import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2195390 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 10201735192) (lf 1204357) (lf 1204357)) (lf 170428060852246) (lf 62128917192781) (lf 141303419363537)) (node (node (lf 1220629) (lf 117659824472116) (lf 1220629) (lf 1220629)) (lf 9224227824150620029082) (lf 9224371956933029675210) (lf 141304358985919)) (node (node (lf 4093878293) (lf 138553095848026) (lf 4093878293) (lf 4093878293)) (lf 11806208974138999439392) (lf 1843297) (lf 3506473)) (node (lf 128105521160359) (lf 128106595147973) (lf 132506789404841) (lf 3441009))) (node (node (node (lf 1188989885655154697) (lf 14630920282) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 1515577) (lf 1728707) (lf 1024121)) (node (node (lf 87421443301523) (lf 126456051843126) (lf 87421443301523) (lf 87421443301523)) (lf 139100906021037) (lf 16980353243) (lf 141304358969569)) (node (node (lf 86441664369572614550798358) (lf 139653412798566) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9445602264933327044768) (lf 9445746397716005126304) (lf 3522881)) (node (lf 15906349229) (lf 120410416455883) (lf 8389533805) (lf 3416479))) (node (node (node (lf 1679533) (lf 98966247473176) (lf 1679533) (lf 1679533)) (lf 35737953443865) (lf 1540282755513507862) (lf 16980598971)) (node (node (lf 84628054144109948558278664) (lf 109964048269376) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35738356211743) (lf 69825498701911) (lf 9482770504547611443392)) (node (lf 53328528777241) (lf 13758931139) (lf 128108608413863) (lf 3359063)) (node (lf 132503030849705) (lf 14832738507) (lf 69826572574823) (lf 12214902838))) (node (node (node (lf 270353) (lf 12483625000) (lf 270353) (lf 270353)) (lf 101716973658265) (lf 66526426882073) (lf 141304224653501)) (node (node (lf 155033153011739) (lf 136352864600136) (lf 155033153011739) (lf 155033153011739)) (lf 140200551866543) (lf 123710025162911) (lf 3162383)) (node (lf 127005338443943) (lf 118211393151171) (lf 62129454243881) (lf 3539297)) (node (lf 1482805) (lf 14027448523) (lf 1144045712428351662) (lf 11275395112)))) (node (node (node (node (lf 1597587) (lf 12080783412) (lf 1597587) (lf 1597587)) (lf 101717107957911) (lf 123709085573321) (lf 9445818464107210014928)) (node (node (lf 10537312403) (lf 126455917625396) (lf 10537312403) (lf 10537312403)) (lf 1548349) (lf 9224362949183415074970) (lf 140204578824415)) (node (node (lf 14832345243) (lf 131956428636256) (lf 14832345243) (lf 14832345243)) (lf 106115691389089) (lf 12986944728738600517664) (lf 3375413)) (node (lf 128105521160329) (lf 128106595131529) (lf 136905372803273) (lf 3539313))) (node (node (node (lf 7379382255801213173892) (lf 1187940) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 66524279136309) (lf 14430134419) (lf 1024053)) (node (node (lf 118208171548823) (lf 139650191573046) (lf 118208171548823) (lf 118208171548823)) (lf 139101174472885) (lf 15101305037) (lf 141304224751857)) (node (node (lf 14966595743) (lf 138555109113976) (lf 14966595743) (lf 14966595743)) (lf 14161584323) (lf 15436898498) (lf 3162439)) (node (lf 16040468655) (lf 119860593524939) (lf 68727060930661) (lf 3383707))) (node (node (node (lf 148439304486928) (lf 109961363914776) (lf 148439304486928) (lf 148439304486928)) (lf 106115288719541) (lf 122609976631447) (lf 1144052860663316666)) (node (node (lf 84628054252200188107194376) (lf 12885721152) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115691405495) (lf 69825364451415) (lf 3449251)) (node (lf 123708011454623) (lf 47834058006599) (lf 1071984270166999238) (lf 3490135)) (node (lf 132504104607913) (lf 15906513101) (lf 69826438291535) (lf 14362386518))) (node (node (node (lf 1319057) (lf 119858042454056) (lf 1319057) (lf 1319057)) (lf 136902151184553) (lf 66526426767385) (lf 1153060609606910140)) (node (node (lf 102815008776339) (lf 123159664394326) (lf 102815008776339) (lf 102815008776339)) (lf 7084410014100092207262) (lf 140202699612375) (lf 3227925)) (node (lf 1035923583082487942) (lf 7896134315035445444742) (lf 66528037642341) (lf 3539301)) (node (lf 99517816152213) (lf 13893198023) (lf 62129454063665) (lf 12886007872)))) (node (node (node (node (lf 1351813) (lf 1523857) (lf 1351813) (lf 1351813)) (lf 105015642841255) (lf 132506252353737) (lf 9445818463007429755056)) (node (node (lf 12147957909) (lf 139650057355316) (lf 12147957909) (lf 12147957909)) (lf 1423205656064065564) (lf 68725987057755) (lf 1153061709118423230)) (node (node (lf 12684861589) (lf 15435874404) (lf 12684861589) (lf 12684861589)) (lf 106115557171361) (lf 123710025212113) (lf 3473719)) (node (lf 8560118005452542083208) (lf 1044945627757707400) (lf 1117024664621465800) (lf 3424633))) (node (node (node (lf 147339658625040) (lf 16107315312) (lf 147339658625040) (lf 147339658625040)) (lf 31339772715033) (lf 14832672917) (lf 141303956185273)) (node (node (lf 118209782210711) (lf 14631256154) (lf 118209782210711) (lf 118209782210711)) (lf 139100905971869) (lf 139103322218653) (lf 141304224686273)) (node (lf 12819095703) (lf 15235342531) (lf 196819964199015) (lf 3457353)) (node (lf 1071961176731410598) (lf 6241755211) (lf 138554573168844) (lf 3506559))) (node (node (node (lf 1302663) (lf 10201366552) (lf 1302663) (lf 1302663)) (lf 106115288719529) (lf 118211594469526) (lf 68726792364093)) (node (node (lf 6789122479188201341064) (lf 138551351017536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115691372719) (lf 69825364418639) (lf 3383707)) (node (lf 7084274890716363292816) (lf 1468220762757857351) (lf 1071983720075411622) (lf 3490139)) (node (lf 8855301943827497287824) (lf 8707854109071898132676) (lf 140203907735759) (lf 15436128358))) (node (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (lf 9150449853405433594024) (lf 1558297154291458074) (lf 2089087)) (node (node (lf 837756402579759250) (lf 136353804124246) (lf 837756402579759250) (lf 837756402579759250)) (lf 9371810785588483047582) (lf 140202699579599) (lf 3490073)) (node (lf 1333122668064743432) (lf 1646665) (lf 66527500738601) (lf 3457383)) (node (lf 846777897163571364) (lf 16040714439) (lf 13577312605488510795824) (lf 15033491552)))) (node (node (node (node (lf 1368199) (lf 13422960712) (lf 1368199) (lf 1368199)) (lf 855785096552530070) (lf 8855446076609906933904) (lf 1859795)) (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (lf 139101174472891) (lf 15101305051) (lf 141304359002353)) (node (node (lf 2214846487) (lf 17046683748) (lf 2214846487) (lf 2214846487)) (lf 7121298999747529801888) (lf 141302345474209) (lf 3375425)) (node (lf 12685025453) (lf 6107537483) (lf 7449976907) (lf 3539321))) (node (node (node (lf 1286277) (lf 16912621692) (lf 1286277) (lf 1286277)) (lf 35737953542169) (lf 120960373522580) (lf 16712007864)) (node (node (lf 7896026205551422750854) (lf 16107651184) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9298023808194401632412) (lf 1826911) (lf 141303956119745)) (node (lf 35736342749209) (lf 55530505183301) (lf 131407277777123) (lf 3293515)) (node (lf 1369155862660448272) (lf 7315529805) (lf 1957999) (lf 1187973))) (node (node (node (lf 1695903) (lf 138548666662936) (lf 1695903) (lf 1695903)) (lf 136901614297241) (lf 66526963769431) (lf 141304224768189)) (node (node (lf 828750302635278472) (lf 123158724870216) (lf 828750302635278472) (lf 828750302635278472)) (lf 140200686117023) (lf 140202833862875) (lf 3195149)) (node (lf 94569275629700) (lf 127007083520195) (lf 57731273498697) (lf 3440993)) (node (lf 12550856883) (lf 7449747535) (lf 1144046262788341966) (lf 17046741118))) (node (node (node (lf 14161207443) (lf 100067638165556) (lf 14161207443) (lf 14161207443)) (lf 103916399648923) (lf 122610379350219) (lf 1720444884026638398)) (node (node (lf 1286173) (lf 14630551642) (lf 1286173) (lf 1286173)) (lf 11806208975238779568176) (lf 9371954918371161194654) (lf 3375401)) (node (lf 92919941079177) (lf 99135754527523827993837576) (lf 62129453998121) (lf 3457387)) (node (lf 846777897163456660) (lf 53331750412361) (lf 141303419363565) (lf 16644104312))))) (node (node (node (node (node (lf 1597573) (lf 11274616849) (lf 1597573) (lf 1597573)) (lf 1396149973103861782) (lf 62128917192777) (lf 141303419347177)) (node (node (lf 151736094523413) (lf 119858847760436) (lf 151736094523413) (lf 151736094523413)) (lf 1126004373065261210) (lf 8191345281055680184474) (lf 141304358887647)) (node (node (lf 10805813403) (lf 139652607492186) (lf 10805813403) (lf 10805813403)) (lf 106115691421881) (lf 53332690051105) (lf 3522857)) (node (lf 128104447402121) (lf 114912455614601) (lf 136904835915977) (lf 3457393))) (node (node (node (lf 1188989886728896521) (lf 15033171985) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 35737953558581) (lf 1728659) (lf 991333)) (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (lf 139100906021021) (lf 14832853149) (lf 141304358969537)) (node (node (lf 10805829787) (lf 136355548954736) (lf 10805829787) (lf 10805829787)) (lf 9445602263833815416992) (lf 1153045214564843680) (lf 3547567)) (node (lf 1062952877965025444) (lf 120410282221763) (lf 7584194637) (lf 3506557))) (node (node (node (lf 918828892453732484) (lf 100065759117336) (lf 918828892453732484) (lf 918828892453732484)) (lf 66524816023593) (lf 1540279456911376406) (lf 17114816731)) (node (node (lf 84628054252200188107210772) (lf 117660629778496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 69823350956087) (lf 53332690001951) (lf 9482761497348356702400)) (node (lf 53330676293661) (lf 13758963909) (lf 131407143526599) (lf 3408215)) (node (lf 106114751766697) (lf 15906480331) (lf 69826572574799) (lf 1523845))) (node (node (node (lf 401425) (lf 105564391079976) (lf 401425) (lf 401425)) (lf 136901614280873) (lf 66526963769417) (lf 141304224522429)) (node (node (lf 102814874558611) (lf 138551887888456) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866527) (lf 140202833862863) (lf 3211535)) (node (lf 127005875314855) (lf 127007486173379) (lf 66527500755017) (lf 3375461)) (node (lf 1387141674337476628) (lf 14027448519) (lf 1974385) (lf 12080701492)))) (node (node (node (node (lf 106662426886276) (lf 12214255633) (lf 106662426886276) (lf 106662426886276)) (lf 105015777091751) (lf 132505178595529) (lf 8892402629997261095088)) (node (node (lf 12147925139) (lf 131953475846196) (lf 12147925139) (lf 12147925139)) (lf 35738221977629) (lf 9224371956382669815962) (lf 140203773386943)) (node (node (lf 10805813397) (lf 136354475212896) (lf 10805813397) (lf 10805813397)) (lf 141300197744825) (lf 12986944728738600452128) (lf 3424565)) (node (lf 6789194545579406164104) (lf 1044949476249747652) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 7379454313395251101828) (lf 15435874321) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737953558569) (lf 14698569923) (lf 827445)) (node (node (lf 118209782161559) (lf 12886425664) (lf 118209782161559) (lf 118209782161559)) (lf 139101174472877) (lf 16980386013) (lf 141304224751841)) (node (node (lf 10671579287) (lf 139654620758136) (lf 10671579287) (lf 10671579287)) (lf 15235326147) (lf 1603340847951945796) (lf 3227975)) (node (lf 12819226791) (lf 119860459299010) (lf 62129722662989) (lf 3408255))) (node (node (node (lf 1302673) (lf 117657945423896) (lf 1302673) (lf 1302673)) (lf 101717107974313) (lf 122609976533143) (lf 2072701)) (node (node (lf 84122774184073) (lf 126456722931776) (lf 84122774184073) (lf 84122774184073)) (lf 106115691405487) (lf 52232909938719) (lf 3482023)) (node (lf 123705863938201) (lf 56630151028807) (lf 1071984270166999206) (lf 3539287)) (node (lf 7084346957107568115856) (lf 14832738501) (lf 140203907735783) (lf 14630821978))) (node (node (node (lf 1450129) (lf 123156577386536) (lf 1450129) (lf 1450129)) (lf 136902151184537) (lf 1794139) (lf 1153060609606779068)) (node (node (lf 120407194820755) (lf 14362116182) (lf 120407194820755) (lf 120407194820755)) (lf 9371810785588751548590) (lf 122610245099679) (lf 3375385)) (node (lf 1035927981531652230) (lf 8486430125394151096454) (lf 62129454227529) (lf 3359079)) (node (lf 103916265447573) (lf 14966972619) (lf 13577312605488510992464) (lf 13422878792)))) (node (node (node (node (lf 1613957) (lf 12885426193) (lf 1613957) (lf 1613957)) (lf 105015642841239) (lf 8265082710607389065360) (lf 2056419)) (node (node (lf 12147990677) (lf 12483739702) (lf 12147990677) (lf 12147990677)) (lf 106115557187765) (lf 53332555816989) (lf 1153061708313116862)) (node (node (lf 14832345237) (lf 16107044964) (lf 14832345237) (lf 14832345237)) (lf 141300197728441) (lf 141302345490653) (lf 3506487)) (node (lf 8560118009301034123400) (lf 1044949476249747592) (lf 1117024664621465768) (lf 3449251))) (node (node (node (lf 1286289) (lf 16643981329) (lf 1286289) (lf 1286289)) (lf 66524279136297) (lf 14765670596) (lf 17181909224)) (node (node (lf 6715326495144419672198) (lf 15033909344) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7084401006900703232156) (lf 16980353229) (lf 141304224555201)) (node (lf 14966579351) (lf 15235375299) (lf 196819561537606) (lf 3490121)) (node (lf 1450033) (lf 7315497035) (lf 138554573168812) (lf 3539327))) (node (node (node (lf 1433735) (lf 126454038577176) (lf 1433735) (lf 1433735)) (lf 136902151184567) (lf 122060220711062) (lf 1711436585126035516)) (node (node (lf 720660063086346376) (lf 139650862661696) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115691372703) (lf 69825364418591) (lf 3178761)) (node (lf 8264866511433774596240) (lf 1468229558850879559) (lf 1908841) (lf 3318163)) (node (lf 12282405043) (lf 1695823) (lf 140203907735727) (lf 16107217008))) (node (node (node (lf 12013707411) (lf 136350717116456) (lf 12013707411) (lf 12013707411)) (lf 9150449853405433495704) (lf 12765570287955624935450) (lf 210015244632158)) (node (node (lf 981871590655615122) (lf 138552827412566) (lf 981871590655615122) (lf 981871590655615122)) (lf 9371806279240076607646) (lf 140202699579551) (lf 3522841)) (node (lf 10920940896786848227336) (lf 44535120453701) (lf 57731139051561) (lf 3506535)) (node (lf 846777897163571348) (lf 16040845519) (lf 13577312605488242360368) (lf 1106020)))) (node (node (node (node (lf 1630343) (lf 14362001425) (lf 1630343) (lf 1630343)) (lf 828762948696850582) (lf 8855446076609772716176) (lf 1859763)) (node (node (lf 47830836387863) (lf 119858981978166) (lf 47830836387863) (lf 47830836387863)) (lf 103916399665325) (lf 123709890977997) (lf 141304359002337)) (node (node (lf 4228128799) (lf 131956831289446) (lf 4228128799) (lf 4228128799)) (lf 9445602264933595545776) (lf 1153045214564942032) (lf 3440961)) (node (lf 15906250925) (lf 6107553867) (lf 199018987487306) (lf 3187075))) (node (node (node (lf 1679493) (lf 17046683665) (lf 1679493) (lf 1679493)) (lf 66524816023605) (lf 14765555860) (lf 140754200363192)) (node (node (lf 1253401) (lf 16644522104) (lf 1253401) (lf 1253401)) (lf 9298010295745849426076) (lf 53332690034775) (lf 141303419248833)) (node (lf 53328528793625) (lf 178125984563269) (lf 128108608643271) (lf 3178833)) (node (lf 106114751783085) (lf 6241755205) (lf 7584211047) (lf 10201636888))) (node (node (node (lf 1695919) (lf 139648178307096) (lf 1695919) (lf 1695919)) (lf 106115288703145) (lf 53332287348761) (lf 139105067180253)) (node (node (lf 828750302635262088) (lf 13422592072) (lf 828750302635262088) (lf 828750302635262088)) (lf 105015911309487) (lf 123710025195679) (lf 3244301)) (node (lf 98967322140804) (lf 118211393167559) (lf 57731273498665) (lf 3473761)) (node (lf 12282388627) (lf 5302214727) (lf 1144046262788341934) (lf 1105937))) (node (node (node (lf 12013756563) (lf 12483723316) (lf 12013756563) (lf 12013756563)) (lf 105015911276699) (lf 138003676373211) (lf 1720444884026638398)) (node (node (lf 2214830107) (lf 126458467762266) (lf 2214830107) (lf 2214830107)) (lf 11806208975238779568160) (lf 9371954918371161129118) (lf 3408169)) (node (lf 128104447402149) (lf 99135754527527676485877768) (lf 66527500509225) (lf 3285391)) (node (lf 1499191) (lf 62128917192783) (lf 141303419363561) (lf 16912539772))))) (node (node (node (node (node (lf 1204359) (lf 11275477032) (lf 1204359) (lf 1204359)) (lf 105015777091763) (lf 101553310987325458780586000) (lf 141303419314353)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 1126003273486450842) (lf 9224371956933029675162) (lf 141304358887615)) (node (node (lf 10537361557) (lf 15033204832) (lf 10537361557) (lf 10537361557)) (lf 141300197744829) (lf 53332555800609) (lf 3211569)) (node (lf 128104984289445) (lf 128106595147913) (lf 136904835915945) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 15033573472) (lf 110512261243017) (lf 110512261243017)) (lf 31339772813353) (lf 14698602707) (lf 991285)) (node (node (lf 118207768879251) (lf 136351656640566) (lf 118207768879251) (lf 118207768879251)) (lf 106115557138605) (lf 139103053766861) (lf 141304358904033)) (node (node (lf 10805829783) (lf 138554572243056) (lf 10805829783) (lf 10805829783)) (lf 13356277955) (lf 1153045214430625952) (lf 3178821)) (node (lf 11879702695) (lf 120410416439491) (lf 8389501029) (lf 3539325))) (node (node (node (lf 253969) (lf 12483493912) (lf 253969) (lf 253969)) (lf 66524816023577) (lf 12617996333166656798742) (lf 17114816699)) (node (node (lf 84628054252196339615170568) (lf 119859653066816) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 69823350956063) (lf 69825498701903) (lf 3219847)) (node (lf 53330676293657) (lf 918844288368394372) (lf 127008828350631) (lf 3424599)) (node (lf 132503030833321) (lf 14027432133) (lf 8523735143) (lf 12885991488))) (node (node (node (lf 663569) (lf 109962437656616) (lf 663569) (lf 663569)) (lf 136901614280857) (lf 53332287234073) (lf 139104127525053)) (node (node (lf 120407060603027) (lf 139651399532616) (lf 120407060603027) (lf 120407060603027)) (lf 140200551833775) (lf 140202833862815) (lf 3244303)) (node (lf 127005875364007) (lf 127008023044291) (lf 66527500754985) (lf 3391845)) (node (lf 103916265447603) (lf 14966989007) (lf 62129856913489) (lf 12214919222)))) (node (node (node (node (lf 1122437) (lf 12215001142) (lf 1122437) (lf 1122437)) (lf 105015777091735) (lf 123709085556937) (lf 9445818464107209818288)) (node (node (lf 99516339658901) (lf 136351522422836) (lf 99516339658901) (lf 99516339658901)) (lf 68723839311925) (lf 1810525) (lf 1153061709118554334)) (node (node (lf 12684894365) (lf 138553498501216) (lf 12684894365) (lf 12684894365)) (lf 106115691323553) (lf 12986944728738332016672) (lf 3359031)) (node (lf 8560118009301034123428) (lf 936859236700815496) (lf 132506789159081) (lf 3375481))) (node (node (node (lf 237585) (lf 15436226662) (lf 237585) (lf 237585)) (lf 35737953558553) (lf 14698569875) (lf 2039929)) (node (node (lf 118208171532435) (lf 13423296584) (lf 118208171532435) (lf 118208171532435)) (lf 139101174472861) (lf 15101304989) (lf 141304224751809)) (node (node (lf 12819095707) (lf 139654889193596) (lf 12819095707) (lf 12819095707)) (lf 13624729795) (lf 1892455) (lf 3375433)) (node (lf 16040452263) (lf 5436448843) (lf 139104396091597) (lf 3441023))) (node (node (node (lf 1433745) (lf 119856968712216) (lf 1433745) (lf 1433745)) (lf 101717107974297) (lf 122060220809414) (lf 8389501021)) (node (node (lf 101715094462613) (lf 131954281152576) (lf 101715094462613) (lf 101715094462613)) (lf 106115691405471) (lf 69825364451407) (lf 3514795)) (node (lf 123708011454621) (lf 56630687899719) (lf 1044962122311188646) (lf 3359067)) (node (lf 8855234388183685070992) (lf 15906480325) (lf 132507192058063) (lf 15033475168))) (node (node (node (lf 1712273) (lf 11275108392) (lf 1712273) (lf 1712273)) (lf 136901614182553) (lf 52233044189259) (lf 1139548160517701820)) (node (node (lf 120409073901723) (lf 126458199326806) (lf 120409073901723) (lf 120409073901723)) (lf 9371810785588751548574) (lf 140202699612367) (lf 3424537)) (node (lf 1384489) (lf 8486466157489772093574) (lf 62129454227497) (lf 3408231)) (node (lf 101716973625493) (lf 16040714443) (lf 13577312605488510992432) (lf 14362402902)))) (node (node (node (node (lf 1122439) (lf 12886089792) (lf 1122439) (lf 1122439)) (lf 105015642742935) (lf 8855378520966094717072) (lf 2056403)) (node (node (lf 6641530511650192507012) (lf 105565330604086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115557187757) (lf 68725987057741) (lf 1148555359906676926)) (node (node (lf 14832607389) (lf 16643981412) (lf 14832607389) (lf 14832607389)) (lf 141300197728417) (lf 123710025212065) (lf 3522871)) (node (lf 8560118009301034107016) (lf 1044949476249731208) (lf 1080992019110232232) (lf 3473785))) (node (node (node (lf 1417361) (lf 16644186232) (lf 1417361) (lf 1417361)) (lf 66524279136281) (lf 14765670548) (lf 140754200363192)) (node (node (lf 7895918115861830975622) (lf 1523812) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9298023808194401697964) (lf 16980353181) (lf 141303956250849)) (node (lf 14966841503) (lf 8338874188302428700867) (lf 1612349146718330950) (lf 3539273)) (node (lf 62126769446953) (lf 5436448837) (lf 131957301805228) (lf 1106053))) (node (node (node (lf 1695879) (lf 131951596797976) (lf 1695879) (lf 1695879)) (lf 101717107875993) (lf 999917328870719638) (lf 141304224768237)) (node (node (lf 828750302635278484) (lf 117661166649416) (lf 828750302635278484) (lf 828750302635278484)) (lf 140200686117047) (lf 123710025195735) (lf 3227913)) (node (lf 8265006124671624773776) (lf 113812943986883) (lf 62129454243941) (lf 3375457)) (node (lf 12550840499) (lf 5436465227) (lf 140203773452495) (lf 16644087928))) (node (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 105016045559987) (lf 1558297154224209946) (lf 210015244632126)) (node (node (lf 981886983952629915) (lf 139652339056726) (lf 981886983952629915) (lf 981886983952629915)) (lf 1581121) (lf 9371954918371161194702) (lf 3277083)) (node (lf 10920940896786848227336) (lf 48933703852103) (lf 66528037642313) (lf 3539303)) (node (lf 828761849185206420) (lf 8781650092566125297862) (lf 13577312604388730732592) (lf 15436144742)))) (node (node (node (node (lf 40134926082057) (lf 14362484822) (lf 40134926082057) (lf 40134926082057)) (lf 855785096552431766) (lf 1761491) (lf 1728691)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 103916399665309) (lf 139103322218715) (lf 141304359002305)) (node (node (lf 4228112411) (lf 136354877866086) (lf 4228112411) (lf 4228112411)) (lf 9445602264933595545760) (lf 1013431976714698912) (lf 3473729)) (node (lf 12684992677) (lf 1486237360290627659) (lf 1941613) (lf 3219847))) (node (node (node (lf 1417373) (lf 17046839422) (lf 1417373) (lf 1417373)) (lf 31339638497305) (lf 1761367) (lf 17114833147)) (node (node (lf 31338296188951) (lf 16912957564) (lf 31338296188951) (lf 31338296188951)) (lf 9298023808193998979228) (lf 69825498701915) (lf 9482770506747171569856)) (node (lf 53330676293663) (lf 178127595208773) (lf 128108608643239) (lf 3211601)) (node (lf 132503030849709) (lf 14027432139) (lf 8523751535) (lf 11275378728))) (node (node (node (lf 927837191354318982) (lf 98967321215016) (lf 927837191354318982) (lf 927837191354318982)) (lf 106115288703129) (lf 66526426882121) (lf 139105067180221)) (node (node (lf 1269787) (lf 126457259802696) (lf 1269787) (lf 1269787)) (lf 105015911309471) (lf 123710025162959) (lf 3260685)) (node (lf 98967590576260) (lf 127007486189767) (lf 66528037642343) (lf 3490145)) (node (lf 12550824083) (lf 6375989323) (lf 1080995317645164718) (lf 1187975))) (node (node (node (lf 14161240211) (lf 105565196386356) (lf 14161240211) (lf 14161240211)) (lf 855787295844221082) (lf 122610379350171) (lf 1720444884026638398)) (node (node (lf 4093878299) (lf 131956025983066) (lf 4093878299) (lf 4093878299)) (lf 11806208975238779502624) (lf 9371954918370892693662) (lf 3424553)) (node (lf 101716705222823) (lf 99135754527527676485861384) (lf 136905372803303) (lf 3375473)) (node (lf 170428463513655) (lf 53331750395977) (lf 132507192074449) (lf 17046757502))))) (node (node (node (node (node (lf 1597575) (lf 12080021521) (lf 1597575) (lf 1597575)) (lf 101717107957927) (lf 101553901283135817486237712) (lf 132506789224625)) (node (node (lf 10268876947) (lf 12080414772) (lf 10268876947) (lf 10268876947)) (lf 1126004372998078618) (lf 9224371956933029609626) (lf 141304358756543)) (node (node (lf 12684861595) (lf 126458870415456) (lf 12684861595) (lf 12684861595)) (lf 106115691389105) (lf 12986944728738600517712) (lf 3309873)) (node (lf 128104447385737) (lf 128107132035269) (lf 128108608430249) (lf 3506545))) (node (node (node (lf 6198790635083801870468) (lf 819217) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 31339772813337) (lf 14430134467) (lf 1024101)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 106115557138589) (lf 139103053766813) (lf 141304358772929)) (node (node (lf 12819112095) (lf 139654083887216) (lf 12819112095) (lf 12819112095)) (lf 13624713411) (lf 15504007363) (lf 3227973)) (node (lf 12819243183) (lf 113263389532354) (lf 7315693645) (lf 3359103))) (node (node (node (lf 647185) (lf 105563317338136) (lf 647185) (lf 647185)) (lf 66524279021593) (lf 1540282755446259734) (lf 16846119099)) (node (node (lf 84628054252200188107210760) (lf 123158187999296) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 69823216672799) (lf 69825498701855) (lf 3350935)) (node (lf 106113677910169) (lf 1630279) (lf 131407143297191) (lf 3473751)) (node (lf 132504104607917) (lf 14832771277) (lf 8523735119) (lf 13422862408))) (node (node (node (lf 1187977) (lf 117659019165736) (lf 1187977) (lf 1187977)) (lf 106115288604825) (lf 66526963769369) (lf 1153060609606910172)) (node (node (lf 120409073885339) (lf 119861129461846) (lf 120409073885339) (lf 120409073885339)) (lf 140200551833759) (lf 122610245099727) (lf 3326223)) (node (lf 819750800968704134) (lf 127008023109831) (lf 57731273269289) (lf 3424613)) (node (lf 101716973740181) (lf 16040730831) (lf 62129722499121) (lf 1523847)))) (node (node (node (node (lf 1220741) (lf 1523729) (lf 1220741) (lf 1220741)) (lf 101717107859607) (lf 132505178579145) (lf 9445818464106941382832)) (node (node (lf 10537345173) (lf 138550545711156) (lf 10537345173) (lf 10537345173)) (lf 68723839311901) (lf 53332555817037) (lf 1153061709118554302)) (node (node (lf 14832378013) (lf 139653010145376) (lf 14832378013) (lf 14832378013)) (lf 141300197744817) (lf 12986944727638820388896) (lf 3424567)) (node (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 136904835670185) (lf 3408249))) (node (node (node (lf 630801) (lf 16107044881) (lf 630801) (lf 630801)) (lf 66524816023607) (lf 14161584277) (lf 1693419987324829752)) (node (node (lf 118209782145171) (lf 14362820694) (lf 118209782145171) (lf 118209782145171)) (lf 139100905971885) (lf 139103322218701) (lf 141304224686305)) (node (lf 14966579355) (lf 14161600707) (lf 1612349146718330950) (lf 3424585)) (node (lf 16040583343) (lf 5167996997) (lf 139104396091565) (lf 3473791))) (node (node (node (lf 1695889) (lf 123155503644696) (lf 1695889) (lf 1695889)) (lf 136901614297269) (lf 122060220809366) (lf 8389500989)) (node (node (lf 101715631349909) (lf 136352327729216) (lf 101715631349909) (lf 101715631349909)) (lf 140200686117051) (lf 69825364451359) (lf 3547567)) (node (lf 123708011454617) (lf 56630687948871) (lf 1071984270166769830) (lf 3391835)) (node (lf 8855301943827497320592) (lf 15906611405) (lf 132507192058031) (lf 1089636))) (node (node (node (lf 10134659219) (lf 126455112319016) (lf 10134659219) (lf 10134659219)) (lf 7084382990303170461848) (lf 1558297154291458122) (lf 1153060608667254972)) (node (node (lf 120409073868947) (lf 131955757547606) (lf 120409073868947) (lf 120409073868947)) (lf 9371810785588751483038) (lf 140202699612319) (lf 3473689)) (node (lf 1333122668064800809) (lf 8486466157489704943750) (lf 66527500738633) (lf 3424615)) (node (lf 103915996881045) (lf 14966972615) (lf 111225344864161882050265136) (lf 14630838362)))) (node (node (node (node (lf 1237127) (lf 13422362641) (lf 1237127) (lf 1237127)) (lf 855785096552530086) (lf 8855446076609906966672) (lf 2056371)) (node (node (lf 1237015) (lf 109963377180726) (lf 1237015) (lf 1237015)) (lf 106115557187741) (lf 68725987057693) (lf 141304359002361)) (node (node (lf 1302559) (lf 16912449636) (lf 1302559) (lf 1302559)) (lf 106115288670369) (lf 141302345490641) (lf 3277117)) (node (lf 11879686309) (lf 1663051) (lf 1117024664621220008) (lf 3506553))) (node (node (node (lf 1679505) (lf 16912449553) (lf 1679505) (lf 1679505)) (lf 35737953542185) (lf 14094467220) (lf 17181909176)) (node (node (lf 7896026205551489900678) (lf 15436562534) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9298023808194401697948) (lf 9298167940976811278492) (lf 141303956250817)) (node (lf 1318945) (lf 1613893) (lf 196819964190790) (lf 3162443)) (node (lf 1369129474381381648) (lf 6241787981) (lf 138554371571884) (lf 1089553))) (node (node (node (lf 1433759) (lf 136349643374616) (lf 1433759) (lf 1433759)) (lf 136901614297257) (lf 53332287348809) (lf 141304224768221)) (node (node (lf 828746454143238280) (lf 119860189937736) (lf 828746454143238280) (lf 828746454143238280)) (lf 140200686117039) (lf 123710025195727) (lf 3178765)) (node (lf 99517413531813) (lf 118210990497987) (lf 66527500755045) (lf 3408225)) (node (lf 12148170899) (lf 6376005711) (lf 140203773452463) (lf 16912523388))) (node (node (node (lf 12013723795) (lf 139649252048936) (lf 12013723795) (lf 12013723795)) (lf 105016045559963) (lf 122610379350227) (lf 210015244501054)) (node (node (lf 981886983952621714) (lf 123159932829786) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356162593) (lf 8265145767599913156766) (lf 3490079)) (node (lf 101716168335525) (lf 99135754527527676485877828) (lf 66528037642281) (lf 3391851)) (node (lf 846776247694688404) (lf 1712209) (lf 132507192107241) (lf 16107233392)))) (node (node (node (node (lf 1188972293469110281) (lf 14630469649) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 855784546461073558) (lf 1794259) (lf 137454121795762)) (node (node (lf 47832447049751) (lf 12214632502) (lf 47832447049751) (lf 47832447049751)) (lf 139100906021045) (lf 14832853197) (lf 141304358969585)) (node (node (lf 4228112407) (lf 138553901154406) (lf 4228112407) (lf 4228112407)) (lf 9445602264933595480224) (lf 1153045214564941984) (lf 3506497)) (node (lf 15906218149) (lf 113813212455107) (lf 7584194661) (lf 3391869))) (node (node (node (lf 1679517) (lf 92369177608216) (lf 1679517) (lf 1679517)) (lf 66524279119913) (lf 1540282755513507910) (lf 16980599003)) (node (node (lf 48929945329673) (lf 17047175294) (lf 48929945329673) (lf 48929945329673)) (lf 1564735) (lf 53332690034719) (lf 9482770506746634698944)) (node (lf 35736342732825) (lf 13490495683) (lf 131407277777095) (lf 3342673)) (node (lf 106114751783081) (lf 13758980293) (lf 7584211023) (lf 12080685108))) (node (node (node (lf 139273) (lf 100066832859176) (lf 139273) (lf 139273)) (lf 136902151184565) (lf 48934106505241) (lf 141304224653533)) (node (node (lf 50029859676187) (lf 131954818023496) (lf 50029859676187) (lf 50029859676187)) (lf 140200551866551) (lf 140202833862871) (lf 3293453)) (node (lf 100617059377319) (lf 127008023060679) (lf 62129454243913) (lf 3514795)) (node (lf 837769598330101906) (lf 7449731147) (lf 1144046262788145326) (lf 10201653272))) (node (node (node (lf 7748434236364146507923) (lf 109963242962996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1126004373065261234) (lf 122610245001371) (lf 141304358985951)) (node (node (lf 6241394717) (lf 136354072559706) (lf 6241394717) (lf 6241394717)) (lf 11806208975238511067168) (lf 9371950412022486253726) (lf 3457321)) (node (lf 101716168335497) (lf 114912455614661) (lf 132506789404873) (lf 3408241)) (node (lf 1396149973103861782) (lf 62127843418185) (lf 132507192074417) (lf 10200743953))))))
set_option maxRecDepth 524288 in
private def p2195390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4437c816e8e1b1c343b581fd0a622b3615f85b90d1d2b2e311882894f7075413f4205806600dc26f84e9096e18f4036806b0d3208145418611159620d43128a7a959710742c4863710520794524c62b10110816414820514fd09c6138809104e50ade0a28800840b00cc01b84df09d212dc34c863d083a18cc2fb82b70409079601b87b903ca07ac30f843706560d12102c6330afa20a42c485530c6e0884026804b0fba1a3c15f8205101a0ba452484510c56202450c81d501662b26554861e949320b41a385330d971dc4365871103f9081602787dd041a0814228861f06620daa15bc03709d200cc26f84b70d3218f415b84e9006600dc26f84b70d3201ac034868b14912b1e408880d03b20a02562c06d00d6183c32f860a958701b403586a90afa183a560c06d00ce2afe1af858307252af62a985309577100c2834ab985862ade50981fd156b1eb4387c7930e1d19e633c8ab38a622ac63d68aaf8f261dba366ca690d9a1e1a556c20115571d243af87129553002429442b7856e1a3a553c33106560e3a3c8c7dd0f72149c00546c98d921e42552c2c304052a8e04e814508821d063a086d10eaa1422550c1450a112a7e13280da953b28343c64a9b809600cc03e80f2953302742204a978c6e0c0c026804b053e276c1744a95836a17b2549c5bd0ce52a4621680f0951f182c30786a90b6d2a3625084809517098c31a4a898c7e12743354a87874e122a542c64110212a0e31e86990cd12a0631e866694ff188c41a4a7d8a52187a53dca5b101129e63d982fb0d9f1b3c3904a77869a29d62e2852e94e7189c41c4a71898219ca537c6450d1d29b612781d303e129ae20185ea94d3100c2fa4a4994920c7a533c2470c5d299625c848094c701a4033804b0fba02440fa80d103ae074c05c4a61891a0cdc21c4a5f8afa1aa431a4a5d8e1a1ea43754a5b853e204252cc29f05dd295e320827e94ab050c371c6e30091294e04e844294a30d34201894d8bd61df43d4894c949f04f416082fe949b1dc404e86cb0e220802525c5c50a61292614c88108daf1b5c0184a478b7a20c2522c4b9097a12044104a43869a10fa15bc2cf10210ad615b803d0569290620f848493671ac451f899d0b5a26ca51fc66b0cd212d44f84a3d80ee02ca51dc16303252676156899c84a3094410b4a39922a178c2b5893306be238251bc68d0d220b644b44a35879e010c25885b694670d942a4854d0b9e059a514ca29146221942b688da946315e42b5886c945328a44894a2f8f8e15cc3e742ab855616bc2d68955008628b6156866a8557199c33482ab12a928ae00e80c89453237c2b98870944f289c46e857310dd289e2ac855b10c9289631e863f125612f447f4955894e2552511c2a903e528861ae854893ab043c1e789d4943f072418d4a1d88620e5250dc1c303291cc63c287309433099431b4a178da21dac2994a158982284e16186769423260c21f4a0f8f261d12506c7a90e81282e0ce81f4941306d40ba4a07826e03621ecc34d0a5d0f5e1eb83d89347096c4d146e783aa0a4c0f846c780921b1c3734a058ed61ea439649d7884a275a501c6c90e5d2806192836a93ff172433949fd849e18e24fdc0ef050d27e6154866a8e071b3c38149f78f261bf24fac9930ec527ce262867a93e316b44ea49ef8b8214ba4dfc2c9137d27b60b1854a938f076416f89c693d7130433b49e989e2279e2ea868c93cb0d7c2a449e38ce627864c9875493bf06ac02e46c98d921d624eec57d0c65276e127863687b30f6433949d984be18da4ebc4d5089d1d963d0876493ab16bc02149d392a21be2378c75f0de127462c486328a6f171429b49cf8e1a1ea438c49cd8d921e424e5c7910f261c6a4e4c58f132d271e3228280938b26141be49c3873e0cd24e0c29f050126fe0ec8218937b257c29849bb83a6093c10c46ff8d961bfa4dcc341086526de2c289b584d218d24d9c4b30ccd1e7e3d0879e93631ae4319470993261c224d7c25f0c69252e32282cf129526b631f8484935712f433b49a983a6092410c49a789be113a4d2c4eb08a9268e0e483229343107c24c8484933f09a40e48192933b0aac021499b8d5a18da4ccc34708a1265e1318638932b170431786750f1a264e3d487a693231e443c98780931f1ab41298634931b092410d498b8d3a199a4c4c35f12fd261e1a3897e930b1c04399c6cd0e65260e3a287930f59260612f86b70c691cae3c5872a92ff1074228497d85520c8a4bdc1d3049e086a4bcc6b50c6525de31e869d12eb0aa433449738f521daa4b8c3cb008525be350863692db022c21a49618782258239bc41d089d1c9639b879b0e4925a61f8896892d7175c1f8805c92d306bc02e49678d3e1a324b2c5bb120d258e0b7876b0f521be24b0c3c30ccd257e3c2877092bb0b8c279869492b70454140495981de12124abc09d03fd255625280428dc71b8c362c0310d8a1b624a9c5bb0a6125463d4870c929f1b443b58530929b1dac297494b83aa0a4c140494986be11324a3c3a506692516371804892871ea43c649418156114249fc545043d24f604584369277024421b423b8476225249cc24310bd24de49b88e908c6235249bc45908ba236249ac229045e21f2499c931122a24742aa8922926324c4488855d122524c62ab8569123524be47584591209) (ReplayFast.packedGroup 6 0x89c4ab46e18aaa1b825c3c5cb14dd2e16192854c8f0b01642ef47798f0a1de23c9c02501b51c2e3c9870a8eef1e843bb410382060c725c1c12f0501275633489d50cd52e0626f86908dbf00c43a986de95c3132421f479d88062b8453847838f061e143ad4727813a089c1008aab08891c163c587268db300c436c879d0e0a06da5bfc2990cd12df6144827e96f70d1c1c94b79868e15225bbcadf0bd92dd601280d88db71b6c0184b73891a14225b8c4c115252dbe4c18a9896db1854227472183ba1c825b5c3570899295e14c8a5696d313a434a4b67884a187a5b1c34716c52d96091810302a52d8e1fb838c96c3191c1434b5f8b1618d23a2c7930e8a11025aec76b0a612b762f5876b95ba1daa5adcb190dc12b263d685c10edf15543b7479b8b1e18e22d9c6bb0822183a2d8c5b1008216ca03ec07d15911ca63cd872896b3058c10b476f8f261dbc2984b578ada2a525aac03f007a16d25a9c41f094219ac5a8ca4109020684083896100852bee04e8afb16990bb609881350e6d0bae176805705d52d3e2698676969b027422f8442969714d433a4b49818a030c0a2886b003a23625a3c4b50966010a257c4af0962010a5a2c313060a085a5a1c03f00820aca5a0c13505dd2cfe20185bb0abe16842f54b3d8c86191c45f42b785520ada59dc58b15152ce6131887a93bf00644ef4b378ba60b843474b35801e004c21b4b33883a10d2598c7f900b91fd609884548fa31fd43e8800a965f0c9c1d34b2d801e04444f84b2b801e004c21c4b298d2a1a3416786c295972b2c41a46e18b8214c2024c79b0dc20122593c2df043d2c962ee8b2292fb1ab44be880896471a5c5884b218d3e18ca58fc1b50be92c762af8b1b869a266256bc1d90c3d1d9e3c98766817f02fc2508ad6962f1eb4376c7930dd91c5638a87230f66298a572c6a30c6d2b1e35b89dc958b1adc4ec472f8f261cba55ec5c50ce92a6e38781fe952f022c0f94a858e461c52531c5bd0ce9292614c827e8fbb1ee43ee800a943b074c30f47a784ce0c623aec79113de20b2390c075050102fe41480bf14fd1c7634c85cb16211bf64af87468bef171433942b7853e0ba205fcad70956209441481e5056e02fc41e863d0d2218cc58886fd0bee19a454b8a488dfb01340278b110c7a1a4431b86330bba20c42dc8553057e18f44148035006e160c40c85b50806167c33482890606205437e85eb040b2c3438e40bf95ae2a1456b84ab104a208425e8671056e123405f8831040a277441686730f5a1e4c3b78abd009a013c2f08ac4840b16e456185c5105902fe41480bf102a25f452440bf904212f41028289017e20341618a130f4e1ea438c86370dfb088417d82f9028a06d4400826d100902fe4ed86370c662024110825904ae154c4008805028a06d4180871b0e421e4c39186fd0e161d840ba81e3017e1422102c5e3006a00dc1024447900a163c1c942b795ae12ac41288291042079401987b9006e198c32b86970d521ab441e8831102a12f415b881d083a1cdc54d8b17089a0d1c223882d15820d941a2843700de0334571824f0129111e2aa89ef156219da15bca6315ae12ac41288210d2e20f425e86ad102a1aa441886570cc601b40348067091a1d7457287ad0f561e9c3c987a10f521d143a7871908e203745638abb10320adc1a38447087e025c22d880101b2034c3188a1c856f01b40348067071a0e4c218858f100a06d417f863101b60ada55dc45715752b9641084bd15251d7625e875c94c72b5c255882510421a5c41e84bd0d5a205435488310cae198c41481e5091a088458b881d14c62b9440c84570806141c3aec7570eba1e843af874f0f6211c44f580dd158d2b96110806d00d2019c1c683930862163c06d880504822002531c829068e298c416855515c92c66558867294c7088401a87b90c7216144028241046e05644008a6310112c5e20e8a9b089a18e42a98347104212f433b87ad0f5e1e4c3c2876f0f0627bc4168ac10b0a206440281b50b3e29a258acaef10112c4e234862e958f0afc1618ac6953b2a743174a9b857e012c01982c3101a20440ec828101e62a6c03a844e962318f43464b0f8f5e17cc586c7850f052c2e0eb861e961310742264a118b820d345088672960f02741168a9905862bee57d874892fb01ac034825f12f91b96372804892871e9c4a1862e960b0d34581c43f0e8e1dc63c287710a5d2c064f0850895ff2ad40ff4afd828a1424364c6c90c5d2bee3af871303fd2be63af875c95ef012c3ee8091011602ca57ac41d12912bce00480ef150d2bc60ec82df0c8a09fa577c06900ce099456741e583ca2b5a576c5a10bd92bae506875495d3076414341e583ca013c02584a1095613da573c5c10ce52b962e086730a6b2ac429a4ae380961f74066806f01652b862f58adf8f4e2b763d4877c95b707541404ad98c4220e2567c09101b507960f28acf15af20e456ac62710512b4e319863904a61afa568c0ab04b20362567c04f0096128425584fa933316ec297470d8806118c28346d1812e2662102c5b50cd107961028831006600dc26f84e9096e18f4412841d091a2b2c41a86970c6e18cc1108553105218ac40482631432093c4ec88051002203440a8145036a1b444168ac11032079420184650cd2143c2ce86cd8d9a1d72368c1b50e1a)) (q (ReplayFast.packedGroup 6 0x10dc2548c5587020c941a24c53883e126421a4c0398060df2628c51f0a4a0f9420a4c4f8e761012626cb0d0bd5311e03280630be507960f28c469897003c00984ab08750796034806d03ca1492624c4ab1665311e034806d0a4508fe11f8237119d1c164658af511851b6e2be863887fb100c2328c0107fa143424b8c3c867b0cf438286da988b09040a282fe98870c9c1df834498831b5436d45c9883a10ca29ac41d083e23da1a5c5c9069614d44ff4c3f8aa618e261cc737166601bc61c4bd180ca2f42503c097140d1c8e3918754987b04ec3714c3b87c6105a61cc41f166610cc6158095064a120c01f83e9074d30c66188480986f10b40ed861e986b0fbc27d40ff88ae100c55d80ff0a190de600e8378986730ac2444c31825e12221dbc50d076e1422617c1650aa130b604b80c498570414038809498531bb43ac43f987f20d241bd4c27828a0bea612c809000a001c3c54c23883a10da610c10f01b50ff624a83fc983f171448e4c1d84a618da60dc08116650ab631f84a10cce19ac20f82ad16a1306644585c11111305e24682890cd530562bf89e4982716f44844c1186be1142607c36712c1017e02f806302e930363e289f11811302e2de8912981316f44664c0782520c7a4b0c007000a00621bec01d06f910062d584010bd50ab6156899d12c20f342448c0708712d4631f866b16a2199a5a9c3eb165d2cae31f84a10cd6199c0d0841f16562d4c6028111008625842448c0780e22eca602c41f094210d2601c7310ddd300620184650a0d2ffe25c80970e6d2e2e2018b8a905720ac371457b8af6236a5fec01d028a031a5fdc41d17f302ac2274bf78dae2fd624783fd87fa141a5f9c0ab04312fc60da87ea97df260c3394bed8d9e1eca5f5c7ab0ce52fa60da8a6897cf15f431a4be584b218da374c6e90db52f8e2c1863297c30194030850c97bf241447584bb11f120864108007000a1d3a5eeca8503f90466135863681c3046407d80e091ef2f745ef88f7099223a25efc4bd0982239a5eec90f11ea12ec4814a25944a242a5edc437064a11425ecc4f109e6001a5ebc3e507de0e4a5eacbbd066211425e9c8630ada23325e8c40107f61b8a5e7c6210f6d2f3604982a703e52f2e04e844497932f2442f824710852f2611a8233107d2f1e2d2889e978b04bc0794bc38252054a5e0c57115f92efe1f783eb06692ef600d801708a12eee22f8a98977305142854bb78b4a24625dac5bb0b352ece09780f0976322ac5098892975f16842d28912975b100c00e837a9757015c27e44f98022003c0fa44f589f2016427a4ba980aa014427e4ba7826602d25d2cba5174e118c234884e974f23642338848974b242c42b846511c12e8e1a1838c93830cfc1c647fd93821ff25d0c13301712e7e2938548973b15b42bb8914973705640fc402b80ce00aa5cccb9710be08b441f4b97848208ac4214b95920a119c4284b8f920a124447c4af3909a027444d49c1938223a4230884e946710dc089843293df075c211861e93ab02bc10c49c188b2119c42549958f7211643ed47f183ae1fc23fec90b11e2116c42b47fb910a220422c888c8ff3006c00c85508fef155443747f3913e096442847f181161fbe0fa81f3033a05623f6c5830c711fae0a2824106011fa64e782f88fcf142c3c185f48fcb1ac45c747e38a4e27522aec55d13291f863238af2855718fc15547df8aaa27ba005c7d300151f6e3e487e68faf1f143f247cb8f821f8a3e3c7d70fc11ee63e687de8f6f1f543ed47a98fb21ea23d0c7c70f411e2e3df878a8ef71eec3bd475f8f9e1d7a3a9c7bd0ea51d463e187508e9f1f2c3a747b58c82270202ec7b900b91d363db874c802b003400a402b801a00aa013c00d004d00a600680288043017c010401f80be007a011c05f004501763da805c800f001c02e4005800a0172005c7f700151f9e3f6800a8fcb1fa400547e38fca002a3f0c7fb00151f7e3f8800a8fb71fe400547a98ffa002a3d0c7eb00151e2e3f1800a8ef71f7c005475f8fe6002a3a9c7e100151d463f3800a8e9f1fbc005474d8fb6002a029c05300150146028800a8037006c00540198032002a00ac0150015015602a800a802f005c00547398ea61ce2018c77b00611ba63c586e88dab1e2c36a47498f421d3a391c7a90e991bce39186f282431d7c09046f78ebe1d4236ec75f0e91048637b812080631b7401849d5800e28ca03ec06913a901ee03d807c95e710b45794a37803628da155c6b105552e4e320866a96eb09b45ba49c183aa27024b5c01b12d506e603181b8836f018c0db440580ca1012203c065080d2dfe3568b7e8dcf097c3734a018036280251ec01714791066036841886df006c1b7436980360da21b6c01b06d90dae00d836a80570054015495d8c8a257220dc06d0835104e0368412882f01b420b441580da105204ac00f0129073603581cc839701ac0e541d180d607420a8c06902a1009e00a802680530054014415380d2054a4b4c01b12d102ce00b80b2816b005c05a40b7802e02da0b3c01902cd02e600b80b8839f01ac0e7415580d205520b5c01902d505a600c8168868b004c1a2415d802205720acc01102b1056e008815a96cb01a45b24b2f877e2cba5c8cadf0ce92e3e320829913aa0c8a5bfc64116fd2e360fe8ab50ce92e2e2de85ea9713) (ReplayFast.packedGroup 6 0x5623dfc4c10a0d13e634d8a80801b10341e84003813a030a000ccad0f7e000400184f9001a093c3e74cd9825602d2669c4c91525331e25d843e994302c410f4c9d8592295a638c4c908812cd6284875913ee05c23ecc4c90ced1f5625d84408f9f33643db44f98f9e000400184f919651f4e35186348f9b1ab431a44f9994213e23e4c58518e11f161f683a68f87069c0e745fb8d2a17ec34847c1835605a23c5c63d0d1d0c4e129899a861b337c3c5403b835a05a2009c95f12a5004634f89dc801f0a7c0fb400d801a1efc650800f000600040088751002607dc14f803a8027000c000830d00262cd43db40138002000c3e080130f8a1d4416187d90c8a1a843e1430d861a00343df8ca1044213e2186c00d0f7e004c3e28ca1001e000c0008011198e1c44387895f0e3633643ea81f503ee098c13282890ea61dec17d82f9036a05143e987cd0d6a0c4c001800113ba1f442998003000227743e8830d0f920d3431985890f41310635489dc966b000c000862119d51b9e35a89dc801b0c343e486e70f9a00343ec80130f8a1f04161822303fa1c3c3d68a14943f06d43ddc4030be5003600680010006334a01cc2e104fd003618686e7143e1eec0098039001e00340008b350076185434b8c9d01a602e45d081310d21007e620801e993f14ec30f4c6d835e0bc23e1cca10072000c00082bf0d221d4426c87c2813f088c160809f03fd13462688349087d312e09280b8978b161431c4a1f8006000466980010006337c0008003143e0c343ed4a1f80261f1437387cd0f82088c65080390006000422d809d193e1d3c25d8b0708821f643a586970c7a2a140ff82bf0d221d443e1cbc5050d1b9e00080031896337a02ec6690c821d42009c003000233843e38c4b0f8600040018ce10f8e0a643208ce90faa1ab4335848d00221b9c3c5805d0fb21f04009800f0f9a04643bd8437083a1f2422d84c10c8232840018001044e027464f874f08821d0c3a58a8503fe1d2450f403b8072004c007803b086e31b420f84b699af031452e8200998b1adc2c4863a996f059c2a84ca98b8e0122163c2c7013207fa64fc013001e12845e7c41f087128be25e8677143f11c415f80dd05011c5e01887168f7b1ac450f4313802600342a98cc5145d0c3620e8b3480bb32a402e422983ea0c0c0fb405d8002000c02e87c719ae2f3c3518a6f0f85017666b863d0d3a1a3c189800119ae32dc5d087c100ba08a43ea800319ce1e2c11387bb19da1a7467287bd136e0884006801105ae05ac186818a80bb1f0466b83130002000c02e8cdd0f6d017665b87c90d3a18f425c868f057e0b5c16c805d09c61f3464f81190f75327e22d8c9e996f1a7431e8cb699bb00040018cdc8627335c1894cf18612147a349c26b12dd0c4e1898ca90d2533be30a868c8627000400183130f161a7466fc6290f8d336e04f844086273284007801103ea07dc18983030d25335e66b87bf1942003c00881f705261f0a189cca1001e00440fa831303ed335e3e080030002336c66b8cd305b2000c00086a30d2212e427284f3026604a43e687c919da1dec22d8a990e962a1404e80030002337c3c58227040133b6007800d04d6034266fcca1001e004466f4cab80ae32aa674c003000218843e38cdd99ce332266dc00300021f3c66e8cdb0c461eda66eccdd0bae000c02d8cd70a521f3c001800119d2107c20e84f70c4e33ae62587c699d3328430f4a49859e2922673cca1001e0044671c2a903ed08a665082210452338a672cca104420894671c4f90f7d3386650800f002218843ea86290f7e337e12f81f486eb0dd42974cdd80ba0fcc66c87d519b71a8c66b8ca90d21336631187ce99af19143e14cd5852609fa51bc69d146d27ce2e189f299a718943db4cd189b21a42667c4bb15753336359866a99970b0c0fe4cc98c4a1e2a663c1fd0f8133162088394998704d40978282993b326c64e815499831ae44ec4cbf8a9215342e78166997b02a40aa46ff8dfe05ba63bc1b518ee14c265dc26d0c6d32e60da816e996f1a3c27984f105ae017265ac0db01ae04940aa4cb38c561e2a61dc39118760e52658ca85040132be1a68726995b18ac3e74cab80b21772654c2cf0f85329e16786a30d2132466488a42994b0fac2444ca383aa1d42650c61d1669327e04e81ff0e261b7454c4c9d824e1a4264dc12902a93266157866b0cde185c0cf81f0992f099464ac09103e5324e01f803d0b6d324637e8532991f28141bd4173813a0d342b3801d169a1d1c3a586ff0de62a140b980c705ee080a646c2af0562010a4b8c6690cce0abc158897099170a841518b4700860f343334c8996561284335866705420a8c1e68042990f039c2444c8588220e4a641c32506dd32066158286851f0a3c09f830098b307fc1608048862312ac333866b0342316402183c90a3614941888c7f8252054262cc10d0222316219dc3af067531f641280050f7131ee17380b498f3093c10b4c778ed617b263ac4f10baa1a52639c12b016531c60b18257032131be1a185c893ff001c00b44cd899a27fa636c00f002610ea635c45107de2802634c46908be23c2633c4c911d531960e3860c98c71abc3354c618ad221b262fc6b90231317606386f30e95316e35c8c1c98b31aac255843b0a4a147c1f283c50c660e1c20a4c579666))) (q (q (ReplayFast.packedGroup 6 0x27e2412c1d3049e1fba019c03314fd20562d2852a806700cc40a86270c5625f441c479d8b7a1e7240ec20113a605c2408c11913b20252406c009012920162b9801d048205140da84030a1a35343ac4801816a3442019c033102101a625e8672806700cc0ec80691a42187c3208a728097074c63c40378c822b5a019c80d0066201401b8745105a012c53f47458456156c0f2c53100db1dd45428cca809729cc01b880d0066201411582c303ca2094025867510021ecc0a286cf05fe06d4620883080d71d143d6404b8c562c5201bc5c5105a29cc2dc8a7f1586291a01ac5bd17222d5a019c06d00d600d401b80331062012c2dc8623106a162c5474067897a284a026c32d06d5012e53f880d058619d401988310b162034161806b00ce01343d6870f10322024131819302d6012c40e8aef100208b44ab404b9582012a40cc70f19c100ce53f85e3101a079441280331032100c025881d08ae2914400826d1a51291626082c3028a08b469e804f8eaa1432025c0bf00d6019c0268035006e172420e8b33068a0c942288ae315ee18e40ae858502d6062a019c0bf101a0b0c17a867103ca2094034806d00ce01340258033009e27242c78c250c660e4c31c82230d7e0d1c1368801148a207420e8b3315c6025439b807309f618fc30f4a458982116c4ab8aab179507965658835148a0792565cacb15b1355612c86389aa705a410e4d5185aa1a426a7c34d142e1cb26a6c9f702e9352e62c86d689a7026c26984409a9310b407786470909291652288289a8f15e46a2c01d04822822565c1e50d562b2a6a1c2c312ad35063128c24830315442a481810b2d34fe330827e9a7b25444ab4d3b86620daa1b7c33106dd34e634d866a80d301a45654ad58aca14c23eec73d080d1e46339875d8f5a2abc52544478512078a034c0bf0c320134025804f086a20a40348791011634ca034c829105a2b545548069107a1a5c53940698fba20c42dd88290b3e155401b8619017e10cc195834515aa01b403380690c4e2a4c41c87ad0f5e1ab45578b0d102a1d745ab8347088d1f7630c80bf08660cac56a86a9086a1f7441c804d0096013c0458d269a4713ec2274a458d5629ca034c61900da01a402780370972348c28e881d104a11345228331074d291630c8613148934de07784889a5b05ac0c74ad5817e184c01a80371a6e2b5469688389a6f18cc05f8619006e16242198d3586560d12699c62b184934c62af8b049a5f0cac6594d2d8b6a199a695cbd10bd534a6034806700963492693c6291849134650684d09a4b036c06c806f0171348e03680690972130428e88249a43108c21087dc9a3f024421a4d1d8726320c1ca4d1b8592346c082827c9a3709240f94d198b16345e12b863494f70a7c53d4d158b3e166a689ca4b117d344610d87c10431342e0fa81f10222342a687c1d503e2343614d829d0085342e0d080429a1307743e54d078b0a265a682c26304ca009a681c6f70f611e160d7878505e52c1622f8b0481d710b427580eb090934061e78115008533fe0ea8c9499fb0d7c4c4854f173e029400c4cfb99f2190425884af13e20a843344cf98c8219ac33382a313e133de16c869099eb1a7431e8cf38bae0b5c3474ced8d4626da675c80d000a001c3e54ce995ea262409980b29503075c5404ce58116024c0794ca5883e3294520407980f22e9a3bdc801000e00143bd4ce1844607f266fc1110129328e43f888b194622024b8c691174e087a000c00112e132260008c88991700046454c8d800232324ffc00113fd0c46000831096a300045a84c0f8002303a4b0c00112c10ab600082ac80a700040294ba980022ea2028c00100a1005e000801680ab000402a4019800200625dec0011779006e000801a8ff300043fc4bd580022f525a3c001168d12be00084ae947f000451f4a35800228d24f8c00113e126ce00089b2933b00044ce42ab80020aaa4aac00112a9010e000804299930454084828299670f341a24ca38abe16ec5824c99899219ca540c001150126d60cc81ce931b33243db4185820e03c203ec75f194632ca02ec05d0d5a0c1a02ec00100fa0aa4029898d030a096c0e6819b00b906164c6807d055206144da86170cd2066c541c3cf0b6926d600087dd03e2065c5a341858002263403e82a900a619ac64c8617039a07c40c289b5060d263600082a900a2006400b805319c22a0c3358617131a337a541c0010032005c5418ce503a6086a672c00105522a0c1918ce919c201f4028805319be19a41e785b5033e07e40488ce499d333841548ce915060c8a66fc63d19bd33a61548309021e042c3358ce78c2e07ca670c2a906362a0e12f830799ba1eda03ec0010552014402986b100fa0c1c12e824919c200f42d7866f15060c7c672c4ab02a53386000807d0492096c18386b10552014402987dd19c219bc33589f10c2e18f4320815905e607dc085831e99c300043ee8b4695072a0c3348cdf8c820bca5cdc10f02a50c1e000807d0fba0aac3588051060e1d4432087b513f21f9608480f280fb00043ee86b10552014400c801700a601f40e481c700ba00044f88159173607c408986170cd501f600086b105521f9418d832319be01f44f88617021607ca66fca830cd2185c10d82f299bb188c3af4cad83e607dc1318158950318745de47cf8496) (ReplayFast.packedGroup 6 0x26445344e1186be3842725caf5131213cc27889fe99fb15fc67e4e498c7a1a646fe4e47814a01fa705c12f15d12eb642c8925175a24326c3c4f309e2361c0b28e0b0c36385c2a84e0b82ca382a6c3c1db000a05946c34e4585be0b941738d909c8719141434e41865610ca71fc2e505ce001a71ec4371466025271dc513086538e631e861e9ba717546e94e1786ca006a705cca1043e361c7058e1699430b9c6504e37851a0bea71acd430a9938ce31189189c630b241404e2f85a60b4470f4e2d931238ae0578e149bdf069c3064c638cce37bc6314e29800a001c3d44e2785a6277c0e9824905a227fc10d4e258b9a173c4ff4e238c1e18240cd81ca8a8f13cc05880570a8e2f6422a842900a138860e9824b16b1387e1b28367000a006a70ec007000a1f6a5b4c1d30496381a1cfc39f07ea0f1419a49cb8da6008a2bbc64316d1119e2338577139637ca70dc1930322065c0e74e1986c201526adc1d30496356a70bce150aa20d9400b4e158a4e005a709c197039938462c3854e9c1f0f8c1b44e0d9b3210d2705c5d50bae27fa5eccbd9084e11524e5c9cb0c5d382616f86450d2933264f1850a8cb7196c3568cc9063e0c6c087826b050609fc5b2812303ba12740794cc9879e196c0cd8cc90085381e0b1821a8c0b181430181a2854f0a9c15280429c0b2ccc2e48111079a010a701c6b713a134e6255863d1a7138062c782570c71342e12581d31a1537fe6ff8847045e210a6ffc245046a225263fc52518fe146a6feca3f1bde37e26fdc589164137e63348667096632326fbc6410c3d37d62e287909be706d46224df18cd6199c6f7c5ad191937b625584f89bd7175c3474de9883a108c21087da9bcf0a1409680f2852f0a5c14a80429bcb0a8c6f1c2a1008537861cc86e29bbf0a845a34ddd8d3233e2138c1f104e207da67dc6af19f5376e16482169bb308ac6654dd78c4e340631488868acb34044368565122134062ab857110dd00ce0198d009a0b00cc6824d0b8066342a687c0331a1d33ee0198cfa99f300cc67c4a37806628da000c033000132260198c88991700cc6454c8d80663232188c03306212d460198b50981b00cc6064b2b80662caa607c033181d0ab601982ac800b00cc00240078066001a5ecc03317b12d1e0198b46895f00cc2574b2d80662cb251fc033147d28d60198a3493e300cc4f849b3806626ca4cec03313390aae01982aa92ab00cc4aa496b806625aa013c033004d00a6019802892d300cc4b440438066010a3f2c28504fe04b43f24dd58afe17346e9c35d0a9d374648087d91259373e0198961000a001c00d854e9b9b00cc251849f0085372e25d8a429b93108421180169b8f0244086810f192a187421a4dc5848a11843174dc3806632343348dc1833e07da6dfc033000e1eda598c03309da13bc5984dbd806636f427984f1000936f60198bd90f6d36ee3478d43043d36e630c83cd079e10e26dbc927058623324b9c9731b1536d62e0855f169536ce28f8523078e10526d8c429016536be35a89d09a1b00cc6864dad8342067c0fc4dab8a4e1d4a6d4c033000e1d4a6a6c033043615346a6854a9b4f04246b24da58e6e368e03780b29b43191401c4b83826a2e0a6cfc61b0a9a2e7c6cec1ad02cd366e020815c9b3300cc25484ad0085365e24f84889b2b0b0c33d4d9391d612ec57e4d918066001400387509b1f09a431b86ad1af936363b986dd08ae13045214d8b8ace14ca5afc2690d6e2d7a6c4c34d08be2c7437ec6fd0889361e057821e9b0b002405a4d838bae1a526b2c12b1ac9360608581509aff0d6c2264d7d910e0ffe313888e86ef0ffc19c83769af717443464d798b1a1842050c0a100a135de20a851a84a3057c1284d7582ca152a6b9c3ef13bd35c644585bd112135be31588b49adb04c41744d6b8916120408480f09ad302945de4d67917216a445a4d6580ea03c26b1c0330d22353434649ff806600144ff4d618bba1a526afc88b0b7622226aec52f0ab6155443843e187820e9a1dec3e1077a105a6adc15f042d35660998d429aaf00cc00380050f8d353609889689a8706b44b04d3d8162113a4b0c03312c105ce22f81729783090c5e04d31845a350a57ec46715f927560ed89d48bb700cc08280428bb3176402d85da82e708ac0b94bc188ce2f02694c5bb1a612f6e2108bda95fb091457e43f988ae0fe25eac61917a929263228a48966f191459b4a7b8c8229ea026c3e9009931ce03a8c729a4300cc00280070fa133660198005000e1f5a510ca2116f532c603a8cd896f700cc00280070ff1277e01989de90532dec21f4033806620a25c9c29917252d9e31f8b6698f3196435f4b91932619ca52ac13d14a92e2e356863296371a8c4ec4b15883a187a57bc4bd0922141a4c8c9910c5d2bbe597848095c7099431c4ad9803a09040ba4acb8806157c2dd8add16352b0e0ec82df042d2b0622b8a42951f074c055824d043529fe2dd85ea94e70024078498b8c7a262a52dc5791715291e048826103e9291612d81f093a72ccc037873692fb191430f49578586338241eccb10ee920e63518118906b2c3458f4717853e19b2148c717052120c60488b32901302440fb479384c202443c940338c4e188c3158839106a00cc40440bf859e1a3a019c033107a18f405f869714b619aa416c63d0d3a)) (q (ReplayFast.packedGroup 6 0x3c2789cd0d03ed3c262128f089df3107c77c84849e2318947324f0b913e08d44284f058c4622d2781c27b0c3d1f463d4800b0fa2254c77ecab115792566323895913ea120269bc647085a34da754c1d31d51344e68988b696f7177c5bd4cf1861633c2777c8b70b8222e2768c90912a6241a731c2a703ed0ad60458089056a068c0214ab58b42249a40ac0d3041a036a408c05b05d11af615f8553083e3b4435e8647194a03bc13b80e704f619b44fa8481156a0b2c1678e63102a3a5435c881108693a565d4832b0c3d39be0ab8e94902b12e440a4e6389ce398a55ac41f0d7a191c65280ef13ea120413b866d04f63b4455a8e6f05e2014c1958eb69ddb055c76b4ec19cda3a8275bc41f0c3d39be32382e11dc6398a55ac64705b60b7c55a84d71cc7001c7314ab5883e187c1958ee8902b0cdc40a49f5965e0c9c02a46bd9da21af431f8ca50ec73af460246bd9da23bbc35e8ab513ea0bcc78284b91d360afc19b85530ec63b2a4faced105a227d47378c5b1dd907d60e981f49cdf27d47688f0b0972107c19b8ef504a610d460e8ebd060a329430b8e6f1d820cfc2c78eb717513b062ca8e7f1bae3b040bd81f09cdf3a6c15f85530b06161476586770f5a1ebc3b38b0d0a56236c436890514b6244a4faced1057e0cdc2a98e6f13ea094c20f8b17086a2cbc1938c4300aa163c0ed8eb780de3442737ced11dea160c6218b17883e3c0a55ac6bd1dde3b4415f83370aa63bf435d8e6f05e6016c0d781ab034e3c1430684b909aa0e1c58b8eb70b16046466089731bae2ad276dc5c511113ade7688eef1cde0bcc02d81af03563c1477e84d5162e3b6a55ac8a7111e23cc48f88590b8a2e2455a867c962f107c58b8eb69e1f001c0028e639cc6355a786c2490fdd3bf635e8eef1da239bc179805b035e069c209860d0d6e3b4417981ab035e0afc19b855313ea107c21a8ebd194a184c2a883250036022c77e4e6f9cde1af2785c2d109ce3642784c4e7000e00145de48159d3219dc3d687671cda245440a89289cdf3bd470cc6b718392d262278b0913fe02bc70c46bd9dde3b4420f82ef05d606bc0d58f050d7a2d2426a8e6f1dae3b0621a897b1a3e022c05a4e6f80b63c0420f8e6f1d8216446eb833f086a022c0294ec18aa2184c7604f0187023bfa5a4c05b0d7e13f45a48f010b221654783c2570c6d3c061c0833f12fe02bc0294b498d7e2d244ed8ed69693107c5a48eb79df232925a4c6130aa210d4192801b01163ada35eced11dde0bbc78281a7035e016c17582bf0d7a2d2435a89db1dbd2d267688eef05de06bc0d38f05057e0bac02d86bd09aa06ac5a48ec1994a3af46294b4980b60cdc2a989f5162f184c2bf8f008d7b12e420f83370aa6104c27e860d0d7a2ccc2c4858b0afa020475e8a01194a114404b80ab1d822344496891f10ea243442c88e3157a09042328b1716913b0645a8ec110293b4602c8ed09e0b107c02d8057165e3c0e77c84829e03154477fc32506d13bf645d862510f53bee2e2891e9df33af421a4ef791b6227c48888eb1da6214277ac8b51de7188c45d4ef184c207ca209c387078a104a777c643194a04b475e841f08693bb626b89349dd7056c0d14ee9977a2ea265bc585196d3b9e73187c6926b001c0028cdd1b7d08ee11d88a50446233a11dc93504753b960e98a229dc713b4240842b085a0152184c30b06113af60388ebc9dc33afc45e43098612149276fc8bd1dbb18a443d4edb8aa60cdc15f89f593ea3a64311875c9db305640fb42b9807e010415c4ed79bae3a3a76ac8e3123e23cc4928859114e3b4e04e8d889d6f3adc4948625111d3b4609a812d165e120a767c1b511913b1e29586271d8d3b36168820d1d671afc31b4e9b975e3b1c48b47639d663a6c3b14ecb92323b26313892c9d8f167c492475d92221d7455e4ec58b7a1d12761c6770cea3a042e08e8693eb27d44954ec18ec6264c33b8b3c8907120c30a84869d7f189c45a4ebd820a03c275dc34d1b1a29d275cc88911022214448888b10fe36347574937926e23844788457121530e661c8b089d6f18a4310888c9d6b24b46fa891e9d6714ac45a4eb18ed62cfa757c88911022c7443f4ead884a1132755c63f133a19b2754c2a71d4f09240f84ea5870211324b9c8e510ee24b448c88f512420d3440a89730ec529de475891114ee236a736c6211cd93a8e12e8c949d43245474fc627125127d648a891d12522af44fa88149d3b17144884e9b932619da74cce33125539fe4718e7f12493a5e4758911163a236a74ac26303e13a4e31389189d23189c4894e8f922e3a36315888e9d1724b447984c112193a263138e719ce223aa743c907098223b2742c9191d0718ac4484e81924e23bc26089089cff24b4479890d123e39f66c68b1c9cf7249c6fa891a9cf323c4260890a9cef24bc48a4e759226188c4914e738cda199c14c86c09ce313044824e6f925239b631189169cd723c4734c62311d5399e13b866c9ccb188c4434e638c4e1d7a730c1ab05e1397e0ee828692b310b44ac4e5d878a0f2c2924e5b855e16bc334400f83aa003a652c41f194a2cbc2444e5987960a9a72bc4bb08b210fa4c8c575048606d44c84e5583ae385a729ce4f012210d41e58b47191a39460ab81f8803f050c0a2801e9c9f02446114e4d913e167c451499188c6) (q (ReplayFast.packedGroup 6 0x24127c0cd8d07b13dae7438f6b1f013e0e34f8b369f032d4c69b830c9eff09d4339498d883e3a1c7b5895916a626327bec647090212141df80e70085263669b898c9ef7007404e881c96ef2a4c2de8b769ef30fbc1f985509eef18ac3af4b7b80a601540288b7a9eeb24942de892c9b6f36dc4514f7391960b0c4504f6b9d0e191c10881d51ed63a1c323841f0e2e10d40458ee68ebb227c46482c30eb93bde77b89129ee307541498ea29edf0b0c7b6c5a511913d9e0ea8f669ed70f2c7b34f69955e254a7b3cd0d04fd3a1e7af8ee09bdf18ac43d4bab80b62eaa66eccdd1bde2ec42e28e869ecb247c48b892510ea234476288a69ec7059410b4f6184be3b5a7afc63f083e12842ff4f5d8a6223b27adc41f1e3632945978f5980b23af27abc41500b20f9458b4f55883e3c6c21a4f5389723ab27a8cee11dea1a5c5954ed395ca097c6b7cd6f10f53ab645688b7117222bc4228ed31125334632186a119a115de48588e1125624dc4788f4513d6260c521436b9d5a15dc1f8836a9d2b37d445b4c699d2a31a423088d49e9f25844ff821c9e9b171445b4f4b87de0daa522c2a71489337666e87ac9e931ccc3c349a5884a26927a3c2c311553d1673c892a9e8704ac22a4f41952622e26f7cdef11653cfe0e9824b03e13cf66a1821c9e7723b454c88528207041c0814f39912e290c4504be197c2208a767cecf10d93cde13987ee9e6b227c31188a49e67175c0b085509e6301d400b4f2f82ae07c2796c4d516113cae03780169e53189c44f4f27837e0c6a2ffc5ff194a3c1c21a4f25922a18ac4464f2391560b0c4494f21863e0c6c12e8b9a9e3f11440378bbc9e3b1d146754f1b89023c1c2444f198c7e32946028f07825e3af2776c63f0bfd3a56425845d109139fe0b2821e9897036c3f88c4b01ad344e1c3851a8907120c28e8123162d33765578d12902b310c1a283cb09011af600280f08bff120477c8059165d0c0e0028cdc84eb16f42e2891a842308443238f1d08563c1c1958325064e002440a86bd0796126421884a11b9a0cfc13a841b0bfe0c0c0038f151dda176473f83f51d2a07546eb4eed8c8e2b5c65b861f07e63c7a181c1af035615442ca8eed1dd63b5a13ac2110c8e205478e842b06561af456b8dcd08623c1c19283270b163c6479082f1052a09d478d815b04be07ca13ac6bd1b9a084432388151e3a10ac1958ad71e0e0c9c1928f1909323c8417881c71e2a002413a8e9506053c862c581a70c3e3c6c13a4f198c8e0b8478c860512ce0f9c00345ff8856191c30285fe9e2b107c5848f1508a13c7e13d848a9e3b1af41e588150422191c1a2841f0942160c76b81d514f93c6e0ea815a9e0716241a24607834e068a181c42b0c8e122c13b81a30c0e0c0a302c2e109da001a2ffcf0309150c0e30281a3060617fc1fa80069e330b84171800709da17441fa4f1589ce27fa789c61f03ba2ef2786c05305e13c1e09a8f1a9d5b13a47564eeb83aa3c4a763c13113fd09d613a81a29d5f075430f4caf9166224c45f887b115a22dc45788450982115c6574def94e222ba1c0c3811d5931960eb8bbc9503092c0fa4785815e005a233c8af013a2112179ceaf11150ba60d7868c845309142334213849a07d2108c6bd0796315420f8499086212846e682e9045211ec09a8815042613f402d83e507e60bbc179880104a630741828211067e3c840f98ed6842334d430f81d304221544175cdd71cfd084e40a8229026a1af423d82e91b9a12842188499083e0f2c62a84e713be11444ff81af04263b341758785067e3b5c540825f0fa30a9c0f9478598aa34d41a285510c3e00242ca81df04d2055c15381f8842708a427381350d7a0f2c62a841f102a11444ff81af0932104c23d82e91b9a16244008d351d6e084c1754303835e37ba114c2e90d7a128424c82bf0aa62054114833f0b12163c2c18ed70606097c3f887d086070bac35f89da8453205411486bd0796315420f82e9089a12846e6843109320afc2a98c431a6a0d140048f150916185c1818c650f0a3b2c73f8ec30c4e1eb45578a768f0b16147638785196d3b1e60e8f0d061e0c147754c6585de0bac35f80590c6e177c10582570aa21652181c58b0afa1f0463281c70d6e18dc4ec83031dd5319617782eb026225ec76b48158d7a18362508ec084531af41e58c55083e128c174844d09423734218849900b6015c0d781ab034e2cbc2098ec700120cfc1958f150916185c2a88ec10c1a20042ca8e7f1bae055c11448018d6e3192306c2eb02aa18342ca86bf1e0d18362c5860d005618c440a88009d8f1af424c83cb18aa107c174844d09420cdc2a983451d8216242c182bf117e3b0c75f87ad122e1d9c76342e98d7a128421884a30932107c1e5864305d204d4343868b09d213b478089df08263b047878637034e0b9416b860d02aa3c64004833f0656187c2a881df04c6165278cc3450712163c2c185290c3e014c4f7807701a609ba174c643083e1af41748009064e3c72174c41f0c863c6c35e84a109460f2c1a28f191e3e3b042c182e90d461a341f6848b00f603c2174c2e914fa3c860ed80549e3f3c6c59780051e3b3c542454f1b80b204b4597848a9e331af432184a10946126420f805b00ae06bc16b8b2f091603c4346807b0b0615fc3614f178d5a046278ac109025a) (ReplayFast.packedGroup 6 0x5a0e3c1c71d310c1e5c982ac838f3b042238553038e244c48889151e220c1c5228f690f592916250841f0bee2af425c8a451ce10c1e0e384470b2224547888c530826022c19f8306838f3b04223859302da154c23586230c562474491888d0b82071c485859f0bfe1b0417a8a890f561ebc3bb8b0d1a2a10042f685eb07aa06dc39cc73907392a26250841f0bee2af425c8f45148b0afc2e48a7b1dd917fe250841f0c7e19ac333829f191a0f341e183819e362f3a0e3c623083e111c2c88ec1094218ac4468d1f10ae247431f85930826071c1e68c8d0b6a17fc5448157148a0e044678d0b157a23c44528fcd8f5a1c3c69847398e721c1a7e5c29f11752a263598a889f93105c1c64a8f884a074c5fc8a8f17e6139c27589de870313541c084129f8f0afc53d4e47883e03bc0ee8e469f8b36b46e64e599cf23732632ce4f1cb20cfc6324e599c9e347c72c8ea29f87042c08681f296d72dac6324fc186ae3caa7dac62711e5301e3238cd4965b19ac301866c888f111c74c4a91826a301a1e8c20907a1121e2408a91090d041e31f84a1147e199c4f88b2d020e32945e74c7d800e31f26dfc29705960c7a223c5531f6a24746df8446995f2aa40ee861e888f3b0431f84a1083e3ed4223858d09022d446218603117618fc2508a41179e01c4336841f054232bc3db4a4583aa010414d8157148a3cfc7c24e47810e391a73cc29b02ae07540f8495580aa0e9a384cc8d0cd5111e76084470b5e25543018fb519f222ea223cfb511763ed448e85c51d8218fc1048873094226cc38b84130b92223473c823f0ce61c242234fbf85ba0b6c4fd4fbd812610d26d4c0051b51103e20783d09f7732343364fb98e76101a7dbc0970185104e20f84129f6b3c4473686230c7e12846fe86030e2e22d2631c63f093a1abc6314fb3857e29ec45a44478c7e12845e7866d0102111a7d8c6af0cdd3ebe31389109f5b02bc1ab801a9f57090c122883e9f53022c5e74fa7883e10ca3bcc7790f5d3e9605180169277107c49d4cdd883e024c66e4fa3883e126468f4c4d880631327d0c2750ce93e6e14a827e9f2b2c3459f4f9383aa0a12718c1d91c613e167c2892a9dc737345204327864e3b8a7a4c47d050d3c0e2768d7a9d0f238c1a688f29b7f12e46fa406d80da292a684c4a10cd933766e68438995f121424080e70746010a59ec999124929de20f8dcd086527ee0028dbe92e7001c0028e1d08ba1e82400c1d91a111e760ee89fa8947107c1048413893210ca193c3a500a909e61d280068423067415e42098aa609e41e58209038e0c9c2c1857d18aa128424c8b090422190c323879c842309e41e581c7064e160c1a2800918aa08245848499094210c4251841f0b0a00ac621857d04220cdc2a9848b08263594078812301a6200434886951d361a8c2dc8f9f1d7e243443a891711c623cc42c88d108ae100c5ab8f4906f920060e3832704f20f2c104841318aa2c2424c84a10afa160c7cd441384f20f2c20945e18856001c076848a88ef04946d941c7838e3d4413c83cb038e190c209c21109423e4a0e3c1c70c8e3a1a0e3c1c71d0d0bae3138a76838f082413c83cb18aa2c2424c81c70942107c1088f6705d611dc19f8fa0838f0c9c13c8499094210c410483cb0aa616242c58c551612071c30b864708262cf476b87ef049e3372209c6b7183a04645628cae838f0c9c1048279079631545848f03001216242c58d35188612642508dcd0946107c10883370aa6122c0e38d6501e2016402b84130bc220047ca41c795ae071c7b389730eba2d963138e8e838f1adc0e38297063e0c6c1358b649f4303bc7734ba1852e09fa54fc01b002e114a23bc48b050e07744fa4209974213a426a827908fa11ec23b821104120cfc743828703ba3ba2104c27909420c9c5d084eb09d2135454f847d08f611dc1e5821118aa0d1469a84510012187c10486bf1f3a3b827cfce9112493e7614b8282841318dc10480b31cdf099476b4ba184f212845d04cb791d62eae31588808dfb0f641a686fc97432e8413c821108fa11ec7378f5097533e7476a4ba184f212845d08bab04f22a7c193847b08ee154c2518ba9067e3e3c65b879c9f1b0c7c318831894ef29dc4884ba984f211f423d82111d0e0a1c0ee8ba89743126413c4a9f864e09e41e582110b12162c781802b0012128c21884a109323e345d084eb17b63b5c4128ac50166326c54f4f978c4e1d727c6c69f1f2d2e8613c83270796126425084311e0600242c5857d08fa11ec10885531cde3b7c4128ba1158a3e52737cf8d050d26363c689931e823a62193c60d04f32634004842b064e0cac737863f0cda1224618861f04f20612737ce6f1dc13e763138ef69f37154c3cece9b117e22bc45c88ad0f3a22ca7c7c3f30bbd39be4c6842b0c8e0cac7c74cb786560c9419f834115ae010c65b82eb0b2a07546868e6e9f33189c46d4cd583aa33527cbc64309da13bc34785d3000d3e5645f8cdd13763b7a7c9cf671dad3e4631388bc9f1f187c7c6c1d51dad3e2e2fb8f729f13185c12581f284a3185c1284f4d9e9a19ca6f1c66d0682378a7c3c677152636da7c2c8a50586233a7b5c8c91426227a6c6c1671ef1263620f8e8712b2263420f8e870c8e2d4c69b8f6b0cce1a5c3558ee8961f2c3c3394a7791d6236c48c8a771b1a))))) (q (q (q (ReplayFast.packedGroup 6 0xa12852c56115291fa64968917124a234401a8874851b0a340da87e8a147103463f4fef858617045c6416b82d6386a513ca271fde236a829c8eb11b62444829886c9fdf3fbc48850a18f5a2af27b7cf6f178d01b66128da919b234840368ceaa13f34cc685509d833e05726dfc09d108d084602b805b0c8e350c143827f031e039c10841bb837636fa793c2691e4d053e135814f1a49426e65d85950c6542660148194a12f189c428417391e6247c471885910ea05cc4534ae985ba2ba284ac2cf0d21424e41386e2802f006c00b84548cb71ab432d506d815609648368bf29e9f0bbc7a750918382057c0c9508f8f5a2abc29b507f8b163fc20e5c6110c1206a40e54d69889a113c1ab8d68a0e316944434f738bee3dcc33b506f884a1134227907106b641fa026c425089a113c026906e835706ac13f508d914e422e3148878a1130e4c1c883c5082d3d1e7a381fe9ddf3bbc791867aa10b42144bd5087915a287c430508593be26ea841c9611c354016802891b10de15e446e508185862e3283fcc7307c3122c1f084849fe73fcc4964b4b84ea24444648913113e236c161855f1695357613a8f8b0f5a1ebc5578b0d1aba41f44654efd9dfa29d25a5cb4b122141f648d886f0b3e2d5a83dc2230456217283cc62b10f141de7f4888aa0eb088c0ff505b85e209fa7c5cf8b20b541ce6fa88caa0e31094226844f065a41be639848aa0db277c10d506b8c4e23aa834c2cf0d46196e32d8b928edf1dbc3d650679f061a7c7818e1d208f191c8235059925a3bec82c4b3b8d3e2cea832c8d120c221d2831ccb1050d41862dd9024a0bf2414484803510d541764888913123221b42b0875ca0b709d433d5059923e234448b892d10ea1d144535057924a2b2c471505595962302829c34d1b1541460da8b76a07b16ec81e47bb8abe1eea593c961000e27fc6758801164d179e3238f830d3e3c0c81a85e719b1413e1448af096fb0afc5be504d8e1e332a4e5c9cb018d412e32388551f061a7c78190470ef54126323888b1f061a7c7818c25208f13bc822c2e30d2117a611c81450a1a17a418082ff05160b145e845e789de1a4208dc5e7128a046c286414182821422821c59f0bd5410609e850ca07f15546fa503d8ac231da81dc403163a157c56e5039955230da81bc2e105c6342a81ac2e105c63362819c58f1fe140c62c48638a05f3ed4475502d9e52229a815c627119140a604e8aaca04f400443150258aaa2d745ab50038b16400a811caab171140863148d56998b09ac662501f85ae1a7c2e9868ea03b001400387a0a03715544a6c5bb0b3e253280ccaf916e5405e00481dea02b0f2420b501397a21432766c2e51d993fae20f8fea9d8719c476140358b3e00d2402c46510090c46355831096f707745bd4d878942361a784c4eb1e11199617286649c1704d4705465b8cb62dfa808c55907b11e76323879ca00315844a94e5384c2394a702c0331c09346e14e8d1a9cb71abc72d84af1be13e1e3388f8685e714b417947e984461fa27e4c0151f9139ce3208e72965319145944de38c82378a036c23700d92dee30d8b7a9e330b2c13f4d879e3231a25a4c41d169119962eb8d868cb7199432d4dc38082370a7a4c47b1e91178632385e09ecf01047b34f5b88623d6a729c41d1ca50dde2b58376991318fc6444b6b8c3a2daa547c24d151d319620e8c649e07190c78143278c860c9a302c1350c0938160d08e049aff10746bf4dcb88ae372a6cbc41f1b2d346e0e98d1a946f18f451b4c8b8c82322a607c165181d3b9617a900098d312847d3425185a2094211dc1e104751c5e1248ee4889318b463443af8c821c5a1cec3af073901e6224807880670684019500f898604f4284500d898217da805c019002e086a804c2890b3a19b25b7cb6f16e13cee79d88a0a00f0f0c2da4fad889e3eb42265005a00a159c2af8870a00b237c2b08864a00709b431d5001844e08b44204fff8dfe1c4200fcb1f003d3ff640886949ff7093c31a4ff98c562222113c223044e211a7fbc90d1feb189c4824ff38c5222427f8c26d0c713fbe2b3886c9fdb3b8431f841f09423fae21a8f5b08652d0e333866b168606842da4fe98b3e221a3e2c88710ba2d5c43e442d801210b43e2848a9eaf0cb400d4eb1836a167c5bb44839eae120a179c88b110a21fc75882f29fcf089411e88428fd31fa46704fe58b6208227f1c9250b8224b27f0c9130b82246235ec05100aa014c35e4fc9803601547e44fdf83a6190c30f80f1066638fc6d389ba991f323c2974fdd9e561fba0ccc197033207da685c0051a1535463518d50989702441328c4a9d3b109474e844e9db700240594e9d889a01346d3449b9db62242243ce9d12310e8602c803f09360e842434b51883e12845a84fdb883e12642404da78902369c24542d985ae0b644fd4fd99d7a1a5266ec8b31156224c4578cdd10893f5e5aa866c9023016440840f180b200241d280f109153f560ab8f3e9fa7049c09880d88fa3096c3e84303800e0c0a7e8c3c109153af65208bcf025a3af27e7ca411d7a2f3a7b4c2d91b213bb60cf8eea9a17001c3af45fb89d217ea543c8c9120a23ac44f8cdd10a117ee3218425148a113c78185fb0ba63b1a35ec6bd000e2a1a66ec145000514860a68520951300f466e4a458c8613a43464447814a) (ReplayFast.packedGroup 6 0x1a1c52881ad06de3b7a0d6c643139e40e420f81ad1c7929460ec8f4880773fb4704803b15851c9e10886970d421c9c5284a89846e20fa0d6c9cf083e190c0e9824f0c3e2aa454f8019066606b40af832b15121f047ef8e5909011f0627684ef000d06b60b481ad0f8234445d38694953f093c0e9897b18f6085a4e7c2110d3e1a5c350841f0c86273c4868a9f09d22c241a38ba91ad241ba5d4c925123e16ec471855f0806266455787811d3617aa54fc2110d2e273c34f81bf153e0a34577c9c91dad2a7e10886970d42273c528c90d0d3e247c4798e9b20ad273e7f68643139e13a45848a5120de0d5c7238a9e94a3273c27482110d2e190c49d804c948b0c9440a49cf837e273c81549ef8c5621f24e7c72704221a7c34b8ed71d3627247cf8faf0c4e40f4436476b8ed642924b8c1550216043c21a493b86de3b5a3d0c005000e002a393cfaf04221a8434f8e911fea3e6434b869f1d362b2c83545e78d2e3b5a245c403069a406a1b7c41f1a3e02441328fc504ca24ec1048638851b3a6c1b7891e84f74094430427795d61432108c1bf083e190c108805900b613b478186910d1a2d444b485b907ce0fb478a84810916373424c8fed05be09ec13b861f051a3b5c2eec2631cf10a365a885b103a2068c0ad85291432009c4e0828d08ff3ebc48f428d9d360bcc146836f924a419448b428da00a0a3483542f385e62332146c36f1fea2944146885486df237c46d902510c90a3656588a3149a21c2108c1bf0c8608441b785dd0d1a1a3c52284b909de38746c8847f1976286420c828c88ff2c9c6908007000a002c2dd81bf0c861dec5d4809d1b121e84319858f20690dbe10885e30bce0dbc50c847f208e41242fdc62b1a15179e2fd863286df37ec08385e304220dbc0df864308fe411c59390672096179c6908c7d1aae407422f809d045a05141a68a4d1b522cec8248971057e1c9c348497183fe273c71b421186de084459b847e8fb7232c42388c31182218c526889488ff041c77043d19a5e08221b7c41f0c86126420984d915dd084632182110d1a1a3c52282e116560dbc50c8ede86df0b841728b2b037e190c2d88f530c6618dc1b7858f1fd609bc0f581ed0c0e3732108c21107a210666448c6887a3286476b436f8c66107c6028d50842306bc20f86430fb62ea4108861f0c6618dc2d882091c7a079c21b42118c86015c0d78d430fb62ea434884e90c3625c41b78bdd0c86015c0d78d430fb62ea42d881bf0d2213a430d897106de00a420c89ef1e9209fc143847f04222a2c1e88d0c842306a40d7821119be08245e749ef897213a4756436f86de107c01385b113de4224104838d21c210ca5d4c41f094217fc3358c8919be10e24f7c4b917511f6e321869109d212e40df879d155227bc61b87db1d5a2f762c786328fb709bc31b42f39196231c82a88c2837f1a8c0df82f30c8613b44f342f38c861a8c0df8cf31daa33dc78742d58c4e342a0dfc1bf15522f720dfccf70d46107c32181bf09da329c6b541bf97ba33dc678805317ba1a8c321883919ee1f6c16a8cf105ae1a4427484b919a206fc76a841f1aa616544d782f29dab1a8c83482ac99e3001c2944cd1893213646688cf112dd35ae34683ed1ad52f7620f86a317ba190c30f81dd165601cc3ed8633083e35467f2843697bb33dc20f864317ba13b402a83a5194e35aa5eec83917ba0b5667b86a30c86354416a825309d21a3c5d38f3c97bb2f741348ae4837f09a435182d71e4e06fc3488321021a2f0a5eec643083e187c3ed8cf710721a8c5ee82d700a6334434884b909d2354c2ca89af03be41a4179ced51dee3fe431582f29aa720e419f8b1b1c792f766d480070ef634842ee8ceb0016400434782310eea0afc5ee47db99ee20e435186431e0637ec80f8b5f1b5227fc0038005203a1dec00d8f150fb643bc6908d53149a1f2a6a9c2d504a6354a526c34d14991c9e25c8726a1df15f48774a4d9b1608c45264cf78d46190c2778cf6a1ef058c12b8d4d16b143d63558632a1e722b445c857910c10cb61f4832d216d43c600d801900a6177c2a740f18916120408480f0a1df172c6e750ed91a221d4471890d100a2162875c2650fd943a61708deaa1cf175c0298359173d43967e18154a1c70b846c150e1878e105a86fc5d506c6152286ec70f20e936ae17882868f53149c6d5800b0f521d7c75887d69cbf397c02850db866a11fc1d18f9ca1b3234416188a692af223c4ab88d0a1af0fbc1f98548a1ab145c31950d3910e23ac44f8b8910a1434644590cf8c56244a864c92d2192229a866c5bd11bd432e6058918a193234416187e88fc3191c07787e11a913f462de87788fc33f443f047798b361de433a50c78032006c2a64f578c8e120424280ed1eae42da4a3c363128d431635689b6a187235446c8b7111bd43063568b92a17f149c00b4e358a9a15240d685de8ff338d43fc50bd86b2367a85dc87d217318ac4644c139826243a1dec8850c5624121c7c6471a9212044ac801b002a0ef41c750b78a9a350c2a450b5885625621f4c3ed07d21522859c54b07e2153281ac2e305c240d40038d0b000a34846ab8da9001616a481250b184ca25ba146c2e305c20afc6129035164e001c0028d571b520a3400550af8d6a400a856d09710b142ae0938522a153189c82e50a78536)) (q (ReplayFast.packedGroup 6 0x155c2b188da802f005c302801101d63a820c2cd3700a503ae00b86051cd901ee0e28195033e182a00bc0110c1a03ac27780170022190c7d38ca51d8201ec0c28fd717650ab634e82ac81d70044306801701d63e9c195852881d7004415a864301d61a0c1c78ec1064f322c33542b589da0b8481b8623166103ae0088ec10c861a3c0758ca501ce2d4c69b8011002e13a426c841f1c7201f46f181d50b3a3c4447088f11216248c565891c81d7004463480eb1cda2cc2075c01118d2136436184e9083e005c276836d0c8603ac657805281d7107c86d40178e3a005c01dc4a103bd005e00b803b09d2107c3218481090a310c7e780eb0256385c4d2401780761f0400b84e90022107c32190e30d7a0c9c2ea87e1217e3d5c24f84a10a72175415a896b0ff10c9e274864321c600444ae8b291b9e128419347c189d2190c4eb89a11e5a01d470b40178022183401d84e9083e190c24084851886005c3e0853f1e863be23e0c4e90f81005e20f864309d2121424090e31a9203b413c8016965715d446d4a458ad624524e7c92510ea2a5446849478c0a3b0240ac9251a2a245a3e0c6431fb11e9e34d8b508e4f310c634471d83be181634c810680770044306803b037b190c7f5403b802200ec0de871d1d81178631189fa856b149c4a38006837b0ad401d841f09da13bc2f08dcd094211e40de8f0f05c22cac02941bd8b96149c30287c1170e06f430181b10412150419a45e1807637740ef4539a08e0b8c076872686d3107c4ac8432807700ec15a841f0c860da41048c43151a16c21b4c2b5002200ec32190e3083e0da424c89a10902352407682790a710da615a80110b2e0da430680110c8600ec15a841f090212146a485399d8201f44be853912aa1a541e18e6686d3190c01d90e30022107c0048527128e178400383a3208e0b8c0768485050e3b8c25081d50d860a5c0e18368807713b415a80110b2e00ec780820907a232cc79987c08077004427784ed0076004426c841f0c860b846f58433093e128423e87279f3a1b0a15ac41f0c860e3c62186bd09da13bc15a8eff0b9642dc6e78b9f1a6a014c0778d968d7b190c871881518861af215ac38f0022190c27684ef16a63bfc85b85271a5e0ad469b80531b9e1a0c3338ec0864f3524193438f883e077c250843286d338f40a387a686bb24542d28928861b15bc2b8886483bf004476040f18c46232201dc3031661004601d801101e213a457a40f1802200ec2c186330d2e03c477041d193fa3b5a078c0110076160c31986a11bf61fb420f864301e2438c0e880590baa0d746e98a211c122e7c0b3861b071e0154819817f01de02dc1c8843100fd074620f87e1037f06fc19f8015003642220dfc41f0866127c7e4841706b20e2a078c643083e00ec00885830c6613b427786870d06373c87381dd01de3d246528432802300ec20f8643002213a439b8b0906ce0d940788da7074e0f8401f8d6481e300ec2748b0906ca0d9c20f87e11779004601d8011061a06fc0e880f10076107c32183690e4e291440a80090a4e187c6cf826303bd1c9e0df830d188600ec32184ed09de3bfc15a8f54861b00ec00881bf1886074401d841f0c860da418690e3102a1af629390df0bc10c360e881bf06d200ec62184ed09de3bfc15a8d3706190da63188209191216c2186c633216e1a0c29380190a9d0ad624f84a11a6a16c410490b6837f00ec00882b501e200ec20f864318d210dc0df836f010e077c30f8527061906fe20f8433093e10dc51982b503a203c401d81bf0c860da44e786bd1c7a30ac00483e08d7b107c0f3808b0c3e149c35e4369883e31a415a841303a200ec0df84b909da13bc393858504c618cc71e8683001200141b4893b82c2153a15acc691276107c21b81bf18d20744078803b0c860ad4617c2631dad0ad61378eaf01160ad2595c1dd1e912a7e0ea90a683a3074401d842d0c6e18e434b8fe4840f051442841d1807610b410381d10c862a7c75e86910d2e3b8254fc1d109423b824e7c5d51ff910b634f8be6840f00ec1038bc5097207444b7842d139e1a5c2ff49cf837e1c9a3ced02b11a11c9e45c8ebf21da245a2f3c14317a110b62f38b2b1dad0dae2e5896683a300ec20f8643178a31a40e88eaf0fe20ad62938ee6840f0dbc0e8cc691dad03c61b5803b083e190c0e88c43056a03c42768eff040e127c7aa4207868a34d43e085d7185d03c66218643148a205429380f11c7e187c34882070c62153215acc430c86107c01d81fb15ae149c69a8815093e13b42778d3700a62c9a0e8c24f04ae0964393841f0076056c6348433086e38f424f8c2b03b601bc0e884ed09de00141728e7e83a300240df841f0c860f84216805b12ce07442d882b48e4f093c12c82df083e1e7471e436b8c8600ec1b58727139e3d6c36d8639180a3f924e7c64306d61c9c01d841f0c8618e421b8a9f139e13b42778ba7210a38f25d4c5ed0f8a2b0e3158ece9553058c70d4a9f8076107c3218639146610dc4e78e3d03a63f7c80549cf83b630dc037853d04351c9e16f81d920c608621b5cbe506de179a01dc41f139e00ec2748fad007613a458489cf083e190c74e82df15ae0cc41b542119906422201dc9cf04221a5c01d824f1dad06b6658821e8077084434f86970b62273c3938e01083e18e410484330076) (ReplayFast.packedGroup 6 0x2c241a38845091a22fc13a833d13af2ec43d687b1155e2be4297891b120e300446e47258b0a26b4318858f134a268439281d313ae2d1c3318f2e93af26b42c786310b0a269405781d31666024c4eb8c8d13f33cbc02149d783a60d0480547258b1e16144d289a1015e1c945848c55007e12cc04a8b328e4b10742c78585134a26844d685530d561ab434b895d09721c9421a84b31a6a00dc74a8e848e4b02bc04b8081012a00fc69a80371d2a249c469890f11ca216c4488465080608e40a28724937b3014250863f1865269620e89a4935b10745ee86330c6e32ec2c2826304ae01bc4d089a598d61cda4d0c41d12c625ae02c813314022c224b1cda3016610d400484b3068925762c589558d5218ca037c41d086e38f403780090e6e3d2c228417f813a116c3ea40ad99d2262457a806f015a301427d8bd707e605fc7084953866e14aa27ec5ab0dad07760ee807c8283124c0a04385870a00aa0c3cb8908b62974001417b83a6096464b8be50122291c31c817b030e085c5a284fd01b5251e64b80910cc6323449cc343087513f67e990e48327064c0c881c302b9099e30d861d0669051e0a38267004a024406b435586ae0d5427bc4f7002213f20a3cc65028e074c0488dc9086e1f441e58d1e828f1e4c0488dc9028e10dc68f80b9079624e20e3c011038d250e55385289273075c3e847fb854e394402147f98c2e184c5ac81631a991bee33383c90a4917d61f383f30a450dce2b681b515b21bec37c89f70eca28343c0852b169a0dcc2fa47e184be2f323e0c09304ca371c06d47398456258c29847278b762482392c0c31852143222ec1d503e6343c049819f00850efe51f85f90cd90e9e00888b0867b128425588b1060f12f445941bf9d82136c01d863f083e12842408b51148206fc1cb801118d2301462183bf067e3d6c7be80711d5601f42ce8f9b057e3f4474c41bf80221b04393863f0022104c6028b2f077e0cfc7ad807100b2016c6f2807d20b506de1d3833c807711743928929060e004449584b905ea11ac485803b124616f448a8a930f561ddc68a87af161a1eb4557859f126624745bb84010bd640040db83fb0e7100ee20f8915002224ac49184b9152612843d68a0f114a11ac01d81bf11e218ac44687e11a3e2a6442b41bf924613a42a984e71312301403781be8077242c2de8a930f561ddc68a87af161a1eb43b3859f0bd60fec201803b0a551c9676087f90e4a136c250841f126612e43fd8623113e2a4c3d68a0f139a1f047888831172a214411a862e8f831f0444f47fb80223a623fcc45d0c7e127435989f91e210c1e359849d060d1c9626d84a1083e12e4008872509d215a448c889f15261eb450787c106be1724602833f1e3d1f0649788eb1e222a6468f88508e4b3cd425c845d0e4a1f0425087f9046a3c44311883110a11fe63e084a100223c44311883121962e543d347c18f82188c44f47c18f8208d43118f1110a21fae7b888b48fc31ff468f87fa8f83004431190cb125e1e9e4a186728e4b00447194679955e135648e89531245117622e84b9002224cc26a892b12463e1448e85bb0cf1135622e8ec100221c9426a849d126612e420f8e991f163c443118d1f0f5a23244758851139a3712392c0110d8218fc25087251b0d117622e8d871d81117622e8e7489b7188c489445d8f4e3b0424c86470e4a136c26a84990c8e107c25c80111c762d4c69b8e991e6a1f042748f870f5a1c3c4e68e6b0fc2245446488db045e117431747e18c4618ac467888d1a623e8c42b47c1867e0d0c5bd8de51e1a09fa3d3cec100221b0432384a10e4b0c9c634471d845a215a361d04f11751af616f86908c87218c123884685d30ba45c0460d8bae1a32302c585151515c61028df28a8f151c65043e181da0f82054c0a9089d004e00987108adf26f43a345638d22279c1678f688a7308bc449433b89de248c19d891289df2e74630887289db13a449189130ade237a274c4e9148a2382274c5691655130e2618cda89b308bc49c4321964e364215dc31b06420a5c15381a1021a0aea1ddc623120903ae07588dd0ade24421dacbd311910e762c3893a802f058c6e940118022251c00b433b8ae221c2181c913120a21444368ecf0fd623220efc0331b81005e00b84d903bd005e00b8f5084f332ac0968694802f005c00882791d82107c250895884f3004476080170606190c20f81d5094226b414f848101da09fc1708279083e12841d784811f520f0c4aa4303802204ee7888f2480070514116800281cb04ec5e8401781ca005c00888bb0022245474f801116620b8453d418583aa22ea072c011002e3c9201dc33b0e4a0e7200cc52f123d005e01d84ef09da06146c880170022190c788801903ae3ea40458343194a03940218ec1055b3eec6468dc0803339b400b8303083e004400b8f110bfe0eec3438d1f030a0ab42748ba70c862f3c78d83b503a6087c30f833300310eee2a990e712650ed668f8dff01021ff431787970de233721d3c3bb076a141a1c7c35906690c0e19f8052830b13bc276818506050db62938052830b00447608185002e190c3368de505420d0c53b43698b0e06320c2c5b109da005c1b4836d074e06121b6c34318d10da619f8c68856b157c6a741df8f4e077a0dec1c502ae065200bc0110c1a06f400b836881d7))) (q (q (ReplayFast.packedGroup 6 0x18cc5e386be97ff18e42c586be92af2344453892d0586255c38790a0979f10dc1e58b3293c324341418639083a2164246892d11a2229c5e38bcf004e1f8c21b83cb068a2bd455f84b907ee27845dc4bc784c602545e34bd38972060a5e3cb5f0afa2f1a5e7c57d1482098c04a4bc79642277414186b5121929065e3808b14812f1e5e78b21178d2f3e29387c6978f229c4968875044221640408a410dce26040f3890d11a20a0c0a2841d19d2187c4718465003a0324375899300ce22f43238900948309bc35b86328507140405aca4111e501e609980b500f225b213ec2830c2e09f25dec9f10126312238cc719132619dc74c4b17889604cc85b40db84ca1f040488b1701ae036c3568cbc976f09940e98ad117e6049c8724bb38b0a074c5b48e2b21ed2ec63138900974f36742a64b878a36148c5c2c10f02a12e0e6f4843496f7096c73c4b51903e004441d4b4b898212ec454801111350c06322909481fb050c07e8300968b1364231862e966b228445480698b8201a2598c55f080600740a2850f16571d644fb8a089653157c7c04b17883a1f041b78e4f1a3e2c2e1e584b6960325ac008896295e700f425b4aa782fe214253ec92d097a2402520ca4110b129de313844110a2027444f49e193c2284a05ec0bd02e1297600e8b349483234452088a6833315f44fe857d132e0662520c92d1d16072a4fac8af0cbb3f3450a41cb9f9a284a0ccc57d164212340e5857d13021b6c11082650332197442c88d1114e297449682c311e6027457f89ea8cbb12340cc849114ee1972473c41f13ea3ba40288959162d19760cc86db04ca15f44c086e711ce107c21a8433011619748638ee912b2184c7ad465d8a4e1972473c9031136239c52088c494ef12342be8a5c833315f40cc8a5d8fc62916599841d01162ef23ebc1d50c8e187c29387d6948328543d6870f1a62376441f465d864a32fa0e5c57d1302297c3548df10c2a290415781eb0cba32340e583c5087129063548df10c2e19bc2d789f1012632b2500cb0100cd275e142827f025a31b24e9c2bf04fe26b679188be93432f1c453496b976e24b24b1c8f90b4a24024aecaf311cd1ee644d82c3118916de42588e91542230a0b3c16721650cbe0fd8166833316dc31986b513fa227431c8265109e23a404e899710d608840cc8b9f064a0d6419788d9086e007422f808119ad16de31986b513fa227431c8b21121e097c46382c3132e21ac2dc86750a871eb40d5c70f1bb1066631986b5188218e412f88c7132e27f45908d0504ca08842a186190f72022c21a843707960d140d5837f0686150c0cc801b0b6e022c77688b28a87227442788e9013a243c16182030e1e1eb4509853511ee150c58587b88a87191c45941998c36150c00d860b0116066445981591dd506ae1c98391068618042a4854f1166184c30d81671a1a06aa4a6c58b132d1f9e4d28a0100b2368a0c7c92d1fc619ca091c64109560c9a086c10d024605520c1ca13058643743d640b38c8e2902056c89d097a226a04aced700ef10744ae89ad0d2e1ab435581830c723fc44cb822104ae02cc056809509661284331865700ee186c2938d35086e3cac78f873706ce12e427d8b830fcd01de20e861f00ee435c27d813308a20d941a2843700e638f203bc41d16121cdc1b28077068a38f20bbc71913261c6c3878bb117fe3d1a04ac1831fe226b434b863904ae1aac05980ad005208844cb86ad12ba10742e48b33188626f40bb8725064a0d9c1a2803f008202544e98073097213ec02b81cf031e15146fb87e7917e3e1c3d6870f1126332c4554725883a1144226813312c505de0bb8d9b068a34d45c2452f92d6368a059c183132e3fc44d6841d0166172421b8e3d0cae00240398a7c8167060c7f889970c72095c19e89ad0d2e1aac356895d067e0d0c059897f0e6e0d1c1ad84b90e4a13ec176812f050214bc74242818c8237940ee82808e4b10745a989bc8a5f3bbc3d68aaf117222d43ef88b68167060c31c8257132e3fc40598c05094230e40998da28167060c7f889970c72095c11089ad12ba0cf4059833f0a5e1c8620e8bbc8a5f10744e980770cae29f2059c0970d2e1aac356841d097204cc6d180b309f610d402d86630cae0bc439088bf1dde1eb43878f4711250cf603789a11349060e4d686ab0d5a1a5c4ae841d0b1e18c42c2833d1ca60bdc0558bfb128226941f78a3318d2326c27d8ad105da060c10e42f7883a0bdc5a385c91666023c043804306822ef217bc6970aa61aac356841d05ee1144226809709723a1413a8f8b0f5a1ebc3878b0d0fce25344eb87251192221c297889e93af2214463852f113925366db88cd111641d445147e790fe230444b852f858641d217bc0410d2e154c35586ad068e31542e48c69091a0bdc493890f12322394490840312990bde13a8b4b0a5e19cc33a82f7118e12f4462452f8f5a1ebc5578b0d0a5e246c48388dd0e4b100c82142f7858636dc44d88971c9a227425e840316ee0bdc664433d8b0a26b42c785530d561ab434b895d083a1c942e4806f091a2d1c331865f0bba055c79f833d0e6e114425c8347034606cc42289d7124e234c487891911ca0514201859f0fcd275e13a89d6867b1c942e48b470b0a163c03789ad0c62198c79781571e7e17742a986ab0d5a1a5c4ae8a3d0266) (ReplayFast.packedGroup 6 0x87466c8005000e01f4005814b1c3a005463e86a10ebe167c19085fb184a42c45f1877b06e6407219cc6f10dba031c2208137097236ca10ec01518fa330484f411b98e213245f7410b907a14c200dc4c91421005603e8007000a006c00a85010216407408d8d210b06422208dc007000a14b408d814b0a0213dc03e82d5164a1f1a08dc10b203a0014003807d001638a410e8d210b820014003807d0216407410e8d21001625cc08d421d8b0643c208dc14b1c3a38a426087908217052c70e8005000e01f4005810b1a42157c08d8ebb1c51046e002800700fa002c0858d210296387400888211b961d1c4af8b1c82170014003807d0016100c0a58e1d003600544b0875f0ad6042c3a9858521e2153c00885b919da167c41085eb21061e0412b826d141e33ac0bf877a82170014003807d00161d7c0a5850109ee3874085811b1c52004441084bb100a336435183010ea1046e085801d000a001c03e800b0ebe15ac201814b1c3a01b43a684c10b7a087408d837d067229c43d88af901fe30f4286411b898215ac201872d0e621cbc4c9875b0f0219ec07f84010be617ac362811a843b134439683f882171dec0b6909f0296001c002801513fe421462540d3964e1d4203ec007000a1c8400380050036005410e901d0f6e31f42c4810b19b201f46758e1d1bf60e44714840d0e9e107c4b888e7000e001400a89ff0862034c32e877a881b001c002821d203a162400a801b0f6e31f40858cd91bf638a41c983f71c3a01f4675806d00ce1ec457c8af70f7e1f1c24686a919f2364210ecd0b00fa33ac0858005000e1c8470e840d0ef608746d48a4d1a4215f400d89610a9a184c31387c70d52297c6fe826e843b0874714810b19b201f4675806d000e001404e84ff0f8e1aa4083882118e2283c3a887ad19f6019c63e44ff8b160874714810b19b201f4675865d18fa1ad431d82631a4d103620686a91aae41fc00280070e4201f400a8c4b1a4d103600280070e4201f400a9003189634ca10ec007000a1a7c16a87c70c7a37f4206414f89762a8a0a5c007000a1c82085c961000e001400a810b0b16267a085cda900fa33ac35b8007000a1c8408c8e1d0ef6380c80e89dd149a348203ec9ff000e001403e8253137e1d4203ec9ff12c225ec612807d1b2233ec810407d800a001c3908e1d02161dec4ff896112f6309463e84f700fa0044877869f1bf620846908d19203a12ec6d48567160a16e43148b230f8d01f6085877b19b231f40a28005000e1c8470e89ff12c225ec612823900da38a40a784c102961f1c03e821f057e0bbc4f58cf920321ec20a5c1fb0295053e63e8cd91c52042c3bd814513fe25844bd8c25047207ec00380050d52355c3908e1d02971d44400821f057e27ac5f68e36821709644ca869f17c901b64ff800712c2001449a814b0f421f2c3bd806d17ca0964805821d0d3e1adc0ec82ee80db1f2c3bd814b0f4200140038935021601b4714869f14321032085c7cb0ef6052c3d08005000e24d43908e1d002a33140a7901d08ae31f2036c005000e24d43e5877b09fe1f2c3bd814b0f4224d42ab8007000a00544ff86db01b2035c048810b02aa42bc03647cb82961e840028007126a1c8470e801b002a117c22d901d0f6e31f20a5c005000e24d43908e1d029640743e5896f08ae117c63e877b0d56355c0038005002a27fc06b80911a4d26560038005201607647a7496f8f9618dc49a47cb8296407449a8007000a1c8470e845f0ef613fe132840d9eee30920a5c5e3126a001c002801b002a1f2c0a58631211243d4787414b800e001477387cb0bc624d40038005003600544ff84ff0c7a25bc2068d3909f20c446f28c8d133a052c159496f89fe24d45f18d21000e00145ee8da913fe006c4bf8e1d0aae31f427b845b16461dec2dc811917ca336467581b50e7113fe49a841917c634842f187cb17ba36a400380050ebe18cc4ff801b12fe387471484ff0b8225bc63e845b0ef604645f28f1d19b125be255851f1a2610cc21d8615019e0c423e5c007000a1d7c3e58cd91e1e017469947cb800e001449a875f13fe25844b787cb12f634ca4b7c007000a24d43af87ed1a4218e42c78da9045606d44ca877b12de3b14714496f926a001c002801b13fe25bc4bf8c7d08b638724cac2f5126a001c002801513fe036406b8137021605544b78e2919960b0c387871b05fd1ede2c48c848297023c0a580d289f334e425581a109f110362068ba28ad312ac21a45578ad234843db89fb0aae342a3dbc5691a42001c00287b7001625ce2aa8d0a8f6f001c002801b13fe25fc3db901d000e001400d80150aa615a4690875f0ab61d4c1c9841118fa3874819845b0ef51ede2b48d210ab2342a2b4c553000e001400d801513fe25842a789951c3a15a43db863312e61ad43008c7d0726115c80e49738aa6001c002801b0c661d7c00a800b21e215ac3509089203915a6002896113fe001c00d8553132a25cc00585691a1526565ea854c92e7001c002801b002a25cc4ca84110afe0e4a520c4c90b822c3a072c509028203942834479886611e419a49e197fe18da4abc2630db50a0e4868283114e10744ab9059178e15f436d89e1148210d25e3c87511a2216449682c3121a24940d5cdf303561c6a4abc95704c62534759495792ae247c5e2858504da)) (q (ReplayFast.packedGroup 6 0x2046158187057e0a0204fc90f028a23d422d890311ee05fc551874b141e124c5428759013e404a4cac211117d25ce7cc88e285e30a1413f812d05e125be3d6806692db1b743ea496187e632ac27b493d96aa19a241ec9e9107a24d617182e1002520f64f486911bd613cc00948218f06141a10ec40304390226044805090031264059418f831e247a0b4c1d3049e344402b813102d2012a0a9cfc302a5148635d85208ff70d643fac33f07151fc629383650fcb113426e87c68faf0d143e5c93d00a11f1e2288b170899112622488f110ae117c47047b7811601423dac4e116da049428e44af886a077c54144ad812612b421a4423884610840284429884e10a402843c9895e146c33383c90b691ea66c680128f43435c85b45f18f0617c22efc919120a12f447c43e9859a09fa196c2cd002506f670b8551037a277a0e1c92b11e2046c47f41bd826a1fd202ac055031a0f341e781c3037a014215dc6ad135d07a62de89228387022c211843880a7389c710405180a2014a0dec4210865063612d8bcd054e27e202ac25b0c36075c02a90c7031a06f41e68c930ff602440f487a0837b063402a81d70c36431c30e825b0b6207240de83c3079e0e3c21c809103d242620dec18d00aa16c40e48c9303ae186c863861d04b60a9c3fd8043012206f40148359071e152419685f90575063602a81d70c36431c30b861d04b626cc3da8b55038616d43fd819f012206320e1c3cf0f5106362da81c3032a0634014816106b20e3c2a483e90bbe00441d447b584b60f345aa85b50ff6067c04887a080ab07542c28ef480a7015402980128f53187421942bb8646049c15d47a1879a0cfc02180291435173e2e785cd00251e462648900872b164c87083948ef723cc31488808ebf245c2b68874873b13c4279835f073a004a3a9c24d17e51d4630a8433086a0d0c3a7c09300851d36795844e8e8b2e1428d4721812215a231dc7d90c0b260c63842e791a60044462401785ca0b9c00b80128bf713cc2788012870337341c045e1895619aa2d9c4590a11155e67d88928a1f1a84319444390221a3c1f986908643097c4cd42118642143c10884290a9a110c34b86ad0d56075414f8641011601dc176882505e20a1402d80751a450c8610884430d521a5c35681d5053e0c8447788c311ea143c47582bf011607cc131803510cd13fe5a384348643110c35586970a9a23dc10886a907f2075414f86410642143c15f84ff121e216c22d8423011607cc12788a9086a1234551454d842212846a48d3716a63ea2287c21103aa0a7c32087b500e23d9c65644ff91ee0754211808b03e632b4131824f153e10d406e848d20be143c42a84ff1145143e5b887ab0f661d24367850f08e221a2287c0351be6214227fc45b15450db60cf81588423110c10884ff075e1aa434b86ad0d56075414f864114f60a14096836d03e6117467283cd18d10db60ea8285025a093c682863113ae0bc4730805b202a0db430c8421083a107c2a58d1d19ca32cc21d436d886610d41e685da842313fc1d7859d08861aa434b86ad0d560fe40ea829f0c82010401e85dd08ba29ec142840d0642009c127863101da31cc20f8c6905e237dc69a805b06da0844844905d0e6e0d1c25c8d5d124e21dc830892089ff075414f864109421f92221c29f0c8219ac27f84a1088513fe14f86410cd219ac1e781d509fe010c7c980711b8513fe01e81131959110e14f86410cd607543f243f9853e0fe2206c1d5053e19042214321853e0c841fcc26519fd0c8635686a9108e0fe44628321091a0ebc20683b509fe093c44a8b550a1e108c4b6450f8d5a1a5c46986ab118e12f435481d50c82303433990730f5a1ea4507861f02fe107446144ff83aa0a7c32081f30fe2024c221cde714f510360ea829f0c82098c0f9808b01263e4c079812d14f50fe614f84a1083e0ebc1fc826308ba10061e6843287f31ab435588c70d2e234c35483b507f2230c260841f0d5a1a5c4698c0501161f5c83943f9804e12841d786ad0d2e234c35486ab03aa0a7c3208b670b9234bc1e6839108ba093c83784b920e50c86320829f0d5a1aac463869711a6075425e83f90d5a1a5c46986a906410fe63d582e98e920ba21c8c35f0b062bd41b9cbd721110c8654988cc85d311c406e828485ab04247c9421d828a119428741cf89be0ba20a5c59f11b5034e2948e3880fb16ec852406d8f2a257c56a40138026342a02ec19b039d005631e89b28027002c2f04007839216342d94005801627ec003800505aa1f1c02e8d4080170014003807d001627fc00a8c7d043a33640098e290bf630948428ceb05860b543e386ab0ebe01b430280351b5101b600380050ebe005463e82d50f8e1aac4ff85fb184a421467580131c52087466c807d001634842e0874501a61d4a009c01518fa1a8410e8007000a004c3a9806d184a034e131863680db01b465d877a80db336403686451b2101b60a58e1d00da18dc31982570aa6163c2c28ceb203a348404e834d08861d1c3a5895f150a0f6456690748027001400380d3000a001c03e800b064234842b0814b1c3a087466c81b5002a31f4350822b002602743bd8a19184a0dcc6708751057e29bc2dc873886e70014003807d001615847ff40138642348410e8cd904560014003807d0016158400982008643) (q (ReplayFast.packedGroup 6 0x84e0488212983702ac4d243859d220e121fcc0910fdd0e1649290cf07f103663d58676811f1074055825903b2250404783850c71023e10c80d901ae3f4c047815487f3222c1fc88b897f31a5c31940a58b0630444a480a51c29036e1328d1f01b6146628c8ace85ef0bdc29d80a508a1275632389031e260d943e344e389c6019a4b4c48d183506c60d88012837b10a412c8bf912820d9c4b48135037a186c836496993aa385a0dec94106ce2fe409a906d12d2076c0de4c3980ee2fba61bcbed0b2930ce61086b50b29176e20f8dcd086610d465283430bb530a60488cb4984b14b40088487017217147644c2197da30662c58978981b41fc4a6806e97ff3bec5f9c627090d2fb65ba80b900223a6c2d88bf30aa6163c10484131fee3e7c76b82631d9609d44b98a6b0efa264c5f6902f0b9239647f64a758bee2fa453a4bf38172265c76b407180e201421a4c34907f92fbe319863904d21afa5f6c4c11efd2fa625c834716112a5e30d8a9705ed0c3e51d830f1c412f4e2e7854e91cf161447342398b4a39c2113c227108621e411c8894973721f41618890969722745a5889887c3191c1f04b758172341c76b495984da2f124a4c94913c905762c282570f3600a40ae48e784ae05763e48a3b032e0572191c3230636049c5cd454d91a6243c43b8be911c90e2612b8bc485ef149c0284183807e2d547dd40cb86ca2e7a05ccc691ebe128486080b90a9a42ea05cc1070172153486840b997da18fc20c86ab094243042a6841f020e00442198c05194a039c07780ed185605540c180b901960bdc1c4807716ea310c24084b91efe1eb4557862b1d2d0e26315905c85ef18fc12c8ad70c7203641c483d0819700442a6863f08321aac5f684a1083e10cc65280ef01da301461590c101ce05540c180b9020e033406582f702da06d4315891120ba158456886391ce208242ce8b7685ef30142a684a10c7e107c2198ca51856032c0668097002210643558bed01de03b486080e702aa060c05c82f715ae18e41e8858f0c5621b217bc1071a4a01dc31c82f710be2f4c75240b98b7a041c44389a710ba01dc05c8eb8830718fc250841f0866329407380ed218210643558155180a153461580ef17da16f4008895911ce12e4293833f1bc60c9456b859d0f42154c31885850056036404b818310ba269c4434183a0a2060c42f4bed8a9a004474240b996ea380405c460d8d22279c30682e300250a8e2868aeb153101d60ec82df0d7a1a3c1f98cab1b762bc414382a300ea03ca3a2c52d10fa224460c9080829301640a484e11b6517d63148d7087cf17d41f38744974f2e9c5eac1271b652a265ea8847151221025eacbd5047a08e44314bd590fa090442e4ba79b662c9c0a84ba389e235ea5c2c8fd097a39ea113cee5044e21f25b3c4bd0bed027e5ee8697013d20f63208697107926561cd8de092ab23bc42588e9100a219a354c107062218da083c1070d52276c5b347db908a1194459433d869a3242083cba312aa15f419e8211020e22da2abc45f160d041e19e8211020e25542c485530d5237f430a863d170a26b43ed88970aae210c45480ad0b8a2c1477e88af068e1c923edc33d12aa08442c488ad0d520cf46fe863d04222e144d689550afa16242c589950fb622bc5cc834d15f621125c2c6a913b126564aa86a9067a37f431e8615042216242a98b850e4a26b41a38efd117d0cf64ca8ba712aa15f47fc889312aa162c43089550b120cf44564bc7949a220219ec9550afa162419e8845149a22ba5d3c9550b1215f42c5886d11b6244444f8851067a29344754ba38d5228645b34725889a114439281331b4610da5c2c6a9023225542c4857d158a0cf2083c6a9020d2d9e6b789958d5219044ca8a3e80ff01fc0284b118d1e04d45884b598b5e2d1a5a0cc6711f1299643c862b113d25262c1835f12920fcc3e340bf8c8a1a8c05f410583aa0a7c320800f050a01c4082840c934f15b42cf8a950efe1ddc68a83970efa264c315887b134e220c323841f1dae2a4c2508a64934f18ac2b6859f152a1e043b38eb10c4e14ac25e888f066e0ef425584c90b922202229c9a70d42137c677853f08a52c9e6d9803f021e35da592c63d1cb52c762d2886c85df2d041778b0f8a3a016420a4af789563ec256acba70a911b36366821c959b1e0c4ff4aad914a16ec39c493d856224f2555c4c1157102360468c2095470dcc844844d08a601646d84a839a0611c252fcd0308dd296e10888b4943f027450dcaad02fd150e2a1806683af075c0284a11875e22ea271d04d0f5902be27180ae93ff15e450f49fb96e22b7c52d49f9847a05c24b0c63d0d2e182e34889610d1d13961f984f6870708740a2846d0a190da656f8a92839b2aac0bf41c1863a0c8c0d381cc815f139400940a387b22ac464c407b82c616045ac8e07026235347128e150a9e02bc05181c11c1e00a403d815d032107060b185810a9e375400981c121220da41c1909d0c15277e31c86370b121afa041c0830191275e3558666935f1a343478b37026a004a4cfc08f022a10d20b7c1b50ada05ba4cacde50d5212cc67c490386ce435c584428180b2016c17741878af21d644fb8d44813f163c31c899511223804454858f0c661ab446986a9124e01dc47a90f5121e09b442d88bf013e31a46028343067e) (ReplayFast.packedGroup 6 0x211445688b30636100c25e837d140630020cec27b049e07d40e981f3033a1ae66838158814f093c3f681d312b22f940488213192e00ac06b819d0f822b3c0538043062a055435582b88caf093c0e9821712f604c46c2460584f622d44ed83fd084610dc2e186571f21170e0e9861f0a43149c3db43fd884610ca027c04f07fa35bc4ed84c78d563b821fec04f07fa1aac45e84c71db9140e3738006898f09ec0278d0710c20ff435088bf0d7222ac4d686e71172131601a88b4888b181466943fd912609ec02786e7117212345f186330c6e22b42a98585044221846b78c3d19822114455801d069222bc233845f07fa10cc21d86150102024c35480c518fe22f437783f71ace20d21fec33707fa10841a2803f078a31fa1fec01d095a10d463f808107ee300c0624349998210742e484ad18fe064e1e283e2809f013c45c8107117a09ec0cc8edc809f22cc0c988bf0692013c24a848f0a410d2624b84930a4106de2bc8b1e832709ec45980111162124445e869717c622b4246863d0cce19ac70288af0976178c31988b50b0a218476988ab100a2d0c50c8844809f09ec02788ab069222f43568be3009e22ac1a488bd0d5a046442288b3017222c425e848d032621842f1880f115a43cc18d840307fa0df419b85c9115e27ec5b8859f0f622be40db43fd8b7a22c425e8b910e590d2602788ab0bc622cc246864b092222c420f83fd069209ac262843287fb192c13d8f610fd90d2642288b30326218402788ab0bc6203c45690f306361114449834904620074201848d16661724040833706fa1cb439a873113261bcc3ad80c90a0619cc2e183fc888b22b445984911162192c2f1848d04a611142e484c59fca18e2222c8b3069322bc2d089fa8327013c455827b04d216144db89590fda00a41a4830f02c6064a1a4c27b0b0a09a43f689590f9a22f445686710bc630e418d889308ce22bc45984c1108a203c2de8a710f5a1ec45078af906921112027c6710bc622cc13d804f115a160c2628845098e21847008c3913ea224a263c8b3108a178c13d816d004e0e44457865d098e224a282cb79087d131e13d87ed049e35ba262c27b0fda088417a867112b209644308893135a06d426284c707f6170c4f987af161a17cc2b688b4898f203c37144c5949e413438d404f9166178c13d8371098a013c4ac90f30b7a421a027c04f1166100c1b886710bc609ec422831b028a131c2c28c39115e1304286875513262dc2263c403101e21842828761098d14163818d46898b013c4598403101e1e1c3c48af90d9e1314263c4c70dc513161b882f5116619c413d831b0a0a115c4ac88af10c200ac0de80db036a224c4d6907b05fd013e459804f116a21842e184c506e209ec2b59087100a1df442289931b2a224c0de88af08ae1342027c8b3098a100c1b886710bc609ec2c289591872211418d88af028a134402744c7898e4102290c52111792ce635c8be2903b269404b881c95d7423c2fb474189221d0228bcaeb1b9509ee28b88b504f61a5c7c8427b84f622d43158b390c6d33666b18b0899af1a8431e86a884f7334413d49d9818e032404b8081134a10da3a0c4bb0e82372a13dc8b913b209ec45b49d9916a145c35189d91bdd33460838ee09547115c19e4a3584ae278228bc8b50a2e3afc45e8521117e3afc45e8a3511662a8c35586330c6e22e445b827b04da01dc2c78257115e13247564aa3916a33046f74a35916a22e445b88bf097a40fa3b7c76f0ce509ee45585bb116a167c13d46118d42426a290c0b91161145e0838f90874f0e9c77a863d0d361a4c35443a79dea041c34d863d09562d0c85886a8863f0e9c45f414d83ae07da003c9c9004e2f8c55f858306be27f45518517161100160e484110b1a001c30885af13e228d4290814d07e62a4418f81af000932fe2118720969f0b145a74cbd815e1a4265cc5271e551f963db8438882b1854309835f0fc90da62d085bd097a0da453543e3882a0f8c26e8b088a2b22ec3208ec0837712a46cc85130a2a06ea3c5c6970f1514f629e8c378846187a4b0c90d080624920bbc1fb02ed044e089892c80eb004403a47db887a1f6a151c45b054511e60838960885710ac23c4381883e0e0213cc12f04f126f60eb8fdc838f30dc0e347f1883e26f2001c45b000503a60748e5e8ea710a478f4311820e0c42213c4270fe1076e2148fac81c7074c3a9405181c60142074c0e900a1021e0438050810b021402840ef81de0142039c07300a103ce0ed80508013002407940f7801203da657c24119712cc61208b3099432b7c5354c9b9202243425d88f2831f29f40c74c938976100c667850d092231f2648c925125a247c48088e310b223cc00dc45f003532261c28854990b43644964b9b973621e2641c5fb208a002a63ec90d11a2051442c4c7b8d4630725ccca6b152a23020b9c17311a12ca646c88d71092225c4608a438922053e22d814e8fb73cec79c84411486027442441c184be1a8c0e0440d9732211c431823111290c7626488990586230a18dc7db1159044e2e0890d11e62ca4471408b82261284045840c821f0f3c18e831b021e066c0214c41887a140425d8c411d0131b615480550cd131ae30d8d1098cf18f4048882d04ba37e46d68b4698c30d0419a4c41802223f261ec02b1896036e20e80db1431)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ec4e186b5101e20747b6896b047a19744d0858913e727f450149c38c9618841ae8baf02f6274445844cb8996026c22040a98bf635fc05480128feb0984614474186ae1fd2368c4e11a7905ee325817b1d8116961e58d34846f093464a417b9bae2ebc4a6817706e2289c325823702f608f440e8baf0b4a1d744b58659809e109634f8f830c8a2e8c64142379406192c212896302f608f41b8881d1eda05dc5d789db129a1a7c35a8b1d046e00ac513896b101e2edc25e84910cb205142328a5c884b05ec11e8371103a3db40bb8baf0b3a192c2128741101e270c60685c9086e2c7411b848d01021b444f98a8f0cb20514232801d01921bb43ac8509009e12e43238ad716120cc43db49f382ee2ebc606881d13e601ba368cbaf0b3a1d04368881d0c9600444b589f513b9270e2ce8baf02f608f43a0864b002225ac40e89dd0da20dc44e189f59ede2af24e1c177134a1094027864715ae0cac3c24741894625e2368c7ad0da21bb40bd823d02ee00441b8881d1eda192c4078a35163a08dc3a08c1b134a19642328bfc8e83192c40e817b047a00443d686d1146a08dc58e880f0dda10947b68437010218a48388a8f0cb205142328a2a8da305ec11e8baf04722074325801112d63dbc4d08aaf0e1e27740bd823d084a2c7411b8d8b0da2080a11cc94d012905ee40e8f6d13ba192c1a6817b13421d044b1801112d63dbc11c87ad155e362c58e8c21101e19746128659202227d211cc81d1eda192c008896b0b3a285433b880f0472104c10486328e83192c0bd89a113ba1d0458e8a4d0c13182432c47418e82203c325817b134227741a68baf215e19645a68a0f0f5a270c4b58b3b1bad270e40e8f6f0fb11d06325817b134227741a6881d1eda2ebc22b8b01198e18a43a38a0f20e2257c3d68d8b14262c7459d896a82f727741b8881d1eda2ebc32589c30c5241c41278b75101e2bac4b18741028a196435c817b00552bae3258b75101e2c044ee834d00222baa580c4c109762c025bac62920e22ebc59bc6b513b52bae575896a84732ebc325869f0d6a08e44b549c3975e115c22f880f0cb21ad45f2481d96ea22c459b864b13860d745d786b702ee2d7c60e8b1d046e289c4d08b79047a046432c806f003a20725bcc64b13860d745d786b7183a26845af8b1d16ea22c459b907113ba293432c862b13e92dd632589c306ba380c5d74b37975e192c4e18ac506b92956562806e8d770c0402741c98d7607242088d7893bb05dc5bc46098b4a27d20bbc64b175e18841ae857d02ee3db44c08a0282ef280c0bb85b90c962ebc2e5896b0c420d745c889a1058619d43d986cf0db61b9c1108265101e193c613865882ef192c310835d172226845d7860912d6277435b86b51eda3dbc4078a550cb20514116817712c6019c3d986cf0c9e0bea0bbcbaf0c9618841ae857d13ba1ad440786b71eda18244b58b911342295432c865d047a18e420e80cb045a05147b78b7504de075c32782fb0e3605dc3878aa5012e1edc077807e94ab192c310835d175e15f452a863893bb2ebc325862113ba0d72304cbaf0c9618841ae857d0b3a1a7c304804f07cb1a7c322860d07ca26ba352c6a50c8a2cdc057868c842b1e1410a85270aa1300e2c081630a9d2ff604b80ab17fa1962217c42f11692ece21484549723192c5d7862106ba2cac50149c38c9639b2128c1d3031a094430a8613135202c43c2801306c20d044e14b798b4a2442595c24f0db529b62548b3293eb18b4325835d13ea29561328a038c5241c24fac64b06ba2ebc36d89110c9618dc31c90310d3e1ad435b85530b1622c44b58487101e1d747c088eb13e7023c027480f8b4a241211cc43d047108de11b8ec0847b16944754237901e08dc11e8e9b198a386461e480f9bae203a458c5a511b5203e76b8875046e08f474d880f134208cc1ae8cc51879203e74d823d046e203c760483585a20b4c009480f8d6e2f9211bc23d04423a6c41a887511a2090c115823706ba2684407888e906b08f41108e9b163a16944648243045608dc1ae89a120e2203e818802b0d7302445f287c10d6a32d211ec23d163a19641208f6d047a2c7432c824706ba3a6c35c8e19134108f635c89a11d3621d442c823d0482091c44788d106ba1adc4ed46b98d7221d411888588d732c7411886598b4a2142302c2931a36092416489bf04fa04ae798812b0011133e2118434898f07146bc43b98a0e14241dc8a54898b0f2c1a2442f809e3bca18fc4cf058a19da18dc2590fd909ee5d9815c814f09a45e2404f916a37bc13d80a7009e25640ced0eb1879013e770827b009e1b9c45c819d04be22ac1318861014e335c45f89ad098907d65318adf1529013e0ce825f1156098c6828221014e224c0278cd11171013e42288b310c2013c13d85e303ea22bc1c888ad21e60074595821c83eb19740a7831e833b18dc13d819d1a0e21820cec27b0fda067445988ad0db622e4422804f0af207d434b86a3117a22ac0da8d670d9907d6053827b0db622e40fa86ad1dc107d645f8893116622ac4d681aa833b131c31b40a784f618140ce842f0b86276c45a80a714da19647c840a784f6093c302819d116a276c3f686db1a0e43cc430842f0b86184c4fe80a7066e22e40e9804f0636067c10488b1098e07d445f8e391f210c6e35c827a83eb) (ReplayFast.packedGroup 6 0x1a8631390ca8b533e7c2d48ed68b8723e431588828b5316a42e185850aa63fdc041c0830d1721d4344c62710d9020e74d802b0106238c4688403036e1e0432889f71a8e2162041c1e100561a242488497092a194440f88c511ae213420181b70482051400e84650f021bb437480828d1340ac0da8659212e1b347cc46598056194613287c1185118462328b308b5316a47cf46018c8a3aba2fec5b90bbb02fc02745c39f3e160c2d4c5510b763eba2a8c91f0b762492292c2df009d148e25186388a23170c412450f9fc6247a270c5bd1a2913763538cf3197911de320804e88973e543ad42e789761304173420f93120d7c1c9820f0c02153a1ffc6471d6d0fc605c879c87cf0cfc1c3c7b708690d2662984990826200485a8070862f020461643098c8a3c4a13ec68d0d1e0b842fd41b18356399444641ab84de06c442e827d0356224213ec84110fa1fb443f842d111606d42bc842d1116042c4428011110618dc4438697111e16a424886cc847b100c15141b190ba21e4444826f10fa06c444386390c6e16244458ec511221a5c1ff41b190f2217443e907b04de2224420887f149a220403789a50c7218dc04b85950c061ad434f8209110a22445cd888315fe019a0d5c1ab036206ee0838ed6835709bc420887910fa19c45cd885d02a2221436d81ab111505460a88636836319c413e414982be05240a8c6ab1dad052620e81930292113422884e102a2069c6d18a6c82a310740a4844d09c2057c62d815109563b5a0a8c1930b922ccc6c085251cba0f8a0a4c6370c6610740c981510292316c12b86d10b2a36041b383650a8236cc00980f30896087c16d804e82a3107462b41498c6e18cc20e8193029210c462a87e7007e010472e83c506ce14fc2a0815118fe138418483170361052631b863302be10740c9806f086616141b3836504de3cac0a48737002606ec027415f883a064c0af86330c6e0d244ed8263095216540d38c5506ca1f2a0d3c41d089a1144270818b9b463b6c1a2843682bf10742568193005208f4226845109ba13842898e3b00262ccc6d1824f03a627f40af859502ca3d8c65c81cf0aa1057e0af8d5b034e062c0ab804306821e1211ec38707ce042c4fe86ab132e33040f0823d0c4e43221f3c387084e2914213841d09521f5a1c3c41d070e10dc2198d9907ce16542ee804e87cf0d943db438798aa0c942548a448327064c50c8ae3083a347c727851309523154584429d8586298a0c9ced70d5618dc3558c490956033c29281930b9109f643e888910f241ec3a241af84fe0a6c13e410b901e042a0a8c0431b32146c1e2843282170544350863704c6143c08586590b2a174c2e885fd015e004c2918127116105464b5810b0cb21a840a885cb0bae175440e80af002601645ea41518cb21a8428781510d2206bc14e85d10bfa42ac009429d8d4218dc287810b0cb218442ca8269174e01641f341518216054432c84b9015e174c308851110fe2224440884108be328a14dc00903b9042e027851108ee19641f886890d16042c4c383ff0d42143c85881d504fe0a6c14e8d99070e31fa288c62b021511de2048453a0d2013a204ccc11dad0fc635086bb009e261c32886a117c627441f886590b72042c027903505c610245c38a1916c90fc63508978839f06bc763415189be05446bf81510a1e160c35086590a2232ac009896b039d054635086590a1e144426f81510bae175422984770025054635086590a1e144426f8429089a0fc465581508a23137c2e985d10bfa004c2918127024a2db45c043878a220e1c1fe46598d421964027469390f221fc4208bc710b919663228a6f0d1a0b84057410b8d421a940858a6f009d042e2dc86a50cb21a8428786370d2631ec2a9822110a2227c4b58b81103a23ac488809d02151a9632c82cf009d196632c804f10f61a942e890368cb3196435086b9122e18f42558b43130f12ac31e86a10bc2335c31b81230df7379421d80cf0df51ae66eb86598d42330431b88c904c621b452d89170cb2244c02786b9122205ec81e46598d4218dc131886d13b6227c85888510dce274448888db149a196447549798d2225ae322804e92c73f9c420823110f12076350881c9163013c43dc6a10c8a3e0c65e481d9bd632f2407c6b9009d054635086370a1e165484d8b271b6609a40a846b98d42191430690e9015d19462c7850e8c1316144f64537952a126e56f8c98847b221c4bc899713fa4172101c25917ca386436d863920621a7c35a858b00561ae4101862904b218e42a9849b110a222443d88911f02023c44042038c5221fa0bdc64b0c420d74304817b11622ebc325862106ba080c6fd896a84071944325862106ba20747b689dd175e258c4d08f6f045a270c35a880f08b608f455e87ad0e1e2abc1018537012e261a4b1c17b11622ebc325862106ba16244fe8dd68ca305ec4588baf0c9618841ae858913e6192c310835d175e05ec4588dfb12d6270c35a880f017620747b6814513ea194425e8963097241bc501c647009d19460bd88b10c9618841ae8baf0b1218e4110880f103a3db46fd896b02ee280c284848d0ca2124459985c912c629747b78a791ee529764fe8c2b009e28563238ca4940720740bd88b1175e192c310835d0b1205dc3aa899313e63dca4fac64b0c420d745d7817b1162)) (q (ReplayFast.packedGroup 6 0x82c1f7854e836f11940e684030b7203fc2218d55005209ac0088071028a06dc4338869097614343ac8a0f0576184c30c85110fae3b5a15dc01110d212ec28241b7839a1194201844301fe16e40da801d04820aec30c83090f0e1c7c0db8c451d360afc3c54309848200742bc814508ca100c378873315f203241be821d0102298215dc5790aa215220c3c09f00e207342d480ff11a6239460988f50806115c18488770576355442d81450f463fec35f80b911ee061c2864551868e180215dc5a911ca0c2443b802b013e234c45482bb10b6194439342bb845607342bc81b5182601c42d488f508ae100c0a2801d013a0aec06380b90dde24b45868ab514d10c262d488e5182601c40e68403013e234c22180ff0b722564014885b028a09ac4548bed057723d447b82a284d71f24304816304ae28ec30d8217032e1f0a0b0c26b0c71027e2d480ff013e05842fe889105763b2213ec61b0a4e17d20b0c91904fa221a04fc5a90b7218ac2ee891880e303fc0388b8b0b5218cc31c86a304be3fca038c0ff0c72027c2a8844301fe16e406586330612184c30d81610a9e0d7c2d280711e561cdc34387a5850e013a2d2c41d1666169421b4161883a042c2a2844d0ea617ec599843702c20f2c013839106890c2604f841d088603fc2dc80cb0611027e04f844301fe16e406d8633029227944c48af51972144c59940db8d7e18ca04fc551088607342d480ff21ea027c3d2824f04c62fe460988e51462036c86547a581fe2fe43d1c5a90e4f1d14448409fa1ea027c408460186f62614504455181fe16a41328e6f17f23a12184c309009d110e2d481cd0e4e110c2a880ff17f1110e0e685a90e4e16e430085dd088518062dd81cc8887110c0e685a90e4e042c4b28011103a23ec2d087a310a618040a288ed08b612ec0a7850911421d5c3cf87490c52194c23888b71abe0a2406e864505be2b6a3d1c62901fe2b8c6af46018f4616a40e687270b7618a46af841d0c0222da3d1c0ff0f46265c6eb47a381fe1e8c57187d28f4707342dd886f0f4a1e8c3e9c6291abd1e8e3d1804e8f4b03fc31c47a3839a110c2dd8853048206d430c824f11421e8c22683310a511e8e22181cd0b521c9c08589650022207425c87d30f461e9457c86cf1772293c1478bd08fa707342d085a90e4e042c008881d0fa6194a40ec965092216ec47d47d38bf6191430d8289007107362d489270b7207347cf45bd8dee1c4a292c09701ba01fa13ec25f0fa50736350878b057e042c008888b04fa14940e6427d8d2e18f413e88b88b5319c42de85a9124a22e410890cf1ae1204601383908e8b18ac86545f58f6e1fba2d4c67101fe16a4604863904be17d22d4c64b0b7a0e1413a867101fe0bd43148d710c661afc2d488ef0a0605222d4c5bd0ce20bd43148d7101fe27f46db88a30c720884644809d0b521d1457f87d88b5319c432582f504ea03fc31986bf0c7218a46b88c5303ce013c269c52107fd05c65a7898309a503fe07f85a902e2302433890cb064218ac6b8480f8592196a0b8c5a902e21bee091804e82e303fc13a85850b7a21c464482410b06433400e8671070a0bd42d480b90e8a432c60984bd08ca05140b88f8711461eb43d8865d0dda2be44aa80c912d214220b8c0ff0b7a32243388c13028a09d42c190cd08ca16a405c8745097a16144388241003a20bc2e386fb11de204404d804902e21c0457c880e82e303fc2de8c8904ea16144388583219a0074120855302e1204662e8c708df703fc2de82750b52107445c80370a4e14ec3c2845082471aac31b84ab0c82048c2f086fb0d51203e0a08bf68e8b16f447e40ff81fe203c2d485b90e8a1e2c08586970c7a2c44591881d09ee21ec40882111abe18ac3e0487b8b52114c3a241cd991223f448481cd11dd20762d485b90e8a1a5c31e81aa89872c340db4443919a16ec46540ff8b5216e43a286970c7a03fc0d5c27d009d03fe2c18585101e16a42dc87450f160afc34b863d16222c8c08580b909ee06ac0e080ff07a7322447e890911de222c0e6c8a3204605fa0e0c8db0c5621fa0d5cc3d038103fe2c18585101e06ac61e85a90172170c4078a650b521d142dc878b0d2e18f45888b230972203c2c28583021613dc1e9881d077a0afc0e6886d110e08940fe84570e261b7457c84c301fe2fd484941cd8b521d142dc8b230972203c2c28583021620741de81ab0b721e2c15f8b2309720adc2cf84030d2e18f431588390c6e21f411081b5036e1e1c3c48af90d9e2aec60b82f8835716a43a285b90f161a5c31e8b11164612e440785850b06042c27b881d03820ef42dc878b057e02e40d588f910a2227c0e690d2856f18ac42e41ab8b72013c05f862b035500ce5a3803310f5070602d86970c7a042c108893d056e110c5e1866b0cd2070412f887a903b00ac08588d511d620744aa8453118521ee0cd8322903b23ac6258baa901f16e43a285a90faf14943c547cb91be246c19e88ee8f8324442dd89128e8b432c2a685a88dd33a14350c211009d153645f82111d05036e2cf8e83083a239420188770056036c42d8725003a11941a3837b0e5e1e04190854c8b5316a400886a11ee91ae622f8c708b5316a42dc86b90bba3dd235dc9170c562c6c44746b98b7216a42ee86a08d4b189c47c45a98b52042c7ba85a90216) (ReplayFast.packedGroup 6 0xb436c46e9805a32a2148c02d05211b960168c588dc700b44a246df805a1b92024c02d00911b1e01686c6806300b401846d7805a1b7a362c02d0d89182601686d68bfb247c47988e31df6216404e86fc8beb197442042e7918e0b9c46145ef886616fe19f87b68acf2ac480843d98ace0f622bdc29307d10c36186857b10d916366cc874f086915d609784e4871716341c5451794c622e2178c1d70c3a02442fa426d8aea29aa0e4c29f1a71061e34e863d18d90196322829303aa0c0478c85fa80c7074c0b18e2104962da46a68cb903e50186475885114a6227a02fc05700b2073417840478f2223ca022cd7d139225ca017c6e3005b00b43748836805b17bc4198727030e206c0228047005a00bc030882b0bde20cc02f880300ca1ffc031883b02161a5c4118bdd08b6205c28b87a280c717bc4198107105e0114023802d005e018441580630aaa209a032c5ef1066041c417805f100609b4032883b187e018a032c5ef1066017c40186971975018e0c3881b008a011c016802f00c220ac03180651481061e2f7883300be200c0238045005e00b403b85fd106d01860308609106d01862f78833020e018402f88030b0a16fc3e6881310461c6c338805f100617bc419858512b230e43f687ff103600a432e81871015018638d805f100617bc419806300c20884131826904ae201c409880b0586072417f471b80be200c2f788330b0a20ec3048bf9106d182638d85ef1066017c40182630c111c6e2f7883300be2f1440141c990321c6a002c1c9000a16b44ce47a3904612ec5f0474588461d123bdc755132640323a2c091148e055c706473383b2376a300c1d305523a9a02fc05f0c011c9e05c881e825310745fd8ad1025225c202fc6e9106e041c04286e9106e0114023802d005e017c4158107105e15845ae8c468dd30114023802d005e17f2353c6b717cd1a2619f843280bf017c300c8330bdf00bc0228047005a180202fc02f008a011c01690930d12017c2b6882f020e189c41b405f80c6019402f89f70f02189c41b8107105e02142cf85ee8d13011c017802d008a424c11086890aa615f4417859f0c4e20dc05c881f0c6e018c34b86ab1076208c346c4bd16ed1a2611086388c1318a440346018c46424a2fec6272125040e081812a8beb0cfc21b45dd925a3bec00c45bf8d5618d226ec26d0122325468f836f086e267c58542d7866e10ea057c6a709ba02bc2ea82d8815f1a3c34682d7015d16a63238f49050e31cc39b4551867e203421b454d81de0a122a5c1410dc506fe32582a9037e14d60e98ea686e7108c72785c9086e28cc01387b700860d5c1b94505888e01fa27bc087086d130e31f8d08893719cc18e8674892b40bc5a084c91761123e7fb85df0c4e29f2221c8fd097a242218ec31d0f710f1e2c1841d12910e360e990bd03ad0dce1e3838c865f1c0429a8308818f051412080c6863704cc6d18bce85cb2b1c52a418b883a2c24228813303150b0624d85f2839b09fc16e82db002506de3748eca830f09ac51d81a9155102162d4807102163a4c041c5a900e2042c07f90f5125901c603885a901fe021447a808317f223ca041c08500e2020c221864b030e22643bd824f0fd9061e03880850b5223d4041844301fe16e40db804f0c8a0aec197854b1ba6149c00982e301d102160c38085036f192c61784430fda020a0c3c085030e020c22185a917c63a4c351902a830f02143448187010a020c22190eb1bad061e0c381b700220bd40428071039a16a420682e50582189c47c8851029e227a160c5bf05810b967fa8084858306d42488497092a2d4444d895d0dae01241608a4f15361c6a15dc64500b6015c27b90e2836f021417a864b010606dc2214187810a0bd432580830886061c0dbc6bf17c5061e042818705be3afa0c3c96b0886020c2dc80ff0636009c34a81870c3606dc0388cb10f4906de30d821f0a8a0dca0c3c5b91aea2884705804e810b020c22185a901fe16e40c38085036e0aec3f6828f849e3a3a00bc0171c4106de2d48187010a110c04187ed049e1d146b8416f8e0605ba0c3c011017224b2042c0ff010a2fe42d4854d219502160e685bf120216a4496844301062f8c3518917114e18ac4688837121a223c875885902fe053c3a58493091e2a14172408381fe01c40c38bf9205e03fc0c38bf9051e020c5718e8e810703fc14780830c522b8c4424083851e110c04180850c52256461e887e810b16e40e68443030e004404180ff051e06dc22b84bb0922333c3ac8757141e1d24220843f0c52189c2388097068e03742a48b9f110e186430d808500fd0a3e0e6809f030e0044041807101fe2fe4147823d921a238c4538c9b10b231f411e428f830e004435280ff039a027c0c3808317f200445948ff508ae12ec1478759141e29da172c09d045a352a147c457192506de4ac8c3d0c52220a041c1870022027c0388443039a03fc2dc8d55005209ac15d808311b2230440b884911aa219446b88e308b605140da82410976124428487570ec21d24367847108de3114147811d1329020e2dc80ff0886061c15d8ff7013e16e407f8443030e0aec6aa802904d6004403881cd0806020c0db883f1096213442c845719261684261875a8107073404f88630af2061c00880831dad0aee591878b0d2e0b9409a86350026))) (q (q (ReplayFast.packedGroup 6 0x24144898f110c5a21445ca80e504860a460e9818d10da13bc533424390a2244c316889f046a18bc276893309de2bd44c4818d045304cc51e40e58f2e2be40724101883a12ac25c85df146e1132011c62306fe244c20e8099095624145a38f110966323425a848d037e11ac31688c9015212e41ee85df097e18f420a802302020244611844d089e0c9422341018c462324436824312263b3c3168415120a1074312862110a22e540a282290c5e0afc3ca87970f321a5458686f10d9e16e42f6830307660a440808fb7089d008e3118905083a3c440b68e5302ae21445ca82450c5e1e5c3788af9043a236c0248b6b0da6113c0fb8023062d02a631188c912262414235862d07920f8c74c80a910a22bf420ac51f09dd02a631e841d1e22188c31680911846394c43684ef04860f9c46d80a905e20cfc02b803901ea14121f3c70d08c61b221f1c6231526244a1e4c623120a107478887ab0f621d2457c84710e1a08bc06e88db0122308c178833f0a090dfe311809909563c442598c8d168e12340df846b1c9224642ef81ff02220dfa117c22f12090dfe31188c9120a3c440df839b07323c140ea837f1ed628bc18f82370e92424c4288b950eae05021bfcf110f5609b63a4847101ba2a7a117c851172a2a82088c623022107fe31189b30223190445a40999e2206fc2358461022202640ff85ad13e226cc04986171cc61f441b641ff8c463c44416883110a2107411781ff08d210d421985bf11b508be20e84b90bbe1acc219851b079a0f8c1bf844c83ff188c788882d1232244c154883110a2107431681ff199a10cc30b8415079a2a4c0c687ad10da273453341ff8c463c44416891912260aa42ce890503fe227c38b85350126067c02190cb18de2a4c46d87af161a09b20ffc6231e2220b448c891310622144316823503fe19dc2ae87ad1222273422e41ff8c463ecc78840998c463c44088883110a211840df88c9045e0f9c44f84830792323428e8d39120a2e547d981450c46244c122862d045221b428f8afd0c5e124c3c6879712a22be40ff850d01322f4228fc55309da24cc725835f0bae24ea28ec62311920f9c44f822f1e2204444188851048a2ae448c44838c460f9c44f822f1e22044441888511192091423081bf0c4a188431689f1177a392407c890512320e640a282c30e320a4417d43e7845e3c44088843d08c20f9c4f8809317050f9e31188c907ce3c4431683c9191a244c48c859d0b6a432c339819f0f5e3cfc586866087cf3c440e9841d0b3a188c316863d162a392448983c907ce1c2426f85fb09e21a1c4828d5b0cca405443685931322236c3a0838687cf188c788883110a209141e48c8d1a7224145ca8482845f188c4648f11022220c423081bf08d612e411781d307ce18f458a851d0792323228ec63d0c463c444188851048a34e43358905172a1a64241c1450c463c444188851083a10d4226844f01020d1c04b8cb90186244449887c10ee21bba1f3c4b9083a177c59984330da211346c083250a3a0dfc659422f837e12e431188c902223c44418846108d608bc1f3863d0caa177c5998b6d0a3e04946d243e79e2206fc23586230cd60f9c34c8e5b0bbd0f9e311889f037e11b47888111083a120c1f385c88907188c4898f1110622144122862d11b613b4589878d0f2e264c57c821d120a34e448c82c3181619d21e4c41d080108be3118f11053e22d2088cf11037e11ac311862d022212e45a08bdf1d3213e4592863d0d360f22088c62311d6118478881bf0c5a3c1432081d5053e19ac08886b3136620b47518905125e244c48c8851045e227c11a809d02fe046c36e8fe10f2e244422ec62f07030154277422f859229ea088cf051e220a7c31188eb08c206fc31688c902223a6469c8905070221441178af1113d08be1178a1e87030a7c0ea84828223117431188c91e220a7c0ea84830c46244c4758f110c5a21440888b07113e302c339811b0f5a025c4e683811b8911763208f11053e19ac0ea862311d616b44f886991cb6117404989191dd61d3c4288727113e092c1b6474f89063c42330c86d09de2a5224cc2f11de1120e04881f71de20db220ac55309da105449944618c46118223ec62d141e27343ea862f012e0e064998b6909dd06fe3118e6d037e0e0425084619e220ebc45a43818c4623e20dfce6d0c4623e420f8397094218fc2448623037e11f44f841bf9e2217fc00883970942107c31f84810c4218b40df8041079a00ec1c08e3b03a61b041648d3e837f188c78885ff0022107c1cb84a10c7e122431684610d8206fc0cf804308fb039c45a41bf8c5a06fa230c5ff0cc2107c250863f0902188431684d71eaa07540e6803a87c3126424140ef81de28520f4c08503d10446428846111d503b61648c068167191c6e6847d153d016632380ed00b207541438135153e3b8a02cc05901da107c3238ed70c96128405c8c31016628541d18e0b007604446f285af0cd901660ee80ed00b2107c1f0813516c1044620f86471b9a30c421c8cc307463794088829705791bd648588f11e8a12ec00888fe806300c437a45ef8bde10d2393c8c90cba241238dc5c113c630020cac1ef03d606522a5c913020e245a00cc91f008e143c7438b19003100b6016854a877300b41dc46fd805a265227ec02d09f9007e016801e8db3) (ReplayFast.packedGroup 6 0x244444390f5120a009c42887f1072223e45ef8cb708b6302c64c87b10f662be436785e8802f154c87a8005120a192c2a58077196e005c46d855f080624444ac88510052239c44f90c500c724144648727028a06dc151801117bd005e87a8e0120662f745fc889f10a21ab439381b6800b154c87a81070c56222c442856b0ada21fc42e8e01206601dc5fc8d8f10f2210465b81b70cba21f2000c2910aa6008c3508915000223c4002892b0022392447f892309da24cc5ce84ef0ad6061c0318017114a035c1c08d390d36323415890a28703008c4788857013a233c116890b0dea1ff40a2817f05461d2c1ea86f3150a1b944e540d7812209840128d1f1b92035a031c8cf091a12cc2558c8d1216018c10788a5029e215a155c527071d0016000802305221a8400284ab0dea242c5a384a111fe12344788483117629ec54f82bf01ba2a0c4f5400585220e5c01186a1000a13bc491891510e615cc47081f9191a154c350891510e615cc470855b123a0e342778923142216bc4f880931db107e625985ad0686103a002c02305221a847e5802305221a8400288cf000223c448a855305560e040488261041e3bc467381f911c2186c30e81d702ae15645a3891d08660efc19285488703008c47882910aa6215c1af88e10892156448e8063114a1974583890b0992318c47f435f80460d7c57b890b0cba22940e9824b1e5e2d1c3a8866c86bf16bc4f88b470126133a155c6a1119e19c42a9892309da24cc03188a51f0a083c42b87151a61083e0488498800b0a4435080230002001415486a109860aac49183811265001600284ef1246120c4d940058d42083c154867111e2154c0a38857000a1ac4359893303d21ff403181c3013a2292002c25b028e0aa4350835f126626cc4d187bd000a185c093815286bf0aa402a8c6d0cde185c259818c841f0aa448a84ed11c226cc35885730ab2185c439891d031a0154259866e8003008c14886a1122a00044918e491d32083c47085730ab221cc48e84af0522394c014802310ae392420e8553072e1abc358847d119e0d7c4528f85098d0d7e7108b6900c602c4125909114b1083e14886a1004600044918e491d3224542a9841110e6156c48e8af506be262409985cf0f4233f4309827d004e37f44d9820f04e5104614880231246104425f44c7845a2ada208c4ab08222ef472d86af098e1d4225fc0231246242c20a84af9bfa120e32088ba88fb242c25c84bd144a2a3447f44158046248c20e814d012627c450880231ca6215c49186b1119e12845a3866311fe055c79f88a5045a138a0a6c435086e2d1c331833f02ae0532000c41d0d42154c2f184ef14721054274893315ea262409987a11972184c30d8569086a10dc257800109660634360446388c615b43fb446390e2156c48d44618e4e227a148c55305223b0476b899703310f8e1f386bf00222e3a0ccc62707c6227c7608ed70aa621b461f825f04ca21440cc8913145215844888633000e40bc22e801102162e3c1f3445da05e189c464889f1d82246435f8d310e1e1eb47b5804f09720d245a041998c4e3b5c7608c3f04be232411083e3113e154c0598a271bf624641618bff171902ce313826510a2097c682889f03321b9c1f388eb0c661f8c34f845d15ea0d7c4c4813317ae1d4c27d8b330166013a22ec62704be099442881990dce232448283e711d618cc34f8919083a051446d846508ba118447c85df140111864ea88b488bb1edc2d243e7920a2324393814f036e004447c43e39d823b5c2a989fc87bf1d643ab8a0f0e921104292847087bb0d3457d43d991aa15e447743c9876615e459488d48767215447788fd1486228a1bfc85311f6290c4504323918215e4466431791b221ac2bc89088523008c4948291062e247a121c6330d6a090a18bced7122e15542ad8f9f129a21d2148c02312523b5c2a98d0713fa18e43af826504be3e7c373824396420a0a119c43d0479008e31086230046245a117c33d123d07fe47188f31d0e0f645028378837f132c0174137896610ca080c63d0d3a262c33480e58966267204cc3df07b62c0a011c1bf08d6188c04c848d0956241401188eb17be24bc07288c906fe244c08087590b66403c2f385068203188c1bf891302020264255890501ca2324011892f037e11ac5ef88eb1e2212cc646848d0c5a27340ff87490eae2aec2d988db026e0bc43c9823709de136431741ff83fe18f43118023013212ac0df846b17be3c445a3848d08e2037454f88b483ff188c01188eb037e11ac04c84ab17be1c3c1bf89130202241407288c91e2212cc646848d12320f8c3d88af9157616cc46d813705e21e4c11b886d1bb2227a080c623013212ac48280e51192008c49781bf08d62f7c4758f11096632342468851045e09140a787590eae1d5444f87491326074c0808e490222246451788b4820311f448940e5813212ac3118023125e06fc2358bdf11d624145a38f1109663234246862d03fe244c08088510466246407282430522227a121c09d02fe08d408d8a0f0c5e17943ac87be84672144482862d0c7a1a744ba819b033e0c8c300822104b6227c2778a9d02fd040631187eb1e21008e311809909562414259848d1e2206fc235862d06fe244c0118101048602446328e530e2e236c276886d113e08cc1f342438c46)) (q (ReplayFast.packedGroup 6 0x2cb4491820d105a0c8c495890b0dea2dba106c023114a215c106892b1f0a0e0431d841f11fd08360118857119e08b40088d3911fe286c48541318046011c45d412d804622ea01fc03f1c422da4098812c807f074c02d853d007e087c211861f197210d2096cd8501eb108c1c3403f8046011c1a48397025a074c02d853d007e03d4106827d186d03d60e980f4807f074c6588b69043e086c01f8249119d04b62508f5481ef10f4011804710ae0d2402d8097013a22940e9853d16d2087c10d8249119e0b7407a812d0ec600fa07ac4230c3e149c3db807e807f04b407a80f7084600fc12642dd857e008c023887303a60d2448a805b053e3e4c16f82dd125603bc1d0803512450e8659684b3096a0024211824c81df107c2508c6915ae149c07743499d82011e02d83970b0616142be80470d420e841a48c3c874309f41d0841d0a22187c0eb836504ce0d040c543a1869218dc13e83a108ba0f8c20843a184fa013c0ea83ff052607cc7c9857b19c90d262118510808f1a8402343399caa187a140c80508da0a02158c2b111390c0e44f806311d5011e132824f04be016c31882210afa16142c18001072e3e7c023862710a221b444f88c911b60074074902f013a117c031810b036e34c4583871309722d0419c834907420f82031c9050806018a074c62711b623244368851083a0524181404780b615f412f8f9f04ca16142c1885911a221d44718047083a05241df404780b6160c471825f11a2093c453826510b215f47cf902f01d2117c20f8233021606dc0238b0681d3099442c805b0b06238c127858510ea097c468857d095e3e7a02dc00101d2016c1da86330c7227f4683822104be0994241849908aa216425f80070397072c00890c8897f21d44688f9f11c612be1df810b21910efe1df890c88ab3e7c313885110da23241f180070292236c181c9050612100c3c3871f163e193c18143e38c4e227c428902f07c6115224cc41f083a40bc0e5862708aa214444f83e382160f8a0e5d02f10b2229c4688499021606dc02381ca89332164453809d1202286c486448384ca097c68389fd0166090a22ec41d205e107c11e810b036e11544718859114e011c2ab88d088ab189c22e8850847b3e7c20e902f083e08f4313885107c6227a208ceaf1179103e2118eaf009d0ed602d8ed6839f19cc0db405b81d243d40e783b514ca0ef402d815b196e061c31a822101720e3a1efc88b0c56152a1acc2b710d90a4687a83bd02b632dc0c3863504422994083826f17da0e3a0c3ccb7077a299434b86ad036e061c315872710a1056e31980770c720286356826e80b703a487a83b5077a073c21181610c722fe431981b700b6029406684b30942170c25e80a112061f1c1b2834509ed033621a80cd08a20d94043405b81d243d40b08bf9036e18cc4ac83b5077a073c2118cb70982028430f805b17f206dc87a83bd196e130408381611c6a3e1c1a387ad141e10fc22b81c106b2077402740a1836e2564083861b0a4e021c0ad80b91f0e10d43d5848d168e198c32f8749009e0a442e1847101ba36ac050807e876b1a840744281836a1b32135cc4111dd059e201882114d5016e02d8166839f108c07481071aaa263c1da82110a2227245458e2116d200a434b8281039e09aa1dac42301d2263c6aa90f5020e192c1cb83bd02ba009c1da83910c661a5c3f881b707aa18ac2a588c910a221b446d83090f0e302c4ff43d5910e222c43e884110ba21fc44184bd10090ed60748d5502ba263c0838001072e32dc1da888b10fa21745fc87f1036e220c0428fe90a6d0ed631583b4877f0c243808d46876b263c325854b1d9e35540138cb721ea0ef4428845b020e00041cb8bf90fe206dc47b88f918160b0433983f708061eb446d8a0f10510e3e1c7862b1106287c420438f90a240a410542b1913e2254451884310be2d2c4028896841723e4553889e830f061c43e40e981d2008c79240e99d820e3c30d85270f6e0c2c1058023071e149c3db861b0c323b044678051016e03a412684b31b722842126c85711e21edc64681f702b20db415684c3091a12ac47f890b0dea1ff415840e99d820e3c29387b70c322a040ab84fe816f149c30d824d1f4a381c13e40518046149c3db861b0c32229402887210dea22ec14f8cff001e3bc4110815906da3d9c142854d0cda0afc06e848d11fe11c42de81fc80a3008c29387b70c361864028807f016e04c407488ba80a3008c29387b711760a7c028800f152e09cc0ab8b47008636e4336420b871e149c3db861b0c323b0418584350a4e1edc624861b0c3212cc25084b5168e32346e18a9703ee055c1da82730f0a01fc1df80f514f60734578820b06ce2f4c36043bf8a4e1e1430d8619025a04bc10f854508a90ed629386191846111c6088d348617008c6718a2304b605646e1830b14f622ea1c7c023030a30da0e1c1e903850e0601188a512560e5c4678f851a621c3c3d68a130fb212e424088fe83bf077c5a3432385523332158c3df15410a46303827e830f21e42fa8880802f17c428640058646218a000c2910c96154c011839700023c9408390f5000a152c4828017145221b42b08bf90c6618e448881b70d5a08841da818701761fcc55588eb083a02920c3c107002e154c51486330d5a0ed45fc81b7000a192c2a5886d0ac2) (q (ReplayFast.packedGroup 6 0x3f54452822d1fdd00360118ec102a201f446784ab0a02005c48e892b00b6245401d88ff00020e5c47080d710ae00342ce83fd067e026c47887b71891026e2e084c919321eb43d787b1155e026c3ef400d89563eec1a1800c81370f6c58685c10bd60eb4202873b0e7a1ca402486c506a2037c09c82c5013604820a8c023002e247449585c1122a00ec47f890b097a1dba0a5cc67006502de0118ec11f9634e202dc42300b501a62e0853680b7008c760805b0c3601a403e80b71256292445d40b780463b044d98923002e247400083970b8211f45ad407d89560c8a034c02310e62454760803b11fe005c48e8001119e01a403e892b016e19b42ce814b1246170485285370f021df44788aaf13261f7c5f4867282973b0405b812d8cda3ef44f840b780463f2c760407d80d23b0403e8d391bda1004646407d80463b04724892300d2233c4398915002e247448580b70b3e01f43c087890ece1b3c096809110ae1b0c5f8412d8002254c21c40b78046233c4398017016e2472034c023119e21cc7608017123a00040348e49124606d455680231d82392449184ab121612cc646848d00b6186c439803b11fe005c48e823710ae051430888e1029604b437a85090eae1d2423880dd138e22ea096cec10966323430d8237004e3924255812c82973b042598c8d0c3608dc0138e4909561ff4096c12d08620e5409bc4f11afd04b621b80e5867e14a2034c0231d8212ac00b891d00020e5c495847d1be9016e50e80231d8200ec47f88a500b62d1c03489231c92396c4d9892b1216347c467840d09c501a6760805b168e008c00b891d10e62294034892b105a233c05bc5bb036a008c4528017123a000439c40698046005c48e89150b821b843ba895f150a1ebc0348dd9119d01a67608023072e0c8c23e867280b7008c4528873122a3b0401d88ff002e247402d890b016e04b446789b3124603944af87af026e01a44954137804620b4080818503bd04b60118017123a3b0448a88a500b6242c01d88ff0456138c4958e49124603940b7877481cb008c00b800109a902de0118017123a3b0448a8873114a016c48580010122215c11880b71256392449180e5119e03dc3ba84d481ef1c0c65740e59d823924011809110ae242c01d88ff002e0004416869d020200cc26a81e70ee62c5436e817f11e102de0118017123a00ec47f8001097a292c271895f119e1ebc4d98ae71245016e2558e5b064613e449188cf1d8a24aa02ac04115e500fe59f8783043900ee76080230022107c1cb864b0942120479285ff025a07541d78c8713e200ec69f82c91f7e135c3604017804600fc792803f00b6160c0e08dd70afa0f7c2c2835900aa42ec0da8ed700020e5c00b81510c6e0ef434b81b7016e03940de8cb7080602e42e18071058103961ac8dd707be3b5c3f883d50b8618ac25e88db10a2100c23281450a1a302c56640b79dae18dc34b81b702a20ef46eb83df06b206d40158a6520f602dc0d887f1030e18ac2e1841d11b6214403383090f6102de76b86370d2e06dc1618151016e01c433a40b785861eb43d9870f0d9e2a9450382fe802f015401f805b1dae15f43188017077a12ac0918b42802f00fc02d8ed700aa18c405b861d0b0a160c2be8017010a299420c85c321760d646eb83df0002140407286690b3a2a543be899300ce06dc027861b107a183415d8cc30f51039676b804f191604dc6f240179dae106400b85c2816f016c01f8ed70c6210642e180550afa16142c180b7002f096418883bd06b2375c1ef8ed7010a005c2ce814b0b3e19a442888c9051227fc1028bf0802f0d6400080e50c56236c42888c91d9e100c23281450d9a11b400b40e5910e21fc420828110f902de02d803f1dae01542c2858304de108c30f852709ee021c69a84b30869015601f805b1dae16142c186ad023202dc1898055196e107464f872480ab3b5c35681190d5201541de40b780b615f401f8ed70d5a039408c86a9077a16142c18ed7062602dc80b80f681cb19a4072866681ef18746598073086d015602a8358816f3b5c356811906b2375c1ef81dd16fe196c834859d16aa0b340db880d147a2f6c65b89fb0381015676b80b90d5a04644b1838f14c9014615480550cd9011e0e98236807f016c0118047069200fc0488c0511fe02dc45284230ad2347c48584b3168e323402882f101de21cc2cb8e49136624ac2a188ce81df09847284051869200fc2118d1f0966323402d8047016e3a8c30f82f700a102de05b81d3186d00fe023805b004600fc478841d01ee114407781d31c56187a077c05b008e008c01f88f1083a03dc1a480ef0e4903de29d833881df0d2402d8047004600fc4788af51312161c0998da3147a1fbc1858272807f008c023834900b610f407b87fd089212ac1918587007e09cc45d84ab03aa0a7c1d7836d03e100fe011804700b610f407b84490b0e21cc1a487fd09560c8c4678e5b1246000401f80ef053e0ebc47f8d390b3a24ac098c1e90a6d03de07b843d0692011c02d80230262075414f820d0a7a03bc47f821f165a06b40e1892a835b0b7c0d689c6843f0a7c0ea843d091a12ac48586f50faa0ba43a1420d869204c421e8023008e215c452820d091a12845a384ab11fe242c37a817f04da1d0a106c023008e22941a48131053e03dc21e885700b6) (ReplayFast.packedGroup 6 0x257c0a5419189820cf20c3ced7049e1a7c31b41858c4e229a0b4c7810efa2abc0a5c99314e903fe48f88e311e6326c19e40e581e61e1468840c3801a018401d80e5114e3804082801701863b5a072c00d00c2041401d80170c4e3b5c44f89c90187030c21180e481f303fc56e853081cb074c127861f104a31ac3db81691b09030e76b81d3049e272420e861f18d6039476b89db0b92030c28981da8187172405881d31392093c0a980c300aa0dca061c9fd0b12276c00885db093e1afc1528ea903b63c240cb8ecd1f19018601d8ed7001a052c01d806101f2041400b8f9f08fe1a2c13189c90186189c464885111b606140a489e1120a004423288f90896026a0c2c8c9045a07ec181902f02160f7416181b68187003401d80f90d162724131801708fe01840a581fb020a216446888e3045a030c085815f190a0f7481740c3807623440828859045a238c07c868b002e11fc0a58f9f001a07ec000890d18fa11944f08011120208cc04d86390c6e23cc3ac823d0dda2abc0b78173086e0204061809708a20d1c59e4173879631540c5416f966617240408fb7134901860a580f903f6041401d800d002e000417a8cc104be3e7c23f868b1392018442c890d11c605bc0db811302e6013427584b90e36123459985c91b4626920b9c017029600ec287800d036e3e7c486810510b211fc07c8901091e063c38d87af0762124c58686d90f7505be572800c80c311fc7cf8cc10c4e214448288db08ca05bc817834d1cfa01840db8a0f00221d645ef8b8f180105be31388db198224144288b1b036e3f840b7804d097219cc38d87af0c9a31320b7c627120a177c5c7871a82a3236c0e3836911f1052e07c803b001a3b5c4a6868a81f300ec006814b01f20544313811f11910546468811f958a3b5a07cc03b1f3e0004006808502a214c4557878112be1ebc3ba8a850eda1e7c0a5810500763b5c74d85ed036605bc3138851119208c4660825f03fa080448282bf012e047c04e8d2b092e40bc07c86530e6e18e45e182891f1905be42c88d10462080404b809d11e61cdc58d84b9039d054601d801708fd052e01d800d002e00040a58085029b3e7c23f8e9b18ed052e08281fb172e00ec00680170002052c6fd81fb172e0bd40b6814d0eea2a14100804f084a40bc0b9809d212d053634f847f03f605b476b85310a6616e41a389670d1e04d40a681730c4e414a0a6c41d0316109422880410572368c51e8cac829711fc0db8bff03c90486313891e820b00ec0068017016d040604384ce816f3b5c04880b72066108c21a8437079634d420740b79dae099450c80b71f3e1ad456290310cb102de76b82650c7202442f1859505e21fba03ec45b0fb500ee0068107002e01f40808697007611e415f80b702421674082804e816f286465d83850c6e2f941ac822114ca02dc0a0c6cb200104860908017001a040401d807d08f20afc34b80b9020e021432580010d420f7c2e18cb7077a12ec0a5862b122223244288b050282236a0a5c3bd10fa21044448b05038205065ee83590ae22ea2090c00d08a6040201dc00d0202013c34b803b09e617ec05c810705c204147028b55035d04163348ddf0ccd040600686a1001a01f40db80b9020e021400b80010b860ef425e8f7f0f5a2abc29880b79ff2244203ec10709561aac09185e113ae1aa40d08b551432317c159405b94320bc44a3402d899600b201dccd90e6d0036011800d1e49007e6508b66801b008c1cb8ec100b600344918e491cb637f44d9892b1216233c00f81f9191a083c42b835f082a23c200fc0231d823f2c7608023001a248c4d98e5b1c92016c00b891d003e02447298ef10aee074c7c2401f8002008c01d88ff1d8200344918e491256396c48584bd002e2474470834b1366233c02d8857174a061403e88a5003e25ba03ec24b1faa07cc5a3809313e219b200fc70f0046233c0a2892b097a2294033822d0f620b1c57c86e3076e0504362400d80b63b04011803b11fe005c1cb85e3001a01f4485801f1bf2040446780b710ae0514082848d168e198c0ab8fd5114a08b40a788f1024223845d2821d0eb21bb40c2842303ee2c5404080c30e4a025c69d84f1089d04865a38df90cc6108c2598137029a105c21881211e5e2c5409cc7b706621d040c489c08243075c1ab8266820b008c760801f142102de760801f1bf2008c03e890b00b6245400b891d1ca623c404c80d70916238204cc091168e198c077401f80fa003402d8ec1003e096c416869d0295007e2ce802300fa242c02d89151d8200ec47f8017123a00044678099012209847298dad11e21bd45a380d711c224dc201834d1b961d1c50782b5161a1d641bd8377003e143204cc02300b63b0401d8099168e055c08288ba8133008c46780b700fa00ec47f801702420cfc522802310ae026448541218046215c48585c9013323c437a87fd004624741cc8001013204840a081390e8e06fa09cc0230bc600044af84d48243008c2f180010cf21d6205bc02310ae167403e890b007623fc00b891d000223845d2840301361d6c5868a7e8137100c1c1407d816e00362f1805b1d82008c01d88ff002e2474000892b0b820544255807d119e00341b880a30b2223c420e8c491ca610cc25688570052026c33681eb03de06540c881a51369026e1e68c8d0086))))) (q (q (q (ReplayFast.packedGroup 6 0x27c2c4800d1f3e160c23f8ed713921a2c00081b70f3a02f405190ac817b185c30a8c97143202441328c7914163832051c5c10a6203dc3ba409f801a005c76b86150c2618cc4fe863904420994682825f013e0f1c060834708a22c241c98bd70cfe04cc86a84fb1b4611ec599409f802e3b5c31c825f04ca088431989fd1392027c12181ca813f40bc816862707c636bc6fd80c5036d01e648d890711f6124425d80718b42059a00bc00d0146003423b807101fe003404f80cf0056030c595824f002e185c30a8613072e25cc05e8c5b0c6e03a43f787b70cae150419a84310682041408f82191b0a01e4587411f801a027c061824f002e01c4067802b01fe25cc05e8c5b0c2a18dc07486170fde04143db8613072e195c2a08335068210c40b28b2b0d163e7c817867100020afc1778647010a1fa474d862711f214dc46441058c2e36040938125043103a628c8d1e817b40bc127800d0c2e3fdc26080bd17ca08dc3288315159d02f68178ff708ae2cac074800d019e1a2c12786170c2a184c0008397215a1fbc00e87b70cae150419a833706fa1cb439a8731141a1c0c3ad8441017a143207fc09f13fa030a038c09f018627f400b800100e203fc8178ff708fe1304551897281ff01c404f80c3049e005c59b863718663e7c23f85c10ce2003430b8001205e165423f8973003212543a28b05212d033e12b85850ff1027e03880cf013e003476b86170c2a137461e40cf813e003430b80cf1dae1d1461e40cf8c2a041c25586ab0ad210cc31b80cf1cba314204fc017013e01c4817409f801a11dc09a811f020a005c76b809f198203fc3d68129093503fe04e870f141e34c446086b91189027e08280ff013d04d6501800c813f027c48641298ce202143738bfe823f01c485640ff81fe0416038902c81ff03fc2608501002e0414424845b1532283c3d6811f020e430a08fc10501fe140404f88e2820b03fc26085010ce2005c000845700e23b5c04f8859016a2a6412f8a0f0f5a19cc2fe86db010903fe00b800d01fe11dc47940ff802e41aa04fc09f0c4e031639390ac813f005c08f809e80fb01f43ed84571091027e31390ad205e3fdc73888db08be29dc50787ad013e29c200bc017018701c476b40a392d606da04ac52f1349018639586de802f018406280c3002e00340518149068e0254190868b215a25cc7fb8f9f000203a407cc01d08ca0dec39787811d3602142f540e99f3e25842018ff4812b02540748637001a030c0a484770d7d02560748637012a030c0a48061018a005c0068615000218f458d868b1f3e115407f40e98186052403080c5001a1854000825f01f218f43458f9f01d203fe4718859077e234207cc25f0186052403080c5002e00040388f9f01d20a0a04ac00d002e03140518347018601842ca86390442097c23b80c080c300344b5800d0c2a031400b80951a0e185c051899701f21f9c219848d04c601dc23f80c302923e7c0f081b7008a27848568ff700c2063438d849f14f903e65998173086d0316061800d0c2e18540c980c500ee137476b40c5802e003461e84771dad030e00b8107018641fc61e8ed68187041c061894d1dad030e083811f002e00342068ed701460d1c06086db0afa120a060d02d001a000423f85330eea2a140fe8ee10c8a06dc7cb8c8481471854228818b06362c22038c4770019005e0068477001a3b5c4fe89db007602c400b8f9f02be01c447180a308fe1654060867f0d02356c5a440c193b6003430b86150c260e5c0db86bf031a094415f83051b6a3e241a38c610f6d028e0068ed7007602ac42c890d08ca3e7c30a800104f61a2c1df88d118f606dc74d808514d61e043be872f1326028c5d640719dae005c0af8f9f001a00ec05589fd0c2a0004313885111b62414232807104f61a2c074801d18f606dc2018177010a29ac3c0877d0e5e264c1bd80a395260d1c25c844c80e3189c46d8f9f120a100c000847f1d3603e2030c627120a00040a881b6802f003476b803b012e276c4fe80010afa2cdc562894d0d3e11fc345802b036e04a400b862710a2236c48288c9003a11940a580c6807718545b6897b1376114409a8d72802f003430a885911c624344688c7d003a119412089d90002052a006c001002e003401d810500c2030c76b847f205a093c0e980a310b2238c060890d08ca01c407f841d0c6e2b144a6861f0d3e2344345882518d606dc00e82410102025c0a580c481ff238c42c890d08ca11fc81780ff1d160cf207fc8e310b22434232801101fd01c601d80a30002005c00680c31dae0184816824f03a6041442c80c1030e00444808f9f11c624342328b1b11a2026c3ad8b0d00e23e7c0cace9b14d5061e7cf890d122e11fc76b81b70226107431c86370c3e165435f818d030e0646564818e830f0f4424f8432818300ec05180c300c240b400b8ed7001a00040858b37036e27f40af859517da0062051c03b1dae0184816800d049e005c23f80c3020a00041cb862710a2236c0608187120a042c0af81b71fc240bc0518b0511f212e47ed41879f3e11fc76b8187007f14043138011171e236c58d803f1191061e7cf8627036e054431c40c18c4e214476b81d3049e11fc0c381b7166e24142328191205e1074562894d0c3e2094464868b18d602040a2801d012e03040a5c6ef0dd6) (ReplayFast.packedGroup 6 0x32407f837881b700ec060c58903a1012e01d804b114e2cac76b406b87ae01247dc404b83f6012c01d857d0032090a025cac7007700ac06d806b007616145f78633084e052457a83c713123cac28980f6807701ac06d8019004e00ec02580b587222bd455f858321a9012e46889250ebe21d400c8859122e00ac47181490182243201dc06b01b603b4129863900760d94717854101e6085a01dc02b0032036c03580ed0076094c31c8859004e02d44718149121a11944b089250ebe1074584845102661e14293804b09f63f94215404b8a4e21d400e8bbf066e27140b2403b84a6009c05a8149083a14440e9827d007602c40a9804b161203e41688f8f042903e6058804b1612074c3f082530c7210747b180130f0a2efc1a08ea9054e010c0cb8f8c809738bc607804a81db01ac06d8019004e02d40a4890d11c62584492875f10ea216476b825f01da10745848451026606aa076c34701f102d659c839080d7036c492801910b223cc03580b510ea1d7c0768b3918b6330447188a712c63dea076c925016a1d7c43a802b125a23cc06d801910b2245c31688d1048203b476b81d3049e1fbc3f6808111c6007422f8a090df21c044fb899309a21bc43c08b4f0192012409f84fd03d2273a076c1af016b01ac47980db0032216401585851a0e0e244d8888f114e32145c4870f0f5a2fb46e8406b805624b447980db00322164486845b00d621d42c280b5136e09a43cd802901da229c04e804f1dae07541498a9707fe021408d80ae81db09a42c2830f11cd02d600c802b0d7e345c05a406b80563a2c06d89250032245c0b6806b0d7e2f8c876406b80563a2c479892d0c5a07a400c885901da229c04e890d08b601ac492890d00562dc449640ed924a2434015892d01b6094c3f688e316e2249448b856d121a1ebc586819481b7036c48b80ed19823a32076c02b125a03b448b89250226247a06dc19101da0064015818f06e232442ca814901b5063e0c888750056245c48f80ed11a2249405785550a1e14c4496891f124a06d42aa850f12be2abc3d78781031e133418f8b570be601242d58c4e83232bbc0c880ed003200ac6488149146a0a0a0c8c02b01da245c492891f003224b4134879b19220524089c191121903b67478193121a00ac0898973122e249448f8555003203b445e8eb5035212e48378e8a81db276c35f80ed1fd9064e015892d08262fb42d882090a4626c41478f648227245c492891f0aaa00ac287801910b20dc40898ff70292104c479833708be07fc0c9411386e200ac280811317da1654569411380560dc448f85010226006442c8465124a100c48b85550a1e025424f818b068e323c00e819397da21d200cc1ad1fe225642a9858b003224345f6891f0056143c559818e803300ac0d6895919763fc42c58553206624b40c98c33003106ce697861e835b06b412c8ed703a60fe20d6c917005624b40d9891f035a317c08c890d0d6e2494370895f0f5e063c1b78e8c835b06cc0d6802b125a3b5c61e85891ec906ce0ce8ed6835f00ac86441ad9cde18e2089c113124906a6015864714fa3ad2015c1a90c7230bc01581a90c661a8c590828c805700ac0d690eb1d1d06b60d686a311a21a7c49281a90056042c4868011015e216476b800711e6272443a838d13fa229c45e817f0c8a1d2c3678df316fa2fc20d6cbe3005506a601585891d36160c48f858f10ea2494800876d0eee00045da402b83522c8401541a98216243447181a911e6115c0088c9b0056154c2be822e835300ac34f81a90ba2174c00985fb12d61a44171804e835325ac0d441ab9db626f20d4c02b0d3e06aa0d0c6370c6609a42ca402b924a238c01589170ad6042c486885908ca258400880af0d7623440428e9b0bd61dfc3c3877715f2026c68a4187800234520bbc5d70c6617ec29f8b0882cb21d44fc888e805700ac41c88d0805700ac48f88e3124a157c0858961010a249474d85eb0efe1ddc00088148057042c17a89590056245c3288e8c82bf1914171828682a309ac48440b38afa255c05986da8297191435e4129920e04a4476413580021de2094c4c1097606dc00880ae824f049c74481b6824f3fd400880af097641aa092c907121221ac3b58ed0823f23dc322860c821f07542c183ff083e0f442908436820b188c46d4103973229ac43240ff81020b5a07bc619086903a612a8fa50435033e2118d1e818b39a422c83ba811b0094130808d0fe90196351810b12960c040328575017d030e12989bf0592040c71840c1836a1404402832f15b102f636a86de812b172404a8b32815f170c35286a11201028e13b8ac0813f099c0ee40238c7a1a7401180a319ea02f4057866b0cd20f3c2da819b1522139404f868e8147279c05140bd93d236f4051c2d90d21008e34e863d0cd619a4011809f859e22ea011c3cf013e12c401183a6813f1a740878923123a16ec31e801111fe242c04f888d04ba092412d8857114a21cc2b085310ee61b740bf88f10d1e1a4465585fb03523c8204fc62b1229008e31e80111f3a09fc13c829a802f305457a89890afe173458b400d977a2bda000c023000214540064001801a11dc0068ed701462c6c00086470179000600b809f0b123e7c2c1847f1dae028c58d81b70b823304000848f1566073a05ecfed0c91028e006896b002e)) (q (ReplayFast.packedGroup 6 0x26ec10c8259018d00ae16f810b0c8a1a5c3c5814b00ea05dc04c401b83b2006c00c82110c8230dc0158527006204040478c2b050a006c00c82110056021c018864103b230dc29380ad020e020c0db880f01c232dc080808f01022a2464c87ad0e1600ec1de82890542057c0f183d4811f19040ec80f7186d021e4ac815c8063006c00c84b5091a00ec07088f7020e00ac041864103b230dc293880f042202b40db8cb719321eac3a4847101ba2ba40aa803104b23e9404380d48063006c00c81070422020c0708cb700760ef424681b7015a023c01840e18036006432081d9186e00ac293842300760382047c1b7003600640838211101e00ac041815d011e00ec1de864103b230dc293842308b632dc070c7850e6e11447058c34811f211c41f8c89134e2142018c4bd19321ec437b846f08e22be408d85090a0e03ec07083ad006100ae00d80190c82076461b8423011e01dc294802b1c81023e00d80190076023c08385951aaa19040ec8c3708460844294832b00de00ac219408f8c82076461b8423101e0844700815f007a14a40b98551011e00aa034c019020e118c2a589110ac221b200dc01b036e01a40568ff5097a02b40db81690f562fcc33941698e921244098c00108dd01a66eb801b0c96093c59586051d65006e0db80ad0c5a316c313801b07121b9c464817b10da244c680824f0fda30fc0a4813111d5006e62d86290c4e192c0db80ad03b2221c4648911166e27f47f089130aa6006c436817b00d22a540b4902e8037221c59b8913122206dc70080450e8a0524428801b205d052e34b814a830b04f416282fa82e710847208c36805702e403a802b0d5a07643208663096a0612015c07501720764320802b02e62d1c25a82a1030b30dc294828500be00220b9c0b90c9600ec03a88f7020e18b40b2802b1efe06145f280ad010a076410886410cce0c9c2ce8b550322064c0b9818e80eb1904083869700e9064e3168165020e192c01d846b0886237c644890908ca1f2a0b9c15d02e506465f1817382e610ea0c7c7af161a2ea20c2c5530c6505ce406816f8a5230da0b6c04f117505960db892a82bf2d1c02d4153838a068a0a3c6c50fb900be09e802e827f024477841338592076452b41138c7a1a7467a856281c70a4c0ea81f703e6096c0ac406180c20d4a058c1d30492038c4d483190162054a084c12f02bd02b605688f881ff11a4515405b88461a2402d40d7884617ba060c2cb065902be21189b901e902360a3808d01ad02b6057862311fd026670584e48113248400888fa80b7108c219843506860224021401da05a0264454801d00b61a5c31b811301fd026604c801d10be3ca44538107114600ec44e86710182226c59a87b30d9e1ec457c80ad00b6210c084848d026622544498df317e22ee410882c517a20a2c43c41339e52229c089c89f064241e2084cf29114e042486088928213026479488a7020e228c01d889d0ce2030444d8b350f661b3c3d78b0d1142170400e885f113e156c02d8843112a224c54a8bf10c824022060cf290211028e060809481431fb40508be281332994051825f0131028e089801d00b63ca445380a30fda03fe099826e8147028c451801d10be227c2b6889d112a016c42188970562107472680fe8147041c816401d803a04fc0b280a3112d059644f856b022605945a5805b1086227444c845b0806007479488a7218a22540a2850d0eb62c342f180851c9a29aa0b2c077205904fe451810712ae4232099c2111125007600e889d02273ca401d401d82260074051c9c914c9007602d8843003a226422d8501169622540a288a1112e40b408388a30806028a00ec01d091a016c03b81330129007600e902c8267229c4e4908a803b01dc2808b4b026601dc44c81071146016c134879b003904ce02d884300ee226422d85011696041c44a81450a121d643aa8a0f13261f6c5ee86971f1622a2089c2690131016e02d8a648133266c816405b813230f402d902c8133227c08984231a3e02640c2411394322992084c0b9114d03fe20183090f0e2c7a07cc361073d03b645d8ddf1bb9036e7d58642819318a401d40c7990210d421b83cb096e04244ad40c39842042c0db8fa11efe0b0c24a902d1c02052205fc20b11d500be0a1802e812f19942fd404b817e1a8c129814b0e6626fc1f98d5880771bec00c402b8c82106414c80c2803b210c44b8d2911410066015801d007600647018589048500ae00e804b007600644718097012a0304121858b11c6025c00c801d0076012c04a80c1005621d2060c6b705ca05cc319402b803a229c025891f0032216411888e3012e0254015892d11a20a0c66584a90e22069c4af83471b15025e00e88a70096247c00c885911e6025c5268874812f007401d801916be162c121401d807600744868b371dad007601d801910b2007423280c111c5007606d80c911e61404015803b1c3228d443a88d100322164471801d01da12e45848737012e031c377895f068e012c48f891710ea156c01585dc81db006442c803b019223cc70c88d10a0200ac51a8875048231f4025891f125a17dc3d687b10dda2be45b9816e819300ac496804b123e1dec00c8859007638644688501005628d443a82410096247c48b855b18fa24b4260843d0a12123406d88e31d0e007450b86eb0e5a) (q (ReplayFast.packedGroup 6 0x18b401f816502160044056802b009a041c6fd8019024e23ac48288db00c705a43a18dca809b18b401f81650216004405682f5009a00640158127010a002c00e88eb02f624145c7891302d240ec1f3876d11b62144800903310d90136085801105ea00ac002800b003a084423c8697057e0f4c4758887044605044368bdd1976236c0318850807f00ac002803f0076002c00e82c30032041c76187ad0e1e33841088886807f05ec005801d058619c40028487026900ae002800b005600fc0838425003206dc026806903321d72034c03f020e01663138018809b00fc35b803f13a200140058119014500fe01f80590032084403789ef00de0134042802b007e016400c8211077a02e4056800500d2002c00e8075036e2e14033859f031d01d60378085005600fc02c80190422001400586970c6e09bc1c28ff9056e4094038c62b20ed01be042802b007e0164002806900160074464891310da2444767873880b300fc042802b000a192c31388c9122621b448885610299013601f802b000a002c08590a9007500fe002803f0422190478b86ad0cb62dfc1768b55083a0684037855102dd00fe204803f00aa02b40268f711dad013602c8647001601bc026906f0bb6139c14a80c104fd013602c806f0c8e00140058095009a16a427380c080df1074002800b03aa077451e845106ae0c94037403f883a001400586450d46329c41c81a109e600fc0ee8a3d06aa114201fc64510720b3c032841d1c8609fc6158bcf052d00ae015807700323fd403b8005005608e45f680ad00aa191405b8077000a00ac11c8bed015a006402a8ed7215a3e7c23f89c9007d01560428019036e001c7fb402b80ee006460c814906e218a4022401b84220062002c02b00361674002817b003200ec08380b90c8219b43348085015a123434b83bd036e12f4339804b8f5600e63a481308057006c0bd80190c8237942598039005610742e48bcf06821d4c29d8f12805700ac01c8583003605ec00c86410b3a379425986670aa61a5c0db8107010a02e4056803b000a2dfc1de84bd0ce61ebc5869077006207041c28403158617ca01cc01b02f60064320859d1bca12cc333800b003a1a5c0db8107010a02e4056803b005600145bf83bd097a19cc3d986cf20ee0a2401c8031070a18e485c822105860be42cf8ece8073107431c80cd02b5006e00281bb00360014015800b010a00e402a80b90c8201d434b906917c6012c1de8cb714520704038845721a21e040b38a0f091a10fc3358667064e0d1c1509007013e05cc08081b10c56082a03ac055017200e4042801b000a00ac005801d036e23dc33987af161a01c4050858302c20e143e290b9058604d2038ca290382434453583bc807300e405680b900ab001476b4039800a00e441e8ed68073001476b841d000a00ac0058039014a028201cc00b003a06dc042801b000a00ac5148039077a12f433987ad031e1c3c4668dd910e100e620e800b0cb63c5c17682cb1c3e1c9200dc03b1bae001610881d5003200140bd801b015a134c629401b80160074002810b036e00ac0ce8cc1081a1b9c01c8f870f5a1c3c0388055003501c6108800519821b9c005802b033a006428183e317c500e62358005021606dc66086e7001600ac0ce852d0972132401c87af161a01c4281870516820c74433803511dd01c60028cc10dce021401580551186219c47783d91529015602a80048073002c002810b036e3304373808500560674013849b016a0522002c2110032075400280650526097c0db86a7152e02141ff80ad000e3fd400c4007897a05a45f5400584220064005802b003a00140db80b3010a1afc5f18039000e02b4087863280732424463886b062e168416181f4800f08440028019001602cc0db84bd1f0e05a43d540058056002c0ce82110032075400880ad0c8a00e4041800700ea1244042800b003a049c00283b30b420ecc0b487430efe021c1e48102800b001446088cd108e119403840078106084401c8085002202b400c800b0056067400e800702f6049c0b487430efe02fc043808f118605fc423408f96ae0eca043c83f02fe219a041c211007202143228019001600ac0ce81d51212231c43581b501062f8c00383e2810706744278909003a0c5c46c8aed0f02283c0418075962a148403a4083824e2eec474402b9a0e029c01540558dce0522015c055005501d620e8bcf086e0d14192818a8063002c00e82270d2e06dc0838085017200c424d405592b2002c2c28290809712e408f40398c8a15f42e5836b0d3e3e0c4d783e51c4610b430783ef02fa153a018c7ad0e1e006e66582011b7e230a005c01b049e002c05c802b9bae006200dc00b017207643238011003618e42ed8589008216c425189df05922e8200dc01b03b2002c323841f0c3e00ac31c83d10b9200c4198853b01c900c600580591e2a2c2416d8a508057002c05c80190036191c20f802b0a22375a015c01b001602e400c81d90c8e107c30f805918d614a46c28d550406071a00dc00b1c02095c31c858b0b0a071a005c01b05be19140ec802b00621e2c0a58b4707e604241508039001500c6015801b05be012c08581d900aa2bc408a8031137604ac7214031822a0af2015c01b0c8a0b7c0ec8c370056108c7218e411e6100ae00d864503b2108c01582df0216) (ReplayFast.packedGroup 6 0x1ac0b6807d018e059425e8079014e169c2cf859d000e01642fb87b10f662be43678065077200bc25e85f70f561d243d68aaf199201ec0a384070e76012406f847080f715641ba40658c8201e424684930cda0ebc36b86c50512019438386e3058a04f40c282fd011206e2003c0a702da190403e80c702ca12f403c81270b4e167c2ce807b022e050c00382bf058a0294363873f0156278c1dc40ab80fa04d420e80ab15ae38b4043413582ca01a422b8407199102ae0ec80aa800f01f40b284bd000d045e2ce807b097a01e436286e3058a001a06cc29f03aa202203dc641097a01e424684930cda0ebc36282890dc6045c162813d0b9e19ec03d8a7880d7029c0b6864100fa031c0b284bd0b4e167c0028599026a01ac23a807d097a1d2406c406b8b3205942e3807d097a01e415f82c5014a1ba40ec86090926050c23987490eae1eac1dc850b00d60dc404c8087015710744a080ab127e2b5a09ac0a702da0374320859d01420ebc54f8b46814318ac032407b80ca0884050808900f6020a063c127014e18f434c80c7147d04ae14f816c805b049c72b84bb122221442d1834f005904a63368f3f02ae2d1a04bce450baa025c1b382151765049e038859f009d004e04b8c750d2a360c2a38012807300e43ab4125883a1c92051c0310145048e04285b6806712ac019404180820ab2090c46b09f500262358008823f11ac1d5411b88d60ea208cc46b09e902b624480ac822b1204056410f890a02b2085c3a50159042625380ac81cf039c0564107894202b2081c3a30159040625280ac81ff135c05640fb893a02b207bc41f015903d631f80ac81e7149c1b28ad4803f16ec00f40a381462a1a04dc4650135002e178800a8067197c01940ed88421542074c24701fd039607980e880bf0fa402f40e183b2073206ac69d18cd03362598c6e81932e54027407b8b02300c4f683310c3601ea002c005183d031e00280ec8187001409d40c1800a0cea05fc0050de9008e00280228173001479b40b7800a263205ac00509d902ce0028448814f00141ae40a5800a3e12051c0051ced0286002823a813f0014760409d800a09c204cc005126d02560028e72811f00140c04089800a08fa043c0051749021600287fc81070014439407d800a242a03cc005119d01de00286c080eb00144524071800a248a037c00511c101a600288f080cb00144464063800a215a02cc005123901560028590809f001448a404d800a165a022c0050b2500fe00289328077108c3db80f5098a10da018c0051bfe229438e88ce8057001420e843703e607dc1958157088e1e14139401d800a03c4467401b9d320016002804e802300440564019840e2322005c1d716d60d5c114897e800b001401d8018800b0014018802b020e02e486090690cb60214056848d036e23dc15f8007809619f2002c03f0062002c00e8007003600ac00288c3119618a446388630032089408388cd204e05044af82bf0f5e11e45b881b6807f00ec00c801b007e42e4003403f84d2266a01dc629000d00c60648007800e00ec00d902b000e042c0db802b000a317c6608881111226c42a98df5097213240568c5318562002003c031000a002c015800716be1adc01f88891c060464349403f820e0064015800500ca26042a9858905d5001e00d83f10036231c00288cb0056230c01881070032049c056800700c62302003c1070032006c4638005119637ec0db85c5000d00c600d802b000a00fc46682e7119621f446382110032168417989c907e2409c01880ac807f0214015800b003a00fc0db8045017208440568881110a326478b87ad1082283c0bf4045807e35f4022805517da02b2022c25f0c72002c002802b0032049c01f85531cf602140db8f7f0f5a2abc7ae8ed10f5e2c34507801d1ee2009c022817b00aa16c485685eb015a082422d8b63179501160028594807f00ac00286450d460b3c305401b8036041c00c8627007d00c60b4876c8037006c01f80050056021402680310076048c31480c3205e159c022403180d200fc0268bed010a006c17a802b00de155402c88e900e200c446a8a6b00ea1df2018c21100562f74819803080eb00fc00d804d17da01bc2aa8085129d01c601580591f6a00fa02cc03f00b208441de8211007e01345f6806f00d2021400d82f5207601c403a9033038101d6108802b00622f744244071810a15545f680ad001600742b7817e80df00ac002800b003a18b4477890919120e141d9865d003205941088479057e0f4a034c069007d013601f806f009a01a674d821100e10136002803f08c6021400d800b00560074092804d11de05446448e7b0a62116c04e8011015a25b43b9404d803600fc812868b007e006c812821106b1006e01f802b000a01a404280750252241c03b8089009a41f4315877f111205a400d404d800a01dc316816500ea00fc034891b0b3e013446e856b00f10136316807702ca00440028075120e00ac476800b17ba40cc34b804c80f300440028907005604a448d808511da002c46e845700f229ac00c87810d2e283c65d807c80ef001403a8907005604a401f80691236167c04288ed001600741618f7f0cba00d43d7885310de2c348198ff111ba154c5354075807e01be313803a80d3001401f8107024100fe002803f122101361bf8018807f)))) (q (q (ReplayFast.packedGroup 6 0x42c07f40078076190445f8007004200ec30a8d1f016603d400e8003006200d457b85ad0b5e163201ac0b50c5e1e344c98039006900ee0108007003a000c018866d1cb600ec0248e3280770244390803b0875012605a80b30c5e1e344c98951009226b428b4049806a07544e98a6310aa34c4451403989923e1a01ac899053a23ba010c00302220082017c9ab0fb223a2010c66d0cd6003603b89f1012600f2003c003006220c420e80071892003421980b5004219040928325068a0f143da8da5097202dc317862310a211a446d402190621074219866d19660c940924007800604440018831010e1074018866b0cda01dc2e489f10b5a180c2fc8c43068a032c1dd8e33000e26b4010878d13263d344d58100804303ac31740079f26039c06e84bd1ee61eac3a4800108e9001604889388007000c0e980790062001c010848d0956041c5a384b3084601f41578fd5008e020c0318145000a01c406081b50d9a01bc017863d1c72004c05f80850a12025c3ab87610e921b3c2388df3023a03f437e4013808e3f5401381d3026e004c20b8045128500be03c8007004212ac03e8003168e0abc00280711faa030404181b5020e1a340b24005804212ac03e807900062d1c157804700c60514083848d1c92059425e803506e20014034808502e2142404b87590eaa0e6c507899315c22d9c030400582da000c0e98021091a12ac0838b47055e011c03e807900c605147248165097a00d42118641006e00ac294800506ae33241fb802e806b01f404380390a11008603c800300920084095816d009e34e40b280710c82060c02680831f8e00d2026c6411a72074c12581f30f6e3e4c02f8009014d012e72d81d315ee27c404981f71f120db2024c12b0042000c0248af102d9012603b806b0cd500860958020807b10ec21a803b865232ca010c00303a603ec2d789f1012607dc3e781f2800701240b28003001f07241d34003809205947248071000e013c03a8079006201f4001848d168e108c00780bb012201cc04180c1036a00ec1b88437066e14ac3b487650e061b3c3bf8175149e2c7c01083fb017900ee0388083036a0304008806f009a29a43c08787155e2be48008ccf00b201a4079803a801f000c5a382af091a01f402481651c9218f4008807500f2018c0a78069001e002c01e816c805700ac4c4403d826e368449a85fb1c963582007c06300062d1c211848d00fa01240b28e4900e20044003807900de02d401e86cd036a020c0ab816d03aa003c290897c800701240b28e490c7a001c0c180030122012c1788064809720c4034807d1c9201c4027806f016a2b2c02c804b0b7204ac0488e490c7a19b4211843900b60f3465983250086023c6d64067812218f40ea80d9027e01040ac404b94d61dfc3bb8186800701240b2863d1c92060c03e8071002201d403c8063028a012c03480bf02fe0a8c3a584030de605b4037800303aa0204032c0411272010a025c12b083a01240b2806300fa392403880110c7a001c02780790cda035c03780b5007a012c2dc805b0c3e07540eb80cb06ca0194799804c80cb17ec5ec8d6d0d29016e69785210871012e535877f0f0e1ddc57c809b1a290126024807100ea01e41618a630f5a1c3c01881fc8093037c03a807900fa0124246810700ce12f4025402b8a4200aa024c06b00f201d403e804900d219740318df101f616bc30185f900b601a4027806f00ca108c048843919660c945cf404981a201e4018806b1062107403e807505860124033810f18e6113a068c06b00ea01e416184b90cee01f43388031009201a408c865d01ee347c03140498f661b3c20e883100c6051417d8289025900c6024803101b502be33589f100ed00c605784b301a600c40e982210426024402380f1084610e41a08fa500fe0434068817901c903c601881d3012208843f740d3997e0124069824501e1034e069804881b703c412280d38c462142057c0490062074c1108c8d008e07cc0f880930086055c06d4049806202bc024816c815f01e401881d30442018c120808301a602bc6468043012607ca057c03100f2018c120808301a62d1c05740ef9f2603b602f800881a70abc7ea40a7812603dc08380f5053e39e4053866b0f6e010c1e183411c760452039c2af01dd00c6018822100e6034c110803100e605b2069c539115501ce14f8cfe807b01f403c8071000e0164031806f0b7629ac3bf87870eee2be404d8bb4804b00f426f8137019a105c20e8025008a1d040394025819a00940698c8d02ae002c3a08357138206240f8403d883a113c7e0844c804b00f420e802501a61d32012c35701da00944e040d3883a1a0c1ce807380e6034a00fc55f003d045e19f82aa82130f0408f41018972045207fc0ff0229039e07380ac81f70ebc0b640a781f60eba003c007014e049c06fccfb02d9001e003804e812f11bc39185088027025c00940a582120292063c0f5011102ae1cb8114814b040402140a181ea19a433381011339001e09380a7000e26cc035c64102d9001e053859d000e01ac0b64089822a3c1c056407b96a62cbc7ac810e80d7041c1d780a080cb01640028567201901260ec829f046d00be20e8ad708a21e1419589c10716009a003c06b014e05b403e80c702ca1674003802f091a0ebc061402f873612f452f8672800f) (ReplayFast.packedGroup 6 0x3f5438b81d30852002c0c68b470022033409488db0b3a401c00f8088802f38845b4805302c60b4c65c8f2b06c63de45848d848023184c0e9818d0f6e09441a08835177e03e2005cc9d0005001e0998002800b3c1400180051ee2030a002cf05018619040028bc90182004c001862321960324317878d1326001c33a400994c6001e15f8cd4800b004c01d80070012041c0024009800e005c061801100060334005818c800f004c00186410532030c12d8b7b03aa108c5118b47000e3e4c02f87b7179a0144004803f04ea045431184b9113e214411a87a6802f030c21180b509b6005c3118f0b0c5d005e009878f0f1a1ddc4c980171e8222d445984bd01ea041c00c40178f1a264c001825b055219045bd81d5168e3e4c02f80e30f6e2f3404a8009002d006654984e1097202aa00bca9314c612e415f81151f36401a009c0030d6612ac5c98f04802322e445f8893115e119c222400d9be20a7c00682d513e10036320829f0cd1001e80380948007000c061400581ee003421a400380060a7c0104003800e000c01880170c7a392469c801101220bc40468005168e108c21b833f00262c54015852880270304062862f0c461e54489886d1d9e1bfa002c2f10122001433680410b69004600b8d391c9218f400880070006006400d81d303e6092c060801d091a2d1c25984231c72004c31188511192364c482401d802e006c00c81d303e6092c0fb863d06da19b200dc019002e34e4724863d000e000c0188423003a2d1c259804d0096075c19f801b04ce0aac1a3803f00160214317879512be22e44cc88b68037006c008401d884619b421c8343067e16d40eb804a8033005c69c8e490c7a001c02b8b470966108c2188027003a006409b8025082e002c71c8df9033e027409c81f0804f34e472481d31faa38e401385210069006600b8d39010a015c21184b30102392400380030062006400ec63d0022148471c87b703aa045c00dc11b07d60fb47fe4019807e18bc3cb86f10091005e0038003002e024402382f1003a04fc00c848d020e108c21b833f006e00a4223898900361594311875c805338cc014802e806f0afc53d89ac80531eac3a4805a8033033c00bc007002e007401b8107168e108c00c8437067e075c025878512fe113c03f835b025e048200cc037168e041c2468007003a000c02a8fd5005202140008623120a39c400c8096806f005c2674035808a30ea00bc007006a00dc02b848d020e01645ac80cd000600c404588bf002e024c02180390f5a273401e815702a5016e3118131097a241200bc521002d0166049800300360eec25e80a880af035c003403d8aca18bc01dc623019100e601d88b2806f000c7828003006a001c01b848d020e015c5a38fd50052021425984230862009c01c80310c821edc02c862f0aa600f42b240598f1e1e343cb874913262be402d80588053243c469891910b621dc0148bc080b700bc26482bf08e2037456d405991d200a4091403983a6000c018801b018230ec31780450f1a14844c9861f0c8200e201bc093006a00dc0104057806a015600186230036214423088ea807b1fec08b840b023500de32080af075d00d6003801d8956035a006c0f501ee022403d8432800f001c21184b3096a041c255848d00060034724801d006a393c1a28325089a12e40544035800e0034724801d01222d1c25984ab083602d425a8107091a000c01880990c5e1e343cb8a0d15f20eec01a88b9115e333c45640358c7a075454f8f671b8624d417186850d0e002408483f5068e395c734401d800e003472480b5095612340018031010e18bc3cb8af90c46214446488db120a0874489400d800e12cc25a8b47020e12ac246800300620034048804700e60c3401a8e4f068a00dc459803d003a2d14082403d935a1e344c989ab117d00de32081d501da2a7a01ac30d013218bc3c7878d0e92264c01a89ad005e22fa01ac641153e3d9c06e82bf005e243c0148470801b001c5a384230966041c255848d000600c4043803d1faa0c34317800d1a6a00dc01a400d8846003421b4035916622fc3c78749097a04c2006c0030062001c2558087168e00f47ea830d0c5e1e5c378878d1326041c04080350a42022c006803b1c6500d601e8031000e12ac0438003168e3f54186862f0846041c01b8e33006a22aa006c8d9001a231a026c4b3009a2d1a01ec00709662d1c001803d08620134782404b809607da026c1d51dd6012e0ab80b8807b000c0038423086e022c7824029897612f447a4007800e18f433680290846074c71c8d2f086500a621780070c7a39240c1866d03aa00f4418841d162a00a402d8d2f00aa10ec026804b06da0272025c04b03da05aa026c01100ae0a14004852880970174696403d800e18f43368e491a72000c0188067016a026431787970de200f404080498c46028a01dc4bd1e9900d63cb86f10f1a264c1838f4d0cee0afc4568e210019001e003864100433c14001400d91662184422814501d1001e00381d30cda003420e81b30b910036336866b001a006c0038021000600c402380b3009602d4317878d132600e42118034807322bc66988b8806b19b4025818303a603bc01a40218cda012c0c181d301ee008401a8039022a02b40978a7280730ccc30f402181ee19b4010803599661f92010c0f701c2)) (q (ReplayFast.packedGroup 3 0x16bc4f880a51459001e2558b9302d9001600280c3001e002c00180050186035400382210022188c48887c110da01b401e40118006001c1248977105a2d1c0cf819b05521a7467a811315221ea430d852103ed002e00180050186096c003c00312ee20b406a8032800b38cc26d80050006030c1548047000a000c06182490c02074c1548013000e030431180c910a221b4123862f0f1a264c5498a631ce20afc0588217034a384a003c0050006030c38b81d30552004c7ea8623120a032486580170bb2002c73888eb15261eb43d587b10002283c3bb8af9084606343db8b470b3600b40038103018d002e48880030552) (q (ReplayFast.packedGroup 2 0x4359800d000d0006061800f0006000407a800b000a01c40278165001205b2007c003002a003a000c00d009e01f40b284bd002201c40008a92801b030c002800d1e09002600080088023030c0b6800d80061ac4320800c801703d400186b10015003e00280030552008a000c7ab0eee0004270400b8142) (ReplayFast.packedGroup 0 0x9f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2195390 : (runProg 6 (evenMask 217) (s2195390,get4 s2195390 0) p2195390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h58 h64 h106 h108 h114 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u42 := (R u106 Z2117 106)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2195390 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3980,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1346 u19 19) u25 25) u59 59),Z2025,Z2893⟩,⟨⟨Z421,Z4053,Z421,Z421⟩,Z1477,Z2323,Z3241⟩,⟨⟨(R u6 Z650 6),Z4138,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1613 u64 64),Z2435,Z3514⟩,⟨Z986,Z1828,Z2680,Z3828⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3998,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1375,(R u121 (R u106 Z2098 106) 121),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z501,Z4071,Z501,Z501⟩,Z1516,(R u106 Z2361 106),Z3296⟩,⟨⟨Z709,Z4157,Z709,Z709⟩,Z1638,Z2485,Z3619⟩,⟨(R u70 Z1103 70),Z1880,(R u53 Z2755 53),Z3875⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4016,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1392,(R (R Z2193 u41 41) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z549,Z4090,Z549,Z549⟩,Z1540,Z2388,Z3315⟩,⟨Z752,(R u106 Z1724 106),Z2630,Z3716⟩,⟨Z1196,(R u70 Z1940 70),Z2811,Z3910⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4034 u29 29),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1415,Z2233,Z3199⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4110,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1575,Z2415,Z3382⟩,⟨Z931,Z1783,Z2654,Z3764⟩,⟨Z1269,(R u71 Z1988 71),(R Z2858 u117 117),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1351,Z2042,Z2906⟩,⟨⟨(R u106 Z454 106),Z4057,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1481,Z2327,Z3251⟩,⟨⟨(R u70 Z668 70),Z4143,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1619,(R Z2458 u64 64),Z3563⟩,⟨Z997,Z1841,Z2690,Z3832⟩⟩,⟨⟨⟨Z189,(R Z4002 u114 114),Z189,Z189⟩,Z1379,(R u121 Z2106 121),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z507,Z4076,Z507,Z507⟩,Z1520,(R u106 Z2366 106),Z3301⟩,⟨⟨(R u71 Z721 71),Z4165,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1675 65),(R (R (R Z2537 u81 81) u114 114) u117 117),Z3642⟩,⟨(R u71 Z1146 71),(R (R Z1902 u69 69) u117 117),Z2764,Z3881⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z4020,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1402,Z2209,(R Z3155 u117 117)⟩,⟨⟨Z553,(R Z4095 u114 114),Z553,Z553⟩,Z1561,Z2394,Z3333⟩,⟨Z775,Z1751,(R Z2641 u123 123),Z3722⟩,⟨Z1207,(R u70 Z1947 70),Z2823,Z3920⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4039,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1419,Z2243,(R Z3206 u122 122)⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,Z1581,Z2420,Z3415⟩,⟨(R Z947 u81 81),Z1794,Z2658,Z3783⟩,⟨Z1303,(R u71 Z1997 71),Z2878,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3988 u29 29),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1359,Z2054,Z2911⟩,⟨⟨(R u106 Z463 106),Z4062,(R u106 Z463 106),(R u106 Z463 106)⟩,(R (R Z1506 u22 22) u29 29),Z2332,(R Z3260 u123 123)⟩,⟨⟨(R u70 Z676 70),(R Z4147 u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1625,Z2463,Z3577⟩,⟨Z1001,(R Z1849 u108 108),(R Z2694 u114 114),Z3860⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z4008,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1383,(R u106 Z2161 106),Z3096⟩,⟨⟨Z519,(R Z4081 u29 29),Z519,Z519⟩,Z1526,Z2371,Z3305⟩,⟨(R u71 Z729 71),(R u65 Z1682 65),(R (R (R Z2616 u19 19) u49 49) u59 59),Z3656⟩,⟨(R Z1158 u85 85),(R u6 Z1914 6),(R (R Z2800 u114 114) u117 117),Z3885⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4025 u114 114),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1406,(R (R Z2220 u108 108) u123 123),Z3178⟩,⟨⟨Z574,Z4100,Z574,Z574⟩,Z1565,Z2399,Z3341⟩,⟨Z786,(R (R Z1768 u3 3) u33 33),(R Z2646 u123 123),Z3739⟩,⟨Z1214,Z1952,Z2840,Z3928⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4044,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1423,(R (R Z2299 u41 41) u61 61),Z3211⟩,⟨⟨(R Z627 u69 69),Z4129,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1585,Z2425,Z3437⟩,⟨(R (R Z975 u18 18) u19 19),Z1799,Z2662,Z3789⟩,⟨(R Z1317 u122 122),(R u71 Z2003 71),(R Z2883 u64 64),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3992,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1371 u123 123),Z2062,(R u121 Z2942 121)⟩,⟨⟨Z480,Z4067,Z480,Z480⟩,Z1511,(R u106 Z2356 106),Z3292⟩,⟨⟨(R u7 Z691 7),(R Z4152 u114 114),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1634,Z2477,Z3614⟩,⟨(R u70 Z1097 70),(R u53 Z1860 53),(R u53 Z2703 53),Z3864⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4012,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1387,(R (R u106 Z2168 106) u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z526,(R Z4086 u29 29),Z526,Z526⟩,Z1531,Z2382,Z3309⟩,⟨Z745,Z1705,Z2621,Z3668⟩,⟨(R (R Z1186 u22 22) u23 23),(R u6 Z1921 6),Z2806,Z3902⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4030,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1411,Z2229,Z3188⟩,⟨⟨(R Z578 u108 108),Z4105,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1570,Z2411,Z3373⟩,⟨(R (R Z894 u81 81) u114 114),Z1775,Z2650,Z3760⟩,⟨(R u121 Z1255 121),(R u7 Z1968 7),(R Z2853 u117 117),Z3938⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4048,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1460,Z2304,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z633,(R Z4133 u114 114),Z633,Z633⟩,(R Z1609 u64 64),Z2431,Z3508⟩,⟨Z980,Z1823,Z2666,Z3806⟩,⟨(R Z1321 u122 122),Z2016,Z2887,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1347 u19 19) u59 59),Z2028,Z2896⟩,⟨⟨(R (R (R Z446 u2 2) u9 9) u42 42),Z4054,(R (R (R Z446 u2 2) u9 9) u42 42),(R (R (R Z446 u2 2) u9 9) u42 42)⟩,(R Z1478 u85 85),Z2324,Z3245⟩,⟨⟨(R u70 Z661 70),Z4139,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1614,Z2439,Z3515⟩,⟨Z987,Z1832,Z2681,Z3829⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3999,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1376,(R u121 (R u106 Z2100 106) 121),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z503,Z4073,Z503,Z503⟩,Z1517,(R u106 Z2362 106),Z3297⟩,⟨⟨(R u71 Z714 71),Z4162,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1639,(R Z2486 u108 108),Z3620⟩,⟨(R Z1105 u85 85),Z1883,(R u53 Z2756 53),Z3878⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4017,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1393,(R (R Z2194 u41 41) u59 59),(R u121 Z3143 121)⟩,⟨⟨Z550,Z4092,Z550,Z550⟩,Z1541,Z2389,Z3316⟩,⟨Z755,(R u106 Z1730 106),Z2632,Z3718⟩,⟨Z1200,(R u70 Z1941 70),Z2814,(R Z3912 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4035,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1416,Z2240,Z3200⟩,⟨⟨Z612,Z4111,Z612,Z612⟩,Z1576,Z2416,Z3384⟩,⟨Z933,Z1784,Z2655,Z3775⟩,⟨(R (R Z1290 u18 18) u25 25),(R u71 Z1991 71),Z2859,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3985,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1353,Z2043,Z2908⟩,⟨⟨(R u106 Z457 106),Z4059,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1493,Z2328,Z3257⟩,⟨⟨(R u70 Z670 70),Z4144,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1620,(R Z2459 u64 64),Z3566⟩,⟨Z998,(R Z1846 u108 108),Z2691,Z3854⟩⟩,⟨⟨⟨Z190,Z4003,Z190,Z190⟩,Z1380,(R u121 Z2107 121),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z510,(R Z4077 u29 29),Z510,Z510⟩,Z1522,(R u106 Z2367 106),Z3302⟩,⟨⟨(R u71 Z723 71),Z4166,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1676 65),(R (R Z2564 u18 18) u49 49),Z3645⟩,⟨(R u71 Z1153 71),(R (R Z1903 u69 69) u117 117),Z2765,Z3882⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4022,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1403,Z2214,Z3158⟩,⟨⟨Z555,Z4096,Z555,Z555⟩,Z1562,Z2395,Z3335⟩,⟨Z778,Z1752,(R Z2642 u123 123),Z3724⟩,⟨Z1210,(R u70 Z1949 70),Z2837,Z3922⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4040,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1420,Z2276,(R Z3207 u122 122)⟩,⟨⟨Z619,(R Z4125 u114 114),Z619,Z619⟩,Z1582,Z2421,Z3432⟩,⟨(R Z950 u81 81),Z1795,Z2659,Z3784⟩,⟨Z1307,(R u71 Z1999 71),(R Z2880 u64 64),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3989,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1360,Z2059,(R u121 Z2939 121)⟩,⟨⟨(R u106 Z466 106),(R Z4063 u29 29),(R u106 Z466 106),(R u106 Z466 106)⟩,Z1508,Z2333,(R Z3262 u123 123)⟩,⟨⟨(R u70 Z677 70),(R Z4149 u114 114),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1626,Z2464,Z3578⟩,⟨Z1002,(R Z1850 u108 108),(R Z2695 u114 114),Z3861⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4009,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1384,(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z521,(R Z4082 u29 29),Z521,Z521⟩,Z1528,(R u106 Z2372 106),Z3306⟩,⟨(R u71 Z730 71),(R u65 Z1685 65),(R (R (R Z2618 u19 19) u49 49) u59 59),Z3658⟩,⟨Z1163,(R u6 Z1915 6),(R (R Z2801 u114 114) u117 117),Z3886⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4026,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1408,(R (R Z2221 u108 108) u123 123),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z575 u108 108),Z4101,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1566,Z2401,Z3351⟩,⟨Z787,(R (R Z1769 u3 3) u33 33),Z2647,Z3756⟩,⟨(R u121 Z1246 121),Z1958,Z2841,Z3932⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4045,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1426,(R Z2300 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4130,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1586,Z2427,Z3439⟩,⟨(R Z976 u19 19),Z1800,Z2663,Z3791⟩,⟨(R Z1318 u122 122),(R u71 Z2004 71),(R Z2884 u64 64),(R Z3966 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3995,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1372 u123 123),Z2063,(R u121 Z2943 121)⟩,⟨⟨Z481,Z4068,Z481,Z481⟩,Z1512,Z2357,Z3293⟩,⟨⟨(R u7 Z694 7),Z4154,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1635,(R Z2482 u108 108),Z3616⟩,⟨(R u70 Z1099 70),(R u53 Z1866 53),(R (R u53 (R Z2721 u49 49) 53) u61 61),Z3866⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4013,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1388,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z527,(R Z4087 u29 29),Z527,Z527⟩,Z1532,Z2383,Z3310⟩,⟨Z746,(R (R (R Z1715 u2 2) u33 33) u42 42),Z2623,Z3689⟩,⟨Z1191,(R u6 Z1923 6),(R u53 Z2807 53),Z3904⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4031,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1412,Z2230,Z3192⟩,⟨⟨(R Z579 u108 108),(R Z4106 u114 114),(R Z579 u108 108),(R Z579 u108 108)⟩,Z1571,Z2412,Z3375⟩,⟨(R (R Z895 u81 81) u114 114),Z1777,Z2651,Z3761⟩,⟨(R u121 Z1258 121),(R u7 Z1971 7),(R Z2854 u117 117),Z3941⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z4049 u29 29),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1466,Z2305,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4134,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1610 u64 64),Z2432,Z3509⟩,⟨Z981,Z1824,Z2667,Z3823⟩,⟨Z1322,Z2019,Z2890,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1349,Z2033,Z2903⟩,⟨⟨Z450,Z4055,Z450,Z450⟩,(R Z1479 u85 85),Z2325,Z3246⟩,⟨⟨(R u70 Z664 70),(R Z4140 u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1617,Z2448,Z3546⟩,⟨Z990,Z1835,Z2682,Z3830⟩⟩,⟨⟨⟨Z187,Z4000,Z187,Z187⟩,Z1377,(R u121 Z2102 121),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z504,Z4074,Z504,Z504⟩,Z1518,Z2363,Z3298⟩,⟨⟨(R u71 Z717 71),Z4163,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1670 65),(R Z2487 u108 108),Z3632⟩,⟨(R u71 Z1142 71),Z1889,(R u53 Z2758 53),Z3879⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4018 u29 29),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1394,(R Z2195 u59 59),(R u121 Z3144 121)⟩,⟨⟨Z551,Z4093,Z551,Z551⟩,Z1544,Z2390,Z3320⟩,⟨Z758,(R Z1742 u114 114),Z2636,Z3719⟩,⟨Z1202,(R u70 Z1944 70),(R u53 Z2817 53),Z3914⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4036,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1417,Z2241,Z3204⟩,⟨⟨Z613,Z4112,Z613,Z613⟩,Z1578,Z2418,Z3385⟩,⟨Z942,Z1786,Z2656,Z3776⟩,⟨Z1296,(R u71 Z1993 71),Z2865,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3986,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1354,Z2048,Z2909⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,Z1494,Z2329,(R Z3258 u123 123)⟩,⟨⟨(R u70 Z673 70),Z4145,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1621,(R Z2460 u64 64),Z3572⟩,⟨Z999,(R Z1847 u108 108),Z2692,Z3858⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4004,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1381,(R u121 Z2109 121),Z3052⟩,⟨⟨Z513,(R Z4078 u29 29),Z513,Z513⟩,Z1523,(R u106 Z2368 106),Z3303⟩,⟨⟨(R u71 Z726 71),Z4167,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u65 Z1679 65),Z2594,Z3652⟩,⟨(R u71 Z1155 71),(R u6 Z1909 6),Z2793,Z3883⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4023,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1404,(R (R Z2217 u108 108) u123 123),(R u58 Z3175 58)⟩,⟨⟨Z556,Z4098,Z556,Z556⟩,Z1563,Z2396,Z3337⟩,⟨Z781,Z1754,(R Z2644 u123 123),Z3733⟩,⟨Z1212,(R u70 Z1950 70),Z2838,Z3924⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4041 u114 114),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1421,Z2278,(R Z3209 u122 122)⟩,⟨⟨Z622,Z4126,Z622,Z622⟩,Z1583,Z2422,Z3434⟩,⟨Z951,Z1797,Z2660,Z3786⟩,⟨Z1309,(R u71 Z2000 71),(R Z2881 u64 64),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3990,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1365,Z2060,(R u121 Z2940 121)⟩,⟨⟨Z468,Z4064,Z468,Z468⟩,Z1509,Z2343,(R Z3263 u123 123)⟩,⟨⟨(R u70 Z679 70),(R Z4150 u114 114),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1629,Z2465,Z3579⟩,⟨Z1003,(R Z1851 u108 108),(R Z2696 u114 114),Z3862⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4010,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1385,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z522,(R (R Z4083 u29 29) u114 114),Z522,Z522⟩,Z1529,(R u106 Z2374 106),Z3307⟩,⟨(R u71 Z732 71),Z1687,(R (R Z2619 u19 19) u59 59),Z3660⟩,⟨Z1181,(R u6 Z1918 6),(R (R Z2802 u114 114) u117 117),Z3898⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4028,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1409,(R Z2222 u123 123),Z3186⟩,⟨⟨(R Z576 u108 108),Z4103,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1567,Z2409,Z3353⟩,⟨Z789,Z1773,Z2648,Z3758⟩,⟨(R u121 Z1249 121),(R u7 Z1962 7),Z2849,Z3934⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4046,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1455,(R (R Z2302 u41 41) u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z630 u69 69),Z4131,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1587,Z2429,Z3446⟩,⟨(R Z977 u18 18),Z1804,Z2664,Z3792⟩,⟨(R Z1319 u122 122),Z2005,(R Z2885 u64 64),Z3968⟩⟩⟩,⟨⟨⟨⟨Z161,Z3996,Z161,Z161⟩,(R Z1373 u123 123),(R u121 (R u106 Z2093 106) 121),(R u121 Z2944 121)⟩,⟨⟨Z484,Z4069,Z484,Z484⟩,Z1513,Z2358,Z3294⟩,⟨⟨(R u7 Z700 7),Z4155,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1636,(R Z2483 u108 108),Z3617⟩,⟨(R u70 Z1100 70),(R (R Z1874 u5 5) u33 33),Z2753,Z3868⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4014,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1389,Z2170,(R u121 Z3132 121)⟩,⟨⟨Z533,(R Z4088 u29 29),Z533,Z533⟩,Z1533,Z2385,Z3313⟩,⟨Z749,(R (R (R Z1718 u2 2) u33 33) u42 42),Z2624,Z3690⟩,⟨Z1193,(R u70 Z1935 70),(R u53 Z2808 53),Z3906⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4032,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1413,Z2231,Z3193⟩,⟨⟨Z580,Z4107,Z580,Z580⟩,Z1572,Z2413,Z3376⟩,⟨(R (R Z896 u81 81) u114 114),Z1778,Z2652,Z3762⟩,⟨(R u121 Z1261 121),(R u7 Z1973 7),(R Z2855 u117 117),Z3942⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4050,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1475 u85 85),Z2306,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u6 Z641 6),Z4136,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1611 u64 64),Z2433,Z3510⟩,⟨Z982,Z1825,Z2678,Z3826⟩,⟨(R (R (R Z1344 u19 19) u25 25) u59 59),Z2022,Z2891,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1350,Z2034,Z2904⟩,⟨⟨(R u106 Z451 106),(R Z4056 u114 114),(R u106 Z451 106),(R u106 Z451 106)⟩,(R Z1480 u85 85),Z2326,Z3247⟩,⟨⟨(R u70 Z667 70),Z4141,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1618,(R Z2456 u64 64),Z3550⟩,⟨Z993,Z1837,Z2683,Z3831⟩⟩,⟨⟨⟨Z188,(R Z4001 u114 114),Z188,Z188⟩,Z1378,(R u121 Z2104 121),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z506,Z4075,Z506,Z506⟩,Z1519,Z2365,Z3300⟩,⟨⟨(R u71 Z720 71),Z4164,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1673 65),(R u121 Z2528 121),Z3635⟩,⟨(R u71 Z1144 71),(R (R Z1901 u69 69) u117 117),(R u53 Z2759 53),Z3880⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4019,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1395,(R (R Z2196 u41 41) u59 59),(R u121 Z3150 121)⟩,⟨⟨Z552,Z4094,Z552,Z552⟩,Z1553,Z2392,Z3328⟩,⟨Z771,Z1746,Z2639,Z3721⟩,⟨Z1204,(R u70 Z1946 70),(R u53 Z2820 53),Z3916⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4038,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1418,Z2242,(R Z3205 u122 122)⟩,⟨⟨Z616,Z4123,Z616,Z616⟩,Z1579,Z2419,Z3390⟩,⟨(R Z945 u81 81),Z1789,Z2657,Z3778⟩,⟨Z1298,(R u71 Z1994 71),Z2875,(R Z3952 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3987 u29 29),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1356,Z2049,Z2910⟩,⟨⟨(R u106 Z460 106),Z4061,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1497,Z2331,(R Z3259 u123 123)⟩,⟨⟨(R u70 Z674 70),Z4146,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1622,(R Z2461 u64 64),Z3575⟩,⟨Z1000,Z1848,Z2693,Z3859⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4007,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1382,(R u106 Z2152 106),(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z516,(R Z4080 u29 29),Z516,Z516⟩,Z1525,Z2369,Z3304⟩,⟨(R u71 Z727 71),(R u65 Z1681 65),(R (R Z2615 u49 49) u59 59),Z3654⟩,⟨(R u71 Z1156 71),(R u6 Z1912 6),Z2794,Z3884⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4024,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1405,(R (R Z2219 u108 108) u123 123),(R u58 Z3176 58)⟩,⟨⟨Z565,Z4099,Z565,Z565⟩,Z1564,Z2398,Z3339⟩,⟨Z784,Z1763,(R Z2645 u123 123),Z3735⟩,⟨Z1213,(R u70 Z1951 70),Z2839,(R Z3926 u114 114)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4042,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1422,(R (R Z2297 u41 41) u61 61),(R Z3210 u122 122)⟩,⟨⟨Z625,Z4128,Z625,Z625⟩,Z1584,Z2424,Z3436⟩,⟨(R (R Z973 u18 18) u19 19),Z1798,Z2661,Z3787⟩,⟨Z1312,(R u71 Z2002 71),Z2882,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3991,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1370 u123 123),Z2061,(R u121 Z2941 121)⟩,⟨⟨Z474,Z4065,Z474,Z474⟩,Z1510,Z2345,Z3291⟩,⟨⟨Z686,(R Z4151 u114 114),Z686,Z686⟩,Z1630,Z2469,Z3602⟩,⟨(R u70 Z1095 70),Z1852,(R Z2699 u114 114),Z3863⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4011,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1386,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z525,(R Z4084 u29 29),Z525,Z525⟩,Z1530,Z2379,Z3308⟩,⟨Z739,Z1693,(R (R (R Z2620 u19 19) u49 49) u59 59),Z3661⟩,⟨(R (R Z1184 u22 22) u23 23),(R u6 Z1920 6),(R (R Z2804 u114 114) u117 117),Z3901⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4029,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1410,Z2228,Z3187⟩,⟨⟨(R Z577 u108 108),Z4104,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1569,Z2410,Z3372⟩,⟨Z882,Z1774,Z2649,Z3759⟩,⟨(R u121 Z1252 121),(R u7 Z1967 7),Z2850,Z3936⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4047,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1457,Z2303,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z632 u69 69),Z4132,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1595,Z2430,Z3465⟩,⟨Z979,Z1820,Z2665,Z3803⟩,⟨(R Z1320 u122 122),Z2011,Z2886,Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3997,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R Z1374 u123 123),(R u121 (R u106 Z2096 106) 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z493,(R Z4070 u114 114),Z493,Z493⟩,Z1514,(R u106 Z2360 106),Z3295⟩,⟨⟨(R u7 Z703 7),Z4156,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1637,(R Z2484 u108 108),Z3618⟩,⟨(R u70 Z1102 70),Z1879,(R u53 Z2754 53),Z3874⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4015,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1390,(R (R Z2191 u41 41) u59 59),(R u121 Z3137 121)⟩,⟨⟨Z542,(R Z4089 u29 29),Z542,Z542⟩,Z1534,Z2386,Z3314⟩,⟨Z751,(R u106 Z1721 106),Z2626,Z3696⟩,⟨Z1194,(R u70 Z1938 70),(R u53 Z2809 53),Z3908⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4033,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1414,Z2232,Z3198⟩,⟨⟨Z584,Z4109,Z584,Z584⟩,Z1573,Z2414,Z3378⟩,⟨Z929,Z1780,Z2653,Z3763⟩,⟨(R Z1263 u81 81),(R u7 Z1974 7),(R Z2856 u117 117),Z3944⟩⟩,⟨⟨⟨Z417,Z4051,Z417,Z417⟩,(R Z1476 u85 85),Z2317,Z3240⟩,⟨⟨(R u6 Z648 6),Z4137,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1612 u64 64),Z2434,Z3512⟩,⟨Z985,Z1826,Z2679,Z3827⟩,⟨(R (R Z1345 u25 25) u59 59),Z2023,Z2892,Z3979⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2195390 ok2195390)
