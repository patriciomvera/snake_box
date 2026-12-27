import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2474025 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3260685) (lf 286725) (lf 286725)) (node (lf 11879686315) (lf 14630469649) (lf 11879686315) (lf 11879686315)) (lf 8412670172895966150788) (lf 123709622460577)) (node (node (lf 401425) (lf 3522875) (lf 401425) (lf 401425)) (node (lf 33538661720085) (lf 136351925076026) (lf 33538661720085) (lf 33538661720085)) (lf 6241787981) (lf 8121098281)) (node (node (lf 10805829787) (lf 3309923) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 745555) (lf 1957999)) (node (node (lf 1324114368627269666) (lf 1187845) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 35738222010417) (lf 68725987057741) (lf 1925339))) (node (node (node (lf 303109) (lf 3490073) (lf 303109) (lf 303109)) (node (lf 3154468903) (lf 98967321215016) (lf 3154468903) (lf 3154468903)) (lf 1035941177349128326) (lf 106993846205060452603936802)) (node (node (lf 117110136283283) (lf 3178821) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 126457259802696) (lf 105015777091751) (lf 105015777091751)) (lf 1695823) (lf 13355938164705535475786)) (node (node (lf 123708011454621) (lf 3441003) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 121510330671253) (lf 132507192090855)) (node (node (lf 26940786647049) (lf 14228168788) (lf 26940786647049) (lf 26940786647049)) (lf 106115557171377) (lf 123709890928845) (lf 16980353213))) (node (node (node (lf 237573) (lf 3162407) (lf 237573) (lf 237573)) (node (lf 16040583343) (lf 105565196386356) (lf 16040583343) (lf 16040583343)) (lf 972891882211819716) (lf 15369535652)) (node (node (lf 102815008792731) (lf 3440975) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 128657491050586) (lf 8120639529) (lf 8120639529)) (lf 13893198023) (lf 59930565189709)) (node (node (lf 11476967587) (lf 3359091) (lf 11476967587) (lf 11476967587)) (lf 139101174472861) (lf 136354476007636) (lf 7584194641)) (node (node (lf 792726454291169416) (lf 16912523388) (lf 792726454291169416) (lf 792726454291169416)) (lf 5033746499) (lf 6510338127) (lf 141304224555201))) (node (node (node (lf 647185) (lf 3457327) (lf 647185) (lf 647185)) (node (lf 132503030833321) (lf 15033876576) (lf 132503030833321) (lf 132503030833321)) (lf 113813212455107) (lf 8121016421)) (node (node (lf 4093911069) (lf 3359067) (lf 4093911069) (lf 4093911069)) (node (lf 34638710399027) (lf 131956831289446) (lf 34638710399027) (lf 34638710399027)) (lf 123709085573325) (lf 132507057873069)) (node (node (lf 99517413499043) (lf 3375485) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405487) (lf 12765570287405265141786) (lf 1153054011597390000)) (node (node (lf 102815948431523) (lf 16644104312) (lf 102815948431523) (lf 102815948431523)) (lf 97926090784102505085681668) (lf 1585320401457348640) (lf 3260675)))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1335429) (lf 1335429)) (node (lf 11879686309) (lf 15301640209) (lf 11879686309) (lf 11879686309)) (lf 5302198343) (lf 9445746397716005126304)) (node (node (lf 1450129) (lf 3211583) (lf 1450129) (lf 1450129)) (node (lf 11363446580124630417428) (lf 119859653066816) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315628109) (lf 13282196226605658472488)) (node (node (lf 14966579355) (lf 3424613) (lf 14966579355) (lf 14966579355)) (lf 68723839311931) (lf 51132995625029) (lf 62129856929839)) (node (node (lf 127005338443943) (lf 11275378728) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568160) (lf 105180088500219139439820828) (lf 2072701))) (node (node (node (lf 1351813) (lf 3244315) (lf 1351813) (lf 1351813)) (node (lf 7449468967) (lf 109962437656616) (lf 7449468967) (lf 7449468967)) (lf 5436416071) (lf 59930162520133)) (node (node (lf 954862087519248516) (lf 3162439) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 104465954168998) (lf 138551887888456) (lf 104465954168998) (lf 104465954168998)) (lf 7449747535) (lf 13355938164155175485482)) (node (node (lf 1008911880453062800) (lf 3244397) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 106115557187757) (lf 118761551593620) (lf 132507192058031)) (node (node (lf 89462576903014139050622984) (lf 15033475168) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115288670369) (lf 139103322218653) (lf 7449862207))) (node (node (node (lf 630813) (lf 3408169) (lf 630813) (lf 630813)) (node (lf 62126769446959) (lf 123157382692916) (lf 62126769446959) (lf 62126769446959)) (lf 972891882211819656) (lf 6913024039)) (node (node (lf 102815008776339) (lf 3260753) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288719529) (lf 125359358771296) (lf 106115288719529) (lf 106115288719529)) (lf 16040845519) (lf 68727060930661)) (node (node (lf 24741763391523) (lf 3506547) (lf 24741763391523) (lf 24741763391523)) (lf 9298023808194401697964) (lf 52233044189259) (lf 132507192107217)) (node (node (lf 1400875) (lf 12080701492) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 778331) (lf 141303419248833))) (node (node (node (lf 1433745) (lf 3309873) (lf 1433745) (lf 1433745)) (node (lf 8855234388183685070992) (lf 16107618416) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314784459) (lf 7584145481)) (node (node (lf 6241624093) (lf 3539291) (lf 6241624093) (lf 6241624093)) (node (lf 33539064487963) (lf 136355146301546) (lf 33539064487963) (lf 33539064487963)) (lf 132506252353743) (lf 139104396091621)) (node (node (lf 125905692598437) (lf 3473789) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309487) (lf 53332555817045) (lf 203416228479026)) (node (node (lf 1053944579064422562) (lf 12080021521) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 112713432342723) (lf 123710025212121) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 3326223) (lf 1597575) (lf 1597575)) (node (lf 15906218149) (lf 15704342545) (lf 15906218149) (lf 15906218149)) (lf 6912860231) (lf 7181475939)) (node (node (lf 1220629) (lf 3408193) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 128655746220096) (lf 103916265447573) (lf 103916265447573)) (lf 15906480331) (lf 61030211084363)) (node (node (lf 4362346525) (lf 3424615) (lf 4362346525) (lf 4362346525)) (lf 68723570860077) (lf 1531274456545771588) (lf 7449960551)) (node (node (lf 127005875364007) (lf 1491077) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421881) (lf 105181121531399715324264476) (lf 208915598639164))) (node (node (node (lf 1630343) (lf 3277089) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 125355600674856) (lf 11879702695) (lf 11879702695)) (lf 114912455614661) (lf 7315693605)) (node (node (lf 466977) (lf 3424585) (lf 466977) (lf 466977)) (node (lf 4362543157) (lf 126458065109076) (lf 4362543157) (lf 4362543157)) (lf 6375989319) (lf 131407411765419)) (node (node (lf 3422855203) (lf 3309935) (lf 3422855203) (lf 3422855203)) (lf 103916399665309) (lf 778311) (lf 1080995317645164718)) (node (node (lf 101716705222823) (lf 15436128358) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595480224) (lf 8265136760400524181660) (lf 210014103650366))) (node (node (node (lf 1417361) (lf 3162411) (lf 1417361) (lf 1417361)) (node (lf 62126769446953) (lf 131953475846196) (lf 62126769446953) (lf 62126769446953)) (lf 58829040083011) (lf 13208364209366475784230)) (node (node (lf 981886983952629915) (lf 3424597) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 136902151184565) (lf 136354475212896) (lf 136902151184565) (lf 136902151184565)) (lf 62127843434569) (lf 68726792429645)) (node (node (lf 29140078370853) (lf 3408249) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808193998979228) (lf 51133398212635) (lf 141303419347153)) (node (node (lf 58827831877675) (lf 13422878792) (lf 58827831877675) (lf 58827831877675)) (lf 1613893) (lf 123710025195679) (lf 1157563658807279808))) (node (node (node (lf 1695879) (lf 3424565) (lf 1695879) (lf 1695879)) (node (lf 3959840803) (lf 109963645616186) (lf 3959840803) (lf 3959840803)) (lf 1053962173398221003) (lf 6912811049)) (node (node (lf 14832345243) (lf 3342685) (lf 14832345243) (lf 14832345243)) (node (lf 34638576050203) (lf 138555109113976) (lf 34638576050203) (lf 34638576050203)) (lf 132506252353737) (lf 139104396091565)) (node (node (lf 8412490009117514285188) (lf 3383707) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 864796144299262110) (lf 51133398294605) (lf 17181909208)) (node (node (lf 4094009387) (lf 12482723857) (lf 4094009387) (lf 4094009387)) (lf 125907840311491) (lf 141302345490641) (lf 3547567)))) (node (node (node (node (lf 873787397950718084) (lf 3375385) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288719403) (lf 16643981329) (lf 3288719403) (lf 3288719403)) (lf 127007486189767) (lf 6913024067)) (node (node (lf 46732801187861) (lf 3522881) (lf 46732801187861) (lf 46732801187861)) (node (lf 103366442524820) (lf 116561655005256) (lf 103366442524820) (lf 103366442524820)) (lf 14832738501) (lf 59930564976683)) (node (node (lf 10625756967207516209168) (lf 3228009) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 68723839311925) (lf 1531274456545656852) (lf 7449960495)) (node (node (lf 1384489) (lf 12885991488) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 123709890977949) (lf 17249050861))) (node (node (node (lf 900799099506311300) (lf 3522851) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 136350717116456) (lf 12819226795) (lf 12819226795)) (lf 114912455614601) (lf 130307497435301)) (node (node (lf 50031738724379) (lf 3195211) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639541) (lf 138552693194836) (lf 8120639541) (lf 8120639541)) (lf 14027448523) (lf 68727060930667)) (node (node (lf 3422904355) (lf 3457393) (lf 3422904355) (lf 3422904355)) (lf 106115557138605) (lf 136903762026697) (lf 62129856946257)) (node (node (lf 101716168319113) (lf 16107217008) (lf 101716168319113) (lf 101716168319113)) (lf 4765294659) (lf 9298167940976408625308) (lf 141304224751841))) (node (node (node (lf 1679517) (lf 3309867) (lf 1679517) (lf 1679517)) (node (lf 106114751783081) (lf 12886392896) (lf 106114751783081) (lf 106114751783081)) (lf 58829979607107) (lf 130857387475110)) (node (node (lf 1946378261) (lf 3359063) (lf 1946378261) (lf 1946378261)) (node (lf 1116994424628740264) (lf 131956697071716) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 62128917192777) (lf 110016824881924623227781164)) (node (node (lf 88253503491431971867082756) (lf 3506553) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592303) (lf 12765570287955625001034) (lf 1153054011731837104)) (node (node (lf 10994520702001000833058) (lf 15301927012) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 122610177917086) (lf 3195139))) (node (node (node (lf 927837191354318982) (lf 3359035) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 31339638579237) (lf 125356808634426) (lf 31339638579237) (lf 31339638579237)) (lf 5167996997) (lf 8121000009)) (node (node (lf 12684861589) (lf 3440993) (lf 12684861589) (lf 12684861589)) (lf 11584834534455803985946) (lf 8855446076609906933904) (lf 9298240007368016167084)) (node (node (lf 1368103) (lf 3506559) (lf 1368103) (lf 1368103)) (lf 35738356260913) (lf 68725718605853) (lf 140754200232120)) (node (node (lf 7315267629) (lf 13422362641) (lf 7315267629) (lf 7315267629)) (lf 125908377215173) (lf 141302345474265) (lf 3326217))))) (node (node (node (node (node (lf 548899) (lf 3293453) (lf 548899) (lf 548899)) (node (lf 11611234469) (lf 14630920282) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 9445746397716005191888)) (node (node (lf 663569) (lf 3178813) (lf 663569) (lf 663569)) (node (lf 93089501971846011145191444) (lf 138550948364346) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7315529805) (lf 7583899689)) (node (node (lf 12819112095) (lf 3342691) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 680003) (lf 62129856929895)) (node (node (lf 100616656707747) (lf 1089553) (lf 100616656707747) (lf 100616656707747)) (lf 35738221944865) (lf 68725987057693) (lf 1925307))) (node (node (node (lf 565253) (lf 3522841) (lf 565253) (lf 565253)) (node (lf 4228243499) (lf 12215189544) (lf 4228243499) (lf 4228243499)) (lf 1646665) (lf 1876069)) (node (node (lf 117110136348821) (lf 3195205) (lf 117110136348821) (lf 117110136348821)) (node (lf 104465954168998) (lf 128656283091016) (lf 104465954168998) (lf 104465954168998)) (lf 5436465227) (lf 13355938164705535475754)) (node (node (lf 864779649745649808) (lf 3457387) (lf 864779649745649808) (lf 864779649745649808)) (lf 95507501207548606221221916) (lf 120960776315076) (lf 132507192090831)) (node (node (lf 3288670245) (lf 14630469637) (lf 3288670245) (lf 3288670245)) (lf 106115557171361) (lf 139103322218709) (lf 141304224653533))) (node (node (node (lf 368645) (lf 3211559) (lf 368645) (lf 368645)) (node (lf 1450033) (lf 109963242962996) (lf 1450033) (lf 1450033)) (lf 7969930299079227113608) (lf 129757741613220)) (node (node (lf 120407194837147) (lf 3457359) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288719541) (lf 131956025983066) (lf 106115288719541) (lf 106115288719541)) (lf 16040714443) (lf 59930565189677)) (node (node (lf 11476983971) (lf 3391859) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 136354006204616) (lf 7583965233)) (node (node (lf 828755251310133384) (lf 1105937) (lf 828755251310133384) (lf 828755251310133384)) (lf 6644359235) (lf 794719) (lf 141303956250849))) (node (node (node (lf 647215) (lf 3178801) (lf 647215) (lf 647215)) (node (lf 132504104607917) (lf 15302312036) (lf 132504104607917) (lf 132504104607917)) (lf 120410416455883) (lf 6913040457)) (node (node (lf 6241394717) (lf 3391835) (lf 6241394717) (lf 6241394717)) (node (lf 34638710399019) (lf 136354877866086) (lf 34638710399019) (lf 34638710399019)) (lf 132505178595533) (lf 139104127639781)) (node (node (lf 125905692565667) (lf 3391869) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405471) (lf 14967087323) (lf 811091)) (node (node (lf 837765199746654370) (lf 16912539772) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681079912863791333380) (lf 12986944728738600452128) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1597573) (lf 1597573)) (node (lf 12685025453) (lf 15302008932) (lf 12685025453) (lf 12685025453)) (lf 6912811079) (lf 9445746397715736690848)) (node (node (lf 1712273) (lf 3277119) (lf 1712273) (lf 1712273)) (node (lf 11363464594523139899412) (lf 123158187999296) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 100344827939109294114947140) (lf 13282196226605524254760)) (node (node (lf 14966841503) (lf 3457381) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 51132995624981) (lf 7584211047)) (node (node (lf 127005875314855) (lf 12080021509) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238779502624) (lf 105181121531399715726983196) (lf 68726792364093))) (node (node (node (lf 1613957) (lf 3277083) (lf 1613957) (lf 1613957)) (node (lf 7449600047) (lf 116559507521576) (lf 7449600047) (lf 7449600047)) (lf 5436416069) (lf 59930162520101)) (node (node (lf 270357) (lf 3211591) (lf 270357) (lf 270357)) (node (lf 12752183462) (lf 119860995244116) (lf 12752183462) (lf 12752183462)) (lf 5302214727) (lf 16040960235)) (node (node (lf 1335331) (lf 3309933) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 120960574849172) (lf 131407411994831)) (node (node (lf 97318121824421) (lf 15301640197) (lf 97318121824421) (lf 97318121824421)) (lf 7121298999747529801888) (lf 139103053717709) (lf 25636487262))) (node (node (node (lf 630829) (lf 3424553) (lf 630829) (lf 630829)) (node (lf 35737416605737) (lf 125356405981236) (lf 35737416605737) (lf 35737416605737)) (lf 972891882211803272) (lf 7449927751)) (node (node (lf 120407194820755) (lf 3342673) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184567) (lf 126458870415456) (lf 136902151184567) (lf 136902151184567)) (lf 8781650092566125297862) (lf 62129722662957)) (node (node (lf 29139809902627) (lf 3539315) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697948) (lf 52233044189211) (lf 132507192107185)) (node (node (lf 32438747504683) (lf 1491079) (lf 32438747504683) (lf 32438747504683)) (lf 13624713411) (lf 6376087631) (lf 1157563659344281824))) (node (node (node (lf 1695889) (lf 3162419) (lf 1695889) (lf 1695889)) (node (lf 8855301943827497320592) (lf 16644489336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410416439491) (lf 7584145449)) (node (node (lf 10805813403) (lf 3178845) (lf 10805813403) (lf 10805813403)) (node (lf 33539064422427) (lf 138554169589866) (lf 33539064422427) (lf 33539064422427)) (lf 123709085556937) (lf 132507057823949)) (node (node (lf 125906229469349) (lf 3506557) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309471) (lf 53332555817037) (lf 2039929)) (node (node (lf 1417261) (lf 12080783412) (lf 1417261) (lf 1417261)) (lf 117111478853827) (lf 141302345490653) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 3178773) (lf 1335443) (lf 1335443)) (node (lf 15906349229) (lf 15704662122) (lf 15906349229) (lf 15906349229)) (lf 12027736546106405347394) (lf 6778806339)) (node (node (lf 3557007381) (lf 3440961) (lf 3557007381) (lf 3557007381)) (node (lf 101716973625493) (lf 131954281152576) (lf 101716973625493) (lf 101716973625493)) (lf 14027432133) (lf 61030211084331)) (node (node (lf 6509830173) (lf 3457383) (lf 6509830173) (lf 6509830173)) (lf 68723570860061) (lf 1531274456545771540) (lf 61030076833871)) (node (node (lf 6715398561535624495238) (lf 12482723845) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421873) (lf 123709890978005) (lf 1711436585126035516))) (node (node (node (lf 4899282953) (lf 3391779) (lf 4899282953) (lf 4899282953)) (node (lf 12819243183) (lf 126455112319016) (lf 12819243183) (lf 12819243183)) (lf 119310502125765) (lf 6778560549)) (node (node (lf 3825475605) (lf 3457353) (lf 3825475605) (lf 3825475605)) (node (lf 66524816023605) (lf 128657088397396) (lf 66524816023605) (lf 66524816023605)) (lf 7449731143) (lf 1071986469458493610)) (node (node (lf 6644080675) (lf 3342703) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 188022797254726) (lf 1076488969238724782)) (node (node (lf 101716168335497) (lf 15704342533) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933327044768) (lf 9298167940976811344028) (lf 210014103650366))) (node (node (node (lf 1679505) (lf 3195179) (lf 1679505) (lf 1679505)) (node (lf 91882494582086001678942224) (lf 136351522422836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 58829979623499) (lf 131407143297191)) (node (node (lf 981886983818403986) (lf 3473749) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136901614280873) (lf 138553498501216) (lf 136901614280873) (lf 136901614280873)) (lf 62128917192783) (lf 68726792429613)) (node (node (lf 55528357437477) (lf 3424633) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 52232909905995) (lf 141303419347121)) (node (node (lf 58827026554915) (lf 14228185172) (lf 58827026554915) (lf 58827026554915)) (lf 46734143692867) (lf 123160269373646) (lf 1157561459784024256))) (node (node (node (lf 1433759) (lf 3473717) (lf 1433759) (lf 1433759)) (node (lf 1378133375302656034) (lf 116560715481146) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 1053962173398212802) (lf 8121098341)) (node (node (lf 10805813397) (lf 3318163) (lf 10805813397) (lf 10805813397)) (lf 32439015923739) (lf 8265082710607389065360) (lf 139104127590605)) (node (node (lf 8412526037914533249156) (lf 3408255) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 864796144030826654) (lf 68725718605909) (lf 17181909176)) (node (node (lf 7315234859) (lf 12483436602) (lf 7315234859) (lf 7315234859)) (lf 125908377182403) (lf 123710025113761) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 3408153) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 16644186232) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 6913024035)) (node (node (lf 10182981059645553156100) (lf 3547567) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101167217803412) (lf 119860189937736) (lf 101167217803412) (lf 101167217803412)) (lf 15906480325) (lf 61030076801099)) (node (node (lf 106113677910173) (lf 3309929) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311917) (lf 121510599237829) (lf 7449927759)) (node (node (lf 2751782949) (lf 13422362629) (lf 2751782949) (lf 2751782949)) (lf 106115691389089) (lf 121510733455565) (lf 17249050845))) (node (node (node (lf 237585) (lf 3195173) (lf 237585) (lf 237585)) (node (lf 16040452267) (lf 138549740404776) (lf 16040452267) (lf 16040452267)) (lf 119310502125705) (lf 15839568068)) (node (node (lf 155035032059931) (lf 3244363) (lf 155035032059931) (lf 155035032059931)) (node (lf 4362543145) (lf 123159932829786) (lf 4362543145) (lf 4362543145)) (lf 14027448519) (lf 62129722712141)) (node (node (lf 6644129827) (lf 3482023) (lf 6644129827) (lf 6644129827)) (lf 106115557138589) (lf 136904298930377) (lf 62129856946225)) (node (node (lf 101716705222793) (lf 16643981317) (lf 101716705222793) (lf 101716705222793)) (lf 5033730115) (lf 1826911) (lf 141304224751809))) (node (node (node (lf 1679533) (lf 3440941) (lf 1679533) (lf 1679533)) (node (lf 132503030849705) (lf 13423263816) (lf 132503030849705) (lf 132503030849705)) (lf 12175256455500821782594) (lf 15503769766)) (node (node (lf 4093878299) (lf 3408215) (lf 4093878299) (lf 4093878299)) (node (lf 1116998273120780456) (lf 136354743648356) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 101553310987325458780586000) (lf 132507057873125)) (node (node (lf 88255274378863047984037892) (lf 3539321) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341807) (lf 12765570287955625000986) (lf 1085498367919390896)) (node (node (lf 10994736874783114616866) (lf 15436144742) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 1843297) (lf 3219847))) (node (node (node (lf 1187857) (lf 3391803) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 126456320278586) (lf 31339638579221) (lf 31339638579221)) (lf 6241755211) (lf 8120999977)) (node (node (lf 14832345237) (lf 3490145) (lf 14832345237) (lf 14832345237)) (lf 11584825526706189451290) (lf 696403) (lf 8855504637150434525356)) (node (node (lf 56627600613411) (lf 3539327) (lf 56627600613411) (lf 56627600613411)) (lf 35738356260897) (lf 53332555767885) (lf 2072811)) (node (node (lf 7315234853) (lf 13422960712) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 123709890961569) (lf 3178765))))) (node (node (node (node (node (lf 141841429446660) (lf 3326221) (lf 141841429446660) (lf 141841429446660)) (node (lf 12684992683) (lf 15033171985) (lf 12684992683) (lf 12684992683)) (lf 43435608825923) (lf 8302034753247350751392)) (node (node (lf 1187977) (lf 3277117) (lf 1187977) (lf 1187977)) (node (lf 11363464596172608782372) (lf 109964048269376) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755205) (lf 8120770601)) (node (node (lf 14966595743) (lf 3375461) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 6107586627) (lf 7584211051)) (node (node (lf 127004935774371) (lf 1187973) (lf 127004935774371) (lf 127004935774371)) (lf 96716463925156082222497824) (lf 68725718556749) (lf 1794235))) (node (node (node (lf 1122437) (lf 3162395) (lf 1122437) (lf 1122437)) (node (lf 7449468971) (lf 102265856147496) (lf 7449468971) (lf 7449468971)) (lf 44535120453701) (lf 6778806341)) (node (node (lf 810733704834072708) (lf 3227973) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12752191671) (lf 131954818023496) (lf 12752191671) (lf 12752191671)) (lf 5436465223) (lf 13355938164705535279146)) (node (node (lf 1008894837821505680) (lf 3506539) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 95509714816837451367415836) (lf 990910679573102740) (lf 132507192090799)) (node (node (lf 2751766537) (lf 14630821978) (lf 2751766537) (lf 2751766537)) (lf 106115557105825) (lf 123709890928797) (lf 141304224653501))) (node (node (node (lf 630789) (lf 3227943) (lf 630789) (lf 630789)) (node (lf 26941189365801) (lf 116560312827956) (lf 26941189365801) (lf 26941189365801)) (lf 936859236700815496) (lf 1892455)) (node (node (lf 102814874558611) (lf 3178833) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107974313) (lf 136354072559706) (lf 101717107974313) (lf 101717107974313)) (lf 14966972615) (lf 68726792478797)) (node (node (lf 93469629776035) (lf 3424627) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971869) (lf 136354476007624) (lf 13577312605488510795824)) (node (node (lf 828759099802173576) (lf 1187975) (lf 828759099802173576) (lf 828759099802173576)) (lf 6644392003) (lf 6510338127) (lf 141303956250817))) (node (node (node (lf 148439304618000) (lf 3211569) (lf 148439304618000) (lf 148439304618000)) (node (lf 132504104607913) (lf 15436529766) (lf 132504104607913) (lf 132504104607913)) (lf 120410282221763) (lf 6913040425)) (node (node (lf 4093878293) (lf 3440987) (lf 4093878293) (lf 4093878293)) (node (lf 34638710399003) (lf 138553901154406) (lf 34638710399003) (lf 34638710399003)) (lf 123709085573321) (lf 130307900350669)) (node (node (lf 125906229436579) (lf 3416479) (lf 125906229436579) (lf 125906229436579)) (lf 106115691372719) (lf 999920078253801626) (lf 811059)) (node (node (lf 1053937981860438178) (lf 11274616849) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926681115941660810297348) (lf 1585320401457250336) (lf 3326211)))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 1204359) (lf 1204359)) (node (lf 15906250925) (lf 15435874321) (lf 15906250925) (lf 15906250925)) (lf 5302181955) (lf 9445746396616225063072)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 11363464596172608667668) (lf 125357211287616) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432139) (lf 1925227)) (node (node (lf 999903581619609754) (lf 3506533) (lf 999903581619609754) (lf 999903581619609754)) (lf 33539064504349) (lf 46734814781461) (lf 7584211023)) (node (node (lf 127005338427555) (lf 12080685108) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238511067168) (lf 105181121531399715726917660) (lf 208915598770268))) (node (node (node (lf 1122439) (lf 3178785) (lf 1122439) (lf 1122439)) (node (lf 91277957943850287122169894) (lf 119858042454056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 4899512329) (lf 55531981545509)) (node (node (lf 466965) (lf 3227975) (lf 466965) (lf 466965)) (node (lf 1515577) (lf 123159530176596) (lf 1515577) (lf 1515577)) (lf 6375989323) (lf 15906726091)) (node (node (lf 2617548835) (lf 3342701) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 990910679573102740) (lf 131407411994799)) (node (node (lf 101716168335525) (lf 15301910628) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545776) (lf 139103053717661) (lf 25636487230))) (node (node (node (lf 9887797121271134814212) (lf 3457321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 62125695672361) (lf 126455917625396) (lf 62125695672361) (lf 62125695672361)) (lf 1663051) (lf 7449927719)) (node (node (lf 837756402579759250) (lf 3375445) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614297257) (lf 128657893703776) (lf 136901614297257) (lf 136901614297257)) (lf 1712209) (lf 68727060930637)) (node (node (lf 29140078338083) (lf 3252619) (lf 29140078338083) (lf 29140078338083)) (lf 9298023808194401632412) (lf 51133398278219) (lf 141303419363505)) (node (node (lf 32438613270563) (lf 12483354682) (lf 32438613270563) (lf 32438613270563)) (lf 13624729795) (lf 778319) (lf 1157563659344281792))) (node (node (node (lf 1302663) (lf 3375413) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 16912924796) (lf 3959857203) (lf 3959857203)) (lf 981897982156300482) (lf 8121016393)) (node (node (lf 10537361557) (lf 3195229) (lf 10537361557) (lf 10537361557)) (node (lf 34638576115755) (lf 136355548954736) (lf 34638576115755) (lf 34638576115755)) (lf 132505178579145) (lf 132507057823917)) (node (node (lf 125906229502117) (lf 3539325) (lf 125906229502117) (lf 125906229502117)) (lf 864796144299327662) (lf 68725987057755) (lf 25233924152)) (node (node (lf 3288703019) (lf 1490961) (lf 3288703019) (lf 3288703019)) (lf 125907571876035) (lf 141302345490649) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3227925) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 16107044881) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113812943986883) (lf 6778806307)) (node (node (lf 5704491029) (lf 3473729) (lf 5704491029) (lf 5704491029)) (node (lf 103915996881045) (lf 136352327729216) (lf 103915996881045) (lf 103915996881045)) (lf 14832771277) (lf 59930565173323)) (node (node (lf 53330676293661) (lf 3178857) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977645) (lf 1531270608053633044) (lf 61030076833839)) (node (node (lf 8486285992611741450374) (lf 12483338298) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421857) (lf 123709890977997) (lf 1711436585126035516))) (node (node (node (lf 9740205152083120300036) (lf 3424547) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16040468655) (lf 128654135607336) (lf 16040468655) (lf 16040468655)) (lf 110514274869385) (lf 59930162274341)) (node (node (lf 1261038684136964104) (lf 3539273) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 3825639465) (lf 131955623329876) (lf 3825639465) (lf 3825639465)) (lf 7449862223) (lf 1941613)) (node (node (lf 2886000675) (lf 3375473) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 123709622493385) (lf 1974385)) (node (node (lf 101716705222821) (lf 15704563818) (lf 101716705222821) (lf 101716705222821)) (lf 9445602263833815416992) (lf 9298167940976811278492) (lf 210014103650366))) (node (node (node (lf 1417349) (lf 3244331) (lf 1417349) (lf 1417349)) (node (lf 91882494649641645491191824) (lf 138550545711156) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 50033081278531) (lf 15973802182)) (node (node (lf 1286173) (lf 3490133) (lf 1286173) (lf 1286173)) (node (lf 136902151184553) (lf 126459138850916) (lf 136902151184553) (lf 136902151184553)) (lf 53331750395977) (lf 110016824881924623630630956)) (node (node (lf 55528894308389) (lf 3449251) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244527) (lf 52232909905947) (lf 132507057660081)) (node (node (lf 58827831894059) (lf 14630838362) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 123160269373598) (lf 3162371))) (node (node (node (lf 1695903) (lf 3506485) (lf 1695903) (lf 1695903)) (node (lf 1482805) (lf 119859250413626) (lf 1482805) (lf 1482805)) (lf 1679437) (lf 7584129097)) (node (node (lf 12684894365) (lf 3375457) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 8855378520966094717072) (lf 139104127590573)) (node (node (lf 8412526040113556504708) (lf 3441023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 860289795624386718) (lf 51133398294557) (lf 140754200232120)) (node (node (lf 3288703013) (lf 12885426193) (lf 3288703013) (lf 3288703013)) (lf 117111747322053) (lf 141302345490593) (lf 3178761)))) (node (node (node (node (lf 73733) (lf 3424537) (lf 73733) (lf 73733)) (node (lf 4228259887) (lf 16912449553) (lf 4228259887) (lf 4228259887)) (lf 927851487757353094) (lf 7181459523)) (node (node (lf 99516339626131) (lf 3391811) (lf 99516339626131) (lf 99516339626131)) (node (lf 103366241058964) (lf 123158724870216) (lf 103366241058964) (lf 103366241058964)) (lf 15906611405) (lf 61030076801067)) (node (node (lf 123705863954589) (lf 3359083) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311901) (lf 121510599237781) (lf 7449927727)) (node (node (lf 3288670247) (lf 13422862408) (lf 3288670247) (lf 3288670247)) (lf 106115691323553) (lf 139103053766869) (lf 17249050813))) (node (node (node (lf 368657) (lf 3227941) (lf 368657) (lf 368657)) (node (lf 12819226791) (lf 12215287860) (lf 12819226791) (lf 12819226791)) (lf 119311039013061) (lf 15839568036)) (node (node (lf 155037179543579) (lf 3342667) (lf 155037179543579) (lf 155037179543579)) (node (lf 66524816023593) (lf 125358956118106) (lf 66524816023593) (lf 66524816023593)) (lf 14966989007) (lf 62129722712109)) (node (node (lf 87650737709102135901454371) (lf 3506545) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472885) (lf 1117015867454554312) (lf 7584211025)) (node (node (lf 6789194545579406164104) (lf 16644087928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570601027) (lf 6510338139) (lf 141304224686305))) (node (node (node (lf 918828892453732484) (lf 3457325) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 132504104607919) (lf 14228570196) (lf 132504104607919) (lf 132504104607919)) (lf 12175328513094859710530) (lf 130857387475110)) (node (node (lf 6241361947) (lf 3424599) (lf 6241361947) (lf 6241361947)) (node (lf 1116998273120764072) (lf 138553766936676) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 101553901283135817486237712) (lf 139104396091627)) (node (node (lf 99517145063587) (lf 3187075) (lf 99517145063587) (lf 99517145063587)) (lf 1432179870104240174) (lf 12765570287955624935450) (lf 9445818464107209818288)) (node (node (lf 10994736881380184383522) (lf 15704580202) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 55531042054213) (lf 53332690051105) (lf 3227907))) (node (node (node (lf 139273) (lf 3440955) (lf 139273) (lf 139273)) (node (lf 33538661834789) (lf 128655343566906) (lf 33538661834789) (lf 33538661834789)) (lf 7315497035) (lf 6778593321)) (node (node (lf 14832607389) (lf 3514795) (lf 14832607389) (lf 14832607389)) (lf 11584834533905444192282) (lf 6107603027) (lf 9298240007368015970476)) (node (node (lf 1324083581899038754) (lf 1105925) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738356228129) (lf 68725987057749) (lf 2072795)) (node (node (lf 7315365933) (lf 14227767313) (lf 7315365933) (lf 7315365933)) (lf 7822338331541218279556) (lf 141302345474257) (lf 3195149))))) (node (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (node (lf 15906218155) (lf 15033573472) (lf 15906218155) (lf 15906218155)) (lf 4899528771) (lf 9445746397716005191840)) (node (node (lf 1319057) (lf 3162431) (lf 1319057) (lf 1319057)) (node (lf 11363464596172608782356) (lf 116561118134336) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497029) (lf 13282196226605658701896)) (node (node (lf 12819095707) (lf 3391845) (lf 12819095707) (lf 12819095707)) (lf 35738222026781) (lf 1744981) (lf 62129856929871)) (node (node (lf 100617059377319) (lf 11274616837) (lf 100617059377319) (lf 100617059377319)) (lf 11806208975238779568176) (lf 68725718556701) (lf 138554170359994))) (node (node (node (lf 1220741) (lf 3195163) (lf 1220741) (lf 1220741)) (node (lf 4228243495) (lf 105564391079976) (lf 4228243495) (lf 4228243495)) (lf 4899528773) (lf 6778806309)) (node (node (lf 954848892909928580) (lf 3342661) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12349530278) (lf 136352864600136) (lf 12349530278) (lf 12349530278)) (lf 6376005711) (lf 13355929156955920744490)) (node (node (lf 1008911880453079184) (lf 3195245) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 106115557187765) (lf 120960776315028) (lf 132507192058063)) (node (node (lf 3288670217) (lf 15033171973) (lf 3288670217) (lf 3288670217)) (lf 141300197728433) (lf 139103322218701) (lf 1153060608667254972))) (node (node (node (lf 368669) (lf 3309863) (lf 368669) (lf 368669)) (node (lf 35737416622121) (lf 119858847760436) (lf 35737416622121) (lf 35737416622121)) (lf 972888033719779464) (lf 6913024071)) (node (node (lf 120407060603027) (lf 3211601) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614297269) (lf 138553095848026) (lf 136901614297269) (lf 136901614297269)) (lf 16040714439) (lf 68726792478765)) (node (node (lf 1351717) (lf 3473779) (lf 1351717) (lf 1351717)) (lf 7084401006900703232156) (lf 1794139) (lf 141303419363565)) (node (node (lf 828759099802157192) (lf 11275395112) (lf 828759099802157192) (lf 828759099802157192)) (lf 97322144410151951708749891) (lf 6376087631) (lf 141303956119745))) (node (node (node (lf 1302673) (lf 3244337) (lf 1302673) (lf 1302673)) (node (lf 7084346957107568115856) (lf 15704965226) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129206375243971) (lf 8121098343)) (node (node (lf 6241361941) (lf 3490139) (lf 6241361941) (lf 6241361941)) (node (lf 33539064487979) (lf 131957099724906) (lf 33539064487979) (lf 33539064487979)) (lf 132505178595529) (lf 130307900350637)) (node (node (lf 99517413531813) (lf 3441021) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372703) (lf 1810525) (lf 679987)) (node (node (lf 1053944579064430763) (lf 11275477032) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926681115943859833552900) (lf 1585320401323032608) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 1335431) (lf 1335431)) (node (lf 12684992677) (lf 15436226662) (lf 12684992677) (lf 12684992677)) (lf 6912794691) (lf 6913040483)) (node (node (lf 10335977619) (lf 3375425) (lf 10335977619) (lf 10335977619)) (node (lf 103916265447589) (lf 126456722931776) (lf 103916265447589) (lf 103916265447589)) (lf 13758980293) (lf 61030211084387)) (node (node (lf 1318945) (lf 3408231) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 51132995510293) (lf 7584210991)) (node (node (lf 127005875298467) (lf 1490949) (lf 127005875298467) (lf 127005875298467)) (lf 11806208974138999439392) (lf 105181121517887267174711324) (lf 208915598770236))) (node (node (node (lf 1368199) (lf 3211553) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 123156577386536) (lf 11879702699) (lf 11879702699)) (lf 12101424440460528091144) (lf 7315693637)) (node (node (lf 270345) (lf 3342663) (lf 270345) (lf 270345)) (node (lf 35737953542185) (lf 125358553464916) (lf 35737953542185) (lf 35737953542185)) (lf 7449731147) (lf 15906726059)) (node (node (lf 2885984291) (lf 3285391) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 778323) (lf 1080995317913600174)) (node (node (lf 92919941079177) (lf 15435874309) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545760) (lf 9298167940976811344076) (lf 25636356158))) (node (node (node (lf 1286289) (lf 3506473) (lf 1286289) (lf 1286289)) (node (lf 62126769446957) (lf 128654940913716) (lf 62126769446957) (lf 62126769446957)) (lf 50032947060803) (lf 61029808365639)) (node (node (lf 981871590655615122) (lf 3391829) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288703145) (lf 131956428636256) (lf 106115288703145) (lf 106115288703145)) (lf 53331750412361) (lf 68727060930605)) (node (node (lf 55528894275619) (lf 3375481) (lf 55528894275619) (lf 55528894275619)) (lf 9298010295745849426076) (lf 51133398278171) (lf 132507191877809)) (node (node (lf 58826892337187) (lf 12886007872) (lf 58826892337187) (lf 58826892337187)) (lf 111063963566275) (lf 123710025195727) (lf 1157563659344150720))) (node (node (node (lf 1433735) (lf 3391797) (lf 1433735) (lf 1433735)) (node (lf 3557187619) (lf 105565599039546) (lf 3557187619) (lf 3557187619)) (lf 1053955576194228418) (lf 8121016361)) (node (node (lf 12684861595) (lf 3277149) (lf 12684861595) (lf 12684861595)) (node (lf 34638576115739) (lf 138554572243056) (lf 34638576115739) (lf 34638576115739)) (lf 132506252353741) (lf 139104396091597)) (node (node (lf 6641602578041397330052) (lf 3359103) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 864796144299327646) (lf 53332555816989) (lf 141303956054201)) (node (node (lf 3020251173) (lf 1491089) (lf 3020251173) (lf 3020251173)) (lf 117111747289283) (lf 123710025179297) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3277077) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 16107315312) (lf 1433647) (lf 1433647)) (lf 127007083520195) (lf 7181492323)) (node (node (lf 5704687637) (lf 3506497) (lf 5704687637) (lf 5704687637)) (node (lf 103366442524836) (lf 138551351017536) (lf 103366442524836) (lf 103366442524836)) (lf 15906513101) (lf 59930565173291)) (node (node (lf 6510092321) (lf 3211625) (lf 6510092321) (lf 6510092321)) (lf 35738221977629) (lf 12544200348022960848916) (lf 7449960527)) (node (node (lf 8486322024707295297670) (lf 12885426181) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744829) (lf 139103322218715) (lf 1711436585126035516))) (node (node (node (lf 756683911430455428) (lf 3457315) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11745452199) (lf 131952670539816) (lf 11745452199) (lf 11745452199)) (lf 119311039013063) (lf 13134568224772871192612)) (node (node (lf 1269787) (lf 3162443) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 136353669906516) (lf 66524279119913) (lf 66524279119913)) (lf 100949364644900102929465414) (lf 62129722712165)) (node (node (lf 3422871587) (lf 3441009) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 136904298930389) (lf 7584211053)) (node (node (lf 97318121808009) (lf 16107044869) (lf 97318121808009) (lf 97318121808009)) (lf 1597507) (lf 9298154428528259072156) (lf 141304224751857))) (node (node (node (lf 1417373) (lf 3260715) (lf 1417373) (lf 1417373)) (node (lf 97318524526761) (lf 12483739706) (lf 97318524526761) (lf 97318524526761)) (lf 58829979639883) (lf 15973802150)) (node (node (lf 2214830107) (lf 3539285) (lf 2214830107) (lf 2214830107)) (node (lf 864792845495992488) (lf 128658162139236) (lf 864792845495992488) (lf 864792845495992488)) (lf 62128917192781) (lf 110016382146554406048989228)) (node (node (lf 55528894341157) (lf 3473785) (lf 55528894341157) (lf 55528894341157)) (lf 4362592315) (lf 50033349713947) (lf 1153054011731837136)) (node (node (lf 58827831861283) (lf 15033491552) (lf 58827831861283) (lf 58827831861283)) (lf 55530505150531) (lf 123160269275294) (lf 3187075))) (node (node (node (lf 1695919) (lf 3522869) (lf 1695919) (lf 1695919)) (node (lf 33538930286643) (lf 123157785346106) (lf 33538930286643) (lf 33538930286643)) (lf 5436448843) (lf 7584129065)) (node (node (lf 14832378013) (lf 3408225) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051482) (lf 8855446076609906966672) (lf 9298240007368016167116)) (node (node (lf 8412526040113757855876) (lf 3473791) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1581121) (lf 68725718605901) (lf 16711876792)) (node (node (lf 4094042157) (lf 12886089792) (lf 4094042157) (lf 4094042157)) (lf 125907840344261) (lf 123709890961617) (lf 3227913)))) (node (node (node (node (lf 172037) (lf 3473689) (lf 172037) (lf 172037)) (node (lf 7449485359) (lf 16912621692) (lf 7449485359) (lf 7449485359)) (lf 1035941177416278150) (lf 7181459491)) (node (node (lf 117108525670547) (lf 3424579) (lf 117108525670547) (lf 117108525670547)) (node (lf 846777897163456660) (lf 125357748158536) (lf 846777897163456660) (lf 846777897163456660)) (lf 8707854109071898132676) (lf 58830516477995)) (node (node (lf 123708011454623) (lf 3391851) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810925) (lf 119311307415701) (lf 110620845065368920025317422)) (node (node (lf 3825541159) (lf 14227767301) (lf 3825541159) (lf 3825541159)) (lf 141300197744817) (lf 121510733455517) (lf 16980484285))) (node (node (node (lf 630801) (lf 3309861) (lf 630801) (lf 630801)) (node (lf 16040452263) (lf 102266661453876) (lf 16040452263) (lf 16040452263)) (lf 119310502109321) (lf 129757741613220)) (node (node (lf 87421711769747) (lf 3457357) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120705081) (lf 126458467762266) (lf 8120705081) (lf 8120705081)) (lf 16040730831) (lf 68726792478821)) (node (node (lf 11208532131) (lf 3539313) (lf 11208532131) (lf 11208532131)) (lf 139101174472877) (lf 123159866671304) (lf 62129856716849)) (node (node (lf 828759099802173604) (lf 16912449541) (lf 828759099802173604) (lf 828759099802173604)) (lf 6644342851) (lf 6510338139) (lf 141304224686273))) (node (node (node (lf 385041) (lf 3522861) (lf 385041) (lf 385041)) (node (lf 106114751766697) (lf 14631223386) (lf 106114751766697) (lf 106114751766697)) (lf 12175328519692063703115) (lf 7584145509)) (node (node (lf 2214830101) (lf 3490135) (lf 2214830101) (lf 2214830101)) (node (lf 1531963) (lf 128658296356966) (lf 1531963) (lf 1531963)) (lf 114912858317001) (lf 132507057873101)) (node (node (lf 125905424130211) (lf 3219847) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405495) (lf 12765561280206010400794) (lf 1153054011731607728)) (node (node (lf 10994736881380318601250) (lf 16107233392) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 55531042086981) (lf 1585320401457348688) (lf 3252619))) (node (node (node (lf 270353) (lf 3506491) (lf 270353) (lf 270353)) (node (lf 29140480991253) (lf 131953878499386) (lf 29140480991253) (lf 29140480991253)) (lf 5436448837) (lf 8121098313)) (node (node (lf 8117414157133615939732) (lf 3539297) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 5704933443) (lf 9298226494919463764140)) (node (node (lf 1324114368224616482) (lf 139269) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 35738356162593) (lf 53332555767837) (lf 2072763)) (node (node (lf 90673421238059478307651620) (lf 14228267092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8412634141899923931268) (lf 123709890896033) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p2474025 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x5fe4c7817f016210a41bf837b17892fa61668bd78352261a5e2c3530042007c00e8bc50eda26ec5e7898b051a21bc3f488490352261c5e8c2cd05492f161a98021003e00744a889570fd21fb4437884d051a06a45e2898a979b0a54321442997ae045c4d3898f0162008400f8bcd13762f444df842917b6262c5f3831905192f9e43a87ef11aa2f8c4cf89358a6e1dc2214c9a7008a01044bf87c3136e2f7c4c582c717c20c241c1899301762dcc3c28783104a12844d189b30fae14042e487050d7223143d7896f12ea1fcc3f5893511ba1d14299842909b52f7e010801f06320a34436886f17be21c25f0c7c3136e2f845f1899f17cb14dc3bb4be38046007c5e94be1919a233c4688bdf8fe61fa43f5896f1122259c3d683870e761e3a5e8c021003e2f445ee898b05122f561368bd497bb1ee45edc2c70ee52f660b5863c97af02c44c78117134e0114020897f0046008400f8bcd13762f3c4c58bd7137e0c64146886d10de21c443a87f30fd21fac3f7896f1122259c46a87ad0f5e0e1c3c8852f0b9a172410f851500ca1624403895d11d52f5e5e7898b0042007c5e8828d06062f563bf899297a713ec28a4bd190ea1fbc46a886d0fe625bc3dc8023003e1ebc3b8852f0a6e14544cf4bcf858e0a925e6c117016201140208023003e1db44a789510fe61fa44b788cf12c61ebc29785c90a2a268c05e88250fae1e143be88eb132626fc2c48bcb86121e425e4c7ed10992f1e3b4886d12e225025e2cbb1130d0fbe1f7852297871bd402e4bc185aa1dca5dfc57d0a312ef60a081e497772ddc4d54bb98f222ede4a88bb592ca258a5d9c7e912c61e425d8c2c505492ebe3e3877097572e044364b798e362eaa5b7c023003e2d525adc7c30f5a1c2c4db484385a21dca420c5bf0f5d193616182a48c9325fc3b6894f0fe625bc3d787ad096a2eaa141c265076905fe058828302fe263c4c38179008200041a9822702fa210c3ed882701760bbc17282a9059a26ec0108ba513160a142e3c86f0fd208a64a8876c82ff0a0c4c7898702f22ebc0588283131e261c0bf8179008225fc5d2898b04da264c05d8b79104e12843ed88090eda01944a782290fe625bc3d6417f81620a0c4c7898702f201044bf8021003e00045d2898b051221b43f9887911b225044b7864902fe26bc42088430fae1f6c4168827017602f42808b5b0b8e16f40c0811904420c0c17a46498c9219345b74baf93762eb616682a697571c7403248778fe221da5d4c26503892e9e19f805c974b0b141534ba38fde23525d0c7bb0ee92e7e28a890b1276234a5cec51517370a245ccc8d5172f23f443a4b9592ca233a5c9c2d30eed2e464a78b8192e225ba5bbc16b052d2dae2b68790850705e40588283131e2dac4dd8b77094205e45a8898b008225fc010801f1702264c05d8827054e0aac3ed82cb06a620244cb806504521eb44b787f310da0a3418c8b8f8efe26fa5c0cb5113162e04136886d0fe621e45c8899706062e3a5c8c2cb054d2dde5a8898b16ee2de44cb899306062e04136886d0fe621e45c7c2f5171b0d4c1554b6b82f219bc4d786570e022dac0c0822717171eb45c4c96f0fe62e1e4a7876c830325fc00080650302202c422c94d10892dae33789af0d0226dc4c781790cae1a144cd865b08322de44c9898112fa1ca403c810f016e01044bf800100c617340c0884110861f5c3ed882d104e02f42a3850116d60d4c1ab810d0232176c2e94b858f762e0e165877297032d444c58b7f8042007c136828896fb0bd45bdc7f310f12de65b982aa96ef26044be82cb05520d9c1b2807896eb1e144d14b73930225f41b5836900f12dc616182a6969b14cc25987aa8fbf0b2c3ba42f387f2112a141c1790162008400f8221169a0bc417982eb0fbe263c324864d0cde26ec5a8898b050621b43f9894112de2dbe3da852f0ed12db629c87708fbf08845a682f102f201044bf8001135e060442188450fb61f7c413880b017a01942e3850116d7195c32d870108062da629987b516cf23744aa897496cb0b445b1c7c50ee52d8640588ad929a22b25afc5010b8e10442994b5d85862d4a5adc5330806196a5acc94f16af1fcc4b787ae96ab13f428a4b2d965a21ba5a9c33d07692d4616382a6969f1f0c3b84b4d8086010400080bb03b220ac4978856969709b4187828496931b34367804c968f08640ec4b45877611e422d83e3116e25744504b438c8218f424d86ed00b92d06320863d09360ff2598c4c716612cfe30886b70d452cf60c2865a9677090439380789673184435f86a0966f184435f8b0f0d422cd64b08b3392e22472598c24100f12cbe30886a8965b25944a84b2b812e2922489c93b12252c2e5858004965302442894b278fda242a592c3dd0a212c8e58f88d8962b053c58a47d98fb20012590c7e9119e144a58fc7f311992c7604b8286962b00140ab8b149637202458cc04d0fb61ff23eac7d70faa001258bc005162b01343ea895d0ff52c4e00288c512ba1f52588c6c9161f0c643c74b0d88d60f3a585c0650fb2257c4044b0990120192583c7eb12cd2c160c5865a9607057414d4b01857e1db257fc16b0c812bf6526866714a12bee558866715692bd657a8af995b62b8c32f8aec95eb2bd456a8af78cce2b6257ac6610ce62b82579c027011a03b4066806700b9) (ReplayFast.packedGroup 6 0x1edc4db8c2d0cd225bc4cd87f30a7223340ee4b7586a626044be801b16ea264c18487e3133e14e401c899b17be2f863f9896f18592f7e447838b0486198c0e3816b13552dd61a985c3185a25bc3f988f50bc215b45ba4825855a1dda1c0c4fb173906064c7800103021dc41c08b83132d0e06010801f0702045c4d38537133e2f6c4c58be311aa1fbc43a837f851a0c641bf438197b6262c6108be906ff0c0c4124181931e008400e8181134e1f1c3dc87c3132e26fc4db838106fe262c5e78b51058e30f41a981790a6e267c5f08be306020e0c46782970fd221240d48bef130d0dfe010801f003a0c641468bdf10de0d4c1bf87e910920a9415582cd02f22f5a1c0c7b9137e1f1c4cb801f003a02d440d87e9119e2fa44c5838118792fa618c8c208303263c0c0876f1892045c4cb87bb186626fc4c98be9131619341a98c2d12de1fcc43688cd17e5312600e801f016a20643f9896f188f0a941bcc353185906064c78181022e0de25f4c02104da0c3c5a5886d0fe621e417b881f86a60a920c0c98f03020de64cb82cb0eed060600e801f016a207c3f6884d103a1fac47c88190fe625bc4c78021187a262c6108319137e1edc4db85c30f5e17943d5835306b20de4269870b054a06045f44c4586a62f3a621c8cf12ca23da620c7670a2930fe38d87aa987b0b1c3bb4c398dd601725bcc6db0eb5212e4aa884a82ff2dcc3c8400182fe263c0008b79137530ae0bc82aa971f0fe431d4b7996f2265c6158b8f055a0b0415c89871872262a61dc6ef0de203cc02e4c39930225f43268ba506ca0d9c0c58079177626ba61bc6ef0ec12eee4c0801b0cda199c3308bbb133626dc4d5833906760e4c273805d186b1bac3b04c2f8242301e3778c0698572e3c15682c10572261c4c58c178c9a2e941cb818b177626ba5c7c01f003a215a5bcc01f003a0afc42bc0b510421fbc4ac876c800305fc4c7800106a62f3c4c588571676265a5b9cb0710e1215e1588c2105ca0c64412cb8f13251f8e2be8c1717c5011658388d0800305fc4c78c2b0002010e1568772800330ac1568001132e1f1c3dd87c5134e26fc4db85c30f5e25bc3f988f50bca178426c857d13362fc44cf400198560ac415d898b130e2d445e7818b135e00043d78b5b0b86269a000c18b135e05e44c582ad12de1fcc44788f5000201141c58043137e1ee43db89a7136e170c3a185e4808725bc3f988cd031626bc0bc804317260e0629b81dd97c6267a021c9750fd6244446e896f0fe623d402089a70b8617845c9857d0ada267c05e8539104e266c3ed840b1012010a022c30106120a5c4df816b0f6e26ac32f89b6800325d43f5891111ba25bc3f988f5111e0114020897f132602ec5b98825104e20ac25087d70fb61f8c44188c51012215c032871d00020e2c12489b70f86269c2e185e509ba102c021c5330ec62de2000c9770fda21844b787f3120a262c15680430082008c010800106020e041928297045a05ac0ee89ab0c2e1afc31b4c2b803a007c05a88190fe625bc40e87eb112630bc5ed898b1842206c3f4886f004230ac4cb82cb1866264c174828898670d7c1524c318316195a615c01d003e02d440c87f312de20743f58893185530be61589970f8e269c616c5c30f5d30ae1c6804112fe1ebc3d685cd0b92087c4444bbb8cc22eea614c18b1749309e2f08c258f56308e5c088f49843008400f801d016a0a3460fcc0b1035307611e8078983723442f38c198fd623e260bc8d50f221fbc4b54b1f963e25ba60ac2c70ee9304e6058890982317142f28c0f89521eaa606c2d10ee9302e4b2886e981325944834c078de20172602c8fd10412de64bf8b790ca1300e1fc864098031c443284bff87ea148a5fec7eb12a52fee4318bf992ba20925fbc95312aa224a5fac7af096a1eb2444c065017a2024214c95f104d05fe058817f132e263c0878429134e22241a985c317aa26ec1658b85137e1ebc4b787f310da23343b98bf385960d7c4c987c5072e26dc0108b4b17c6262c4cf8b51052e2fbc4c3868313362fc629c877697df062c0b589af0cbe26aa5f6cb5710d92f9e3dd877297ab170c5f54bc587e611841e74889932e263c44489bb16770b2c1524889931e265c4d38b3b0eda253c3f9896f00822f1405d88270fb622242e187af0f5608ac1ae4bc5978a26fa59dcb3b0c8e262c5ea8021003e171c1444b3b808225fc010801f0f7e1db44db894f12a2170c3f987e912de21bc3d787ab04561c3403288090c9a1f6c4c5882705120a3417080ba8853265c4c7810f008225fc2ed8119105a20bc3eb87db100e209447680bb017a10a42e48bed13761f1c59d89bf00422f9c5ed8b4b13152cee3e38021003e2cec4c5826d17ce0a225f6c35317d72d643b64b3b8f8226044be836506ce01e400d833d05860ed414b82a7041204fc0d5817104d2065437484e916761d5a214c997131e008400f842913760b2c3e38bcf075e262c1808be7051910a621489bf132e263c5e2c0210c9a262c2e38b4a8b231c343d544298a02176c4cb898f008a01044bf8021003e1e243e08647131609b4214828910da21d43f987ef11b2238446a8be30b2217241ad85590a6612ac0324647867a0b0c1d744298a021724010801f0c9a262c136828910da1fcc46c894112de14cc3b487b50806191c3808655135d)) (q (ReplayFast.packedGroup 6 0x27dc50382bf0eda253c3f9896f19f31dfc3be89f3140633de1ab884099e332245094cd189f6144a65dccbb14360c0404881a119a227ac15c8ce98b8e0a32668c29505220224042867b038e279a65dc301142632ec67486b50d6e3342674c0910342284c3088ce9173e281a44cc97b07121fc63f8889899db2d444f74ce9860232ec0d08a130c220224042804f130a33b43db876f0f7633a450b89f712de045c2e187f311ea24142f28637085619dc4fd89e70a72071c14a80a899db0684676896f0fe621b43b9830101220ab4148828d13d533b6045808919da285c670875e99db013c4c2867513f614e405482910ee533a63db8ceb142d32ee04881a114261844311808b0112014c0288a1f0dfe1afc5cf8a07197627fc29c89fb19aa25843f9896f0cea285c3ad8ce18e0232c265dc4fb0afa33d42894b9f8a7614dc4fd89ff09f60f741c2cb9f0c6d06865098623011602240298051028e32ec3f4881b112225cc6708a1b19da27dc6788ce913ce05544f5838505360a5c048830106661bfc4f782a506a6068408b87ad140e1c043828a170f861d7267ac0450f290e16034806713de0dc415241a1857602d40d0838499e7045c01982bb016933c66708a1b19e2330e66189ea99e30554677ccb513cd33b66708a1b19da0b5416889e702aa27aa676cce11436051c67489e70cee1dcc3e28a1699d71c146584ce9811202140e34b07960e2422673c2c7052d33960448085059a071a670ccbb0fd225446704ce385860ed2670c1470112021433d89e7038e0ab43b64cdf8ace14aa66ec5030fa9336e3bf8a1e99931df42ec4cbb9992286c65d8cd98cf6279a66bc77d1405335635f878e999f13fc58b4cc99976279c0aa89eb119e051c6648cc3199e27fc29c867d13f5334e3db877299a3333450b4ccf89f61454048829a9913022c04486b50d6e3222666c08b01121edc3b04cc99976279c31a815513d6258c0a38cc913dd332e08b89f699930b1c14b8301179e33243c78a1e999301a40338333067a0dc2661c2c713dd32ee65d8a0f028e02240428cc2998f045c1c74b1b96360192662c6ff0eb5330e64f81c09977233c65d4cc18d521a8c23e845a997f0b4c0e34cbd81260a1a65dc1470112021433086630c66071c50d89fb05a614e44f589ff1973025c5e94cb786a61eb23edc2bf13ed1f663ed87d8996b0b344f74cb3856609b418182849963170c3d54caf812e0a32656c18b055532ae3fd804c99530ab458e4ca78c661452652c9e7141e31e44f74ca38e0a285a650c1c5193f062c4f74c9d89f6326e04b851299330ae43b64c978a66145464ac40319270f442224c9186a60c041d84c8f881614ca646c2ad06020ed44fb4c8b812e3216642895899131d8450b4c87812e25ac642cba30a25320e18c87909263019438f880f11e624c2640c1d103ae156c2ac80b908b2114c58b4c7f86ae1ec245bc95d116d0d2e1e5848f08010d261a58057069131f6307861115c61c845744c7b86020ed261ac4ef186931e61648c77831607125d3c341174d31d624b84930c7531ce394818d0cad31c616482a298df04842d4860698db127402e85a90dfd31ae24c83fc98d312642004c6798ba319c5148677153d319e341867514613196394875e98bb317456c4c63805200ac4ce867d0c8226b2630c2b518bf00cc05a4c5d954a19f451b4c5998b2316e550867d1465316633186651451315e3be8c558b7e2b12629c79512c21fcc48e89410d42154c3b44c51867a0a62627c4190ca9313613283ac98970acc3b64c498ec208d43ab48b3927622ca610c6b50c75305e2de85e097af26cc35f89aa97772e544a84bab82f20a9a4cdc7f311b214ca4bfc78d11172e044b0487997561eaa437c5c3185a21365b385329043255446e47ef964614ca324c97111b1060658f87aa800306044dd898f00020b0415c82bf130e262c4cb82ad130225f45d2864d030e062c1b38079135e305c5dd437f80ca0d74406892f111500064c78181137600044cb801f003a006c3b6895112b21fa43f7886f119e20845f180b5133e0dfc4c58b7f132630cc1af82c90556261c337867b0d0a26bc4d5899b031e0fe4320863b042205ba1bfc76d12ae1fb4426894f0fe625bc4cb804112fe008400e864d05860d4c15387af0f5a30b40bc85cd023220b43eb88070c9201944d7821f03162f5a000c1811376008400f876d12a21fa4437837f003a007c0c089bb0eda25643f78821016a045c4d389510fd2233c5f1899f12c6253c3f9896f10f2263c000898b18420d4c3d787ad0b92268c3be87850f0226fc4c989b306121e3c34982f8984326044be801b054a0b144c380370d021a1433d89b7133626ac29a8c0f89e20bca5f9c16b17df1b6c31e4be9894e303a324c64906a60a94162866f130d0a0e1678282977f008c00f8bbe90230c9c14b47e7859e09941d547e380ca1f9c4084181931e060405887e300852f7e1bc8bce96b70c3c17b47e3855a008400f882516b6262c15889970f8e1eec3e28c33134e26fc4db89930b8609b418787e30516267c43785390fd2266c47b8b7589b217925adc825179e2d441a98b5b132e1f1c3dd87c5134e26fc4db85c3185a25bc3f988f50bca178426c857d133614e44cf4b5b86a60ab415d8987031626bc5ba89a70a6e267c5ad8b1f17c52dd61a98b75137e) (ReplayFast.packedGroup 6 0x283a696c2f313f52e5e3cd8d2d14362e5c3ed8d030116021c02780530c1616c46a38d4f942e0bcc33f89fa85e7022c04282f29a8f022c0448d46927324ec49c4d2d8fb61e6c3b84b97972e1dec034806b0e5d34062de8d0e97772eec2884ccd8dd233325cbc6e90e02280c04580890ace1d843df87bd13ee281c2df8b5d8f562d4e4b7897111ea344a46ac8d5172e0a1a5a4c3570f592366385840b100f21343d547db8fb6286c40385370a7627ec4ff8a030a0217e42b385c911b227ac5ed89ee91b3025c66888cd12e223644b785330806102c50788cf9a2a1952413c089010e0b445a947db940617243ed480b901601923edc807140614042fc807b1302159c3ed876d12a2254c4a7896512aa25c4467896311c6250c4ba88d90ab2156c3d587af0a6608ac25983c100ca20244af88270ffa22e45ae89ff0b46287c694878d0f22285c06d8b4896bb334428880d908f202ec22e82ef0d361da23edc8070bf21f6c15f82b913ee27bc5ae89ea8fb70ab440385f90ace287c69687da900f280c02780530b6216d45038567100e286c29c89fb0a0216f46808d4f141e102c29988df11fa25e468a87a29a9f1edc04580890ec21ba450589ef0fda352e33e89e69a0316f450b84d90bbe23ec47e8979085a1dec50948078a36159c50385bf0ed6151428084231a02255447c8975100d3406045808511ba3402403cc2d0b7e1eac115850100f6177c5f480651012201c4af895d117223146a58951129e25944b888e311b21564299847707821374216845c9a97352c4f74d4d8e021d726a5c089010e30b42f08c9906a6045c4f589f7067a0b0c1d54d49984617826a3c6e90eb935161608ca113cd350e47e88fa9a831ae43c64b35966a1a8a69fc3f30c7534f669985e09a771ad431e4d359a6a279a69cc3010f2134de18787909a6b31e45074d338c9223d25dccbb90ed934c638587aa9a53022c0448d289a5f25b443b82849a5b022404383b3076a0d4c18087af1a57222c3c84d298ec21d7c35a87011a4f1e34692c88b0f55348e2f087911a432ed447b4d1f816e156a68ec09107a214a268dc9eb1a3305ac0e347a3811602243af87a30eb5345e04580890f6e1d7a68ac7010f552d865b080649a27045c2f04d11812e0a22687c4d90bbd24464aa891096bb02240438b5c9a1b100c4cd4d0b91b625944a14d0989f6102c1ee8b238a662c8c2884d078116021403589c500a6261421084010889340e03580670ac6176260cc2bf022e1db42f08c1912a51fbe3f78cd099af05541464c97889227ea64accd101560e22485c7010eb5234e2be878c8fe713ec28847ed811202143f5c2cd18ed06865cf853b140e14e44ff8a130b861fac0d08a17085b1c143d541a1973e14ec50385c30a7227fc27d81a1142618440458085085a325c46688d30fe61fb446c890b0a66325431b4c978a7227fc29d8a0719a215f42b48cd7143d1fae27d808b010a25bc4ba87f30fd6233446e8c96973f2e7c4fd4cfb854a33c61a987ae99131fcc4b78cb0975b0b2c4f74b9f8cc619f450789e7123b27bc3f4c18b175910b635f8c890f6e287a0f8c0910342188c045808900a60144027898519e210b450f86ff03e2286c3f48761142e19d433b89fb13ce14e405487fb85a61dca3f4ca130c2206845cf8a07011602243f4857d13fe14e44fd8675142e1d6c3e2870113ee045c3fd47e9973e281c3c6896312ce1fa43f588f711a2242431b8cd113fe14e44fd842b120f170c2ef47fb9426068430885c30f5625bc3f988f5120a17842f286370afa10ac4ff853913f51f5e3eb880700c907c650f805300a2188c37f8a130c222604045808900f619cc33d8661142e279c507875b0e0232843b6894f12a21fcc3f4891d12de241c4b18b390d461eac31b8cd50f1a0eec23c81f10a9212b4074804d08b622dc3fd4ca1811202141568ca09977063c5a8442d80f602240458981142606840488cf119f632ec3088d03140e1df450185bf0efe27cc68389ff0a3e01ac0298471085a24143f988d9128227144c285010a661da4201826d13de0f3c4f580a10032022c044806b00d21d7c3998ccb831e196a216c07b0112022c4c08a130342281c2df877f13e6341c4ff861100d601a431b875f0e021ccc280842d0fe624744a0896f0d461da417687b4885b281c40c894f1a12286c29c877313f60ab433e842d13ce02d45e08cca9a13022c04480850ed619ec2a2876d13ce111415686530389341e30884fd0ad2144c46687f311c2247464086a31a0b1c043af4d0399ae022c043806b00ce151c681851d0bb21822681c54701222e7c50d86230116021c042806b00ce014c027898513fe029c27e80150cf210044fd85d90b9218242b38513119a1fcc46c8d018a6633fe2018444997733ec5098cbb0122188c4c0807b00a6014450b86fb0e0a1e9c3bf877d0ace14744f98a0313fe13f428988cd0fe6238448e8b3f0b92320267dca1301221dfc3be89f3140633ec50387b90f7a286c67ec673142d33ee4c0807b0b7e33ec50b870519fa27fc3d5896f0fe623d467f8673143533fe3dd853913ee27ec5bac11716e933f627e85690a2623343f988e1123a320459f4cfb8f6e1efc50d89f7057e1db44a787f312de1ebc3d583530e2227bc33d8a0f195a279a678ca130d7e1adc50f8a1719e21edc3df87bd1436))) (q (q (ReplayFast.packedGroup 6 0xffa0bac02902e905c6014817082e700a40b9416f805205ba6e7c0871b9d36562478d94869700ac1a54e258dca18f2711c11705620e22710c05b06a1387e2a186029c3b132425e875e9c371d6425f87609c330f2432d4e1798461792491c93b12453836706876c9c2b06bc2224e1397fa1db2708c169038d37fe142887192aa21c248fc5c9155520264b2891e8ffb380c38b80651012257c3fe8dff0d8e1b140264e0f87ee18fa706c96312a1382e27786089c131b7c370805c9c0f039c3c84e05840e0792701c5831c030c843c84dff8f1e1e34190831f0b0201326fec09306420a1a6fdc0e7050d200e02688f3100537e62e48df78a0214ca6fac6b90f1d37ce2b68aaa9be318043b04def820a0eca6f6cbb511b537ae216888b1a8137a609083b0914b25344524de781220a1a6f2c8c71147257c4514de39b9629726f0c10f0755377e3808ddd880619526edc56d0f193766445878e92c725944b1878e9baf124437e4dd58e221eaa6e9c16b102137460bc81c49b9f040407581249b9b0c043c74dcb859230ca6e4c5011555371e3e48dc589e21d7a61cc3f70c751be63768c388def1bdc02d86f8915325744544dc383160a8a6e0c7ad1b7f0d5c52c4dbd80b2015c37d436f8832196a1b6c36f00e60db26ddc96711f2160c3c880e10bc136e65178acf14ee09441ab83869b6f107425d84c70eb536d61b58b309b670bfc3c1823b03c936c62d685ab00b936be2d385a900b936b62e085e5094a14ca6d5c05900b60d1a6d4c10b06e1369e14d829701f2029a6d2ca7d06122a425a0cb411b4700ac3204da1892e13ca4a1c9430ed1367e0af863c983b00bc60e4d9d804e00ac2944d9b94e629c453a8b2589fa2c926ccc26d14ad365e307861115bd36561e5846e9ae72b1429c8a9a9a171da468585329943009c015852a92a7283c6b98a1f11ba286c50585670ce619ec50b89e71aba1e344b3895512a632843b6496f84da0a1246ecd7311b923464ba896f12aa25c446888f51b27144c6c8c0ab0bc1363e3d58d8792ea25bc4aa897111a223d4677c5e116bb02ac66848dd9b0e285c2b385b511ba33bc2c98a071b1e283c50f808b0112170c6c887610eb61f143808b5d13ed364635a86db14261c444bf8cb09b1f022c044806900a201ac02987810dfe3636399875a9b171afc3c64d8992c6259447b8d129b0f23746778d87141e19a46b789fa9b0f23745078cef0a72360e33489fa99df2374681808b010e013c02985b91b06182c29d8cef13f5361604b896b17463342677ca0f0ee619c46774d8391ba283c0458085138a01ac2fc87c3142e360c4fd8d850cbe282a6c2c44b08920fb42104d8391ba36065078d7f8cd2285a6bec18f05552de604580890e422de26bdc53905e535de36483dd1a531e3464bc0450a2123ee4aa88d091bb16d43c088fb0b6a159c3b888dd0f861f1450389f70b862d4c3e18a070f8a27dc6bb8c2c91bb284c47d88dd0b6a159c64b89ff0b26281c50f8a1719871ae42e1897f0859325e50988fb11ba287c50b86b900a616d402785670a0e16e43c687c712c227dc4b8870512de35dc3d648dd8b6a022c04285670b2e167450389ff0ee213ec3db8a170e0a170c3d5897512de25544b888dd11ea14cc6878403192d23ee2da8567198617e45038d290f8a27dc2e181170bc223ec47e89791af31ebc6bbc3571aeb1e144f94cc39ae6330c694490992aa2422694c05300a235cc37e8a1700d2013c035872f0caa35d42dc851b0a7218ec69489fa9aeb2714035853b13f610741e4863b1a5319d45054cc38ee6287c2da8567172e34a4503859313fe13ec3c6896712aa23442898097198534a650f85670b8634a26b9c77d0b6935c64ba881d92aa20726b0c7c50ee133f63c08a12916325544584b97811602243edc6b50ec11e8e05082988f3718ec50545b59a06022c043804f00a61f6c2da85b10b6e1e6c30545b5972e282c6b08a1b19fa358450d85b50b46281c50185bd0a022e5c50587db011602143d187010f5625d44aa88dd0a66100c33c8c969adf022c04289c500d6112422583eb084135b65c887aa9ad7022c04487010e221d7436e8a129ac335843ed87709ad325c44b787aa9acf02240438353175a0eca6b2c1170711358e08b838c9ac31e6c2da4d5b8576279a2dacd0301161f6c043804f00a616d43058b971406159c6ad8a1b01161f6c5018a1f172e282c04285670cf219cc33089fb142e283c22484030b9214046ae8d5f8f1a354c4b34d5d8116022435a86bf0eb61c845094d5b943e282c3e187c7142e27dc36485c91ab61e326abc1850cad34b63368d2c9a9f1c043d64b979406340c04587db010e013c0298b970b6a182c2e48d4f14361f0c3e38a1713ee355c6adc96112e225bc6a8c7af085a0d5c6a84d579a06022c3ed8087009e014c5cb85b50c16353c50d87c713ee1f0c50b8a1f0ace2f2c6a08d519aae27ca6a7c7db172e014c0278d030116021c2da860b1a9e1f244fb8d511ab325d44aa8953160135460278053172e16d4681808b0fb6021c3058d4f0f9227dc2db8a030a02172417989fb0f5e1eac1ab870113e635644aa88dd1aa135665cb8a1f140614042e4856711ca259c2ac878d0d22355e3c18a129a9f1f6c5cb8053009e353c2db4d558f56100c4264d5392aa23742994d518a6619b46a3c4030caa) (ReplayFast.packedGroup 6 0x104c00288ae9cbf38f45168e5d97da396e5448e599706297a72bc26d172a302c460828912de184c30a809906161f546558e558af6394e1ef85109ca3183c4604e3f955a16f455546259c7a189455b8ad114722b6c5628af114a615a471f897511f6327271fca8117da2a54136856902aa286450d89bd1c7e0ab4723c09705122e6466846259c9238f431282ad1c8d393e2b48cd09c9b0c2c58b46258c4a2adc4de8a1b15a228e450c8adb158a2a045788a530ad213f45f68a951c7e392e4ba88fb193538fe27e856902aa0ad43d78e4b11f223dc43888bf1c7e25ba725c7af06b609b42ef85e117d2043c58483af11720c045d3896f08ea21b444d885f0ab2184c308845c97db0d5c5f689548c4b1894724ca250cf629e2721c429161118967218e471c9228bc51d8a3114562884516826d0a0215a4725862512e9392e2b4898913ce1eac3808673146e392c47c862591f6218431285109c97177c2f084cd021e1d5c1d78341180d392615b867b1495391e3b68951129e25645ca8c0b117e19245c08d430f5e1eac1ad8e4904da2dfc7238a2f146228ac4f28a2d0a0214cc2b48559118212cc28883bb0c2a2c2a724ca451492291c2b484fd1b25391e3b6894f17021ebc1ad87ab12b2350c3248951117e09b433d8aaf14122b2455e85010a6615a446085590966177c1e2869b08ee2c2445c845c9c87390c722ce45057a0acc5104e45944e0adc5204e438eda25444a78c0b117e2e043d78357150e289c5208a8b151a2a2427d826d02aa0a142b48e3e9c83288c15b8a3c9c7f0b942ad49558606255271ec5c30b922aea62bcc5715a138ee568856d158938e625e84c5089138de5138677152538d64dd8ad114322bb42f085df0226134e26b84d3163538ce051833b053138c61608a229c5f299c35f8a629c5b04140924e2b8df201746d1c3fb0c85278e11d823f028927860c6865c93bf2b6c66a8ae893bb12f427c49db822e178a4ecc9d514ad275e51a8acd1522045c15d838893ab36fc3d749d394d210b453349d18e061a824e3c9c715ce1afc56c49cf8052368a2eac029004e0a6a2e9c5d500ea174a4e6c6770d022b6a4e5cbf118cd272615d8a22938f1ae43648ad6938728e45408a53130a2b6a4a4c94913861e324e2c52901f6148a4e1c78f061e29242b68a4692cb004c4b249b59a6e1e343648a4a930b0c3c364897116e61e3a4bec031005e19724a5c141129525c60aa8b4a92cb02844afc29b053225761078170929325243c6495584da0abc0aa8284929b045c15d838e9297080c0b7494994ee15b453a4019937200624a3c9a1129125164cc8946928726444a249419382250a49dc9a9128124be4de893a924f26d44974919933a249a481c98d123124064d8890291fb26b448048f3931223f2476c99511e5239e4d288ec91c72614473488d9306238a016c025005901e600d888c806f009401b4039804a00e201ac07d006900460088078801f003c03c400d801a01e200cc9df003125264e98018928f273c00c4945939600624a1c9e3003125064eb80189277278400c492f93ba0062493c9d1003124664e480189207276c00c490193b2006247ec9c7003123ce4e6801891db275400c48e7938a0062471c9c3003101be037801880db01b400c403180620062017c02f003100b60168018911b25f400c407180e20062026c88d0099001644680048ff322343fc406591e60192400c92f10011f9649787e48fc324bc3f048c9925e23223eec94d0fb923864a68918907b253441e4815929a20523fbc94d0fed237e4af89269187257c47648b992be22e2429c95f10a520ee4af883a84e72574139488792ba221a428c95d10a121864aa8860906f255441b480d92aa2032460c96512850f1e4b283c6901f259440748bf92ca238a43dc96510f5217e4b8885e913725c447041ff913607fa402c89b1009220644d88809047226c411489f91fa239a44ec8fd11bd12de49d84b6891724ec245422d927608b241ac93b106904f649d813c8ed3252c3b4486b92921da2430c9450ed1217e4a0876890bb251c3b446219206188242dc9010c4112de46184b69073230425b448b917e122a1e3c89d078d20de44f83c684e721ac139422d90c208b20ffc85f03fd20d642e81fe9067216c0ff413d906e04f2407c8330279203641a813c900b20e409e4065901e0192400c80d00c90136402804c8fff1ffc02647e590020132002c7e500091f863f080048fbb1f740024e298cce19bc51b816b0cda300c5524e278eda2b426dbc0311b6d35be29c8d6e9803185c6004db5806236d2637c7c118dd0956040825484a70204129411980fe046204dc01f01350566010815882b700840ad43e380460f8a5a2c02316890f8601183e087cf008c1f343e580460f9226dc08309b5137604184dc806b007401a4dd3859e374a413c7bb104d36860458da098d700ac6354c69805631a227cc08b09f110860188420883b00c420e441f8062107a279c08b09e513de04584f689eb022c27a40a5804e0292053c027014d09a6044826884cf02241334123810e048a093c087024d00de01680368253021c0944039805a00e25a3c1ed168d04960438124966300c45984193805e064a1fec02b07f902a601380a884d702241354177805205da0cbc02f032d06560178194880300ac20043ff8056)) (q (ReplayFast.packedGroup 6 0x1c0432a8a32827b09b475688c10a02140c4d18a01158a0adc3b68957129e2e043d787ab06b61c043bd8ac10e221c5c55f880b0fba195c0a581d702f204f2756c95112e639e4755c7ab0e023974216871115da2b8c733c6e90c761d5c32a83f907f620d625d84f2848b38f41228ac914962af441a8adb1cce25ec3f88e4d151a3a5e1ab8e718606388a726cb8314c520d6280826d1592282451889ab1cf225444a78959181622fc46086491702350c29987af0f5612cc1e1835b0c4b202c747814b0fb9091616f86251c7a091441a8ac715a6295457889bf1476140473c81551ce120d641a8a210cf6294a41ace3d106a393474b8ea9945a3a9e33d8ac49d470d6c58d4e9784da140446089730f561c0474b8a390cc2342c6ee8a329d2f09b4280885f129e055473c89bb1cff09b428088c112e61ebc435889f10be21b447a8e8f1a1539e615b876c9c9b20d471e86111c9a39ce3bd8ac09c9b18447268ea09ce325444a78959181622fc3248b811a8614cc74787ae9c9b184472e82b70eda2e447264e5d8ef62ba2726c1550c221d8c3bd87af15d226cc15b876d12a2253c4ac8c0b117e19246a18e8f0a6520d61368a2f15762b4428082b70eda1dec4a88acd0c222302122ce3d048a28b472e8a46848b140473f8e7106a6091452a8a1d137e28ec1368155185a25d443888610c26185473c856f0ad63932122c3530a0239cc510898b13d230b4753897512e625dc4bc882110c222fc6a1853304e228f441a87dd11763a5c2ac85df0ab612ac23b80b9048a1ffc22e815314813a5e4c588350fba27a42b7856b048a1ffc52081531d4920d62038b6d1485054e0a983050496074441a424593d2262c3bd82cb149e1dd4153853902f2290c20384090fba202c3ff82450e3207541164e7386a614041368e971d46055430a861306a630b44ba89791cf221c46a1856f0ad63a140008e4c9ce314047388a21131627a47398c2d12ea25e44bd88211a861fc451e82a5055a0b2c52081170bca36b41c4838d060a091c3eb85e1090203a46554ea78c223a963bd8a4e9d0311dc58b4e718a0209b47408a3b1d4623047384ea38c223a863bd8a349d3f289c74ec3571d370c0c74ccc2d1d2725ec3f88e229d0309b42808e811d2630b44ba88611cf31854309860f0a0225d44b98821117e14cc2ac80011cf13a4e13685011d263a5e4608e9592e61eba749c56b0ade055430986151d2628744df8c2d12ea21c4726c2b51c9a25ba749c61117da3a243088b3b1d0d3a060aa826d0a023a0442f886b1182342c47a886d113e25cc0008e8f9d0a0d6c3d584b30fae3a3c746c56f0ad632ac1858e8c9d033a045f68e91952e3a2e5c18a6c9d033a046058e8a9d1f3a3c2ad4e8b8c223a1c4aa8e8a9d1f0b94746c2b512dd3a2e3088b3b1d131dec5484e818a02236c29986111d023a1e3bd8a669d0323dc74289730c26183c7408b6186b61eac2598b6108253a16041807f0bc93a0620486150c262fb41ad8001167627d45854e7f945e29245f68e7d9516366e5c18a608c4b18941a98d9a9407280c008800d001e239a73dcd430a6639de73685de9ceb0f8c00288a69cdb0f0c2528511084a11fc73a4e578156144a6cdce571b35397e13688c09b3738f453b8a73132629e451f8a750ad21ebc73e84fd12ea2e5445f88211b361fcc668855b0ab2108c1ec80991cfd395e71e8e57155e2aac5228ab90f5e140413689751cf6218272bce3d09f6397c55d8abd134628045168a470f5e05544b982b51cad397e27d8e5f13562b24525856904da1ebc4ba897312f223ec4108861117e350c2888533078615642ef8479084a39da72fc4fb1cbe2884524898b0f5e15a44ba897311f6208445f85110a6615641ee83d91d01397e3d7826d09f625d44b988fb1042218445f8b6f0a66397c2b485590956398272fce6d15a5189672f86249d07226c5998c810d45397e71e8e5f14ee29cc4c989f114f228fc53a856909fa39f45ca88bf1b361444668855b0ab2108c1ec80991cfe22744bc87af0f5612bc1158e439c8602ea73fc5331cfe230405d826f0fba20a273eca7314ee29d427e856913e2236c47b89730a66177c2f087af0f56129411587e3100222bc465882b1d06156c47288fb1b36144473e842307be1c2c26e4e8381ae02ea73eca7314ea13f453b85691b36144421183d9082520d636188349cbf38f472f8a4514422924525898b13d2291c2b484fd1cfa2e5445f85110ab615641ee83d91d0214cc44e89790f5e1eac1ad82ef095e2c2446086150fb13a0673f88c104e219947314e7f8c1e18547314e7d92e61ebc739c357147a2cec5204e5f9c7a397c5578a2b17da39cc5434e7b8c221dec5594e798cfa398a739cb3b14b9397e71e8e5f15922af42b48e651ce539de2558e7587c6228445487d50c36104a739c9731ccf1ebc1ab8a6317062a3272fc26d1c7a397c27e8e67145e27944c385691ce22e5446085110c5a010c72b4e7192e61ebc1ab8a231676289a737c8c112e5399e71e8e6717da2a2c59d8a609cdb09b446086111cd71dec5664e6789fa15a473388db11ee14cc2ef8001056a020c252815509fa39ac30986151cc2233446b889b10ee156c2ac896f017211dc7264e618c2a184c307851107ba3982735c4fd04da39a64358ba31939399e2b48e65972a3272731c4ab1cc3) (q (ReplayFast.packedGroup 6 0x163a793c22511113a4e1ab83031d261eba642cc850ed93c962e58f031e43187c3ec8f2116113c8e27e876d12a2253c5ca88bf170214442ac87af0f5611e42578ea29e430d6c78fc7190f593c7639086549e3722044bd4f1995961c2c5674f1787a21452740c56909fa09b45cd8c9b029605444668b951136217c47b855b0ab2177c05c83c51d013c562bf857b16313c4e15b8eef84da3bba788c14b02a2333a787c56909fa09b415a80971936233446b889b10ee156c17282869e1b0ad45cdc0971736326a785c4ff0fa93c2678187dc9e0f283458d4f058d0a2a7a780c63d1e022a2a781c61d0a0a2302780c14719653bfe2b58efd89aa177a77dc1470c793be61e88ef78c8218ec77ac21102dd3bce63a84f29de309441c34eef86163ba60a882849dbf09444a64e7b8a0a2c2a468ca850596296a122c01f00420a2209ece3d048a188c09e88d115722b1c5698a55137e28ec27d856904da34343d7835714da2a5c5c18af1056e322e645876c9a1b13ec4ba897911f6208473d886091a3234471e877b1a1a28845298a4f1dbe3b9e4ba8ee597fa3b86160876c9dbf1ebc3d5842d06ae28f4380871114a229047728a4c9a1b38f4468877b04da3b842808d0d145e2b4456682b71d6e389c76f8aca9dc309b45558a2d158a2b0427d82b71d6e1db455f8edf929e19245c08e7d8a6639de6ef87aa9a1b09b431185011cee343475b8a350cde2ba273bc50112ea25e447d882117fa21846a185331dbe1db415b8a2b130e39da686c50104da1ebc3d583570e023b842168e7d1dce15a47748d0d0dd21d5c31d84cd07a23bb62ef8eeb98861442686c7ab0e02343451b499b9336253a774ca6b152a3b945764ee794ba2a1c55a8ee58dd21d6432b863d04c6063c0b74e7d95c639f45198ae1056e15a437487570eda13344ac8ee39a86177a770c7ab0e0228d45748adf1a1b0adc3b686551a1a253a76fc001156e39de2b48e769dbb21f44728c8105e9275e3858c251a1d234671e89d7148a292452384fb0ad2234476dc7af1db30d5c76bca3d1dab2e0c5204e7d95562ac45598d9b8a023ada4ebc26d0ef638f46cd850113ae2ab44d38a05159a1dcc1568e7d12ea23ec43888610c3a187c04b8cd1050e1f542ba8571061632aa73ec7af06ae39f26cdc26d155613ec3b982ad012e366c4ba88fb10e23b4e28a82891d9b0f440a386409b371ebc72c83571511275e136877b1c7a14046cd8eb714ce2e0c5488357060630b476189d69b37140471e8ed10846366c46d889d172a25e43d783571da62e0c7648a5c9b37188c6cd850104da14cc20180010caa196c380823f0f5625d44bd88fb10c21fc41e18ecd03262e0c74b8ed39d922a1a766c23f025604fc31e87d90dc61ba4455872f0942104a6cdc501135e3b346cd884c9da314fc3b84ecf8326005c09f8b409b3709b455885691b363b363d7835714ca2e0c5474ecb9a66343a764c0971d8f15a42894d9b92ea25e447d88611a8639da09ec245027a366c5698a551d8b29b45c18e9d152d3b0e3f8897a9b3738f46cd8a211492291c2808e8714820d5c616897512f225ec4108d430fe214cc4f4898b0ee21dcc29c82ad1486045c20485e1071a0e242b7856b03ee091c58d4e87970628f26cdce3d05be3a1c5178d9b15160d5c18182af0f5e25d44bd88710fe225bc6dc8ec1828e3a3274fc251055e0e1a743ce3d1d0e396474e8a889d0f3a1c74f8ebd8ee60b2c5114eb78c2e1c444608e8f92e61eaa743ce9d1d1e3a1c30b861d0c3e3adc4e787710ee614e475e86e9199a3a3431d83f307f6146c3d38ba7041e0b5c0b7813f1996195c75fc4c708393af634685011d7a14cc44e8979085a274c1658a929d7b100c32a865b0e0208fc3d5872f12ea25e425088711a863a1400088af15263aee1658a689d6f3a3c30b89b1141e2a3c75b8ae10dd218ec1fd8771174e146c3d34eb78c2e283c280842d12ea25e443888211a8614cc2018ebb154214e475b4ebb8c2e26bc506861f0c3a10244574e879d0e3ae43748ccd0c76273c1fd87710a361e9c3bd8ba715213ade1fc8037088d3a1e74387730ee20b2c29c8eab8d062a12747c50104da342c460885f10d6100c47b897310da227c3d787ab00023a3c38081470caa3aac7468eb70e163ae63bd8ae69d6f1dec56f4eab885a1c445708e8d8dd218f209ec2451c7a04f45638ad314aa2bc451d850104da0adc3b68951129e302c45f88c11702189209ec13d1442294c746868114a13a36374863b07f2399e3428a42915f00143ea88af0826343c2b7856b1d1a0544655413d9c7a04f47558a391cce3ad64ba8eaf97fa3262733c7ab0e021dec51a8617085a28cc7338a369d5738f409e8eab12ea2ff47578e7915a13abe4ba8bfd1cf225ec3f88e970ec6397430b861d0c3e2a544ba88210a66100c5718eaf199629aa757c40315c6196c32a823f0ef626ec7578aed0e5e12843ec88ab0d06104a759c3f3079d3abe37487270c7a18ec0b783f907f6098c27987609d5b1c0432a4eab9d5a22fc60587630f561c0475582b71d5e1dec3b68ac1129e185c3248abf1d6337742994eaf856e2dfc3d7835b0f561894502877b159a187430f87171615189615b8b7f0f5e0d6c3d587630eda253c4ac86491a8614cc74283c30966189209ec26d027a28b42808d0b1182100c4b987ab0c96) (ReplayFast.packedGroup 6 0x21c44b84b7d84da2df27e8c9fd133e151c55b82b70eda3f3e136830f12a22ed4605887b1a6e380c7e5c2f70b023e92057c13d06ae02bc5118a271f962e0c51c4fcd9a86178277ec5811df93f2e2a382b91f93261c4f2835b04da0c3c3b68951129e2ed4605887b170234dc701878f12de16040fd85c316321f9465588030f562c24415885112561ff438680bd0dae0bec0a781da815f3e3c09e82b5015d3ef6131876092371c445714687899e1792057cfb306ae02bc4fa8b8313d902be2a380af08a30c3c13688711bfa25bc0a589711dde09143b5835b1f9225a44b0896b12462dec5c08d4308a21eac3438fa519560bec4288fbd0fad1a1e3d5835b04da0c3c2c08ec50bbe019458484d309aa246c3438f3488a30d6c136830f0b8a1ea44058b090fba2c6479a84510d8a18743504fc9861e09b44388dfd12e23bbc4b7824506b634dc3c785811f4a32ac4018fab0fae24ac2e28fc905f622044bd87ab0ffa1c3436b4fc990e209146fe8581195621440a58c2b0a062182615c69703b502be2a3887d11f2259c4ba8fb910e621b45e480010b861eac324830f0f1e34dc2c08e0306b6151c3fe8fc517d212cc38685e5015e09563c08a66815f0d5c1ad8353061e09540a881f9015e30ac0d4425584da32ac40187ff17f221a449582550dae055429980af0a0602f40d487dd026a0bea7e3c78115653f161ad8801161220ac69b8581061e1e3c701826d1f872c647e0c1f31e613ee64b3826d048a3eba7d9cfb312ce2ff47dc876d14313ee67d9896710e225ac6a1896117022dec5fe88b11f713efe1fc863e9f7b1c5c0ed4fb984da37f43b6830f12de052c4b8826d1dde09142a38fbd0ace16047dc4fbd86b609b41878ec500ca2c2448d8b191e6a170c2ef87ab085a1354343c7110d0d3ece69b8e030ace16047db8fb310e222c45fe8fb89f77149c55b4fb99f6e09b41228eef061e0a1c0488b1912e20d6c3b68ab715b62c2429583d107f22a9c26780331f5610142174fb784da0c3c50c89fd0cf628243b6895118160a1c048852b07f23ed634289f89f6700044ba835b0a8e3ebc43b895b0eda32c43fe8fb18f022ba27d7c97510fa34dc2c08e0306b609b4187896f1dde3e940a58b1910060bec58488590b8a076c3fe87aa9f5b0fe42914fab92de3bbc7d4c14b162d3e9e1f985229f4b3bbc7d1c7e5105602f27d0c5c71e253e7e136830f044a0bd443e888110e225b44b789710f1e051c69d8ac89f3b09b41878f9b17ea25d44b98871176a21ec79f8eef1a6e0bdc2c28f9317f232aa7cdc26d061e20043eb882b1f3634dc3c785850b0e32ac5beceef03e62df44364f9b84da259c4b0887116f63e4c17b4f99945e09b41878ad1056e389c4a8894f176a21ec5c0878f05ea1eb43498f978f022b325f0cbe112c13e5604c828a9f2317142be8d3712ce2ff47c88c9914713e462a38f909f273cfc05e4f918afa34dc4b3887111f609b41878bbf07aa0adc50c8b09085202f404c828b0a26052c27f43d58afa34dc4b388fb177e25ac6a1896117022ff4438830f0eda25bc79f8eef1432052c1ea4f8f827a3e2c51782b504da0c3c04b828710da21d443b8ba312da1e3c35a84fb10be14541e886290c762b225a6c5cd16993e362e6884d187d3e2e2be8f899b0a34da757ceaf12cd3cce15b826d061e25444a78bb5181621ec69b878f1e2625bc79f82870912052c2858cab0ffe1f7442f8bf910a218747994f878afa3d5669b896710e209b41878b1c87ab0f54762c5c51ea90f563eb83d5161104f609e8ec50efa29527c2c4d30bbd3e0e65583d90fa93e063088a4e9eff29443858a4c9efb293c3828a509ef7025405a4f798b8629227bbc7d716123c547bb84ff19093dde04a83d599560f543ec4f75896614ca7b9c0ab18213dc630a86130fb13b1609e8ec50efa2b4a7b7c71115993da621480bc9eb72b3c3828acc9d8b09b409e8ec51ed228ec15a8f5b152e0d5c7a24f6d9e2a326c27fc4ff0fb13d6e7ad8e8b15e13d6e04b82b5137e28741368547193225446058f3f1dde0a240a58f5d1eb60d6c7ac87171e593dae0a181e290531f7441480bc9ed31df409e4f4586063d127b3c2890c222f1a7b2c8d519a13d8e05e82f69ec30f7428a4f5f918214541df885a9eb31db44a88b951eb13d763b6894f17021ebc2e287ad12a2302c79f887b172a052c010826d1eba21ec5ca815102960554010826d0af63c5478888031612230438c871d044a216c1df82f5050214527aecf5d09fe14441df88c09ebb1f843ee882b101602f411282fc9eb71db44a88c0b1e7e253c5c08b950f561eb42e2835b1eb31f5c4058b0919563c543ee83d589fe0f542884f5787a2190a7aacbe90bbd3d4e7a481da9ea30bdc79382f49e9f1c2c5474f4d95b21c1456b4f4b95221c145494f4989fe3d1e30e88609e8b025c7118c13050d3d0e27d88609e830ac45134f3f84da0c34797c099050d3b1609e8ec50efa3cba79ec10507613cee008800d005d3cbe2e18f2e9e730a1c06c82f69e6f1a8c23e86a89e5f2ae451d8af1056e1db44a78b810f561c047978add0cde1a145728aa907f2195c77ac6410c7604fc77a4f358852214c799c1db1e6302f417d4f2f8cf62bc2796c78115d53b1609e877d1d893cae577870b15c93ca64bd87f11d2d163e4df8a1d0bc21794240804d11e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1c64c87bf027a25444ac8ab51816350c3868cbd20262c64269856b0bbd07363d78f0f039a2b142bf857b12913b662df8a01145a2aac76c8ac49c6b02bc2a38e350b861ebc3d5835b06ae3d7c51d89e5130e28e45158a270f7e28dc3868b0908523c5415c8c99165a0c2c136876d12de3e4c4a881ef10f60bea7afcf5f1edb1df455c4f5f8f5e0d5c2bf857b12922bc454a87bf15da10b47d84949812e0ad43d7835b0f5609b464c813d12a225645ca8c0b1a862dfc1448e8502aa052c4a48803187e1c5c7888f5e9bf70c346fd4f4589122c62786c85303b53b662e2894906b63b6271ac54704da02bc2e187af06b60d5c71a8a3b13ca261c51c8a2b144e0ae464c80970f7e25444ac8a371816350c79f82870bbe0c2c2694e358f5e0d5c1ad82b5039a2ae44cf89fd156e2a1c64c813d0f7e25444ac8ab51816350c65e8f84839b0ad43d7835706b61eac13680971dae3d1457889bb152a1efc576870d202610a471a830b02a23bbc786886d09fe2dec0e682fb008e02f271ac9bb056a025c76b8e3511f223ec4388f6d1ebb052c1444f45856a025c76b8c99129225646a18ec4997b09b41868cbc9db709b47a24ed9812e0ad41368c9912a2302c7ae82889daf020c03f807d0bce02d440e88f89293025c15a826d193204f44a88b9518162dfc144814b1eed0ba615b876d165a3cfa09ec2b71f4102be09e80af14923b64523856d05d23b6c76b897285d30ba45228a2114a62524772cee512cd252652982df2016252276cc0af027a29248018ed912f6404451e501586221e3c0f982f4a0231fc48088772a0270d6c5845011855a0b2c8068a409daf2ed45e58ed6a01f0b2c51e4ed9815e3b64801500d86ae4022801c0af1442294c7739002a0171ad46f95003815e294c09e89e91316292451082c10eda25444ac8bfd176a350c2e187af1b760d6c803858120062c2458c83110f1e1b1c22850078f5e0d6c3c8878d0bbe3b14188848316353b5605e82f89be719ec3428a4b171e290a174c9e91316292451082df0afa37cc52385bf09fa3b545298edb12ea25cc4bc8bb5117e350c4a487910ab615640fe847d06260ba40268861117a0f1434a845d0946177a76dca47149216fc76d4ed593d2262c27e85bf0afa0b043b68c8512a202545da8f2306221e426f9ca491be6294c51e900712e62ed476a50079be6294c76cced91ef21eba6f9cdf3058228826f9ca491be6294c76c8be1200d40261848d64a00f29246f98a53147a3b562be8bcb1da940164f5800d0022003c48150038f561c5c2284df3949215f43b68951129e25645da8b811a861e443c68ec506220c4c61689e913160d6c5848b190d8a11463c08a4e889f113c2ac40af815e04f42288df3145e28b42b685bf1a6e25ac6a180b10bc137ce15a84509b2315f46f94451815e09b409e830f08a228bc516856d0b7e34dc4b3896b10e2350c6c8828688a302bc136813d061e114455d9003200a21b443b8b7b170225b417b87af0a9634da802d003061e25bc4b8814715923f4c4b08b811c7a1eba801c35714c22a2c5c18e5aa00325d47ffc40b1aa53fc6136830f0ae63fc272dcabb05be2b4433d8ac91cb63ffc43b896d12921ad43428b8f15393ffe1878ad10cf62b2455d8e5b12de051c3428c0315393f4e16f8d3b1291396e55685731a6e259c5fe8e2688a302bc09e84511e723fdc4d18a011cb621b443b8b8112da3f4c3d74e5b9fee28044d18f3904da0c3c16f8f270f5e25cc5da887b129234dc17b84891f4911461ab8fff08a221dc4b68d370ada396a1dec7ff114a0ef2228cfff06b609b4187824512de3bbc0a584510ada34dc4b0896b11362e046a18fd70b7e3a147fd4451940211447dc4fff86b609b41878ff90ada34dc4b3896112d621c45fe889b1702350c122896f1dde052c3b68a191ffb3f5c7fdc5bf1d8a177c5848b190fb211dc28285589ff32b147f28a011346171c7098fae9fef15b42df8d371feb222c3d74c558afa34dc4b3896117fa2e043b68c550f5d3fce52e8b83150d3fc669b8fef92ce21c458e43d587aa2aac55b8fed8ada0f9a1eac35b07a90f9e7f28d36877b3e3c58484091fce14cc31783bd07cd3f9e2678409085d3e3e2e08b08815f3e3c2a3813d015e28bc7f382b5111328144d3826d061e3fac4b3896110e22dec5c0828705ee1eb45fa80d91f3e22227f5c26d061e34dc3c7848916fa23bc06e80e705ee0a1c7f4c87110f93f9e15a8357151629847f18b8315a123be2c487e511dd3f8e7f18fe59c26259a7f1c30f140a269c1368d370f1e384c43e8fd901ce3f862e382869fb31224136830f1f83162447588f117f23f0402640af8a8e09b409e830f015e3f644f289870b861ebc7efc973176a21ec69b8e030f1e0bdc17a858103e63e8a7eec00f11e53f6615a8fd89fb7003c4974fd98a8e2f847eacf3904da0c3c69b85810b861ebc4ba897312f221c443d8d43048a0bdc7428fa49e7309b41878f389f6f2f842a3826d061e34dc2b385811f6e170c3d7897512e621c443d82451fa93ce6701896712c221c45bd8f389f973f2c69b4fd79c062dcc6fe4f278b8a09b41878fd312c22dec5c082f705ea3c9c3d64fd38b8a09b41878d370f1e16045be8b1910062c244958fd30f5a25d44b9887110f63f567d282f69fa709b41878719044a1c3c17a86d710fa) (ReplayFast.packedGroup 6 0x1e3c35a83bd10e621b44598b7b1f8a3f9c33e83d10c762a321decd370b020c3c3c7803306b609b415a8fd71f723bbc7cc88b110420ef26b4c35713ee2664187826d0ede35a41438b4b12e202440a38a8d0a4e167c5a14d6990da35a41ab89f5132e0d6c43b896d0ffa3ae63c08a909d27170c7494eab803e00841454e9387aa07340578e930f8a0c3c13682b51fae3f24755897512e621c44108bb5048a34dc2c0856d14023eac2818f7710c13aae3d787ab085a1c341ad826d056a3f5c755887100023bbc2698eb90ada3f8e69b8d210bbd3ae65008eb89fa30a1c69b80911f9f159c2934fc984da0ad47eb89b7142a2b0c2b68ff71a6e0d6c7d7c96712c225ac438889b1702350c5a58eef02963fea7c9c7811421134e04184d29f230bec0a581da9d27151c1ea830f04da0ad47eb8e9312ea25cc4bc8871176a21ec6a18b4b048a3bbc69b8fd50f1e052c2c0835b1d0a3e9465582fb10a230ac46085031f553a4e2a381cd015e1f141ea87ab0f5e3a4c534898f13da10b43868eb910e23aaa749c2cb0f5e1eac5f88e93085a1c34755887100023ae476dc68313f13ae615a8b4b02963bbc187826d06b63f5c80984d31f323cd42c08ee310fd3aae1ad826d056a3f5c18788f912ce3a1469b878f0fae1604367800119553a4e15a87af0f562fc438089b7142a2a940198e9310e222c44108671169625c4570814702962b6432a864108060f442998fe70a06396a749ca15136e0c3c43e89671f5e1e3c43989cb0d6a22cc7e2863b07a23f9a725c2b11db50f562e183d5015e073451d87bb1d26289a1eac1cd015e3aac7258ab907aa2a5c1ab82af1db50f5675c83d49e73100c787c4fb0a653ae64ba887111f626fc50e826d056a025c65e8289028e05547c98add07a219021eac5c30f5e0d4c53683d50549392e13687bb0f6e1df475c8e4b06ae0c0c1578251070e224c448888f10e221ec5c0828712de3bbc17b87af0f5a2fd406c814b0b7e1c3c3828a011e6a2c22725ca87151213f42b48e4b0b7e3c3c3d74eb984da2ad456189b7142a2a4c7c885bf09fa15a41ab830312e621ec45f82f519023ae2780c3c308253aae79c8eab158e16fc7808e93152d3c0679c8eab039a3c040574fb7913623d27d9c68315513e6615a8cbd1dde2c6274fc35706063a7a7c8cac319ee2a4a78bc3570f5d3aae05781cd0f6e1eec78b897b0fe23a5c4fb803712f61fc474b8a931d5614e44bd87f11d2e2a4c33b8a8d07f23e1e225863b088e125c7afc4bb09ed3c5e15a87b70f763d7c3d787ad17ea16fc5008a8915863a5c78b870f11262004438882b197a02f27afc7b70f760d5c5448a930b7e3a262168e889e7307340578f5f0efa30b47948f389ebf02bc0e683570efa3ce654b8f018f8a0f54577868317e22aa276cc5391f590f9e260846e87ab0b2c3dd8a6c839b07341f38a39056a0f5262ac3f9115f1b6c31d43d595a228e4187826d1db20f5455b8c550afa34dc4b08b7b17020bdc17a87ad115e1eba76cca1913762b4451c826d1db22b1471d8ff71a6e0d6c4b3896112d621c444d8b811a862d2c777814b1ff9396e3ec901287cf07341f389a7140a28bc15b8e5b0a8e3c045568e271f320d6c7994f018a0e0adc2a38fe287cf0ae41f348af844a3e421f3cb89039a0f9c4578fed145922be2a38fc918590f9e0e683e7115e0f547fb8fd115550f9e2be83e687ab0f547c38fb2915f073445785bf1db23fe43b689a314023f3a76cc5071f663ce42838fb31f6d22be28387af1f663fb47fc41cd815e07344ba8871115e2b4c5178ad10cf61a045648acf0dd21efc78048af839a3ad451c82b5115d3a0604c8cd0915f22bc0e68eb5156e28644dd8a391ebe3b647408ac4a0231df45784f938a3214542bd8f10915f170c0e68f5f1f2622bc57846258ade1892805cb1919562c243ea870d08aa12da73fcae90c222b6a457ca3912f61fc40578e97152a1efc4578ae30cd62bb2457caed1472191415a8ac5143226ec4bc8d4312ea2084438897304da1a0c4e68aa707f218ec32086e3028e14045748e7f051214cc781861f015636b44574f939d6a07327afc1cd12ea2ff43be8a3b1cf22bc2735c4d91a1e038c2f241cd839a2b4c735877d1c793a861fc85449cd739ac05746258172156a2c7c55b08f615820e6c5c3039a2bc405787af06ae2a543df8aed085a39720e6cea11476170c0e6858f0c4a2b1a2c7ca3b056e32644a88c0b197a141c4ac8d43027a151c2c7894f0c921ebc3d582b7181626fc50e826d0f022bac38b901301563e4a750c5c31ebe02bc3d78357144e1efc51b842d1d41400e2f284810bc119760c8865c9f43302c7c9c28902963e163ec850311823dde1e185329ebf170c3be87af06ae02bc7af862515121efc56146259932254445f8c0b04da140431288c096c3193c5b04f5f856e32644a88c0b197a2dfc4ac8d43027a1eac3d7842d0e1a3a141ad84d32026177c58c856b1ce53d46076808d01493c5e13683031c460bdc71ac87b112137ee1368dfa839b07345698e3515a139ae3d7835715161efc567842d1cd538d651782b7155a09b405780971cf225445ca8c0b0512051c0aa8ac90efa1e6455d864309fa3c5a4a4c26d1ea107360578e351db207345168a39145613f42b482b9191507363d7835706b61eac15a81cd1572267c4fe8ab71556)) (q (ReplayFast.packedGroup 6 0x415c75a4b9d87ba2e72745c7c71d15416e3ef8a6c877b3d2427d83bd10c10e0615a809707ba0e0282cc68314b5415e3e3877320a60ddc34188d0a0ab19dc53150538f8e413e29d87709d6b1f1c5c18a688e7b1cf451d8a391d6a28ec825c5c90efa28b275aca370ef628d475a842c9d273a4c813473d8e7a413c825505186b61c3c3d64bc38de62f0a827c681208f1a0c5534d039a06411a826c027005626842d1852c9a07021c0458d030c19412e576903d8d0a2a9239ec73d207a1a0457885c90efa2b12824c61110bd411e043808b0c1541162d18526a0871df450050418efa2aaa81fc5350b463eb281ecb6115dd40de30b88c096c31724816473d96c240dc39e503b809a232a81cc5610ab202e42b88b169f2b09b41868f94a06f02bc34082b504da40dc3d5897512e623ec4388eef197a28644dd82b520722adc04b8c9d09f60a2428a88c102960efc2428b16a07314d42d18e5d0efa2b1428088c10c223eb456d50378e0a397281ac289206702442934b6195da2bbc5b087af12ea40c65fe8e7896c32d84817c9511cf12d862118a1504da39e44a7864917021eac817853311820f0c5b0502f8a0240b63be8ac2a0570d5c8138ec30f5d40a615b82af1529409e1818ef0a04b255455e5023812e1452810c5351d4b164c7d6473d95e21a0457740af815e07345248ea51bc21cf42e187c514820d5c5248a210f5e407e4bd87f1203b0aec806473d839a29242e1873ca037403c80c8cab0b021b343c650198b06405e18987908e7b02bc75287890fa207345288de114922884341873c9cd739ac77e8b1aa01f0c44805c6cf0f1d1cf639e8a429ffb15f47fdc5e116bb23ec5ae4ff98d6a18ec1e887f28e7b403c5f88a450afa1cf46c74cef91f6350c677473d8e7a1cdc7fbc5df1fdb34843c64de19d4a1e240e68a49015e1f3c3e585c31bc21ebc4ba8bfd14423b845294de19492170c6f04fe786221e3a6f0ca5314421a146f08a429fbf0d6c3f18ea312660c4438f8df38d8e1e3a6f0c35314a629245108fdf0e021d1c3a687ab1be625d44b98979148a2ff45da8d430afa1db43c885e1055a0c046f04fdf947a2884529866f149a19ec525835313d2262c5248657031e0a94156876d12a2253c4ac8bfd176a2e046a18dbb200e15f452283f91ded3a960e68a49015e295475287bb0f6e29442e18a21148209441ab8a490f5e3f5e4bd87f11ac70aec6b14ea5839a294c51082c1039a294c524876d129e2e040578ea51fae2902752ca550f7e29442e1876d129e2e042168ea49faf0d5c6164fd58796123c1ff4d6586ae35927e9c4070a651fde3fb87fe9f8b025c14485191eaf051c7ab4f9f89fa1442786c61d0fb936e62038f7697db024429548898b3a149a1dec61f0fb9073605781cd077a269c5028a2f1b722b4c78687c515160d5c1578889155a2fb45fa87ad1f3e3f5a5f6c2af061e09b44ba897310e22ed443d8f3f1a6e0bdc2b985851f49222615783570a0e222428382af06ae28144d387af17da25d44b98ac910e22ed45a58feb028e151c7e94f0d877a02bc0e68db915a628bc50289a7159e3c347e28aad1faa2fd43d6870f1faf0c3c13682b51f5e21dc4b68d370ae63e6a7eacaad061e28144d3826d12e62ed443d8d3705ee40547e5c5730b0a161c7d14c2b827630aa7e2c2b51f8a141c444c8890a8e38f27e4c871050d3f1618787af12ea25cc4388bb50f1e1ad43648ac90c7a051c15a8b4a9f3309b41878fae9ad3200c42c830f04da35a279cc30f10da21dc5c0896d0f5634dc3c7870d0b0a161c3678ea29e1b073405783bd1b721f4453082cb1e1910161ad826d056a3e646fe8b4b202623bc3ff814b09a21f74202900a9e1b207c5304db9945e281413682df0f761edc5458acf06ae0c0c1578db91d27224c448888f10e221ec5c08eef12de0bd45fa87ad029608941eacb090e0a3c321dec1cd015e0f541de8e93145615f469b896712c220845c08c2d06ae289c3e28a370b861eac380870b14663b5e79c86549d270ef41ea8e931fee30b44c389e5061e09b47ef4e93877a07340578357144e1f141ea85c3146e0d5c5138a2305960c3c7498d3712d6350c6878bf114513a4e51b856d145a3b5c4b98bb50f1e1ae47494ed7946e10b4749c78114690ef61ea81cd015e0ef47498ff7061e09b47e487af1f8a3b5a793cb731a6d3b5e15a8ed704da3f5c7fb899f1e4d3f2615a8ed704da3f5c187897512e621c45da887b1d563f2a749c30f04da0d5c7498a871f8b15f469b8fb992ce21c47d7c2b516393a4e3e285c31d253e465b982869daf27f42be80971dad3a4e1ad830f04da0ad47eb8e9312ce25844b5887116f6226c5c08d431d562d2c1438eef0f56052c04b89fd156a10b438690131d463cd42bb8ffa9d2709b415a8fd706b60c3c69b878f0b0215f42b6899f13fa2ad435c86cf1d46200c38688590f5625d44b9887110f635a65a58fa51f210ef61ea8789039a02bc74987d10b860ad41de8ff70f5e25cc5da8fd4877b09b415a8fd706b60d5c4cb89f5077a2a242b68faf1a6d22ce1fc8528877b0d5c4fa8997056a141c2a38d6911661eac4ba897310e22ed45f883bd150922ce1ab89f5132e09b415a8fd70a0e0c3c3bb8539150a22cc4b3896b10e220846a18eef1dfa3a8c7d584b31eef140c29948b380660d5c4fa8997061e) (ReplayFast.packedGroup 6 0x12dc83690708a5f0ad42138357089e0c3c1368b7d0a5e259c43882870122415c2e48a891fa2297a297c357096e41b41ad830f04da176c69b878f201e1b3435c85551bf603744368b7b05f61734809885303b604ec297885e96fb2a1c7e88a5c8aab23bc2e58ea2889f109c4db8a15089e155429b8b7d1569155650a89b70aaa2df615a830f04da2df44b3896110e22dec5c08b4b1dde0bd43d68bf50296089440580650fba21647a94b7d861e09b469b878f0b0a161c5be8803163224ac78d86d712e221b45bd8b8105ea1eb45fa822516113c6e1368f0910e23d247d54f0990fa25d47e74555856a2ad450a89b7061e09b42ed8f0912ce25844388b7b17022d2c1438eef05ea0bdc3d68bf502960244112880b00ca1f7482b88591586076c2aa8f469e1328544db87418b923faa227ca15136e109c187826d0bb60d6c1ab90470a6e14ec55a8aa51f5e025c2e6905f10ea1f5c4b38c05105a34dc63085870231109e187826d089e14dc29d8427183e1d043d7897512e621c44108bb510f634dc3c7900f05ee1b3415a826d061e3aac06e87ff1696052c7d287dd0ae6153c7e98a988e830ad4136830f183e40ac000874112ce21c47d78a871cf729746b4c7c71705307e03f89fd183e27e23a0c4551a6e15cc78d44558d062a62213c30f04da2ad45528faf012e13ec43688750c922e8c29984270a29113e1878f092056113c3d7897512e62ed43c786b50d920ad44388b4b028e18f43b887c71519113e78482b506b640ac187826d20da12dc22a896712c221c45bd889b17022d2c1438eef0f5610b40a5870d1612214c0ed82fb01b22c6479a87d90aee39ec22744b793ea3f444f64455861e1e3c35c86cd1a6e403c815906d06b609b48348ea30ffe1c343d5897512e625dc438887b169635a40a587dd0a0a115443083c30e8212da836c98f1fa2265a78dc30f1a6e1e3c80786b920d21b341ad90631e721c346b48f1b0f5541a66fd886d17021cdc3d54f09861e09b42ed89b7142a411c3d7897512e62ed443d8d370f1e405417b82b501ba1224401892b0ffe21c4136897116961b5c0a587dd1e123d24477504786ae29a45498fd18f8e1f7a202c73d015e10147e890690b920ad48235067861e09b469b900f0b0e16143f28b1910562c24828897310f63d8a823c681208e28644dd906712c23e6c83750678d0241b4823c30f04da41cc4b38871208e419a839ca19137641bc838c5cd20c9307e04b8faf183e3182837d047156d41a615a90691fa21a0450c89bb061e09b483785cb0a960f564b3896110e22dec5c08b4b1dde0bd482887ad02960f522a5c5cb061e09b469b900f0a9615dc2bc82f716322204584897b20a141be7e88681143226ec187826d158a41bc4b3896110e23e6c1438ab70122415a837cfd10d0241b650c89bb061e09b42ed8feb1f3641ae4368fae9f372e048288bf51f3541a615a8fd10d0228644dd830f20d221dc4b68d370f1e403c35c8fb1158a172c83050698d020c3c2e4826d050e0244562905720cf3ebc55b4fd1861e09b42ed8aed136e285415b867b1cf204f44a8894f176a302c43d8b811a6e1e3c6fd8489100624ac36b8f331f9f0bd434987ac9e6725445da8d37061e1e3c2448c0b056e37ec43d835b1d46172c7998fd8880b1cf4057840520ce1a047e78fd1208f14d48235067861e2bb44db8a15056e19ec73c813d12a2253c5da8c0b170234dc3c787af0f5637ec2448ea310061c5c49586d691670d6c15b813d1cf20ba479985731e451016057873d11660ad420250659a6e403c831c5870b0a3a8a830c5770af23a8a202cfcf080a3f4282dcbf90179412e4b0889b0ab13f463408f99156d3f3e187886d10ee2e044b687af0f5610b469b878f201e1a043868ae90d9a26ec50c8ea30af2270e3c08ac4880b0c3c13685db050e024482b84050f5e25cc5da8fce880b09b4187828701223bbc122850705be3f444b98977176a1a0469b8a1913862b142b385770a5a0fe42028aa69fbf1a0450c4fd18f561c341ad8b4b02963bbc13682451bfa3a4c2808fd112c2226c3408a1910163a8c3ee8577089d3f46136830f1fa13f3e7e78d369d271a0456248b395da0c3c13688b3156a39e44a88c0b1f5d22ce33d8ad9116621dc4b68d370ace1a147d68aa491670adc187867b15b209b414380910d0a22cc5524b6188123f7a39ec0af0e7a2d8451d904b1d253ece28a8eb5974621aa749c26d1d26289c1ab83030f5e25d44388eb50a6e28ac75ec2b116393ad63dc8eb5055a1dd275ace93144e0c0c1ab826d0f5e25d443882870122411404b8a2a9d271ee475e4e8989f628aa5b0c73d04da02bc7448eb516c228745778a9706ae0c0c1578e9296c32d843be8fb2a04f0d5c8134fb384da17342e48a8914020d5c18182af204e224c448888f10e221ec5c0896f050e3bbc17b90510f5a052c06c8b090e0a3cd275aceb515de1f1c7d9905aa0af164c2934fb38a763eca7b0cab3154613ec04b8f609d6b1f1c2e48b830efa297a744c73d015e3ad47448aef20562a5a744d0572056265c4fa905d0a6e14ec5438a8520be25d4744505f89f6025c15a826d11f621c44308515051232f477783db077e3ea227ac6070c1a12f427a502b855e40aa82ec7b90ee1415e549835706060abc3d7897512f621c43f8896f03460e1a75ac73d015e))) (q (q (ReplayFast.packedGroup 6 0x9144a78b810c9212a433d828514122af461d814b1ea7216c3d544a985ca12a433d8c3a90f30f445f644a9856e39e44a88c0b197a09b4122894f1702192445f813d0f5619ec50484a91579163e3de83530dd21e9c2d185970b6a26847a943e586ae0d4c1de826d015e0f942c789bd14362bc454a87bd1ece0c045d385a709de1bbc301860d0b760e943ae870110f23eba7b3c097056a1df43bd8ac515d213f47cd8adb02aa3d9a7cdca1b1349163e13682b70b1e0c047a349c189de18322c7c2b704da3d1c15b867b0b1e2b7473c8951172a302c64e856713813a967519013090a13fc28a49c186a60d5c04b826d0512051c54b8a1f138218f42c5c7c90b161be22c7c67b0b1d162e090858a8b1f1ef468184270b1e1df461dc5c91579163e15b902f0f7a1ba43d3856704da163a4d2c7bd0dd21e9c4e78ea48f43098c1d8458f98162e547e24427856e39e43de82e506160c341ab835304da25444a78c0b117e2e0412287ab084e159c2cb86d5157a1ba42c746d589fa156a2c7ca89134a3d4a213c7a70efa1dec3748abd15ae282427e87170b1e3a8a1f2c35706a60ef405783e5137a286c5788ab714d62a543de85a30a4e109c5d384ef0c1a0e8c15244278f7a1e9c36a8c0687cb0d5c1de80af07ca16ec2138ab913fe268454387bd18de301c61d87a1174e13bc3014f1b8cf62aba61dc7bd06ae2a1c4d089ff06a63c6a213c5bb06ae19ec61d8f990d0a17242134f998f7a168c8268d030c0613c42778ba71f2b1a145424c3b8cf630ea709c5c9158d30ee2dd8e130f7a168c82690451a06181c61d87a687cb0adc1de80af07ca28744fe87bd0b4619ec504873d1f0b1ba43d3454b8cf628221f2c35706a60ef405783e50cf6152c55c89ff13422a1c55787bd0dd23d4c19f8ba71b5e13bc30683a518693d4e3de8f1b8f4e3a966d78263076217fc3b0454b856e0ef4057854b0e7a19ec709cadd143e00dc6078c1f8d0a2aa239ec7bd0b464134681879f1c26149c4ba80f90f561c043ac8757041613bc02e454b8e7a39e415b826d12a2253c605864917020a1c14287ab0122052c42d854a9253098c3ae485b8a0214cc7c284b320250f96180873d20620f9239ec9bf133e1ef42d187a70dd219ec4d546d581e6162e1d887550c190f9673c89750f562394172830b061a253c32483e50953140429985610ab612cc23d8ea2884f2b1c56e8ea515510f96185830d056e09b41f29013095202442a584268953253c3248fa112a10f964a786490f561cd438b84a9095e12cc34285330a060f94213d04115710f964a88c0b12ae0adc2ed842707ca0a24048854b8a4e122e2d18593158d0f960a581550fba1f5449487ff11421b541f2848a884f254460585670b1623ac3ea814b20690ef613680af0e7a0c3c1ea89e5130e28dc1de854b084e307c3d790510f5a2fd42e48705012e0194833885912ce25844388b7b051607bc17a4427930e27942ed8a2b0a6e28e464c842712a23c6c3d7454b93ca0c3c136885b183e1ebc82887ad17ea1c1451a854b12ce25844388b7b05ea0bdc4008065105621640f78f950b9202f260fc98713ca0c3c1368c1e9e8f025c7f04c1f92e62ed443d8d37201e3f2c17b485b930e2794187826d0bb6216c51c8c1f1e3625cc82887ad17ea1c1451a854b12ce25844388b7b05ea019442c81ef16960ab43ba82b10f8e289a0f7c12f03de076a2a5c98713ca152c79cc7811459307e4c389e5061e09b43d7897512e621c45da887b1a6e1e3c80782f505ee037436686c911de200c2a7883f10c204ec0ad8b4b163b02b4145485b930e2794187826d0bb6109c82887ad17ea216c4b3896110e22dec17a880b107a0ae43398285025e07bc0ad485b861e1cdc3c74427861e09b44ba897310e22ed443d8d370f1e403c17a82f70d9a1b2406e880311de20fc2a788610276056c15c8284877b28dc4c389e5061e09b41ab8a23144e109c7e885370a7628ac514809709f60ef43d485cd20ca259c4b488fb10e224e464e85150516418c36781f508561d121dec4fb012e0d6c187826d1e720a2c403880b00ca41944b388fb10420ef443085150a6604cc1ee83bf0816216a403c70d089f10244034427946e28e4213844f05722c74515898713ca1db44a88bb520e12c7629a8b1c889f28dc15c844e980719cc518444f861e09b42278fef130e2794838444f861e09b4515844f1456261c4f2830f0bb634dc3c7900f0d9a1b242aa8a310af228b47528b1d8cfe28a2213ca39146e0ae421344b78266056a213c98713ca0c3c136842714563ce458e4427861e09b4213844f92ce21c41428673028e19fc5188c031451109e187826d0f1e1ad43648a310e6e1eac4ba88711df60a121eac73d015e1014213844f096e0f5429b853b00020ad4136830f183e11547dc830f04da3e6483543d5856a0f5278dc30f04da2ed443d8d370f1e403c2a582f70d9a14be06e88ee87ab3c6c2978001061e09b47a383d50a5e00047cc886d1ea53e6669b85731f353d4e7cc852e9e8f018c2e58f9c8a5f00042978f1b930a0c3c50487710f8e27d48138893112221c45da8b7d96961e3c3a0c1471a7514be187826d0bb614bc1ea87408a5f172c5fa888b1fd512de2278427096e14dc29d826d061e307c00084550b9a3e6443b896d20c912de213844f0a5e0c3c1368fb906ae) (ReplayFast.packedGroup 6 0x162c2b38587154e318408781190c0e20b42dd87d708123c3a4d2c3bd015e0b7c1c087890aaa0d243e48d03006e0ad4187826d134a2adc6078aa71386259c4b0887110422d2c143814b0122359a72ec5cb187d359e82b8ac513762e765c085010b9239f45ce4c7d9bbe14ca4e1c30f0f1e1ad416f878906921f246818037156e303c5538a6b06a6359c31e820f1afa05ba4d2cb7d0701162e18783bd015e34dc3c785670d6a26922aac381061e0d5c1de826d015e15542c582b51e8e3ebc4e18a9515b621dc25487c913bf25b4278878f0d6a31f24e1c507061e09b415a8f47012e3ebc436887510ee2e8c4b68d370f1e161435a8543077f2e041ab8a950f922864311842309e21d5c27d87010a2a217c3d583bf07c6173445190128b1715541c0858b10b70c3c13682b51e8e3ebc43b896d1a6e277c2b989c28b1715542838381061e0d5c1a983bd04da02bc15a8f47012e3ebc50d8a9510ea21dc01b87c9180a25b469b878f0ace15cc35a8ac5134a2a9c6308e5d021e0ec4306860704ba13a427785d100220ff431f455587020ef4057858b0aaa1a767558535095115561ab855516fa2a522aac30f04da176c15a8555156e27f44cf8e79027a3ccc4a8894f176a302c43d8649170234dc3c78cbd16961eac7ec814b10b5155615a87c9061e176c29a8b7d154e00cc34e887310ee2f244b6878f0aaa054436381f915d219c40d48ae302f2307e39086568aab21dc4b68d37061e1e3c24486b510da2e0450c89bb0c460d4c39a826d0ce22b8c31e8c1f012623bc2aa850110bd1a7615a830f04da2d2c1438147029602447608d3712c218f450d89bd0df2169434e4ec184da0c3c14380911696052c0a385671a761e3c4b0863d0d3b2e045bd8a19143626f44dd87c906a61b6c37c8ae902420ec407f8755016e182417d85bb0f561c5c34e901310be140c3ec4b7d856a0c3c73c8951176a302c5be4e918e822d2a2c5c357077a02bc2c58a9506ae19ec5468a8713ee00dc6078f948b17162c59dc0af077a0e047558b3b09533a442548aa69d2319ec7824b3b96763a442b389671a6d3aae78d8ab69d230ad44388bfd12e21db456d4b3b89e21f2418786030b762cec4368877170225b43d5878f0e021ad43ab4b3b856a0c3c1369033050d14b6013802b0a59162e05783bd0f92340c01b858b1342303c631458b856a162c43b895b16761db455b4b3b815e0ef43e48d03006e0e042c5887712da34dc2b3830f0f1e1ad44d2895b056a3a4459d45558912200c2aa892b0f561a3c36b4e91861e21dc4b6878f1a6e1ad42b387c906a618f48198e5d90ee256c73c8c1f1acf19c45714c1f90ee256c43a8c051cf23184535810f076235f4131816e96771db455349a58f92340c27884490c1a1d843ab863d098e047c12e8263001e05ba2c5c0af077a1f246818037056a0e04187835304da2d2c75581470296269459d858b0c792e762e485330816101c2048a0d1cb5162e3e48d030df216942c54b3b956e1a1454c49a58f92340c1a984f1181e27f431e86b50db61be42c589a50f1e2acc2cc81210ace259c4b08aab0c16218444d8b810b7618742ac87ab095e3c824d2c9fd0f92340c1a986b50db61be42c5878f1566166409089611556182c5c085050b761f643d5871720250e061ab83bd015e0ba43e183811d210f9629b87de87030d5c136838106020f945a7853b134a2a1404b8faf09f621d45d1851507a20f7454686e90c7526963e183531ace26945c18990934b14ec1808ba70ef626947d7886d10ea2e8c2838b3b09f6217c3088f6096772cec53149a58f861dcc1d08c3487cb1f0c1ab83e487030d5c1368c1f169e14ec1c0899913ee2a1415a809709f626945468155173926963e186e90f4e17dc6d7858f8ec2082431e43818a761f0c1a98d67134a163c4d6899d02aa0e022c7c53b0f8639742c787a69cbb1f0c4d28c0702420ebc16588d10cfa298a60fc7c307cb2d3c29b8ff285d30ef413680af07ca0ba41808e5d15e20adc60f8f4715713976180835704da1ef476089bd14362a545d384ef0dde397455b8f6715b631f67d7886d09f6217c63e87569ecf2adc3be8ac509fa3ebc04b8875174614547a9c3d10c753976377826d1cba1df45628501056a3c9456d81550c222f1c4b74f2587f618ea760c301056e09b473c895118160a140a58245129e2e04324867b1d8228243be8abd18763d4a760c301056e09b473c895118163b041424ea58b961eaa213c5a30b4e165c2da89a1174e2a1a174c26d05d228744df8af1056e39e409e8951129e2e546058809170232f460f8ab9012e3d1c33d828905c62b740a58c9d1d4a109c77d4f238b9a30fa213c6b50db6109c5754c1f8a6a307a174c35706a609b41748a951e463d9c55b4f238f7a14d42d18aa70f4e1ba4254c67d15b50ba617484a8884f1c5c3d584ad0d490ba61ab813d0cf60ba415b826d1cf225446058245129e2e041a984270ace17ec2cb8f9d151227d427e8f230ef623047928a909f3b165c2da87bd0762098c6d789a51359109e09e867b05d20adc1368e7912a2302c1228b950f7a1e9c3be877b0dd22af456b8a09141613f404b8f471182144c213861f0b963a922c7c5fb1f3912a63de83570b1e2a1c2d1877d0f4e1ba42544f9d87623e6e1318dae8b1f163c3be84a9856e09b473c89511816)) (q (ReplayFast.packedGroup 6 0x4212848d0911339426e38887aca133133484bc2430eb5425600d826f0fa9424e61988eca123273c33c89ac8a5b0024003800b139e26b4296892f13220094014867b1312070c0c5866112013f3e27487568a5b002c0048007212226a429689411e371ee43b9452da12226a400480070016273c4d6852d0f86006478d867711e514b684889a900160024003852d123214ec3bc452da0f6266429689a1212226a40048007001617544818319139e26b41ee87791f9e1d9c04b851511ae23ec43b8967051a18c45874ca18afa3282848c009000e002c2ea8903132214b44d08999212225041528353000e002c0048e4b20154246004800700161754481852d13422664846c57d211336146414ca1994241ce3b38c9a8a5b26640058009000e175448190730ee62f944d481170b8614b43db89410d0e34862f08d21190514b60058009000e00644cc90730ee6176c08b85c30fa23e5447390890bc217942b384d90a5a14e448c5089932223d45c0881f211541ce84485db0016001c004892f139e26b42ea89030a0e266483d898300361db44a8894f176a2e048468941063241cc1a98bf70222320c587908b0e7a1b44477508f86b22c6a846d0890056009c2d1852aa11717243d750898016001c004892f0baa240c4cc802b004e26a408b908912823e5447385bd19be3062844d07b13220c6440f8bf6a10f320c4a05085a0fa3d9c4808019139e197c4d6507b855a273c4d6800b0012001c83d89bd0baa240c15a82b11312251483e8f671d21420e32f8018a10315f43f9507f8a76111a83ec991004a00a4245507b855a009c01482b90536263283cc57d193541de04b904ca0eb08f40ca5073854a2642838c251070e41be3c7906d976a2242835c195055541a6162829aa0cf025c4d0421b844e086a832c98300362c5a096c137025a0a1210dc21b070d129e2f384a709b9418e2b98790a0bf1edc3b8504d89fa15cc2894ee9862a3ba20fac315050a07d41c350478afa320a820c83d02b540d64488bb5190540ce18c83869f5305447d44f2f862e3cba5fbc76d17ee0e22818c5cd081214ca817c7050f59328618c80970afa0a1c438896719051a1e65089a88b8317043435027812e3d92805c77f11d93fce3e287789fdf3e443c74feb8e0a2cfa7f0c7170fad3f6618f900a9fa721ac3b48ba310ee145431982889f2b00ac0138f94989b1efc6264fcf8a7626747e5c3dd13853f160058009000e251c29b904c910b16143c6439185360e4414e43238fca22141914fc390be253a7e0c02700520cf414e4fb98baa26327d5c2b91e8d120623f84810fe53e967d0838901c6037c6684fa181d2039466848078b9a201a7cec11901693e6e1878e0c9f33061c1b282a89943002c00480070ace15f465089469f2b16742954629976a18a43c6450f8a1e0a22314cb95118218a42884f83851218d428c4f67804a00a47b0c265038d3cd63e38c0c9e67195432d872903253c8630986150fa93c6e02a802500523b060e181c7046209aa748ce9100313aae2c28b169d23197c4804e7d822e327472dcc430bc1359e1ef8f82997b217c4b04c6f86ae392a617c5c313b1303e1088296973b1b4c18d879696fb1b9c372805c96c3016402b86fe9677103c2088b0a93bf0d0c1a2805c938713ec04b88d591aa14524d2c4f1089110861e48420826b088409a81d892770c74088838e91671d9414248b1820a048a42dc47907c120de503800f001a24ea416c61504de218239ec31f0da61e3a34ec61504de23022c5c2c7054512a658c84a88aab0c3c2b984b1850e2e6428944a989622c22245c18b059a070a1dfc7c517050e063e482b504da13c41c083bf012e122c0aa828910da21d443b8b811746256c3d785bb0c06159c73c851315e213f42cb8ac489171f246818adb15ba26b473c894f17021ebc3d685bb0e02180c6378daf180e24a21dfceab09e21f241bb82b504da122c25483bf0f92340c56e89ad0b461e9c617860c89530c044b7815515b62b7439e85bb1f31122e43688771702256c3d78e790b762bc42d18602877f05542788289012241145788e79129e2e043d785bb0c061724245438189e21f246818c0f08960f4401583f707022bc455c80971cf225444a78b95170214643d785670b76180a1c0c7c90dd22e9c3d38f9b0ec104f61c08789077a02bc16f855506921f242c583bf027a2b6c187826d056a1a744b8887713be12a209ec5db0cf639e409e89ab14123ccc459869c877f2df450c89bb061e0d5c13685db106e025c7d7886d10ea21dc5bd8ba3180a25b469b878f0ae616142c386b5077e2a9c6308119105a20bc5fc8fc2906f0ad450c89bb061e0d6c13685db156e14d4553803310b6259c4b08871116220845bd8b8116963bbc1438cbd029602445ce8ac50b2614ac1e889a5085e2fa48098ea31e6a1f6423b85030c3a20da4d2c4070812396a42dca1913760c3c1ab835b0e6a09b469b878f0912216c436887516f619245c08c05134a318404989c30a022e742e4885f0a66186c5b087aa938712247e049a581c60464416882f0fae230c2e684091bee162242dc30f0f1e0ad4748458b8b160b7c1c087890aaa0d2442d8b3a8b170ef405782df07021e242aa83490f92340c187835706b609b42ed82b5006e26947a380971f5e2864436887510ee1924602896d1a6e) (q (ReplayFast.packedGroup 6 0x1d6284fc2cd0ee5425635b86a0a12725ec3f88386a0eb0a9c83a82a4a12303ec6359087802a029a71ace3505e9419e14d829701f2419a842c29720fb0cbc198805ca0f70a6c14b863d0c8203e424d906784260172832c5c30f5614cc25984129f8b1e343c886cd062632aa7e0c2d3006d3ee601b84449f2b127407e805c9eef14143ee4f3b84621d6a797c8bf0ab21b543d784af01b208ac400880b161220ac3ee8f71017609c44604e438ac2156406e8e429e4f1e9c295863905393bfe27885350c0538ae0c48656910f1f1444383af02360172443c7c504c60eb21aec30f063e0d744438caa899f3bf42ef85e1099e038458d4e0993de003c0068011128536c63df82650ec136be7f287910bbb17745fb4da78f5a2fd410f8b089b3b13c43e4860c98db195c32a8417031e00c2631c04d125a1b5a26bc4d70af6241a603c1150afe17825e9c703149d2f0e1278b1a93bf0ee47bb4007800e277a5d3c00717852df60038b7c9687001c79d4b15800e38aa037c00700dd01b6003806c80e3001c038402f800e00ba018c007006125f6003897c939f001c6d846f9800e1be24dec0071b5d26c60038e08935b001c6d349a9800e31b24ccc007180d26560038ba69323001c5a1405d800e01724c6c49b07fd26162e487aa9307123c236492f81de0332343c20303c514b6003852c87370cf41cd868691cf03cc1d847f581ee04923cbc0fb014d1a1e07982988bab09446b1452d8e021c2c4be8900880b0a6414e82d302e10f9618c879685d30f7c1ec8b1480ab13c4222402b85920d7c6e14029829e09bc144401b8a763fca005c7c707c900267938b4a800f002c004800705d2264400d898d058e24bc4e789ad058a1012013c6d3004b0c6c3c7401b8baa26c40058009000e1a1c4a3801b004e224c014899900aa0c544a0802500160024003907d1f8a23cc4d4824b129900a64e789ad13220ba40058009000e14b2013c2e9139e26b44c8800b0012001c3fa8bfd104221c44e789ad0036055c003800b00121a1c4a385d5136241ec02a831512820a147ca876711ce1db44de907d1f8a23cc4d4824b022e16f44a688971a862614631401b800e002c0048687128e17544d8907b17a601544a0801b17fa3674003800b0012251c4e789ad20fa23cc01386770031009e0058009000e41f4479905f0a72318a012c00b0012001c0128303004e23b200dc00700160024343894717a601544a0801b0606402a013c0070012002c343894700aa3d9a00dc9671126001c00580090d0e251c5e9805512820ddc13a85d513620ba401580270036006401482dd130626a44ca852a933b17242164983932217544d8818b11262e34711402980160024003907d1f8a23cc76f89a8803723e4449800700160024343894717a601544a08f9511ce17544d889830036009483e8fc520be23cc4d48539022e388c4a685bd133a087477f85e10b8215bc58d402591260ddc13a89910baa26c4174907b004a00a416e818b0382090c5c6838693731d24304405586ee17544d880551372259c58749b98baa26c483d800b0012001c5fe89b91b3b1db449749b980160024003907d11e6318c29c8d9c80ab273c4d689910016002400386b50d921afc4dc89270e4230c4390899100aa002c78e86570322099c3ad8db7086e36725e9c00b0012001c1748991128a0b2c49789cf135a0b242024687939e26b417489910016002400386870feb2514296c2cb059214b2343c097139e26b413a82e920f600ac012800b0012001c1bb8687062a3a44605889112a22f4c47982dd0496253433e89a9123214ec22584f11e5e0062343c097139e26b483d800b0012001c3fa81550d0e235c43b8955051a23b418c8f678efe2502343c09709f614544e789ad0fea0ddc174827503320b740058009000e0f7448c8c9d1ece14ec4d486870ad242427b3c9cf135a41ec3fa837705d209d40cc82dd0016001c00483dd123200ac012844b1e5e26e427889a91942417c4a04f2f939e19dc4d649898f72413a3fad07b13122f4c4a88959180a1fd25e9c00b0012001c4c882e9059a24bc83d876c8feb025c4e789ad172a302c3fa82891e5e053c5e983df07b241925e9cb9517a51fd604b89cf135a260c00d87670a2a0f7c1ee83d9212a1fd46558035022202d2748c31502ae0a32481c5010b7a14ca2eac9cf135a002c004800713220ba448182cd0ba9268628085c9191d26560058009000e159c2d19086930b00ac01285330bca100c26684449207273c4d6800b0012001c33288f28bab1984497452d925e101633d88f287030c84049828c85d314b474882e9139e26b4296907b1322002c004800711e60e0400c85d5130a240a1c0c00b0012001c479852d1322002c004800721260ba4842852d20f6002c0048007070226f42ea8ff3120614e429d826d061e26844d4857d204d0e0617489cf135a41ec3b68951181625c47dc42e9a10a14b483d89cf135a00940058009000e25047e0890317ce24bc3b689511816427c4ca826d1d2223cc20280af02aa0ba41c082890a6a419a748c9cf135a2644012800b0012001c01481c31ece062c748509f8a5a30cc4c8509d84620eca848c8e70efa2502842c52d212226f45b180070012002c2968be71282273c4d685d512064214479907b132200644c2c985212542160058009000e) (ReplayFast.packedGroup 6 0x279a649c8cd11f62e044b387ab0e6e1e32646c31d1787161c3c84b978b0a0f6c288424984922f0a23cc479011602240438d1b142e323430485bb172e34143d54b9780d6019c045808708f2323430485d90b76346c50b8f47143e340c27d897512e623ec4108bfd176a14cc4f7840319262e5c3c790e9077e27da649c4fb0a0e022c0428a1b0a861db40568c930a2932367a38a1f08f20224043856711ba286c6a3897512e62ff45da8b010eda32343c84d4788f2237468d8a171e8e287c6a3850708f2340c2a18a1b1a36285c044808716021db44fb82ad0766371c1a98d4e9a8f159c045808912a22ed43ed878c9a373d1c50f847909f6022c043807b1302360c50d90d512a2253c5ca8bb51702192487589eb1aa227dc15f8cfd1a8e16ec304856721c21e343c88a0f0d9a0c7458c8d1a9a8f1eac29987010e16351a875c4fb1e8e287c6c18a1b21aa253c5a68b8112a22ed45ca84790116021c03d8981193a3f642b385870b0a2c643048b090b761c3c3d54d5189f63d1c50f8d83143643544a78951176a2e5423c808b010e43ac2dd860921c23542875cb810112021c3d7835313de0b0c1d950e18c8a159c8708952a1a343742884d8388f2340c045808711ba14ec30484fb13f616ec46c8a0f13de1fb47a947cd80d6019c3c285d888f327bc3e68a1b00ce01a40358f47143e11e42b98a031b06283c3f690eb0f864342875c7cd14361f0c50b8d83141e1fb44f382c70eee14ec34189fa9b071f3450d87c3142e360c33589e6a1d30c246ba50d180d2019c0359005077a35d26c1c2cd0eee14ec6c14d198112021415682bb0562279c4f587ed141e197c68c8a0a8f9b1f3415f89f721d227ba3e6c9ef0eda253c27d8b4d0f9933f618d86cf1c191f367a38a1f0eda43a44fb894f1702019c034806b08f215cc501807b0f9a42bc58487ad0e3233f23e6c76b1e8e287c3b690e90f9a27dc4a88c0b08f216142c3807b00d2019c4c0806b16320c6c70690d10da61b1c0fd8a0b14262de4507866f13ce2f646579004a1d31f248728a16a1cf0b246e150e58112021433386811a693dd625a8f74969b19245c08b4ca15f01ec1ac8b088f37059414e447989f63d1c50f807b130211e450b87c30f92286c4fb82bf160232144a8894f012a2e545da8b810a221e443c683d1090e07f435a8b191a36283c6ae879a9a3701ec7918b0916470d6438e87ac88f3346c23c89fb09f6022c04290d51436237429d90af089611241e88403164543563b68d451aa3199c507447980ce01a40358479140613ec7a38a1f1aee282c6a8878d12ce23ec2888c9d07a227ac861c64102d63d4e34189e69aa31ae467e4d1b89f63d1c50f8951172a2ed4288878d07a21ad4364879a88f33d1c50f8089010a35443e387c91436285c3398a0b08f21db47708c99055a346c4f344798b9213ec03d898112a2253c5ca8bb5117e2e04826851120c61e342ac87ab012a11e40fe870d0e1e2c6a6a8c0870a8e16d4045806b00ce176430285c91e8e287c27d89f71aa2282c7a98a1b0a761f0c4fd8d77142d3d4e03d898116020afc86a4d519e8e287c4fb85c909f6354450d87cd160225448618b951426144436d8f529aa313ec7a38a1f0f86285c6a890e392ea25cc47d8bb521c3144486fc78d21bb0f4461050db812e436664190d7808a413286acc8512a2253c5ca8b810a221eac1ec8f2ea1a31ad47a38e0d143d42a6184878e9e8f43443dc8a1b1e8e01a4033806b0b9242a2869c2b5138534565c08d14a1a31df48684c4192a22e5462050d1a1a2022c04390b78c12019c03585d89e8f1f044fb8f4706ae42da868c5970b69433e61889e69e8f1f044fb8b591601310615c8f47012e3102866c1f9070d432e2ce85b4a193022c04283f90889431e2a285289c0f302c5da83211c0e0a32862c2c90549430e27e857312a2253c5da88bf17021e34860c5590d221eaa85fc5450a4540ee81d84dca17b231c26e4d298d7234a2662c08b011201440298d17198942ee8368388991332244b050b1857225ba856c5011cde422a678ccf10c993d761378f5c9daf2e042c842f385e627ec76b867914153b5e17990ad141e35143b6894f1702192485890af0f561c0476b8fa7217301ac859c41d0ca93b5e76b89fea16342cc50f82f313f642b45078d450eda253c5c08951176a022c04485670f1a1ad485887ab0e021d6c85ac67f142d42c68598a1f215a283c6a2876d129e25445da85670f1a1ad42da86490b8614c4503859313fe3d4c85850b3a15a283c6a2876d129e2e04034806700d642cc37186e91426285c21685c90b8642bc5018597140d42ce17990ad141e35143b6895118162e54034806700d618ec31e83d1028e42d48028cb913fe42cc048828904da42de3bf89f2a16b27ec5ec868513cd42ce29388890b6933663bd8a1e85e742b41798953215e282c5078d450eda253c5c087af06a627bc155818b19b142be04580870b76170c3028a0685e742b4507808b010a0bcc224844b13fe100c1e890b1113a256485750b189f642b4507808b010e14cc2dd85c3140e18142b38511172a2544857cd450ed942b6322808b010a01ac33690a713f542ae2be8569143e42a63be8a02a14f1124210844a977b0d7c1618057214a03b407982ff07561e0c1178bbd052d42961618298a1470c2452b50a184ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x247477b50cb80d6005c09f90e88a7b108c29e805100a60684505863b1d4235c437e90cb21d514f623c8a1b0a7a0bca6bfc1a1141618ec7508d7ea16f11e4211876b216d43b64a78b8119d535c60d08a0b0d6a1b8c6b850c780260292750c1a114161ad43748d709aeb26b400990749ae316d450f4d5b8b8a16426a5c57d167935168718cb08b6b16d44ff84791a96281a677c96719de25aa64fccbf1ab50216044808518f12cf67f2878c95e70c3c7f745b58342282c64f8a1b15e623746a2852b07e632d42da8b3d11c535165798c9f143632fc02780a5196a2cf60098479140e01ac034806715e6327c50d8cbf200a2cf40448085038a065c1528353185a25cc5da878d219e35c44f94cbf8342282c0448085197d327e23c8a0700d2019c0358c9f200a32644a88bb51bb6280c8678d749a5b171461f4c9f8342282c64f8b3d1a5a283a64fc4790342282c3b58ea10342282c57f8af2967b2bcc0d08a0b08f2351464f801507e62bfc59e90c7009e0292875c479217d327e6a28af3193e01ac874c41d0cb532fe0b58cbea19f0c3c3c750c982d60b3c14b4b3d8342282c03588dd219214ac1f988e3083a2cf2864c1a11416013c864851f15fe0292864c04f1726029285bc54505e535c623c8a0700d2019c035856d216d351657981a1141611e4503807b00d2019c4c0806b1af60fe450d864115fe051c8028d45193225444a78bb51c0e2e043c68cb1185a2c3c706858104560d72579c1a1141611e4503806900ce01ac02989e7219e283c6b88a1b0d0a1a044fd8a1707f243245bc841708de3b844a88bb50f1a159c2b6852b140611e4033805100d6014c3c285d715e615926b8c9e7219e283c0d08a0b1af627ec3418a1713de0efc4fb8d6f88f2281c0d08a0b1af6279c034806700d60aec08b85c321d2063c6b8841d0caa1c043d5897912f6350c3f885e1201a35ba6b8c9e70342282c6bd89fb0066237423c8a0707e63bdc2958bcf01220d4c05a8d71185943a60d08a0b1af601ac32d841d002e0fcc5a88ef6a19f0684505866f0ce2286c6bd89fa9adf15b485b89f29abb05040b84d3583060a8a10ec389071e08741294d03802604fc4d64b9f82f22e920d0c1a113dd07c623c85c3140d021e044808705920d7c1d541a183e2286c0d089f70112021433d86611a6907c65cf81f113fe06844fb8bad17e107c623c8a0703e2283c6818a1f1aba352e2be878d12ce25ac6a18d078b863fea681c1a11a0627da0f8c1a113ee07c450f8d038f762eb43b941f183e206844fb8479140e197c2be8a170f8a2eb4044808707660ed41a98cc58602328e69587ac83e306844fb808b01121c043858a170f8a1d7a0d0c1a113f607c46a547cd8d6a357a0f8c1a113f607c44f787ed0cc6283a0d0c1f103421c044f783770f9a35bc3f685390c4611e45f88771058e340c4f987830efe33143e847cd88f2281c08b85c313de06840f8806900ce01ac4ff87cd19460b1c80280af1cfa27cc2be8cda8f9b1c0423c8a07011602243f68a0f0e161f3450b8a1f0eb615f435a8fed0bc1328e4ff8479140e045c4f781a103e21c043118d07219e284c6628ca29a0f341c00b9074a19f13ec23c8a070b8619542018533104223e42f0857d19b1357e2e184fb0afa357a0f8ca1b03e219845074d1783f207f41c749538912120c2f341f1943627bc0d087010cf6433a0d0c9ef08f2188c0d08a1b0cf6198433c867305e6279c507895313f6285c618818b0a821c8432d81f1086614aa0d0c9ef08f2281c2e1806900ce01ac87587ed13ce19f433b89fb142e43a480281a113fe14e43d5905f12e6287c5da8d5d161d06864f790eb0fda279c33e89fb0cee285c035806900ce43a48028479140e170c73e80970afa287c68b905f0e420682874c479140e170c163877317e21edc87489fea1d727bc23c8a070b86188c0288a0f0cca197c33189e7142e27ec1668ce51ade16d44ff81750ff61edc874ca1f184f045c2be8c269e8f0ac46504dcd82860aaa6bcc171027e2d426aec6c91aba285a6b5c13f02e1340e23c80ae8f9b1c2c50b87b71ad516d60448085038e04fc0e2447993de11e44ff85b513f6340c3e68a1b1af6282c3e18a1721d219dc4f347cd88f227fc2da89fb0a6a0bca2dac5b5143635e415f8f47143e1f344f9830908f2176c03d898106ae373268cc0e3071116d63e689f31af2340c1ab80870b6a022c23c89ff0a6e18142dd87c3142e3d1c50f83090f5e25ec3f889ef21d2279c1288d19070d43a623c89ff0a6e438616687769b9b2fdc706876d022225444a7895b176a2e043f88bcb21160e1c24481f911dd346668c89ee8f9b021c2da808b08f227fc6e68a1b0a6e1f343024dcd9af23734034806700d60afc3b6894f17021eac2e490b78f0a280a6e6cd791a063d1c50f807b00d2019c4c0806b0e021e143c18a0314261c1438b8a170f86286c6e685c9057e1db47068951129e0c7418d8bb517021e343d78577163242ba6e6c08b01121ad43ad4d838af215dc58c4d799a0627dc3e38a1b0f9242d26a3c0130199340e23c89ff1a0614dc29a8a1b13f6351c65289f69aa31ad46e64d478116021c2da86091a8e11e44ff8d030a6e286c2dd82bf0eda253c5c08d789a8f022c04385b5216d346e0a587d88b6b11e44ff85930b69329604480850cda1a146524d058d02) (ReplayFast.packedGroup 6 0x216e3758f24904f0f0473148178e5238aa3cec2c91f311a1e1dd885a8b6b07cc6154479846e3daa140c1410d0d069622384bb08950686027800f001a0044480408b9aee296a043c04f001e00340088944810b313c03dc04f001a0044007897c80d728e40c58ae280d3013c60e4067801e2d0a029c16f0c85013e042806b00d2019c02990050562021c0d08a0b009e27ec1408a1b1af627fc035806900ce014c802809700f621b40d2828c810f0214043808b143d0a060438a1f010a01ac034806700a64014625808b129d0696042806b00d2019c0299005060627cc0438cda81172e0440b407b93de0684505804f13f6051c32083f913fe0f4403d808b143501ee035806900ce014c802808508f2281c0a38ce513ce045c04b807b1036069405a408b80d601a40338053200a0684505804f13f6051c32083f913fe1db44a88b9507a213ec28a82810342282c0a3864107a201ac034806700a6401402789fb07f227fc620876c810f068450585b50d6a209c31e89ff028e0214035806900ce014c802831908f2281c1588097051a2e646504085810e286c4fb8bad010a27bc4fb80871436279c035806900ce014c80283bf07aa30cc4f940858342282c02789fb010e286c6bd89ff13ee11e450384fb13de0efc5c18085142e1eec5078a1f0e1602262be8d44810f11e4503808713fe209c7508d71142e284c87690d4810f27dc04589e7010e287c0448a1721ca27ba043c479140e15f43ce8951176a27bc035806900ce014c8028d3713e634e4043479d80d601a4033805319324012045c08b143e23744a88b950f392376035806900ce014c73c9004904f013c4fd81a1171e282a045c1990efe27cc029876b08f23782044c08b01123a8486142f387f214aa0f8c13f054d01ee6058b9500d601a40338053200a11e4503807b1302145428c87670af615fc788828880a70bcc0f881a11416013c4fd8d7b13fe014c27d8cbf13ce11e450382bb13ee27bc4138a1f0afa438c67847ed86a61932029c1a11416013c4fd8479140e014c4fb82f31af6209c4ff8a1f0f3a13ec4668b810c9207c429987ed0806338432a47ed8342282c179805313ee209c50f85b50d6a18f40b28cbf00d2065467642f39436013c4fd81a1141611e417988dd07f21502029c05314361fb44f740539712014a46ec1a1141618ec3208ea102d6341450b405380a627ba40bc47919f2281a3cec5b50d6a013c4fd81a1141618ec3ce83f913fd014e02981a11416013c4fd83f90c7611e45038ea11ae235fc50b40538fda286c4ff8479140e1db44ac8d43022e014a3f6c1a11416013c4fd8479140e35ec65f82c713fe279c08b805311f223fc47d87f10f3a287c6668a1704a2207c6b1479d8342282c23c8a070b6a15f47fc453d802605944d6405388f2281c034806700d607c485585e080a313ec871404f93de014450f8479140e014c2be89ff00ce01a4035856d140642dc50d804f1d420224045875b0f021e1439989f30a7a1fb405740538f3a25cc5da90b71436238c4fb8051143e014c6418c9f13d51e760278ea10112022c48e875a80a742dc50d88e313ee014450f8bb5190627ac65f89e70ce2014c507453da16e286c0d08a0b009e3a8431e8165197e014450f88e313ee14f4211806900d60fcc20e8d6f0326196a029c051143e16d40d08a0b009e2de450986c70d8a3a8423c8a0711c627dc5da8c830112022c3ad870100f626043c88301063a2c6408b8053103220745c088f90f5a1704857405380f626040288a1f0b6a0684505804f16f2284c36386c50fca205c85b8a1b13d632fc4f38ea10c7a059429e842300d2014c01980b501220a6404d82c70a0e064c70c83fc80a311e450388e313ee0684505804f199a286c750806900ce01ac3be877f140627cc2df8f1712ea21c4342863d13ce051c5ec8cb32009013e50b90b5143643ac0d08a0b0a7a33641f988e3084611e4034806b009e1f443bd872f2165013e0278ca50342282c66c863d11ba14f41f988e313ee108c034806b0f4e1dcc50f841d2196196c65a8d6f0325013e65281a11416336431e853d07e6238c211847900d20144027806b0f3a42e43b9872f051e1dec1a8479d8f3a1f4266cc479140e285c26c853d13fe0f4423c8a0700d2019c0358cd91dd6287a66cc479140e01a4033806b0efa280c2df84fd0ad23bb2652cd7100a6285c29e842300d201ac3978ca507fa0f248774ca59ae201a4035872f0342282c29e8a1708460fcc65248e3884601a403590f111c63a846b88a170e5e329620e90ee91c73294045808911c61f143b048e3994a285c4718a1319b2287c3dd8bc11ea5336635c85b491c73604029842321e20684505806900a201ac31e88e300261e0c66c81e30f021c0423686b299b343cc66c48e3a196238a879c479140e285c26c806900ce01ac3c08a030ada32c46118906a1e343cc29e83c900d201ac7508d7121e2285a879c479140e0684505853d07e627fc65283d100d2019c03590f30f8a1eec50b8a1f09b23bae2da857d0d72284c3c08a0309fa3bac87450f3802e06845058ca500a21dcc31e82d1178205ba878c72f21df1954875c669141d43a62df856d0bbd430e3df87609aff33ac5094ca5994a286a48ec47919c2281a29ec1a1141618ec7508a172186108c6bf8a0f0342282c320853d2196)) (q (ReplayFast.packedGroup 6 0x46d654091b3877a294a8d8ca83077a29528d7c09d011d46b653e86b914fd46ae5428a8f0cd22a4a8d4c26d06060bda737c6171cde426a5bfcb7f1325284e5098a3e9c33386452651a78586257a8d2c6bf1c19468e3828da4a03f407c78b518b80ea462a8d0c3c90839467e575871115c946760b98214a337003400c51998f7e1d728bec08d22f903ae07581229a532adc57884fb1a51465e4e3878ea32b01cc03b85d6a327016402d834ca3232a3418c8a4aa317042c083918b0ac9463e1288a8ca31b271c56e8aeb0d6e2bba8c5c7811b2946263d787ad22b61c2c8ae51878f921d728c2c10b020e15928c1c0af230329e453d865f14fd45fe8b580a302c201728bec0ed019945e68bc8a50a2f7130c3ae4b5b84da2d6a8bcca4d22ef19a45215175959629ec5478e71149945ce53f8a9314a2392c567517189f629728b7c4fb156945b65598617156145ae0fc916985860a5a8b3c4fb14e5453e8a78aae9237246c574516595ae1c4456a516385a643d28b0c2d3052d457e2e18ad2a2bb170c565515b8b862b3a8accec30ba9455e570840b1549365e6cb8ad70c2e2b52694caed15d22adc6948ad0a2ab170c56851538afa29828a8c5c31591453e2be8ac89a5315f4694514d961e1e34543914b8afa2a2a8a4c43d2107124c1fe48fda10623f28a3cae50ae62afa8a2c05900b60d3a4e0c7c91381450e24984990c19450612c836507650fa61f48445091a0f3a652c15d194944fe29a8eeca27b02e458b513b857a3bc21a5c34b088944e65178681159d44de6558bf9017544d61878df4a26714a44e280a4a263025c5378555152d44be18c8388a25b279c32d512b8d921e32894c18b05920a9a893c2330eb9449622683ce9ef704447bd4b7186ce01a45b851238ebe1d5c1068266a24320f43ff511f858a370a88ec0f50245446e1808298a2330c248048891176a2daa88bc037089144560e281c3041209aa889c05d07f6148a4d6c9ad014e015c0b851118cae0644042510f841209a2886c4bb0839442e1338db6a21305b48338642a20f13ec6855105846209a27f0c7191fc13d160c582a683f30cec19c805c81c70c64449896712ea40cc1c48b0f190607e46d380e31e89440e1c38c13050944061668036a1ff14e487050fd857e296287dc2bf152122c630688b10c05079e10281e6a1f3057c32050f78b4a26c287ac15d052d3afe32b8ebf0cb541863e3877485cf25d44b9880910c20b9c3514d8392a2253c5da8b8120a2360c830870d1d49418680790610fae3f126c1c94f170241444a88bb5201e2fd43eb8b091b063f12194c32b0652017219bc337066a0172879c4531635368e5d38da2a1e30b6c14b50ef8d22390a876c61119aa1afc59a50eb86be0a8a498c7ad17ea24c2866c1fd219943968728a310cde2b52872c6610cf628ca443cadd0cf628ea027c04f110d3e560278f949f83013c7e05067809e419a842c04f210941ee027907a800f013c0034ba7809e2e9a5bec04f16f92c560278b14801f013c007400d809e0032008c04f0021273e02789ce8df3013c37c4db5809e36d24dec04f137926c602789b09353013c4d44999809e26624cac04f132926460278990806f013c01b4039809e00e2598c04f16610176027805c864707f419150d589f63f0e7e1876ca1971c9c20c8658a187422c56350b9809e167c2cd805ca16f14042de8c8ea16b083c0ba50af84220a727edc04f00223f6a46ec7d9163209bc46e50ab93ce0aaa84ac04f139e1bf283ec04f02d62f64320849b20cd41b65c4908aa073013c83e4ff981fa0d327fbd00d20da42a26c9c9591a8625445ca85c309f615f46c94ff38afa362a7dcc04f1f7126e63a389b89fbb013c0088fdc9f33013c00386e918713dae11f81929ea7149c295853507fd3c4602785a10b4a0172783c04f001e003400888ec847308e40f14eed809e0fe47d6863b0c82271424e821100b93bae16a8ff29dd313041e6846c9d43181c3a886049cdb03cc0914e638d72293a730c5730f19396e3308a4c9c331c445274de184ca371a6c0cc23185935fe3e490a09af70afc5204d718636093c1c34d6f84c60ed2682c10b0c1133e602787590eae098c27789bd132a1e9a678c57d0b86342427d897512e625e447d8821176a350c3f98cd10a661e343c8890707be039420886d3207533b63af8759099a1ad47fb4ce5a14e06ee02781bb006d338627d8d7699b702bc51f4cd98cbe2942666c10b054932fe1008266996b2d2444590a8994b06140e14ca19702338264fc1910cad312e4608c4192e61ed2615cd251b1530768548bd391163c5a5d6cb8111361ebc3d58559045612bc4984b99809e13c429d8ff30c060b5401b844b08920f246344b798a7611025a1c5bd0bbd287e27d8a44943713ec50bccbd0f19284e53c8155144916e602b85b8941f29fc3648a789417198c32f8aa4940f29445e98a4c93ff36445568573157527ee25c848d09ed27de2de8e7c93e7045c72d8c9a93df061c15149eb809e003c008800d1281279e11f8067809e019a4c0c7631cd9251627d8e6086bb0c641ae413d84ea04f21eac19907a9155627e85548b670ddc61741cd84ea07322d7c5af00b216ca48ec4fd20710d76190835c827b066409e42e980420ba22aac26d0aa90ef613a83bc920326bc78348e38c22425246ec2af1dd1) (ReplayFast.packedGroup 6 0x2a4a9b3cab9193a29529b2c2b712e14d8e20787dca6c314ac4af829b02c242e29afd28515d54d76432811704394d6e53d8a7122ce323a9acccdd11814d5e8f69247229e4a1435f90a9150e3fcc5455355824218229a9d1c90f1d2fee05e8bfb04a54b0e02b92c2a6a317849a7ca8b179629da44cc89921354d3627d93488ff31fe4453534b857228fa9a4ce5f1d1d134e1ac84d291e3197c567458d809a23c42c65347857229429a2c5810f19499e5778a9724ce2a0a9a1c0f301ea0a629a0c65f15694cfe0a78ccea1d70b24875533d82424c3299dc2710fa94ce60978f309e7b042c79e533784da217a99ac79d14d54cce02d916b02c241d2998c09119a14cbe378833f0f4d20de0088836a65b0ca41b083b0a657004c05341bd859e059c0de532995423754551531f86a60d5c54a931f14d54c9e18182b3070d4c9653b826d14914c8e2e18a9ca643020c03f85e6a63f26541648c4ca63b28fc78b8a40a63725d44109296a63309fc28a52f39fce4bca80bc587202d4c5e13282cf0f9207e41d653159e86259a667c0bd03b5146628c85110132333a989c32f242d4c46527830f14f93f9e3698fe6a61f0ae46fd530d8f920a0a985ca771a6e2922984c0970a314c1e53d8bcb151d4c163e4811f05054c0e15d8d64a603259c07192ff86b24ba297ec87101c54bee1b583691fb54be603f808107193f760068fdca5ef13b424f52f58c9e14ca979d0191d454bc646284dca5df17145848b190b060c743c84d1992b61fc44a88bb5063a34643c852ed890e1e325e1c32117854bae2c086d10f194af629a92bc9abb080c6ae52e9991a2c6a7d0c5871f421e42973c77d15c94b9616182a2a5c70cb43d352e18f7a1e9a080c1350d5103ae08080eaa5832dc432642e792e60b9c96052df89d24b765b882a4a213016c88452db94f61c4453e52d9814214aa96bc2bb070d4b565398b49150d4b4e2c3858519554b0e05192c2a5a30c3c13682f4a59f044458d52cd8e162992965d1eb0f594b265da8b0ea58f37b464152c5953215f454e51f588162aa25abcb8123ea2d5a4bfc97f0f594b0e85c852aa46f48dc4a152c1976a37d27edc00d1fb54afe08f810ca3bf16548ef52a186c24a8295ec5930a454aee84d8a668b73016c2dc52b9969a240295bca111366038c57552b5841e0d42959c2d112bd4ac654a831914a51e863d0805ca55f2ab426c8a98a55b293c6418a90a557098c1948214819b03348be892f00ae101291cc7c324714aa61688296a54f132439752a58b9e17440085285a50a2b32951caa30cfa28d2950c25d07614a7e1628298a53b099416483aaa5372e0492ad2550f554a66522815514554a5e27d8c8e897b12f4264875ca52b099c3ae529394661c4451a5291a3d61eaa947c1e102894a368f58d24966b1ae459a8df4a3df47bc51d4f0d9e1a202a945c7c91c3d49ae9358ab4a5130c646fa5287951a1afc54852858afa2aca941cae9250319ec51a527f8ba2159293ec0af249e49ee53c92798cee289293bc65f14f149d61de8a4aa4e735ac8c98296a4e32b545198a8f12aa2932937d221156149b65369153a2a62972935caef0afa2b3a910d22115c936062e18d811a1d2f4e5e98bcaa4d32f2c4458b48a4cf1c2c5a452658f22472451f8c8314dd498e8e49227147d49863c8878d1b4a1ae453f8bcb1525497e6e08a56a4bb3c5c7a787aaa4b729f45758acd1522407451a525994e20d5c542525795d62b348408ab2a4ab1ebc928d25123e1494e03382a8a4a31c449224d6d8b7635b2927ca7f077a2942926ca7d077a293a731ce6314a1492e6df8a56a4931eac532871114cd491e5418a770afa29ca922ca7b06ae2a3a921d20913a548e62e892390ac949065c0923fa43e1eaa91ed201169232c453b523b877a28f291cc1010c1148de0178c70a46b0d5c919c5c314ed3d3e7a78a92a463021c78b8f06a45f0b1414b522d99622982915ca87152e42045455229955a32e452441db85f60bdc11181daa44f0c64537522594b6323c53252239562323c54c49e193c229ca473c0f911cd463e7428a0493c30c3c522497da31e28c203dc07b13c225f2910c57d1595487e532870b14d123f600681a1001e23f290ecab919722952422c84502f9486e065806ca4331b24867521782ce0a5a90aca652427298c908c65f14d1483e32f8a92a41b130c6ca520b86023832904c5c314c1481e3fa83b0a40b047c6ce5203861e0bea900ccb1151547fe5728c8f155147f66cc8a3ca3f72b348f88c2ca3f31ca412e9186a3ef29e41ab8a8ca3eb4574616909b159947ce5418357152d47c653e8357152147be0aa8a54a3db471c3c88d8b1b4939c65418ad3152e39c452a51eba3d61c2c3828adea3d72b843888ae6a3d30b4414c51e795221ae454951e58b862b328f1ca670d7229a28f0ca811a6e294a8efc59900b947765ca87f2a3b713ec55c51d989f6145a8ebc61723ab09b475a51cf81f6473a8e1c0752385474e5548ae50cd22bba8e8ca73077a29128e7c0fd053947361848a86a397041c047806ca3930c3c1848a40a38f29e45e58a8ca24f090489351c583f20a628e1c07706e947063dd87dea333098c8cc4ff59fea1e328dfd039053944d65408ae915e22bb489a8a52a37b1e442be8ab31bea2ad28ddc48f07960ff28dcca7b0e1629fa8dbd17d0ac9))) (q (q (ReplayFast.packedGroup 6 0xb343bb853b0cd22a12503d2b70f0247249ce8a0704da47ac5a4939392ea21c475e4a0794a2281c9c98a4ea75f2b7c57091eb27254e765588ab515664e249c9c6b919694ade41487c318b63c5484f8773055a1e0495b8a7b135e28345588a8f262a293295bd2b7150a19c451352b7a56e29c43388a24a56f4e4c27d91c9256e290c3388a20a56f09b475e886d10e2217c30b91f1256d4e4e54c867114554c561ab93ae9e2b29648fe8a57239229744c789ed278a28f2725c2090ec120a698a8a6d10524f2c0e54829a62a2ae427d8ae5152e2b4c4df8a830396188c2a38a5504da457c8f98f1712ea25cc686886110f615fc30c861b105246a21aac30304da13ec08b80970562392c75e8f6506aa21b443a8c0b0c92350c4488dad071e2c241278f14a62b4c549c953998a7e1dda9c8c16516814c560e5931527324e7492391670f024e429cec1cb262a4e749e5c2c70a7a41f483a5391a1c64e429cec1cb262a4e64530857d14b22f2c4b08b810b654e665568a7314ba4e649bcc2c720f94c569db80af273a1f44745909f23fa48442be9265262a259c3b188fb26f14ede5398a77248e29bc9e58a3ea73b072c8c0ce8b23024c9490851818afa460498a86db0ec618ec1e88a0aa42347244d38a0515164f1452451818afa499498a89610c2e2e048fd4e8b955a2a1c74e8a44992f4f4c51f4a0b992e49920e5ca0b03963a2c5058ae515ba072c9cd8add15ca316c672c6631551316e3e1853b19ca1de2505c1cb14161f1c72681cb14161f1c5c18a650396282c3e38b832421282e5058ad514f22a3462d93ab196a1e044e34a0b98b6460462d939d14162b8433a8aa094174e7462d8a0aa73b316c9ce8ae1151e1b24184878f12c22e049db8b48a75f0c2413693c2a73b072c29d8c5b24221ddc16682c7275d484662d9210a5fb4f6455851df880613342204c5b83961f0c9ce91df05962e6416a8a6327ae316a8efc1cb273a1f0c8ef82cd25fa29e4512867d209e29c297ed39d23be0b1c8e492fd27be26ac5048a8d149609b48fb93c2a7bf072c3e18771273a477c16681cb0a7631628efca6514c6072c9ce93df27ae33963e184f10c16180c07b91df024601d40398ce50ec21d7c3708732a7c3159c81353df839614ec9eb52fda5fa0b2c52e52fd94e62abc52e82c7059a4bf285acb8314ad37c613281c5038e04fc85a8175076a08446f853d78cc6296a9e2c35727854e760e591838f861dca297d0150a5e0bda4a2c2cd14b9072e0e5894523064e4c8c188f127ae2a0c55c8a9723e64f149ce53d7a30623c493b93d7275e0b34534865f18dd4f5e15682c727ae29729cece4b14a94dae7a18974928b072c4a288f1959223c4565518385a20b548c1494583964e7453d8ae115ca2ac456a926f26d61b244b3896112d623ec4108b811a864f7c526826d135e457427d8a1b0a663b144a253dfa76a29929edd15f26994e760e5939d03964f649ee865f242226dc50a93daa7bb15f49d591511b1d4f6e678881f23114f669a08aaea7af15f452c93d5979625b43f8900ca78f0b1c53053c5858e29b29e1c2b1012e3f267e480e28397072c5698acb27861e049c8888b26ad4e4e93793c6a71f13ec9becf17260f397c4b94be18f024e3a0e5d3c303962b94937924517c24c1a7b1c0ed05320a6c8c9937c8fc3083c02e41cba786151c7b18a83137e287455c8add22be2a5c8f9860f09f63c5c4ba897312f223ec410886110f6350c72a853304e2301c20784110fc21f7441587ff017a0c1417c81cb10153d8e9e187350a8e4e4c923914f0afa160c2c08a870b860c2460e86d3133e27f402688cb100621a46558bf9150e170c78b897b0fe225e46a1897310f625d441083571ec6108c9cc8199022e17941c584dd00c6094a7b1d2230ece3d8a9c9d3c30f024e4a9e1cb6516c60ab416a82cb14c24f0c536857d278903b604680ed014d4f363b38b2996520a6298ad3c904da4c549e653c994aa4f2452053d3a4ca4f460228f46a79f4e9c54b53cda2be39f454b5315a62a49929e5c5c31cf94f262e18bd2a78f29ec572915d17a62a3a9cccab914564e6454353c5a3fa4f0c0579167147e284c5cd53c3815e29ca9e0c67114614efe52593bd8cee28828b9d17315694eee29f877498df2a3453c8a4b155e31bc5644eb59d6a14429dcca79039a292a9dbc78123d54ed662291889417282c56c8669153d4ece1b282a4a76314ec7e853afa49e49dc32f9274a75b1c2c57753ab8e162b629d4ca8315722b4c54b8a55274f47cc72553a5858e41d29d1c5930a6e148a8cdc00f23354e86104820b05394e7e29d8f34a73b2b749cdc65f15dd49de93b8a7e99872b6456b8ac9229e330a9ccc5c3203d4e5e4368954a5fb267c4fe8a2b148a2a1c4aa82af06ae4bf29cac13f005d21be205886ea72747b44b08b81272347ec388923ca71f2ae45438a7315662abc9c486bf19694e365e78a54a7171c4455153898e222aca9c3c209041e0ec29c2c2711675286e2be8a1aa7072a1c6888a40a703130c237537f822e2b32834c16b20d14df610780ef00b94dee52e9379993628f29bbc167245d4dd6549830314a14dce26384c3079e01c29b8c61907c51ac6358814493a3185c4e8536fa3c61e329b6d1c70f1a1e4450786c906122a4a8e2c2cf23894dae5708ad524de44aa9b4ca7f2152) (ReplayFast.packedGroup 6 0x311e75e8a8c8a5f09b454389fd133e2ae41818bd306ae307478b848912e62ed443d852e86ab502c623877d06aa2ac453d926f15c90d5630b877d06aa37be3c08a7c86ab1d8c1aa860f0c2e09546f7861b0c321d942dd8f9704ea3e2c4df8aef275a23643d589751a1a23ec2bd8e75243937be2dd8aad156a1c2c3d58973176a505a12ac3bf04a926063e282d504ca38742eb810b1bdd0d5613a83550efa4eda1aace8b0efa09d4505860f0b761d9413a835513024842745c60f0efa09d4505827518de46049e74a0b9d1629ca4c0c76304ea15f49328a0b1fc6259c01188fb104226042994da18ebe36843ac4c47a81616ec6238acb156226bc53d84fb04da397c430886b11ee25cc4b38ba3280a1df4910900715c9326e4b98f16988f502c7b6941919361df453b84fb188d4dae3328a369937506464d85bb0efa13ec9ed936b28062b3a9edd3ad27b5506664d85bb14e62ad4556870b0f5625cc5da877d282f2ae418791bca2e701143c64c9b8efa45cc8b38a7314ee311e9238c9b119a295c5c082cb188d45ce13a877d22e60efc5308a6d26d713ec9fa51738f8a29747d1d09f015d3db6a058f6d1f46505a7b6d40b26d645cc7b6534da60e49728b9c27522e61c2c9a64919801a0044007891886ab2b4c54b89bf143a0d54577536ba8163e8c9b594178efa2a0a9b5d40b1eda3e8c2dd936aa71f4e3c54b536b84da09d49e780af0f6e427c9b589d8a79f4f3c56954158606503e1368ebc9edb3db47d1c5bb0f123e8c5398a7714de491c73e4fa3a81e3e8aa09c49709ed3e8e13685bb0a8e2a1c4fe8aad133e2f4c78b8c1d06ae12242c18973176a21ec5ad90151f45503e13a91c904da13ec42f93f510da503aa08c503081e342aa07cebd1515502e0c08ae3280e1df40c08a8104da2adc27d8af110be2584a05878104ea44d2a05c181156e2a0413684fb10be21b4466830f28162b6ca0786db1eaf025c65c8f570515503e0c08ab7150209b427d886112ea217c4b08ae3143226ec574830f0f1e2f0c84d8f230d8e1b14751540b83022a043be940aa81b248c42e540b84da2bc41878ab709f6217c43688cd012e32e4319828aa81325cc5a454078c2e3ec2a00cab728022a0261bc4ed186d501604c857f0a25500e3859348a8032b4427d93f520213cbe27e8f2ea7870c649e147fd8e321ff2173c6b905cd3f168078fc4a7ff176c0e64bbd86622ef2803ce85200d3cbe00f8f2e929312d44a453fd9d0a2c6a267ce85099d37c63e48df09b4f02046d34ed78b9a3b5a7c6c4111f1923f600888fc97331f145cc43d584ea0f52955c05b255533e63e48cf895e709b457945b385be16ca0dec25f037946663789198a40709b490153fb89fa3b228a0c2c92281425624e909496f313c45bc4f5d856e3d72997c7bf265d4fe61618c50a7ef131420e50918a4242424c1c3cb13053e561098f94a7eb09b42be8cbd1a6d4fce03f8081071d1ece1ac871d0f654fc62e18dd4a7df35645a453ed84a60e2a9f3ca9d150a3a5c521534d84da4f9c54585c326994fae0b590748f4b1e947078006a7d3178408b8a58a7cf4dac5a4517395260d5c8b953e582d218f24e4c9c914b14f8e3b08e1b09e506063be8180a7bf0a1c942d33710d9375e31d8dd7079d363e1d381c68397072c414c6710cd228da0e5caa50cd628a20c0c8290302072c3f6c7c71085072e0e5818110520b449e587ed27be29b23f6c1cb1052060494293e30113406c27d878123d6363c0448acd14ee2b2c30b86b905ce1fb48c4408989f602226c7cacf24d6456c6c753e3a50a4e7480d53df9706193483a93d9872e4f4e0b5922ea0372ac455a870b155a170c3d5897310122ed44fe899f14e6406c3c08ab322da1ae435181d719ba0b9a9e5c16520f54e765328a690e1648b44ba89791a8629848a98d06a50b20a45b28180a3a7126431d41819052474c5c187c703022a0c5728ab914aa457c13684fb1d6e3cb20c0c82923a62e0c3e383bf030229145248f7f0afa170c6c741819052474c5c187c7077e4a1453d8a7314ee491c8b38a7f0b86326c3858180a50b20a40e591d317061f1c1df8623273a1e04937826d23d64a149e5526fa4de3e22942c4fb061e09b47c492850c2e32f46fa53cb959e26dc935915b1a1a32c29cec30f15622ab455a85c30e161eac4b98bb5237b1e048de51d39052474c536878114ae299452e91fd147a13ec3e3830f14ce185c3b488771f5e2f0451151d394da072c8e9926794ba298427d857d21c6487c65851d38f0229948fe91d314ee459c53e85c31d6d474e4148c5b815e281e3e28bc0905320a45038c5b24ce29b416387770a76474a933c7c322132f6c5364c5b940e2b9454b8ab915062954136830318b63af44368b8124cd316e5038a9715062954181826d157213ec57288290f86316c84f8a3b1f5e1e044368aeb0c2e217a62dca6d140f20a40e58a0718b64e741638bdb0eee3d8c29d85f90aca46ec3c091091bae18ea9ced39d14ad4f162078c00a73b29640e58829140e316c3c091eb23c632d262dc7c318b64ade5ed92e9256e2992974c16b05a641ea95bca5b0ce2288a503c1cb256e281c4c989f114f629cc5378a3f14fe0ac418c8f1512ce25d40718c831fb23c8c1ac858525d13c5604b88fb10e232e4766828c940f20a478a92b7140e2a3c5498a41077a)) (q (ReplayFast.packedGroup 6 0xd461098350a42700bc1534f919f221e42908c8fb26f5483e9d58cb0a303170c94851618afa170c3d78b1f19a1452e5c18a66a1bb025c52150c5859630ca84ec16b22c142063438636a0372b543358a30a0230dac5e747ef89f61fba7fec6eb18713f8e02c80570df93ec602b8f8b82da2642783cd0d13be3c1a796c2cd14d13c1e1378e749d57350c48347f9806a1fe41f143e5976a0f922bfc57f0227044c2f04e8b90ee34425e8c35317a102263b5878501112f860c085d10b9e3a1c90a81810ba2173c7438a65030217442e78be11d0f0b443e38fd116e20a8c2f7909d24a52f860c085cf17c24f5c5314d3982fa1f1c743417d830216ec0be8a7b147e29cc69c8a7f0e161eac4ba8821252e29c46d4ca57058e23f269cc7c317b6295a11ec66314e105f60be823d0efa36a45478ae51a721e049d74da9830216ec69c925d12ea25cc4108bb51b520b1c47e8e8b252e2a945548a85061237d43c08aa29d172ad473dc669153136a669c81810b761e0492e8973176a296453691e3215134e60c085cf0f864adc5f0c7c30a7613c43bc8fc1214d23f629d8776847b08f454792e715aa06042dd8c1d0d7e11463c08ade847b05f43be81810b9e1744228823d242517d69078a8c847b0b1c47e82a5047a2d42228c4510302173c2e885bb0f862f6c6df87af12ea29647048a6d1042307494b86b51892296a228c77d17c105f65268451030217442e79005042e29342dd8a4509f627a44c5931d12ea208443093850a6502260448ab715c62b4427d915502fa183c56d877d15e215f44c090e311b64bd43d5417d811205f452985f515a21df455b84fb15c62bc42be8a6b0586211c4b993f11f6126062be8b95176a437c84045f581122a0454a9155156e2b442fa901086ab05ac9e583548c534f2c83a4355838e070c1188196811305f40c085bb06aa26043b187650efa34e40448acb156248845728da9172a2ed4314908111a6437456a4da992e62994622cc450f5d02261aa817d13021df430b8f2d02fa0d544c08d391b520224933860f11e24f745574da982fa0d545b28d3993022934228c61708a126060c085bb13022ac453d84fb0efa2b9453283bf15c21e0456f929123d60b9a4c0c9810efa2d9469c808915de2f3c32f8add0cd62f6c9ec8a3a811336a43be80889b53406c47893dd0cbe26dc50a8cf1276934e63be8a6d16ca4e7452e49b5887a18ea4c0c1810b7628fc524898114a21c2c3d5897512f2350c3be8a451ffa29524c0c981015d0d560c0817d06aa28fc52b852fa32a36a45e7435582fa14bc1aa4847972a2ed44608d39279917d62be8d89179514be0c0877d232a36a42978bcf0b7629b452c915317a514be5248a550afa4f221e3d0a922961e321aac18102fa29148ca8da9179e29720bed40b04aa2adc5718a8106aa17442e78fdb078e05f4307861715b62ba40cd93350779066e3e4825d0db61c943ac417d84da2b8c7a1892112ce1df42e885cf1fb613ec2dd8af102fa500c576417d861e13ec72f88db252e2a9c136885f10da25cc4878217143226ec3e4825d09e2371c3b087010e4a1ad43da8ae90f2a1a8c2c2858703a2075c4018ea3108e104404b86510516066c0be43c784aa502c5408ab709f62b8c2dd940726fa2a521aac25515c6501c12a940086930d4c8628a6a84ab502c1aa83c704aa29ec30b8dee84ab173c2e8834904aa068429783bd0f3a2992297c3bf14c9095630b82550a5d17ae3e38bc08a5f1f1c5e083bc88430b543bc43498efa1d942e785d10bb616ec2a3852f069226bc50681a1151e2b9410b924517a630743d785850b0e25cc5da887b202a4b4440188590b690d262a385bb0bb614bc30b83490f0247c4551931b0f5d0d2630785470b76176c297827506921d942e785d10a7639ec92e83bd12ea25cc4388bb510f63a2c2fa85eb0be226d4210845f152d108613a830f26a61ad431d863d07ee10841f6814702d2057c224828b00ba00b404880c701fd26d630d86190c1e1d9413a8add23ee28244d58ad9136a2f0c80a8eaa9d1721c429d8779055a0b347458a6d061e3c52745cadd061e311a73dc61704ea39ec74586b50db62bac60e8a909d1714ec3e1877909e231243b0863d001e08240da816e9cf7183c56e8a8d141226ac98a43c786aa0f1c5588a7b09f609b442f886d1cf64b9c3e38ab109f629ec136885f10da0c3c021c09700860a1a73dc26d15622a3c22fc3031d790f1ea0583550b9e17442dd8e7b22ce3c1c1e38a731e0e09d422f8a710816441c74591fc88bf459c29d8f8b14fe1c2c3d58fd112ea366443043c794e6151c3be821713e2264c5418fe314e2102c94b91071f1a236c410826f172a25d45cb8dd50fc62c2445e87d908be0f4c1e34fe394de2a0c18c853b1fc629fc93b870b0f5625d43bb82ad1e293f8e29d8a6f150609d43e18c490d6a1de4587896712c221845c091fd24aa0b3436d8a251f2f199453c4e7b8efa39ea745c2cb276539eea0583550ba2173c2dd8e8b1cf63e5c3e385bb077a0b543bc853b04da13ec685940322ad3e5e7458e7b04da3e2c27d88c11a1625cc205878126513e2e29d84f11dd600dc8534f6d877e29726f8c2d51be23baa745c5db0a8e14bc27d826d04ea4e3c435885f118222744b08973252e4d4c91886b51d164d34624c7c309e23122745cf171509) (q (ReplayFast.packedGroup 6 0x1c0478e8b652a5e29841638bdb031e334c3a3863b241a54d41e88ad320222f3c91e897511f6472c55687f30ace46144ff51cb8a3e472aa9acd3f07da14faa99c0cb179e023c8c2809d09320172a98c7fb0e8e2f62a97c7710f8654b661e8a60aa57290c5798a70aa534eb43d5522795e6489c7f7552794c216fc52f552592f6548e3f8952098ff299c5348a5914ae1c1463f552194c228f452c8e9714ad547e90b805caa3b14dc82e551b82da0172a8cc7b729d64f8c3d38773041206d41d08266aa2f005ca8ac13f1d7d544e3748b8eaa23051c146550f98c2092c0498b18822715bc089550d959e34c4565550b93fe2b1c56985691571542627e95078ad227caa82c28d0faa0c5c6554fc986323f22a81c09112bd5406219841ca9ff0f34a7ecd3908dd258e184835712c622444b983870712369c0888b1892c70c244b152cf870e0e2412392ce84bf07140e1825f02e92cc66188b0506ce2cc2a7dc41707da111261cc05d174e30e260bcab9158e15a460b54f98cbe2b0a0dec1bd00b953ce27d94f30a2509660c48259038953de0d5865aa9eb106426f8444a9e727fc2b48ac687d3105c1f454f185a238caa77c29901de023aa75d4ed0c7601dc11a94eb0ead53b631d8e1b0ec253ae21e8ef2a9d327644459264a06b0c641289035070d539e1bb827524c953962b99026a9c7295c8678a3ca9c32a045798a52a9bf1ef477f54dd83b21a9aa6dc97517fa51aaa61d4c3156d53663be8a6ca9af083410983b0a9ab05b431e519b8022466aa5cc06729714b5e12892d6a9a71b1436387fe924f0044006800f124d53461608a26910b1b3444254cf82b60a32969c0112899403e376875a9f8b403c9698fc4a99b050c0c954cb81ea04320cbc13f032d532615c8a4c8407080c0f254c78cfe1a045144c03a8b627364e68c0314715316a338aed28d32b6433c8aa4a8cf51a4a338aa6a9872a9c1ee8adaa8d319cca3454c1a9262992a5fcacb0cce2b3a4fdc99102d201721a5c9fb069552f61828b18a977184468554b9a00a2e947ee54b794fe52d63338a7aa2a729b48a98bcaa96709b47d5445fa64a117aa58d0a914e552be1d683b3065207e410980f5069d52b62be9264a95729bc99b8a40a9530acc7f28c82a94f2b2c3368a9ca94b51bc55094a38cf22b528d2cab715662abc8d28ab89c6f38dc54652afa55e2ad2a50d479154219fc570549f95962ab494b8a9ca93b3344556549b84c61d62a4cc2090eb5525e722876ca92b0ac457954938cc2298a4becad9159228c44be894d1519331e53b8cc714dd42be7ca90aea9230ae451e548f82ca190aa46c48508fe177aa45caeb0c222b72a44c417079d521e52894858ce6292aa41ca4f14a237d452a422f845e0a02a40cae1149a29ec90c8ad4a8ff198c56454118c325042a3ec76705ed51eea37866d0cde1b6c5ec8a28a8f3199c3368aa49c23097c708547784c2059c0e35475899a242aa39c039038151c60b1863ca8df19843368a9ea8db34e46ca863b1fc64f22a35d0fd0ed951a633f8a9ea8cf19d456d546594b619e4531546395de51863398adca8bf2ba456d86bf15e1517633c867b1451516e576945995b2515e33d8a36a8ab19d452d5453879a19528cec1e9233949de0c59114a46349dc4f39230a8a314e45c94d339a661792938d27114f5513e3968e2aa89b10749c5544b96823bdc0b7805b07f951263828ce11545511e5388a7f288b1a0c51254439a720f349c549ad935a257aa20c7730bda1ddaa1fc6b50c764632a1eca2b153250ee33e8aaea87325f41c3543788361952a1acc73001d34ae69587aaa86725d441091710a6550c626284c90ca950be3c886c9232150b611a82310cad50ae11b823b0cad505ea0b8ab484ff242431b827f10c150a655287051545388602c8e20a84f4e2c0348b310cad5096120872ea84700bc018865aa84310647dc4b0d88362c32a0fc7bb1781507654e8aa519d62a8aa0dd19714d9506632d8655047e1cba896d12d00f5505e3828ab2a8170b346e1538b8cb6279c32a4d398986130432a49ef8cae131c32d4255a7162a820c0c2cd13dd05f6044876b03021e1412a817d273e34e2a03c6170d45500e29d8b92a803119424f43519fc60d420c0c0890ed606043c2825502fa2d9469c53c198b24f0454f52a3a5462b5a9eecde90df137c601c8df0a7834f0456a4dd99bb21eba9edc67d14754f661088174a7af005c77b4e8784c2386a5f0c919034219c47ee418181121dac3c28255030205f42e785d11a723a1c5f080890ed6095469c803925ce072a9e8c25f02d24f3e01c81c6a7934ed431d849100b917d62fa8a8ea76f19a452d53b58c82084431d501ba0362b6266cca4d19b2292a946d28d0f194e269c48ab0a76726cc5088b1aa75f26ac5048b1aa757127437e539d84b6061c0e253518afa045c9a8538f95ca198c56e4ff38afa3fca9c2c7610eae08d4133537d8d7e293a9a6c7910f1e4d7c35f914ea653096c0e24ff3a55a3fcc9948a8ca66b4f446414b07960e18da994c78d19064ab435f8a4aa637025c05a4743822e17943a1838ca5eb1124223849309ed117e53b8aad1516117c52452e785a60d5295bcb5100d22f3a93bc0672229072e0e58ae114661a0c55040a981f602a24f7c36913dd49be57092678cee28ca929c5e518463752918c2350389) (ReplayFast.packedGroup 6 0x334c06685d722e255022ebc2050bad33160c782a697db23d45c08bde92bb2b4c54b8a6d1572045c2f088f911f620846688f0f0122100c14d82991852332c4ae40cd9b7e033453085c3019a334c5368b65040a03349f48205024e2d9447b88f5176a2e044ec8a631b1625963c18a66819b1fa45f88dbf024e03345178ac90cfa2a72467c783159903365b2812717e20334546852f944e19f454240cd96ca36fc10280cd0a5e38f42ebcd1311ea2e04622452f94c2297c71e850114b214bc410853308062d4c467452f91f2344a066c77719a608146df812716ca14bc06687010e4e1ca439085d7002e00445f8895f012214743c28d5d2496298c3d6897512e625ec40e8bb50fe233cc6c5925a925f170c61545d797e22594a118ebf031e545c3c28a6d052e492c66240cd92ca2fc406686570caa4e549fb841d052e01d414d8785125e14742b240cd802e195432b83c908362fb42eb896526c214743c280cd0ac92fb603981931aba14749b0452f97e214bc4d6d4531a7242ca297c12719a636fc5b287210e022fc47ea844d26c202443c29184840b36fc0938b650ace417c1638cd30a5e2fc44d6896524e601d410287850f023574226802f0e0246146ca8bec805f195c32a818f079a00ba8c2d23d12ea25cc4bd881d10121fc492d8cf316722b245468a31203a29e2679ca3b15a62a5c6798aa89abb46145e74205a0be0b1c093852f135a25949398cd3179e0a9c1b5818f005e257c05187871e3a1c844d883cd0d66357423c8205052d49ce82f82c7024e14bc4d68965256e0a9c393818f286e00ba4d6c7e920bd14be6df905f058e334ca85878516ca14bc6df856720be0b1c669950b0f0a2d947b18f45024e15943c082a7031e26b400a94fd00b649ca82fc3ff05a6334c6df812716ca298452c8a6d0b8615b452f878514ae30743c0943287ff2d946df856722a60ffc5368a6114b215b45118a5f0b86407c3c28a56880b005c75f43ff824e2d94669905f0f6e14e41ff834305221e7c0039385092614aa1ffc7b70f4e1bc44cc86ef014614ac202801707fd454e8a98785024e1dfc6df950b16ca372471e953d14b2550608b85e111ea2e0447b8bb511f223ec531898f13da29745368b4d1caa2e7497f8c2ca2a736fc5b291530efa298452b8a591c7a2974a9fc11714be16cc2b48d48a2a72d946df91532a7b36fc5305153a49630b44b98bb514ae454c52c553989f62ab2a9bc5c3185a2d9c78755338b923c3aa98ca630c22299a851ca59214629b2a97ca791506335453e54339c5e29b2981c5c90f694b4e55e8ac70d7e2b0291cd04d0a2a2aa41ee8adca39719f454d50118686001c799c4ef270936fe3e187710a761fec5ed8127192b298c300ca230cfa296a236c7ab0287172452f4127824e005c0b2863d028619543a3877108da14ec29b8b4088db050c32a812727960b1c0b2863d0e8e1dc437487010dd61ad432092e916ca472c2368a6d0b861eac4b98bb511a62972236c51f053a46fc92f830112e625ec5da87f10f1e4c0a0a1c40308da1f0c0a1446d824e059432092e918e6005c5b287710866443420e87272245050e09381650c7a1ba435a93cb058e0ab44c88c73002e2d943b787470cae050c8e7846d0146149a236cb41010a29842368785018238f4a9a835328661eba236d01114b23fdc536412788da005430087c31b7e049c61e8c9518da14fa64ac6010f8611b43a3952e824f11b479983c915fe180431d87470cae064c03986f90c821edc2018dbf0f862d9491c8777055a0a3c1498127192a1e14a9892d314d954c630087c314c14b4e52e857d2a6d32562d780ff016e3252799c6552a623cca91cc6010f8611b48d78dbf0a7d372627d8dc8a35f0fb420b8aff1e6536fe300846d1f62216c1f9805d0c762714051876f16d314ac7ca82988c0311b45b28bdb0ff61dc479984030792105c20d863b0df2180429b92c31de6319489187011c7a1eac4ba88210a661e4e2808a5e8c0311b43fd8bdb1e661dcc1e486410c761be4374828f115e106c1e6841708061dc47d8853f0c02195c394874925a62da43c98a5e96d3166491c47938e02151c3c380c11b660d4c2e4850116d1180623687fb17b63ccc20b87710a7e1dcc1e486410c761be437486b5051e0a4c0a388af08060ab45b2819318ca17dc30080ff016e1e4c3c28c9594be1724280853311b622fc2ad8a5d0ae629b24b1ca970ae62a1a3c9c793131e27b452e8a5914ce288c5368a570b0a0c243c7896312da092c0e881fe8f27297452c8a6d14ae1e4c1848dbf12ce25b447d87f1192911b6974846d17b61dc479995330a7214ec8d75533a21a1074632819313dd46bea1192e908da2f6c79987711f6214fc7fe805d083210dc63291af00193196a168c64a60728ec54b9303150540465398d5f150511b6a11846d235e11b403980750f6e508c9748fb10df2017431d83f7091e107478e865b03264044a99878688db508c9748fb116ca53bca9c846d0df2017431d83f7234236dca9dc07704cd54e632b89ef0e520032a77c6550e4e4e2a236d423013a01643db92e90ca653bc163819300ee50ac04780c5018e11b43c386db0d6553be04e94ee8f270c243c9553794c2296453693d514ad54d619882fea35f02fc8d7552f8c761ca45ec83c90cb6064ca9a8c3ca3971954393865b13ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad4a4483cf0a4600e4201841b04b2003498286f72a3e14dc3f487811c7a298452f85010a6620844b38ddb14d9547e038849b15fe0b3c2489489093a148c1e7803904b2106c00693051e8a51a65359467a8ce51a2982c2cf005e4c142a24071859e38cc0fc951e80df01c4037800caa832e048458a5ea18725444a78bb517021e3486151c5859e0a648e28f95093614aaa92c5450a4950de390805b0dbe1d6c2468783286e1acaa5ec6df09de1d5aa5cc32906c60ec2a1bc479183d508e0c58c1e832f427c01c819703894f0e55b857315894126394872700191886304860709e2150a09dc7c1132a0eba002c48505ee0bd406e813b1cea00143ee8c8f0ffe07443104d999b92492c6cc89ed131e298c52e8a5914ae4f0c1588097060629b4143877b10da412453353839c7a09d4a9289d8a5eb34ac57852b7959219dc5175237957a19dc516521395ba19dc51d4d21958629445678aef0b7a045c2b68d20a3372abc3398ab4a267148c29383f52183028c02e50938a6a3eb2830ca8f204b19bc513500b929e2e044a888bf2181401600a91329ff31ba45ec4fdd827e064a7edcc6522453f0627e8a16909b1724426908a87731f6427f83b90a293d9e3d5822b0f5d38263dc8a651c12298c3fd8ec38cca288a704c7b91c121ba47d8863d0ee626f414787a69c1329945348989276d353e52c90a32496424c92f45fd97e20fe45b68fc1089617f476c4cb786320ddc13a853714ba3fe46798a5f11f6259c8314bc7946a2e861668a6696eb3af452c494784ea0c0c1428947282a4a624f5ca89204a28b24d2c275151a2a1c0aa84fb178e4e0a4a3cc47155d250e3dc85f70ee1249e1688ba09233126c291437380ee0dca479c2c7053114b6280855a80cf2b845658b75154100c66878c43164900463648dda801f045c2f3400d801e00440068067123200c20d0c6c7063e1e3a03dc58500f31b143c6403180220034007852d1fb623cc4a78b8100f2068401887ad0e0201ea476d48d0a2101e62968fdb00f219bc7ee48eb8a6a269203cc011001e0034033891900f122364758489195616240fd8cae810f14042e48e430a660f0422e40798022003c0068079111a14b47ed802d010e23b45fe892713d6280c4a1894706e5280e15980e2928f0664a5c49439c12249c4f588ed17fa00b40438011001e0034446807900ce0aa415682c501c640124a0c1110439249e01680870022003c006892706ae402a493c8ed129e2e044a081a12136249a4a0c8ed129e2e040078011001a00c40338d4f0cb124665c68942805b003c008800d006200b45828e0891db14b44798fda805b06842968fdb0022003c006802d00ce23cc4a78b811232466c13288ec92331c2c3d68353246d23b60e282c91c1114b62968918906f1eb476190328a5b20dc043800f001a00444a0801900ce251c7ee89430a5a23b465b82aa91db250c157801904a225ec3f88e9f11da0aac1a990331ecd251e70482cd2979246695b9004906f24649098837286e418248cc011001e0034a11800f0022003490988370a6e251c27d853b1232250400c81a102fa280c2e488d8a427003c006801112820064a1181a10e160034007801124262464a1185c30f5625d447d8e0900ce2d4480285db1282003c008800d006200b497a8539128e05f49fd8a02a427003c00680111282006490986690341484e007800d002200c49c5512d91f64fea4a0c9411c112f8629c8d6092830044007800d12820b2c909494197c2250449ac7c3126925060438837022e0034007801100ce2d4480282b1225a2504155877f06e144b61558353185a3b0c8974be1801e004400694bd059a021c0338b51200a00c4896800f002200344a381a102fa280c2e48be109f6025c0078011001a00c401687ef08162464a9e89f3106d2f860be8a03001e00440068947006200b42b4883717c254f629d89a4a97b0044007800d242550de1658e08a56f4adc70448f38eda23cca1b808691e70ab4008800f001a00b403394bd0342199c337919b175223caa5ec2ad0022003c00694bd11e63d144a154bd8022003c0068e79200a4b044a154378022003c006876d057a0acca5c8942924f1dec49353f78a061874460536185a600ba0cbc197038d4d3e07e85b68927124c24c86089e5f3cbc3d551538602418a853c02f058e454a7b5c6551ed6196a091d0a700ea38e4301860b01ee048a389c4570e261a82210c7c70a761082939c2cf26253b8e7718978a30b299438585bf0f5542ce2e4850111b1417e29b90569ff327b44c78a5d0f0a4c5452b4cf393da263c52c8a3d14ba4c5404b8a57209a1e1452f4bed805e0b1c0938bed0b86298c5f6802f058e08145b28a59022e178447b88f5176a2e046c5896513b12fb601782c72a7915fe08b8a6e819b0c1ca5e402f99a636fc2bf8b65024e08140668bed0b8616ec5458ad3269e29dc4b3896111f62e0471e949d01222d243808a6105363d8c14c820f1ff23d142b2895f002600ba5f6c57f1b7e25763c28e3c8baf16fc563457f824e334c06682051b7e2d944ae857f151629845e98a77198a175c4b388fb293a233e0488c2912bd175e6df8127159208146c588ce8aff2d940938dbf040a334c066895d04ea175c4fa8997151a29645438bed0bc215fc5ae896712ea1e343c890070da20c8a2ebc127040a) (ReplayFast.packedGroup 6 0x4e040399442868f03e41078295068d45b65e38772a1b327fc86c513191223a7a590cf7b0aea2c8440d4f41a2620ad47a0513194820aec5104ec99d922b32879ca87148244c45444ec99d922aca7e5c09120d13d962df8dd49d932b049fd8a4e9d2f2afc5658ec91499366654b8a87295a2a2a609c45721e521ae136886a934b17ec6b749558b4e26524a1cabf09fa2ac23dbc05b00ae16c4997443d8efa1e4a1ffca29191e28ca002c43d0f6e1df43bf877b000a2f0484f87fb14c647f49258a6714be184485640058efa1edc3b880050a6e38f429c87730efe250c16382d114be2984280924b14b2296c52b81170b6621bc4bc8a651a860ffc2f049438f6e1dc400285370a7210f44a14947aa1e2c224a1c77f277202bc66948d192aa304c74b4005934a1df43db877f087a00145e0909f1b3228f2002c43d12861edc3b9800506ee0b2c4688a630cfa288a002c43d0efe250c3be8dc9134a38243bd92a3000a2a7c5218a99150a18448b64005887a1dfc3db8773055a250c3be8dc9134a38247e589ab1412292c55791f7151a30ec13680970606251c7b289c310da0f4c5bd8649000a217a7e5c43d0efe1edc3b982ad12862694704867d144e28848a483031f954e0e99b93969c13334c53c49a592861edc3b8853f0ee60b1c6df8e0892871edc3b9877f0efa413c71e8943058e0b4452e8a5914c254fc52b49438f6e413c3b9877b0efe1df421e89a5209e2f0484f8942934b372415689a5059654c48fe886b1746297c51e8a6127f629724d2d3b9173626940578e3d147e29cc53b950914e926965208a2714de09b44d2528580ea01cc3994b9b973618440e68a7ca2db4a14a0a5149944a09b45104fcb94563f2c510502395120d5c53a4f8190da25ba669ca250cfa29c2047c08f00d931ae2b48a5e97373e045254943a70628f22fbc5c9157d10f63db87710bee10f4374863d0412051c31d83d10f6e1df43bd877f2b121dcc15681b502de53ac00b82cb074247f43d385670a3631ac6698dc914ba3ad45cd8a4f0c2e29322fbc43d0dd218f4104863b0f6e14dc4de87a72b121dcc0da83a102de4e1400b9148887b1ba43db877b0ec21d6421e8729048208fc3be863b0c7a0f440a3877f2b121dcc3b882ad29da14dc2fb8dc90f4e0c0415591fd147a0a14436887510be2e8c811916c887b1ba43db8e1b0eb21d843bd863b2b121dc4399843d29da14dc2fb8942a9d753b4a75863cab5b35ac15355ab976a22fc3c8855b060202dc17f55a98eb60e9c3ab55a7946a1afc51855a585722882ad1c3bd144935be4de833f1add54160148e912a09568651b8a25146a1c145a4559f954a2a8c92c902ea5c3168c970559d87ee00e2acdc3571fae33daaccc2fd2aea157aacbc89f1249565619e95938f821e9aac8c4230a7d3b8e7718f16ab1f1fec01c853f0f8e3b06169816b17b2071c1068ec0ab1b0f44a1f4ec182d63b029c8c0172721546608b8a84a9ef0fc402e4ed197b629a26d5ca9316a63c5a669c63d0c761dc4827843329da196ca7b8209272a05ba4a1ccd30f6e1dcc3b886e90c7618f43bf87a71b5654641fe8943079206b432d4cd38f6e334c76854eba9d6562e1048266ab133fe43748b650f6e1dc47d8958729da53ac13355878f7a26f49c287a709de001aac2c5bf085942464de816d0c86424414e409d813a01b2ac1c6f529a9560663a9384a10710c48414cd38dd218f43db8b8316ca281c67c904f0e523f749eb49438dd218f43db904f1b7e334c16b93d7031e05bc10782090f4e250c3b0557f86a6193452e557d858e18a2abdc53b2af342cc54c44f7a9f6105c27b84bf0ca909a61d783b5046609a2abbc2810d6555d644f887eaae7148c6ca85649b6b36d415555718a723bb204dc09b016908be3ab875909d2260c11786b2a7af27bc32d8ebf23424f5a9cac01700264e5431e47258e461c94006556f9d2200a414683171acd31b60098ccb18da131c397556d82060aaaab5c2cd0ee61ddcab4c53b0fa10dce03a837287af1f641eb8b18aacf1eb44459352aacb0c64657437180ea01dc1b85563954a2a7c32f8aa080632b84550803115a955865528b2515b1557e5b389a0aabb1c2c4c2555b89fa27caaacca47151227cc55d5557a25a25d2889c5372226149c7d3809f813e01b2a94d52915c94abe5568aab255e43a29f5c2c727964faaaaad0d71cc1554e9a18124aaa31c741ad87acaa9f15b48258ddaa6ab1f249aa52318f023ba43595115a22a01cc91850f987f243e2220c41707d61102aa6caf1152a49a454049e3831a278c32b51139e22444aaa5c63d0c7605b41fd805caa93028c2d28526aa8f08440b85545a8624e2a357c6af157933d6826857319e9550e0c28144aa3f0d8c00653738caa4dcca0c54698cae27bc39752d994be42fe2b48a609a0b29a43398a6280df0b3c038849b0922125c24e92d900de0cf414b815d00da52241e78039083609640068d05217e47163dd88429a0b1f0408f8d05075d3d863828aec909b140442646af8ce62b0a037c0710936127496c8aff059e01bc0c2815d028a363c35786f69b1f09940df406f80de01c424d8aff09220b3c0369489079e471420d829500724c146c78f6128d1363e1678d8f10854c165b8911e80df0b3c14c829701420574982806d80da01ba982c2cf00e2126c57f849d0922)) (q (ReplayFast.packedGroup 6 0x3dc1d84bbb89f62d3237dc31912a2302c3eb888c827713ec5dd876c814f00343958084803335745288c51067a0a5c63780190f821decaca821114d204ec05386fb0936148c29a94c4803335745288c5101222b3c00c8ab518fe25445ca8da10ad240b263fcaed1aba294419e82970eda38ac5768ad915ea19ec51b8f451a0900666ae8a51067a0a5c6288aed01421dec63f876d058228dc0ae816b00e20064a628af507ea105c9b94c7f959e35745288c510146253c5c0877d158621041a98c7f174e552a63fcdbd14d131be6ae8a51067a0a5c5768c7f1e8e273c90b8c6e9e8f2ad46ae8a5118a2159c0488aed0ece2b3c6d08c85119a2e046ae8a51067a0a5c5348aed06f236f4715c16b1bff0b0451b4dbd95da2b6457a867b1b8628da6d0c7670a2535761368ca58efe29fa09dc33d0de62e9c0b5812102760ed41b2910e814f0a5c6de80a70026551c7a28af498ff0cf414b89bd02ce31be0b69458961b12741d783ad01ee083402e42338466443a070c0e101d217824f0c06f17b127762ad855901b20eec58b417f82fe0a124e2c0e3063237fa4c6c33b07551e8e08594268917051c24545639ede2b2a27cc5ed0a6e2d3c21a419785aa3bac3e282650a72065c03b8da0886b02942b185ed014a1e8c47884f9086a1ddc29c91812ac625cc5da898d15b219a456a498d8cc61e14a4044358efa10d2406c6690cea2b5227cc0a509f22f6c90a44f989f2458c3be85ed0f461bdc05287d11726514490a8ce702ce0a6403890b90a3e02840368465280235744ee8c33236d1e8e5f285ec89f317b427c8537014a1ddc2b1c2cd242913e618080a50efa4634478856309f11e5e16a87d08ac71e3c4b08b81230113e63be80a5086b2b743be83a795de097e32f8ae4814b17b43be80cb0a7214dc01c80a526c21fec1698ca5231a1bdc3e882590252097c0e383a7060229b4531878f12c22e04a0e89d30cea456a1d3c7a302ce01b414c90b90146147c02e8b0d09f2500212fc3a728d206ac14b412998ee0e7c88f40a58bda032c29c8039014a0b54094818b0bda032c0528a070a72095e531817594b619d45344129880a097a052c5ed019614e401c85370efa04a4202836d086a1dbc052817504ad09ae824865884af00e40e082430cae1c043c281c31a9d05d60da93d902ea016c9f140a5880a00e412b81c102ea015c53686571d7e196c3808015079202942958567231a1e344b08b81283a1eac534867522a1095e12b942d04d5095e12b9468886b1dcc0d987d086db0b344f04129819617b40bc818b0a6e14e43be8129038b070c5369433131e27b45338a61147a298c52d8a592412184438c8717022e2c3c18c896712d625b44108d430fe236e477e85e1071e3f84405858319561f740ab81ed04de20320e1ca3d056229620d9c1c503861014130817482531df429b8a6d286628f452c92091a4a2c3a065c0cb0e0217b43b88777059a0b545c9877d025229b43e88727036616ec69287852866538a11ac791255a30ac8c841b38366159c3c2836d24c906ce2938f512ae504a606585ed0ee21ddc16682d5055a1df45c9905f2746164c3e180911ea248342b2918d0f0a16eca1892a70ba255148fe8189046a468421a81c1028e31fc4ba887105124a8c53640cb8bda1ddc16682d50efa2e4c3b887971c5606cc00686570caa06140d8841700da032c09485930ba255ca094c7710efa29b43e8812908621d6c35a878529c60db6a91896c825301b40658523138a04a43c2856306da04320d9c4190cb206cc22484e509ce1f423cbce2b0bda1dc43bb82cd05aa1df45c9879714da1f4415686570caa06c44c68075083a4684802498d801a106c6db87850d6a26348fe85290122489c51e4797a0be4e8c2c98f511faa159495294310ba251322f6c797140e17b24f0c48b1e8e31da2f6c5ed02fa1e143be89e1007231bc166818b091631dc2028f47841205d2637ca3d14da29748fe8a590562025c717922693c31df42f687970f0a2784581c53b169d282e32b81b10ebd278663793a926ae259c4b08b8123f618445058b8111f613ec43094ab264a3d1c2e1931c8f2f17b43c2877d0f2e2c0cab5918d14da506c8fe92a313c2025c7a582b1244d2c0e3cb877d231a17b43c28b0325465054a0d93b9012e2a4ca4a8a7ea8372a1c539941706ae559aa0aca8d1e9a32d453c53b9812e19d454282b12a554a8e5208f7d196a28fa697c7e914cd2c0e56e8aef0cea2aa23cbcbc10f8e17b40be87850efa1fa49dc8a6d0f2e4c424f0d24b2ace295a497cb0f06320ac46974797a3fa4ee48c68cc30c2227843cb830f143629223cbca3f248e459c73445ed82fa4d845c982d3125e17b43cb9431283214fc21d8417194a01b23cbc92f16061df40be93610bda0b4ca2985650f2e506a581c17d26c24a8ca0a8059014e2c0c036545381da24bc2f6817d05a64d843be941b9e8a0a6418093b88bdb0b4c0be8b930ff64d843c2877d0bda14ec2fc87c70072329403694151ec61592a0ac465254524be169817d17261fec9b087850efa005449785ed0a7617e43e38f630aca34e420e9418925f05f4614817d26c21df4536926d14d2299c5308a630e0a24ba9dcd20913a625cc5da941aa72f14ec01c47f5876a0eb408187f4a70340bc8fd4b0385a62c0a951d2a328a653f2951c4c30e5e) (ReplayFast.packedGroup 6 0x23ec41087f1070e0e341828e570ae21ffc45285c9015614544ef83e29caf1df456284fd1cad46ceac18c39068a0164161916b27f24f2c9a1809d04660fb43cc863a9c570d245768a390cd62b8c3418aa70d5a2cd455b952b15e238ac3c08ac5278629ac2e48bd3152a0b0c8d987010caa106496e51b389fa446e87189849c572bc41a48aed147219ac5718683154e2cd4a9582df0f0e51b4535952b15da2ba438286b9196a2a5416f82c3054e19340c8835316e20d9c04287ad12fe13244b985670aca2ed48be911b1be92cd68d9952a86931ab455b952b05be2bb47158ae30e162cd43bd878115e24f0caa6905714a60c3c1a48ca2a0af0b3c83e4b35966a41f41628a6a966b2b8c574861715da1c2ca9582df13762864529826d20ae2bc489a86b9061e259c4b48961166a21844918b8103ae13fc4e89291259612b480950578efa2b1427e85c9269138ae7158b0514d538ae356952b05be38ac535877b15e21e0455b8f4522520b149318a53012e5252715ca6b0c8a0664618806b098e38aa356caed0d5a2a9ca6286690d062b8c51c8a6b186201aca9f84c7234218ec3558e2ba84a0aaa356ce2b15d21e04562877b15e254ac16f8aed20ae3bb41fc85350c8229ac71d86ad15c65574335897314722ed40b591e08d5b2e3c3558b7d0d5a3bb429a83f9291230c432b8c9f015e063c05380a32a6302fc04750579c562ba43c08ac50b921dec578952b15da2b6c57a89cd0d92307454a912914d538aea958aed0d1a1c1471585bb22aa172429a8ac51dda1df482b92bd0b262bd44e68af1231a0fd41f58cb529fa2a542b280711ea138ae576868d085a25d44b98821176a29aca9883f9171e4ed432090950a5655140b5816501460a4c01b806d00ba38ac1f48ae2aa8b2ed4346952b05be294c89a826d0efa2b142808533080646d481b8b0515c554c6346952b05be2bb456d8af5139a18447a282c50592294c89a8a9504da1df41ab90ad158954ae5358aed150254aca989545154e1e0c5748785158a26744b98bb50efe2bc435c8eed15f227343c7802b1e8a0b1495855458f062ba43c28ac5133a25d433488210b92140429984032a7d54c6540878315d21e14562899d12ea20844b985c90a021dfc5788533080654c455386692a7f1a0c571806b0cb554c65da86b9158a14d46ed8ad0aa572a043c28ac50f062ba43bf8af115da4f0ca79cd4112c22e044ce4425884a1442a6fcad309b22bba4eec01f13b94b3e15d92ce92933cfc4a443c78f120f1a590c095164151ee28394f2a6af1e249ab4cf18cbe33c28d7c017235d38ae3338e2aa8cf1daca335035855e40d2a3cc76b02794c7e002931e8e270ac4ab240d38c2e1c4a067d47b28f102862d194de80db028403640c5818a01b205fc0bf00d90326064806c811b02340364015802a033a009c01301a554a600980ceaa4728b42b98a2aaa1f258c5445495958a2adc57890d7a1ae418aa0ac15f037d4eb6333902d8cde28da698c5710a2533ce3c086e30db61ad4816940109ea34c46798ae5158e2ae49d685c9130a25d44109297155214ec9d4d0e114d933ce9d4853b0842438451e8a59161e259c47d8cf2a7534ea484f90e10f8e505455a8ab12af62aaaa0acdc9282a291c5448319161e0ac4a29cf1512cd50562b985c92aaa438c04b8f7f0f554ea66e49452a42f1e342de8d889a6338f4a8593a90f1a25845c09217156a34c455853a9a6ce2c7ca9452179c7a259c5ae941489eb5004ab8902d0f022df437286e30db61ad4a4a84f50b4a14dc29390e101221e0c0e1921727521404a295495aae21e0437186db0d6a485ca4a8ae115862a9456789a11bda376aa4ace3d292a52042b68ddb12c225ac5c08d430bbe13646988aa0aa1316f426c8d010bca15b49dc549595762b2c8598a9ca9032b0c55f86691535514e0a1923f12ea20849125401a80255c4a4051b98f5649748dc54018dc640b436d94010f0646c2a00d02d0db650045288a4d0cd62882a00d4010f021b6c35a9481292a543ca8494531585543ea298abeaa131e0437186db0d6a1c2c1de950f2a120ab4165866b145a4834513857312ce025c18c88fb10e20a347668516aa1f13f4a86c78314e9542647e8e3d2a1653b687187aaa92b1b6c55a8ab10cd628aaa40c6db0395514e2b9878d283b259c47d9076a8371e0471e541592c225ac5c08d430bc2543227ac7c70b4a14dc09084f4a8031b6c5348a6527d719ac51153d9951213f454353b995a6045c54b4d219a422a4a9d4ca4715e629d29b9c5a522254a9e0b28144a54b18143b78608a41b28ec5158e61145940b63c18b7d205a53c48168b7d0dc61b6c90652a38fa21dca906d20d0fa21fec5b681caa44f2b8453d8abf14662a3c565921f84a2566a906c5372a9144562b98a5ca05b1b8c3c086e50db61ad4974911520ce1dcc90687c727d640b4536521795de2b9456390b31551483697491150ee61f4447e81caa36f2b0c51691638d062a6a88ac2d1058e492c536911522c629742b98ac3230319ac5165163a28e2ac288ad21f12fd40b6a858e3d1b9248fc8718a5c84670ed411983aea00b199c57243c7a48e42a41e38a8693df27bc88a4fd58cd22aa27a3c66914e138ae335907d147136f615c8afc818f031c0364d5da79631fe04e829898df3d049318e0c933713ec4cd876c98a3))) (q (q (ReplayFast.packedGroup 6 0x29cc2698a7f047a0efc5378a77000a2a0c2c08583040a28fc2b3899313e21fa4512876f0a56148c048853914e2045c630881b103a2ed444988f9211d1dbe11e84d314fe232453983bf0ace081453b8005150615b453a87e90f020f444ee8ed927ae063c58383f30a3e1dbc063808e8edf0fcc1fd8ed90fd20efc37c899100ba53ac104876f1b6e53bc8c582a4960f08f44648a7309a629fc1df8a6f0ace29dc0028a831db208143f493d7031e29c451f8a25055e498c2938091022e3e9c630809f10362644605951093bb29f4541926314f22e6ca978a130d7e2c1a269ca7709a6160c2b795651505134e26989dd144a232453985671db219dc53c49dd89a62772758c68314e1134e2698a6f119229cc11e82d517822fc401c8a5718f2062c6d4c39f0545134e4648a731b5229c418a913714490c5653b811706ee1cd429c823d0ee21f445f889930332094401b85c314ae0b1c51f831509a613342f292470efa23e43808a751042140475844d397e20b1c29c844b07f249f218ac251022e24f449f8d430fe217944a685d5062a134a923c7450cee1ad45c78a78a07704fc0b74da994ee136421183770e6a08f401c8117288a170c2f28a5711ea0b345c0927719d6513c53e49dd8e6a511a464c5071192176c2b49565248d232653b88c91b5208f453b88c91b7e141c4ee8b930ff61ee4ac78a830ae629d46f7c7810869277611e8a77119236fca2348c994ee232453787c72169232646489dd15061ee43b9903b000a511a4eeca3f056200e453884fb132627c42b985870b0a29d452b89dd12ce25d40718b0f1bde4bfc4018cab0b9a2d34403892b0f5623347f08cb907ba1b5a6f7c1a11bdd277651f823d10e215fc2458712919323248298a6e919314ec82e8a830b0a28fc4c989f114ae0ac482790e10f8629fc2bf896712ea038c7ec92ff0b2317342c8457f947e23ec4388cb90e260f440a38641142508f611e8a7302fa29d42bf88c90ae615a4541898914ed23264648735047a05f453a89dd14de55ac53b81171a9316fc6a49350aad715fc29d956b187a295aab5ca7b119208f40be8a7514e628fc6c3cc9d163e55724eec57f20a608f45398a77119205f453a8a7b1c7a361caae48c994fe08f40be8a7514e6001454185730afe172427e89dd14ee295c1df8a6f13e6232451f49dd960615fe4ee857f14fd277652b956b14de08f40be8a7514e60014541857313ba29dc3e18bdb211228fa4eec23d02fa29d45398005150615ccab58a6f2b3616fc4ee88cd172a23ec5c088f712ce1ebcab985e0ab3708f453985db02fa29d40028a832ad629bc51f9589812e4362ab9c37b20c555ae2bf927b935229fa2bfca7b14e2102c11e8a7302fa29d4a998a7b047a05f453a882112ea557211eca7b047a14dc5a78a7f0afe19ac512423d847a29c42bf8a250ce229ea847c5c1211d08f62bf823d0a722db41fc80370896111c25d8f470ea22e3a897c44b088e12ec7a3d413171d15fe52b90e1059a43fc29b8a770b8629ec538840b175629f43bd8a830f023d1c53a8a7f1f2e0efc2bf4bab9baa25d44888bab1801423e1588b0f225e345c8474f978ada34f62de8d3d216d08f652b8a7b24f629e47cb853904793e5eab58f9714f5347668e828caad74384512527b94e605f453a84fd24f629dc2b485bf2ad629bc08b89f30bc228fc47c88f511f62e044ee91b8aad7295c53d82cb14f2197c5b18a7ea4f7295c53d927b276208f453c527b94ae05f453d8a7514e629e411e853b24f600143e18a83182a50762b99265283a28fa93dc53b14fe438493d55678b7a15cc6778010aacb1df453a535ba16e29c29a8c5bf237144de87f8a56a0770b3452b44b5896a087c3eb48c98a0e00145418bed02fa232453a49dd8a0e13f44c989f1000a2a0c5f688c914e22e5c9ad856909fa236c4108bb5117e36ec3c8878d0ab607f489b48c98bb613f40028a83084629dc2b68735132627c446488cd172a23ec44d88f712ce36ec2ac85df0f221e3423e84a303fa40ea464c005150613f453b856d0a22108c39a88c913ba25844b5889b1a8615642ef948d0776128c6f2c3e31bca13724eeca8309fa29dc2b68511209a108c13a899313e21e443c681fd01ca121c0268323114e0ddc1f1800326a23edc4ee48c9800a2a0c27e8a770ada141c4c989f11352395453788c9191a2e746558bf92a8a22fc47b9350aa8b13f45bcc0bb0ab52326539857309fa1cd44b3896112d623ec410889b1a86413428883d107ba0f7c53885c90ab6156406c8b7914ee177c05d84a309ba23244154b7996f2100c29949a98f8a42d236ec2c9075900b613284f11bc21d8436e86e90de226644d493550242132479e83b1048200b2a9fcc350dd2265431e87a702d226f2a95c587292b025464252ed8eda25445da858525da04ea9c9cc8d00f632ac97f8fe10f594d2e38791b386b21eb285cca0f0f193c369a58a809caf2df4aa547098c7a552c0b680a30a4e16b485c87868e0f1a9435387090e0e3c32715c3ed29112cd608f86088d5b02448264349aa562bb43568ab706922bd44e68a6b18623d148948701058a2a545298b49060609b49c943498d5a2adc576834914721a0c59a8e2b14d62a9cac18c3901aa1df456284fd15da1dec57487051472188ca9589bb143246cc54a8b4906ae094415d897512f6) (ReplayFast.packedGroup 6 0x253c5c087ad0f560d4c61d878523ee439c34295a6a1731e243b682ad1e8a0e42650d46f29452e9685c87010f122dc4164879d196225d45fe8733097e131c4e382650d6a423c3e2945f1942326450789ef0c9a2e941cb8297035e112489b80710a8144de224844507ea150285cc79d138e09943c486b52172517c847875b0f922dc426682c9138e328460a8a0f09ce44dc64c92dd13dd44de4a7895917fa2e046a18dbb1ece177c6c784890d7e325c7918adea17317b427c8196a16b0c3ca59508f8eb2386c399505d95aa1afc56f4fd1a7fe176c60a8fd10f1215b496980a5138e0b7c50392871e5249527e8c9c7061e1ad46958bd30e024a1c3e290a09c5f0b1c0174d81938e0efc717401b9b021e24a198fcf138e0b2c00d8df127813f3e3c48f47938e1f14786cbdb28653c2600594329d9b1a442ac4eb1815e003a755c76d17fa2dc44a78b811b1f2b5c36286c7141226ac6dd8cab14122b5c7f08cb09a0f1f248248fcf1a0d36064e387c9173636048278a0e9b032c1c4e38dbf13de1e242118df11aea092c6bcd0c5286535d6ad38789072213ec56b86c50d8e28244d5830f04da3ebc813886d10e2161c58c8b4d20263c22683d049001a09743ac4cd382ba363a24ac49509e5331e824875a9943328415f867908461e24a378ad519420e4415689c7151a099401c8c7714c5328660a8b710eda253c4ac8bfd1702350c6dd8efd198e3b146504b7196e22b22663cc150eda12244a78b810f56160c65087170cf22b5a650c76d129e2e047b38c9798fe2b5c36993b298ff1b1c35f93ae982b170c8a88b718d7e2b32583cab30d7e2aba507caa30d7e2a7a4fbc36506ce00321c8c3912b4e0aec94383912b4e0b04a2f82ad16c646324f7d37d14950e46a1982ad231a1ad451d82b505760b0452a8a9728be00bc3e28c1513de2dc44fb8d7919ce0e448b58d750726138c28e851f22f6127a4fbc02f266527bea198a3b0582517c15a938c93531f240fc83af075a0484131805c928f139c3ab474192ce25845fe8b810eda1ebc56285bf15a118b61618c328aff29747308a5e8a1f15dc3c644d5801e3c32269c31920c50c5613194d70ec108f6316850e801f003c11e8a8309a60c541258a0f0f1a259c52b874114e6135429d904f0f8e438461e857f14dd1356007823d1506134c18a824b141e1e344b58d4312ce29cc6838a76847b1d044c49565047a295c18a8a79049629fc1669278847b29dc0078a7309fa151c5f38a6f1c7a0c5411e8a57001e29cc269811713e6178451f88f9058e32ec47d87e92a06144a18ac74114ae092c0078a7309a608f418a84d50f721eec53b848b14de28fc4a389f714e9251e3be831489ab0c543a08a57170629bc3be84d514e91dbe4c088f6862b2a0c0078a7309a627c43b78a7722ce26042e190e306291dbe541874114ae003c53984d30a7623f461e8fd1055a28fc931926514de025c4b38f9111f621c43b385171d9a1c4a3a0ca57049608f43f4944689ab295c0078a7309a62f6c8278a3f13ee29da245d583058e41f461c93cb006e01641a284f718fd0c5647b8ec5185a3d9c2f0811706fd092e4d48a6f062a2d3c1254315862a14ec12589a914dd0c560028a83001e29cc269823d00720c546df8a3f193a235c43b84d51c1237c453787130916295a26ac23d062a36fc51f84d3001e29cc64e88fb12ce235c43b80051506135453792630e261d043ca44d5862a1f0c85a4315801e14fa125ca77000a2a0c0078a7309a608f41bb8bed192d003e269899313e21dbc51f8b0714de0ac418a8a2513de00145419263126a29dc08b94e712ce25ac4b6881d1a861fc46638247049614e4007424b960e29bc18a8a250ede28fc15889ef126a29dc0028a8324c6134ca73896d0fe2331c123896b1a86259c40e8117006e092c4c989f11942003e538800f0b8213544a34ca18ee20fe45c78a138ea2112a4f7c24b13de29dc50983f91db24ed47884a13862a511a4f7ca7f062a00dc512823d0496176c5d78eb0862b08f45838315000a295c87f818b18620b3401c89ee862b2c1c537876f147e134c541831514ee045ca73896b1a8627762e185e0862b14dc8708a568497092c52b82cd049608f47a28a568497092c53a831512da1df46504315849629d43b78a13144a29e451f8b0714de0ac443b83151506498c146809120be334c29c852907a21e044ee424b8ede284c5128a3f14f22c1c53782b11b0221dc3f883150cee2a0c650926307022584142876704962db4669424b913629fc3b78a3f160e29bc15884d3047a19144c989f10f86331c53b8247049616fc2ac8c13175936065128a7912da3284002867714fd32865838a6f0ede28fc26994e715050c563f8876f147e2c1c53782b1000a29fc128868314e214e482e8cc7062e0c52583cb070f7642d2583c4d3047a26a453f8b9b14ee2c1c16a8bf114e2295c26c89071862328447a4b07935208f45838b9b006e511c5d7c53907f2111c22584191e8d2e6e29b8bae960f49ec52b87350596002c5f88b068edf1dbc52b4b0794e229fc53b84d909a62a0c85c88c99d5625aa3b7c2c717e229c461e853714ee2f3c11e82c7005e29fc26983531b01134e4648a7309a614dc52b90e1144a232453984d30a6e2d3c53f867714f2232453984d30a6e2d3c53f85671db23ac2269ca571192)) (q (ReplayFast.packedGroup 6 0x19f45f88a5a820b032c5f880cb14ce298c3c48a5b0072198c3b98a650f8600bc0528a6114be06cc904856d02f2071461540cb94b2298c00d81050196296c3318a65126a02945308a5f022e15b46ed896b1a8648242f040cb94c6041429c877100360b4c51e8a59161e25b43f889611702108c18c8a670e6a1f0c5308e2327e20d640cc89ed14ce298c3b58a650d12032c48a8a5f1fc21f5c22b8b36820b0b5c511866517da2992070c785001d006e00d92870f120404a2f89c7020a2c1c09187c316e2045c3a78a0f0fb60384a1990ff2b4e06ec26692530cca2b5a0ddc7890202517c4e3874f141e041458381230f862dc400d9287286643fc29c8c3d015e003c4f7803701c21124201927c82471e24080945f0e9e2db4507410580364a1c3c4810128be0414283817d25a613f42b98d97138e172409187c316e2562408b89ef0bc250cc47b82c7108d048e00d92870f120404a2f81050a0e05f4969874f141e271c35a81232b12092a091c4f10a761d843bc81bb024504063ed801b250e2e944a78b811646255c4898951101204146cb8bd70722198456b8a0922ca1b1c6ea8b49182a32ac64b84a910a212b40808c00982b006c94387db0cc22b5c5d2894f170225445da909b23ee1e2418e87910af249ea5d2c01b16024a1a5ccc4c70e651d3e21181050f121d3c650945e918f42ec3c8474f8f1250cc4e3874f118e1f7c5b848c78fb6198c56b874f059a102c2e18baa8fbf1f0c84f474f884604149e040e1938e1f0c60a401b8f120384a2f801b0e9e27bc3ef853716e23f446bc800e8fbf1e24070945f138e1f143ef94328e9f1e240708fcf28bd006e3c480e128be3d1c4f7801b16e21e24070945f020a05f49698b070e9e271c3e286b5118e1c043ab84cd21d244b447c48c7aaae1eaa00dc78901c2517c4e3801b084310846f8401bab4e1e24070945f003604144e387c50d6a00dc33e8a0f09e2312429d8b990eae38e4399474f8f120384a2f81050e9e05f42e492d28e9f1e24070945f0b863c245b840e18fb651bc3a78c1516e2108c3ed810517ae0e444e3873521ca19841328ad7141245943638dd511d625e41568d4314c62e94180878b01c2241c2f08b19021e231c1d584dd094227da5d2c789020a1d3c87287db0cc22dc460a8ad71baa298c4b98bb50f2215b45d292d29c131f241328d808e9f04143a790e49c030b0c4d44d8189e21d823a7c9c7020a1d3c2788ca1141d25c62bc8e008fb7041482e474f938e09943e487da84973c344f741058f120414a194235823e1f243a784ef297104163c48105046a30c4ad3897104960efc4e3424b8f12041492395a7049625c6342945e87231b443628ad684971e2492383912b4e4a1c11a8105138e1ad471789ef063236041258357015e09b43e189350eb22c1c12184fb2066440c4b8889302aa21843478ad69b03271c11a8655080638bc4f792870f121e1496985c924f22dc449a8b07012e35d62b987ee989f062c32c42359aea271c6278e2f13de1e243808b71182a3f44658800f12e62ed41df82350ada49ea6bac9c7189e38bc4f78701020a1f0c49a8d81250e0c6484f8970989f1e24380810528be19e485c4971960e569c21187890cfa35d4704878525a630ec2b98d2a820b271c50781050d5b1c9c6274105941e491c4e38105082e19549c587010d5a38bc4b88b71182a02bc658800f12e625e41b58bb51a860a9416592871fe6045c58385e50a7213342204971806e54f2475cb8919611ab63c489c7082e1954a2f8701248e0e44999876d006e4b4c4a8894f172a2e0465887ad16e20d4c02a88eb07a22c1c3c28cb9258e19344f74105938e283c08286ad2092197400646ada48e00dc3c495a7138e1ab44f7937d271a517c4b888eb160e19ec6ba8a7892e31e2492383912b4e32644a88c0b1d561afc4b88a7c9d572dc42e18eaaa71b271ca9e824b1fa22dc29bec9c70f12491c1c8836b054a1e1432a92d30e021724999945f2a7a0b2c5b892870ada4d4618c8d2aa6671db48a1cb9113091ab64e38ccb0f12491c1c88e2f28be450c161876d12a22e5496380c90f0a4b4c047806d0d5a2c1a963c789248e0e44ad38951176a47b4244878b12b61fc44a78b81250e1e24a978f1706ae173468c8387048e325a8a1c789138e38bca2f924707220a941a9876d129e2e0475687ac9b1f032417f41058806283c3c492470722569c0828b712286517c3b6894f17fa2e0460a867b1b1d450e5b889c70f1238bc4f78fd1001e450c5f09287182a49f693c927b8f0a4b4a93cc5010ada4b1c29951439fa2003c3c48b070f0a13ec83c92d3119a1924a994105a48e00dc4e386b50f1213c493c927b28be312429d87c3126a003422581052286100293dc5bb08061e2492383910eda253c5c086490f5e14cc1a9850105564b4c0c885d1001949e64e384f1248e00dc201878907221ad493c945f24f61d5c3ad87c904861db4943895b0fe249f4583853526660d4c6be82a505560b740c8806d2742099a999d06d071a4b4c08785930c0949f63b6895b0fe213ec4cd952b0b9a4bb464b8359071a0e1c055878b190949ee3c4924707221c0432982ab06a62e2a93cc4f10a761f0c49a844b18d2180a923cc310f121c047a282cd28be0ab43b6894f17021eb48c5c353195945ee164818b226f00e45d450b9a172) (q (ReplayFast.packedGroup 6 0x350c52e8a5918d640d671e8d129fe7100c2234d1d9a3a18da606cbcf05a20a9c83a8d03027e14e4673839718193f4637c954a9f9f099c02d92309efb3bd49eb4f358dca2df40fc8f29813a47a2767d0631d9e413277cc09111e53bc63bb81271ac20b5a75dc64307e601b274fc783001d36ae08f94b89a5f1f1c0574cbf86ae2d241de897b14421fc47784ca5a0c629725d0ca93156a2b0c18c8af38ae62c1a49dc07700e61762402cb6d17e21f4416a873b806e328239bc7bb05a20cf41d683b502060e6c09246cf80ee4682296d21112cd145e165942113ee0a921c8c8a307c50d3678791dd11b5052629f90e080cb0194534806501c22bbc3be8f35170a3d2c1a6951d1eb605247be8ca5039f3ca467b414980ca0384577877d1e6a47ac1a6951d1eb616fc5c28f4b15ce1c5c38c8a15136e1dfc61e800f0a7233dc6d5942912ea25ec2b7856b104236e43eb8b0918522d443ec8cab146e05e430f81cf04e20524402434d80ca03845778b851e961df479a9417069a1dfc5ed800f0f723d6c2b485bf1b550d367be806501c22bbc3be8f35282e13f42e4834d2a0e3d6a1a6c7b90ee60b340ffc77f249d03860328a6900ca0d348f5870103fe4314070941700ca0d347be8097142a26dc7a59315063229fc3c290d71e690d360328a6923d61c0432a806523d603841a68789231a0e4461e82c717b6505c2018d5f159e1f1c29d8039083a01dc93b8c66872347ac3808655082e30c4633434d858e03843c491eb0e02195483d816d08060e4428b83c9287e18ec7f1908711e60c041a6878f0f0a259c79a88211bf1145e03280e10f120e448b78c3d17b61f4429d91eb0e02195420e8bcf01c2505c1a983710f0a3cd42b990e321150e465ed80e1282e1fb47ad839123d20e5c3264391812219341a9916081c31e2403291eb0e0203847a5839105a229a465d94f10a2e195483d954b02da18e49d5852b00da106c96e451780ca0e448f580e11e960b445348bf10072210c0948c66872301948f580e11e9629a475d8701186607fe618924e81c301940708f7d03fe30f453441ff81c23df41bb878900ca14dc3e88ed081c30ddc3c4806504ea038429b8d210fa21e1465f877281c301948f58777197e1e1479a82df15ce1c5c38c8a150e02195420185010b9237e446d8bb5117e43bc58740658e0a2e845758391159a0194a0b80e103fe28d45c9853b2b1e3d3421a94490ae63cd20ffc70507222b3407081ff187a14ec7e741ff8e0a299a070c065282e1c141c88acd17422bac386870f1efa03842b98ac10f0a003c98881ff1e961f1c5e0924c83ff09b404b82b11d7a2bcc60588910d9d038603294171efa025c3828ba115d647ac38080e103320ad40ff8f4b255a0c6433b89671f22299c7a688fb0ece195c28b818f1df107fe3828391159a1f1c8a540e180ca505c3828391159a2e8457580e121123d2c0efc7c70ee503863828bc680cb1c141c88acd0a6e1ddc5e3870d0e1e1c145088ba115d60e445668b9b1e9614dc3bb82ad01c23df403292ad12da1fc4400882b12c2226c12890351d3e24ec8f887a901761e142968f3481c31c141c88acd0a6e3f443bb40658e0a0e4456685370eee3f443828391159a14dc3bb82ad17363d2c5d08aeb142226cc386870f1efa0c6439b896712da21c43f886cf01c23cd42bb8579276609240328b091ae221641ab8bc711ba054400181df03fd038682f809115e60382367c73b0d9a1b3c49d93b28e6f1c145d08aeb0e6e2c3a1c8c70517422bac386870f07223df469788f7176a380c7ec87371fe534be3828ba115d6176c697941726be1ce2697c7051a5e28d401b905d0e0a28d42ed91eb175e3f3a7f9c78d0b024eca697c7051a5e47aa1c8c70507223d2c8f58ff30072210c1688fcf146a04a45334ff387223d2c16887770bb61c145d08aeb0a72505c9af873911f223dc47d8bb524ae563446947398b86241c2f0873916ba259c46943918bb61c145d083770fa23fcc1c88f7c9fe71c147f98a351742176c1bb87d115d64234a0b8b6d1f9d3fce5d085db06ee1f44382819922d92e8638291eb0e02299c6188705174247aca8e8a35006e3fcc5d7905d8cee3d327f9c705146a3f3e34194289e8f100c6fc4ba18efa3cd4a0b8f471e961c145d087b91eb64dfc2df85690bc223d45c0877f23f52e86382877317423f3c7e8c2c714cd3f3e3bf924c9e8f1c143dd914a9e6b2b0c3828ac09e5b15a4ab048c991921e32786c5371e693c26544856d152d3b3e0488ea49d5718ec19d8b7c9d4b0c0447948e38e0a238a73dc33d04660a5a41bc2af048e0d6438c88369c731f5c7f08ea49c4711643ec4d7993422a9265fc00f1e5a0ef2650c3f90a7244ba64bd42b197e1d6a624cef70c8218ec09f87470cad2f5e4e7834317ad30563428a2697af273c0b6829d139e05b42d68ba70a42190a5d2d0591445014e02d86f300a52dc656193fb14a12c1e2e48d2a941f05a40e049ef8cbe499a4e3d06314bd24562bc87fe8fb721b4688474f8d9242a2344c11f001918068d08640895339ec558418da7ae12a403b8073031a51349c583c91ded12a676793d687232f6c533424b812e2aaa0e2d24f001e49d41de93bc83770ef452041b39c5e0b340c581b282470efc065ca6301961f145e08b6d0c0104165878a3c8197298c06581051446) (ReplayFast.packedGroup 6 0x48c469c805b286e1234118875704ce1f0c0d8950b17e21072794cc0b061e503a122ce630e6a2ed4641887b06ae2d6c06e8b0f09121ad413690151aaa302c15882451696200c0a3892b0dae1a34793c63d0035398e5da8b0f1906122443d835716b6037413690151aaa0c3c60592d11e6a007c401883f19560ac45a5812f07aa12dc9ac4d559e4e27d46aa89fd1cc62864040807f18160c3c13683570716223c5c08f2901223cd615882869e5330b48458a0520be2802793ce63143236d47934eeb9dd60b541328539279d3c9e7318a191aaa27f45da8a1513da3c56187800b140a2dac6fa8f9314013c1e84f89ec9d93153c4604e63807e00ec02f8061007a398c9d78c0b176a433c15c8631169539ee4ac8d430b863a12732c0911df60a2a731cbb5219e1ad415c8c0b1b833bec5a54db5877e27b26aace65181615cc50090b51432025c187826d050e141c0be82b513ca1fa44f644b78c5612da6a7c3f90a6a14a26a0c7e902f934be6188b051a4f062c6da4cc393ee31c2606cbb517852e8631d93b50df92d463d38f2701462e9a59fc3f917ae14ac0518ba7179a1e9a4f1c61504e2217a421c20f01f201723a7c065198630ac5334737a6da222c4ec47318f0201922fbc34b097e29a42fb80650f0217dc03281bb069612fc5368a5d0e6225cc5da8a630d92398491b473194be17243c189d88bef06ec1a584bf14da17dc2368973176a298c3648677241917de53689c90f0a003c925925f12e625ec5da87f114b21d3c18494388aff1e0c032434ba73e0d2a28bcc3b0bee1724a7c44978cbe1b248a3878c874f0b443dd8737067a39ec14b955300e6443a1a5c1bb0696303490a434b869606ec8e283a712ea208424b87010e564b0490487812a1629a428b809123d20c046958a6c8a2f542c6e48973176a25d447d8513293a2ae45558011155d125e32a84030f02372471e8532874f0b448e283a70e02195432b84031a064acc3c080911c7a542c3d787ef2afd0e9ea0d87aa869706ec8e282d1074e210c01b85170f0a003c24b85bb241232ec32691a713ee0e5c0768b5108320a5c6b5834b0b72159224bc0650f5625cc24b8809176a46340328cc3269a1e34180935f24d647a459f809105c64adc33b91611455145e0dd918d00ca38f4a858d27092f28ec56e867715dd0e9e0be8e3d231a542c94683a715b906ee27b8143037615fc16893cb0a2e125c9cf90751c7a542c536929112e62ed49b74497828615fc16885171b924f2c27b81bb00ca414c24b8e3d1aaa3daa28bc57f02860b449e584f7037605f48298777092e3dac2018433287e29b45308d5f14b9125e168907b02da278c31d8517092e1bf22bfc1430e621e142bf800e8e6313dc0dd803702861cc48298e3d2a162e8465fcab51bd62aca5d0c0651c7a1eac4ba897311f62ed47648d41163f2dc456741bb828606ec16893cb163e500431e863b02da0fdc1f681f91e52017258fc2d127961ddc58f8f6b082e10cc79a863a963f0b4483d816d0fda1ddc4f1863b0a2e10dca09872b0ca9278e16893cb07ee0fb40fc805d013a23ca0ddc1bb028515fe0578d2f209d06ee3c1800f247634bc5c1414381ea3d0401b84f70afe01940dd87850e62050c5288a45148e398c52789c7933a260e4458e608e632b1c5778aeb133a25d447d882126ce48746fc950b07a2100c83f414382862e82396c5c926a1050e0a1950f15122a1c5488c9d163e26720a1c3190e5a2acc55586b902862672396c31928a60c649449063158106ee032800f2362493c0dd91c9197d15fe3c080f509ee1e0c00791b1037647441de8a470ae608e62e48bd2828725d44b98bb50f1e3c5455c40f589ee12fc4e480f500ca050c3c2800f249637044b9897b176a1fc45348a5914da0c246fa838704a228d20a1c4f7097e29b427b84bf14d2050c07a84f7097e274c4b98bb526de08e435c857e84732b042b98ab281eb13dc25f80f50f023a7c5368a5d2a1638f46e490e313a903d627b84bf04721e0c07a81650c7a278c5be80a7239e047478381650c7a1e0435a8641002e003c47e9083254a16ec4ea8973176a15fc53640f589ee12fc3c1924b001e00dc29d8731047223f43c08f6b082e106407a8983053a023c0b6805d017e0034396942b24621ad453689c72a1e050c60e49c7a4961e34aa0896093070a4c04e8b7d0c7903d6180828f269e190431e90830d6a2df407a92a50b763764536473189d6162e1fb844a897f2f6cab48c3c84731e0c27b94010c7a18ec0b681650b160fdc0be8037001e08e45368a59097e1acc91884b9089214ec4ff8e3d17a512fe38084c7097e49a4224853b13fd162e0be89830f06003c39882390d661c0411f82410b1629b492f8a5912e60c245da89c714b908e6007817d08f208e42c589c914da29645348d4f1466548c38592689a9f09449668d4e8e631cc4abb4f079ed6196c32a86ab272913de3bf84f698d71fcc1e885df23be3c3a26bc9791a8625d441088fb0fe62f8c26b8f0689ef13dc0078989015d13de3be877f0ef6560c61c834509ee339c320863d07a20a7414b809105a2492c3cc904f1b9229a49c0897511f6145452e44f7ab0630e402c8c6b07da18ec3bf80370f3247148278bdb09ee489c82ed3eb14d131ae3bf95830ef6059461c8345013a47a44798989249629a49c08a6112f2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b6c0a78cd5096e076a42ac275033202ba2a7c1ef025e010c6aa830f04da2c742a7885513d62ed40a3815515b6302c7d78ab7056a0a1c0488d4f154e37f448a84751a761e542b38577158a3eec29583f32a022fbc237863d0df219c45718ccb018e49fca26491582aa2b6c0a885db0042051c5da8fa9122a23bc3ca93f718c524567818bef15d12156021854f163a1e2413a82df147229ac3e482c910a9153e2ed8c0b176a0c3c3c8813d0572142e6fd826d1aaa07bc0108bb5061e1e44867848908a223040fd85db18160a1c28587a311dd04f60f78bb5219e07ec1878791091200840978d5510f6302c136936528f20adc5ad82871bf6318c09e850b0a9d1e8e0f78bb5219e07ec1878791091200846aa87a312292c7627487c903de051c0218bb5061e433c3c886b50ace386c3ab82630e46132400d9355163a18fc02e83f71c3d2c7627487c9163a386c31f826307f63c449aa805c963b1bb437c8f1126a9153e2a788ee90ab09944fb83b31c9a047c704800d00724e722dac4e91c361d7c70e8f95137104f65da90cf008621ec13688c1027a1a5c96841ef981609b418781ee896f1f94415854f017904be605830f04da04bc0f7cb1d12dd04be097887b176a0c3c39a8df51fb21e4486784891aaa15e4010880310b207bc2a7883f04da23041ea84b6825f16d42838bb5061e1e4486784891fb23554605827510aa398c010812f03320adc0578dfb0bb623ba097c8551cc62ed486786c9061e1e447ec8df510f604ba42acbb50086433c35a86c9061e1e442b385b50a0e12247ec8d55181609b44dd8adb171e18f473281471f760a2c07388ef0bb615122dacbb51aaa010c42a89bb156e3f144288bf9178639441878791219e21ec605826d1d920a2c2858eb9118216d417b48559ca22ed439a90cf0d923f641878df50f2221ec73183d5025f3b2406e920303de04bc82088549d9300845da90cf061e1e442448fd91bea355443d87e5100620ac42c80bd03dd3ae65da8bc30179398e1878c0b216116d61ad85b51e6139465da830f00861cd43c890cf09123f646aa8c0b0a8e418c2bc93c3133e1ffc1ea90b10f472ed418787910af2433c2448d5510f609b43d18e5083df0c3c13682f72406088c0f74e5188a22302726c3ad228a52ba6e0caaf0ae62af26ccc9bb161527ae0218a6a8f47153c7bb812f240511460fd9121096d08c6a1887a283630b543bb4043808608c40d8800b0f8e114413a8bc1247506c62288043046214dc0d88c0b176a09d454990cf0d921ad45468dc1077a43840e14451846224d40214231846206c42288421151511465da90cf0d6a114477d823108a22ed418787910ace433c35a80430362302c136896f051602444f582ad17e209d429583fb1b323d040e18a850fd2170c5478de788162eaa6ccc7c527c609940e649eb84620c3c5da8b6b036227ac3c08a91077e299a4f5ca89077e297a228c2310362114454687c51c9911465da830f16d608c402181b108a22a243e289eb028e05547758a2c93d7302c187896f056a27aa228cbb5219e1e0400d4231976a0c3c11886232432465c5678b6b0f022b0a118cbb50f120c3c3c881b104622a2c5498de71e1108c65da830f0f121e4486784890d6a010c2838d55181609b411884511596269c5648acf100a3f6454e863d028e0a2c07390b311dd11461188bb5061e1e240218b6b1b322014a408781176a11448f190ce88a3010c3c48805061e2ed45b582cb08a22b0c570915b22ae1e045d58ae688a30c3c5da8b6b008637d47288451157d39463c4880529021e043348aa29b33010c56a8ad9039a298c87f86692ac508c65da830f04622dac6cc8abd0f02465a6ccc2df04ea366492787e914d13666021830f18162ed43c490cf0d6a18f40a3896f100a2dac6fa82b51b32478c3f48a349b3318ec1f98ebf1b321e0452f4d9983163ce2118cbb5219e1ad4605830f159218f40a3896f056a28bc0efc7e914c1010e6058bb5061e09b413a81df008608c46548ac9219e1ad431e814716560a2a654c57d1a6d10861df8a60846308c45da862303be0c3c3c48ca88087077c0218231176a0c3c3c48aad0842188c654c781269910865da830f219e1ad46058aaf0c7a051c4b782ad0ee61f148de41df808608c40be82750f8e077c2108aaf20a62f045c1818c8843077c0218c0b176a09d43119219156a108412282b51455077e0218c0b03be0c3c1368ca8808708c40d88bb50f1209d416f8d99150e302c5da830f04da010c5498de79bea3ae2021c7c300850916187826d050e2d2c13a8097253108c60d88c0b176a0c3c136823115562a2412287c71f5e27ae52f909f145909163c4950b1a6d08c60d88bb5061e09d416f81c9150e3db43c4879123a217aca8541c9972a41da0d8c87b176a09b4587835719061ad49688b5b0392398c122862300363ca40d88231156205f43078ec9155508c65da8b0f048a188c00d8781046112363bb8527055a379a118cbb519062c3c35a887b06ae4b440e48e63048a188c00d81b116b60ddc1188623181609b413a82df13d649c42a78e508463398c49a8e63176a320c58786b510f60d5c96881c9048a188c00d81b106ee09d416f8e3d1e2e25ec3f8823121fe45d433193e684633c5c4bd87f106ee09d416f952083630ddc3c48721183e3c743598781079a) (ReplayFast.packedGroup 6 0xabc9f98891176a1e2402f803d00c200ec01f80811202320c091867113f1048e2b38b031db205f4a8540f587d6148a040c08101ea152c50c40f581ea00f401f805f00c200ec04093af276619dc33e8a1513f22c0c0028a05143a31fc0918005143a1f145f689f5112a27a2091cb6d125627f2040c17713f224fc3948a19000a049c50e89e9035224543948a190352048c0a38177109602020d4c12713d20ab415787730f8a27d2040c1270332020403e81a902f24f5a425c84f1a8605ca394cfb502ef05dc0cc812317922d6c32d86550e021ca47ee81790e4e28647fe884a97ff4e1c0b7484b97fe051c42585c914021e144f88ee70f5a2d241a9947913ea38044f4484b810201f43d5897510962ff40d48e79055a0af44f492dd13e92ffe50285c3184a463a5adcb03000a55c432a8a05143a2d6c4fe4bc983322f2450c9571037505de0cc8177142a2ffc0dd8fde97ff2ffcab88a1897ff05dc5e4c681142905de20b8123033205dc50c8b03000a049c5028a1d2ae227f45ad86571dea04fc31c9083293205ba5adc57d09f61c046a2493d813a14ac49bc0f1011d215e380933282ef048c7fe8417028e020403e817713d205b40b2805d013a24dc3b68957179206a40bc8856926f0ab415e8299067627d242bc4170cae2126a98904882ef048c0a3808100fa0adc64c8957129e2f245c081a902f2195c38087ad06a60aac4f641238246286433d8a09024628640bb89e910ae287431e86410d6a1a144fc83f913fa32644a88bb51aaa27c4424878c90b3319404248498ae6212242bc12314321a0450a803d00c200fc02f803b1d1a215a091c123143a001450a8859140a1ee48278eda90b3048c50e8005142a03d43be8a0116b624f46a185bd1d09048e0bb80f513d200f4030803f00be00ec9d98859112a27d449b8a05125627f45ff93af024619dc50a4bff93d224dc50280f5007a018401f805f00764ecc42c889513ea24ac4fe864107f227e46da893f8d06285249bc03d00c200fc02f803b01ea4ecc42c82b5112a27d40408083122a28540328745126e23ec33b8a090c822e6c1e88cb913f924ae2be8fed2641245603e807f126a27f404b80b510362e546aa904d1255225618c82af20de4fca42cc06100be00fc01d86b50c7a31fa0bbc0f502ee28645ff829b053a0ab4168830113ea4fcc42c8895143a24e45f68b5b142921660bb8a1901ea00146678a1513ea2d6c15d893f0fe2245442c4ccf867a4aa25ffc177143203d45ff8b5b142a00145f68a1c96b700f4030803f00be00ec9d9873500ca2d6a5ffc09102ee286403e807f126e207405a82ad05760a5c4f689f50c9a0e5c3b94b5b8102020c3a286b50d6e18f45044177807a018401f805f007605dc42bc67b275d05de0bb809100fa01fc83d82ad10ad2456180833d27e627d20bbc177143a0a741a183450cf61a145048c3913f105de16080f5053a0c0470686b51e4d05ce50285c3231d03d607a8173122a28643f68176922b03d40b986810cf61a1450a8a0913f21b6c7fe863b0c7a53540fc805d07da059404e8299058627b207ac77b143a27d407a8a19057a2d6c5048681142a1b6c45783d10d0a27e45c789fd027615cc48a4b5b81ea19ec50c40f581ea05da495c9f110931e1450041778ef628740b98bed142a281433b8683141227e4ab889fd0afa1dbc99040f582e606646df8a150cee1a0c50489f901ea14ec2fe417382e627a40cc8783077a27c20b9c17302ee2fbc504417793d21dec50e8c1f02f205dc4248d5510a905de0aa808100fa0ad40d441738332018402f803f007600f44a5892b275e05cc0bb813f00b6084433b8a150e4248c432c492b8332252c3bd8a1d13d2020403f892b13ea0c641578b1d142a1a041c78a191122010c42a4b1d8db6123c457492b93d206644a5892b0c763bd44f5c6ab0cad24ae0a386390ef628742478a150d0228643c082b5140228543c189f116960024438857313da259c78a89fc891f1c843c086b3091e3ba478e49158f02280242ccce713d921563c189f08f4737e456344a7894e1782315c11f0bfe1c948c3454f859e2042292c5250af215dc40145258f221e3418e86d11005142e02e8f1117fd12de31d863d07f6057c0b4937300b9114685387d10ff50f561e8852483df14d46ce413d83de11445da830f03b61e44605827527fe39140e6813d0a1507be2288bb5061e1e446058199261e2ed4867830f0f2212240f781fb0042355443d826d0fca20ac3d1933907a9114609781ef176a010c0ed90cf061e1e44244887b152a0d5c96881fb1aaa00845ad80dd100624ac22887e5105609b485680bc88a307ec31586970dad0f560f78bb5219e07ec187879109123554010880310b21ffc41e87e5105621ec136815b19aa333a0edc1ef004204bc0218d5510f6302c5da830f04da076c57683d5219e1e443d182b91bfa07ec244845083b7153c0ed81cd03321e8c5da830f0f2207340cc90cf091207bc0fd80211aaa21ec605826d057237f4228c7e50ffe1144415883d19aa4ce40ad4451976a433c1878791091207bc0fd8021025e355443d8c0b04da0ae46fe87e51006318c4158859267d076e5da80430a9e433c1878791091207bc0fd86b50042051c6aa887b04da2b446548e03156e200c42c88551472114413288c114d60b240e380391f7e)) (q (ReplayFast.packedGroup 6 0x2c2a0b8c211002e05c2793c49b0c7245aa775c0651dd53c563808c3123d521560b582c510aa4212784c6eb0c7d26ce4d787111365153e0ae854e9e0f03a44774f05857e2a3a781c01b0f193bee863852a9dd73d845744ee995e2335456d4ee78d8e1b146124edd8c4a304a76dc5610aba3ddc2b787fe917b1f8c45e4ec981e60b641344e419c8229aa75cd05b18493a8e6a18c6a9d0b22bc5754291900a06ea0e3c2950522071a741c7d7184939ee52389a11485149619483ac807700ec2924d9980763662631c03b18c52c2e01d8b0a9c7300ec71c46fb80761bea383c03b0e0d304e01d8c12896b00ec25a437f80760dfa4e2c03b138939ae01d9392819b00ec06643d780760f5a732c03b2a09398e01d8fa89ca700ecab74e5180763cba501c03b1405021e01d80869acf00ec6b34e4d80763f22446c03b1119390e01d92ce9c3f00ec7e24e178076534a58bc03b162d092601d82489c0300ec98a4dfb80764bca2c6c03b0b1937d601d93009b6b00ec97f4d9d80764bba28cc03b0a3124c601d89309b0700ec89e40e38076038a6aac03b1fc1353e01d8d8299e300ec678432380760c8a5d6c03b1759237601d88dc9a8b00ec7214cf380763a0a1aec03b06b90ba601d82e8923b00ec48e4b3b80762cea673c03b1cd5252601d8948999f00ec7ac4cab8076404a648c03b1d4523be01d88ee990300ec7c74c7f80763b72584c03b1611202e01d880a8faf00ec3eb47e380761f8a400c03b10011f9601d87e4900700ec401404d807601323ffc03b0ffd2c6601d8b18984b00ec65547fd80761ff25e4c03b19012d6e38087b09683170c5454b1b87ea127a50ec03b0b9215cc4c2864b0fde3c3c1a688db07b23cba50cca21144e010ca0443c7878e1e3250ad45d1e0a28c2508cf1121823d4a506cf110a6a44ca504c76b139a5162502cac30ae62ad2500ca2b0d022ad24fec4fd0ad232124fccf3d0c1527d604f80bf01fd27b69f187a704c6273a4f4c2652a7d279613189bc916b0b3c5bb82cf02d609940e381f90dd6567431f48558dd6383a412cfbf02d2273a117c7c319e622bc5f78783045d208e2ad82e50f5d1fdeaac8aaa885f2b0c0028ac4832f1eac4ba88fb2a1637249bd405f8ae6017a091c00f245a25cc0218a6c80bf017c536408b8b9235d2041c0812a1e2c446e04081a85e1e3203fc46d0f0a497a03ec64107922d02030c011153d017e0458a62807f2a2c5038ace806b1614729401d807600743fb8034807b00ec00e8b1a807700f401d803f00be01840918a19141a24044f48a0102fa020403e89f9204232445e4407d93d228040918a19141a05f404093a307a2417c048853700be00f4030803b007e240403e807f0106102c21788b51046209405a40818246286450689e9140205f402f803d00c200ec01f89010102279403f8083140a170c8c7925316b623d45088b8119621c043858a15032e27d41ab885493d3309450e805f007a018401d803f141a24040918a190102279403f80830a8e282450285c30ada178c4f688f911ee34f447d8bb513f243fc4fe879127f651ec1808ef913d128266128a1d00be00f4030803b007e28344808123143202044f285c918fe14dc29d89fd13f200e42b9840b216634243f78a151412025c3e1909f25ce27a2648c123143202044f287c31e0d31fe0918a190102279487089ec984b410c61281231432001450a805f007a018401d803f141a240404089e5216627e487f89ec984b048c50c8c2513ea1eec0408f0713c930960918a19010227946128a050f723c1a612c9fd024628643bf8377141a05f4500800500fe15a46a44bc9a75e197c50a4b5b80fe020c2e18e171859283604089e5141a3d144f64a0d810227940918a19059a27b24f8c951129e2ed45c0878f19221eb244ac7011372212e2dd872997121eaa0edc6e9132a4b820b9c4e91c3a180a016ce09005a1bbc4ca412393da076c4fa8b5b13d2048c3b6895b0fe24fcc18189f102e61dfc50e41db9792017c01e8061007600fc04089e50e52225489489010592212c6128a15143a09943e48c351c12076ca5748958102279416489f9007219b4506818b175222520edc72916b627a404089e506a60d7c4fb89f103b6199c4b98a15213609943e48e1b0db62842612c72901022794425866d142a27e43748e088e5300f401f805f00c200ec9d7808113ca19843944bc9940a39ec091876c96b702044f282c516b641f45044b5b81022794030805f007e00ec01e8c290cc22402495c2c520f9048e4958122927f05ac2a5492b927e02044f2892b142a19cc504816b055a41ea495c92b127f0ae44f4492b8102279413282ad13da24ac506818b260a31dc8658038925702044f282ad00c2017c01f803b007a41f433093ae922b0c045bb48978de6565244ac84b1429213e3939304909702044f286670e5344a45064123857e27d2040c05f007a018401d803f01022404091866f1431152e19e91688247048c50e808100be00f4030803b007e2404002854a8247017c01e8061007600fc04089010246152e3358a148353025c630417386324fca091c1231b6a27d2091c2bb024627a40b992f906a62f3c4f6417380be00f4030803b007e020448088971a8619c44fc8b0302e505de163907a8247017c01e8061007600fc0408901024619949d741238632) (ReplayFast.packedGroup 6 0xb1c3fb950b246e10ba3bac5db1c7a141c3b587730eea10bc5c2877f151206cc516800f2046456478b47759c7a37240d981772a161dbc3e890a70fed1dbe3e28c33069607120d9ca5f0fd22afc3b58ce10f761dbca8585eb02ee2af40d98ac30f761dbca858775148e2e4c29d867515351dd654481b3158605dc55e8ac70f761dbc588896710e223ec55585870e260ba465c41b38eea2afc3dd876f2a1605dc423853b007206cc52f47758f761dbca858177157a197c56187c317ca2a6c29d877497cb05dc3318abc8f771eec7bd8abe8f7705dc55e8a5f059a198c3dd477597ca1dd23b7c76f0ee62f961668a5e8edf1dbc5238be5000a1f143e18ac715122aec641896b1a8640d25f2cac302ee2af452f865f0fd22afa464cabb0a6e211e8708a5e8f771dac6b987768edf1dbc5559451153605dc55e8de705a61dbc5558be515861fec3b78aab28a22a6c55d84d9108e2b1c3bf87bb001e38f47718a88908f2b0c3b78aab28a22a6c55d84d902ee2af436488c88edf1dbc52388471852297a423cabf0ed6211c5638ce1885e05dc32f8abc908f1dbc5238ce115362e4c29d8abb02ee2af471e8847157e4d845618e258d9233bc3c648478ede291c6708a9b172614ec71e85071b922aec1698177157a183c32f8847158623dc5038d13151133863b78a4702ee2af46708ac31bcf4d843318abe99c305dc6708abc8edf1dbc563941f0ede2b1c13a85071b92297c84f87b91c7a55623b7cc9d11f6259c3b78a0719062a223b7c177157a44ac56141778c4639640bb8a890f761f143e38ac715862aec6e18aab2a16379c7128dd3148e1dbc2118e3d193a135c3d58f5f972a1ce647b87389c4b39640bb8a891b861f140dd876e9bcf379c72c817715121eec3e38dc32a162b1c3e28e3d0ede0d2c864816b060207e46958e2500c91dbe72c817715121f1c71e87bb1b86542c5558abb0f8a2b0c5638a9b0ede343a6f3c00f1cb205dc54487bb0f8e370ca858aab158e3e245234dc39cb205dc54487bb0f8a1f1c4028a9b1586379c79a8dc29bcf39640bb8a890f8e1f143dd8805290238f45238de7216a3d7c00750b59cb205dc54487bb158e010c4b987ab0e0242c66188a5e9ebf00ac52f4de79cb205dc54487bb0f8e1f1440291b69b871a0c51646fda76a18ec2258dc318ea1bf26e1c63b0896111c3728f5e989300e4760473b8f8655c40a141779cb205dc3e18ac30e76370c51681bb22c51cee0bb85371b8628b472c87c315863bb48b141779b861cec1bb8e590fa2379c0bb81271892297c1f98d8f0db61be43a387870cae063c82dc09f203d363eab881270c7a252c58e87872086049c31e894b02de083c104905b06d6363a82dcdb729dd05de6f3873b1b8605dc55f80af001e2b1c523878315822aec82d86b520ff2c3c837c96117024fc282dcabf1b8628b45c78671153505de6e181769bcf0ddc72c873b0fa22aec6e18ac71556423452390a702ef05dc0b293a514bd05de0bb8a5e9b87370c9748a469b87370c555905b15361cec56383771cb2268c01c908d1576297c3e182cd15863804007818124ee19a455f4dc3a0b62a6c39d8ac706ee297c16690e1125614dc5238abb1c7a0c6474c835320461e0c5608dc31bce2afa82dca5f20b6291c39d8ac7059a43fc47e8aab211a2aea82dc73b158e0b4ca2888fd16ee2aeca858e3d06021fe608b8d228e7739643fc873b05a605ac82d87a516ed416e5c980051e6a563a3fcc7f9157e1cec7bdc7e914bd1cee72c87b9000a1dac2178377145a1a0c39d47f9948e1dac21787f923011cee54d873b02851fe63b5842f0e1639643dc8e3d1576188c0cc8a5f21c21fe44ba87aa8ff30ac408b88fb103a20843348d731556092c73e8cb9016a15ec4ef87f89cb3297c84f8a2d0ed63964563842f000a416c8b14e5994be427c72c905b236d396672c8a89213e28b44d1877317b60ab4523906f15762c0c49a8a9b155637240198e01001e41fc4b388fb103a21c465c8b971ef61c4c1e98e62a0ff37245558a471cb22a2451689a3161e323483d88371dce113c2e687d6a0f71e0c560444f906e3b9c6aa844f0fad41be3b88a2d1cb22a243b589a30bb642345558d731c7a170458786b529d5170618c81171a46160c2c0896712c225ac43888211702350c6dc8f670b822374584505f8faa3b9a82dcb6d037534ce1af8a5e845b13646998c8e826f04dc09c822c908b211440549edaa2627b2821d5150c79014e02c83fb1df6014a089c6251f6e044a820c9952b2527b637487bf10b626540ed89eca0431bc4970501f818a023a809c1d503a2304a807c835224539b6736810305493fb65728acb1466407c54748bd8b76159471e48b7915a202a22ec8bd08b9209645b8c248b5b16b45d388249fc301b42934fdf8fa244227e4c07700e651327e2c3bf14d93eee3dd82d69f6b0a542954fa983ae360a7b6cf6d144d3e4e4f78a370cca2b82279d38527c654ec2794f0987f63c224edc7011861128e4ed847709463a0a7c7ca851482289c3388127151d3d667ac8a9c9edb2a143418a929ec32a745178683159d3d663388aca9ea72884521868314a13cf649592e6941f08345074405830a101279cc057201e08244c84f3582d62e4c1698aff0a3e0a6a798d51b22d53cbe7ca852a868f0d1c3214f2987f6127a108c1d503ae))) (q (q (ReplayFast.packedGroup 6 0x145405680ab07190c5e7b38b0884bf050c5548add27b629b41668f4502864e3c554403d94da050c56e803d15ca097c29c8ce484bf050c56e803d15ca4384094c665147500f6094814315ba24d45698be9147619f4554853917c22fc45368a9727720ab41638a5523de457c01e80910a4e097c2b38fcd1219097e5f4814315ba28ec33e8aa9025214e45f08a6d126a2b4c54b93b917e20ab41638a5523de457c4688a83007a024429483d1012626fc12f85270ace18dc2f088f511fe1e0c5c087f115d61eac68b86c1034f3554612403d8e6a19f440c80b5034e00f480188f911ea21c44108b8105121eac3b38c7c807b206405a88d1150626fc01e897512f225ec43888211a861fc4144828d1d22358c3b3831706b236b49fe403d937e3d9c1b685e511f221c44108785051a3a4473287a3062e103401e4819903220745c088f913e52fa63f48a6c93e73d9c2f2900306db2fa43eb92f084bf050c3c1948a82532bbc0a192131a7a097c0a189f3147639f45e082d517e200e42028a6d05aa04a41b64e7d8fa2427c53649f395de050c33b8adc84bf2bbc0a1825f15b9081626d804d1195050e10289f3126a2bbc0a18aa91cfa3caa742c065130939f610289f31a7b14dc9d449f393e6050c5548d3d1d0939c67bd8f0e9a7b050c4f982051cfa36fc69e835323e629b4a05878527ae05dc0c78ef528960f441e4921d0caa42d44664d3d93e608143e18773055a36fc52a8ab91cfa2a5c0a18d3d0f0a003c181826d138629b41e8909f1ef934f610289f31b7e1f0c0a1817714da427c9eb818f1dea512c1e883c9243a1954466870117024c0a4f9ca6d15ca08140a18aa913e61f0c84f8e7093e7050c4f9420582862aa48af8a6d040a2b948fa8d3d0f062bac5d582cd1ce319c451d4d3d840a39f4536915f152e003c8f98f1712f61fc4738892b2af9081669e8e7d2772050c5548ad322be2a5c3c2800f23e63c5c4bc897b1a861fc42f085e51ce20814a6f4d3d9cfa4ee40a18aa915a6457c0bb8ee31a7a178481a8ae49dc739f453685671dc624ac7ef82c72796081483a4ee382ee3b8c73e8a6d02862aa45698a9714aa073c54190b9217640d43f493d72a12063c77a8aef0a3e0fcc6c7901f0df142ee0bb8e7d152e2b4c52a81cf150614040a1915f15ca47fc410897527e21e0c57550b99cfa3b8c536814315521dc487087d1147642e43388ae4a1733e9c87093d71b1e149c0c7809f0df13b8e73e8a6d22be2b4c54b8143157214fc61e8ee2a16b1c04838cb81130940d647c88f510422e047eacdf91ef7377c4c24f2b8d0628ea73ec143155239f45728fc51d0b29b43f48a3b0d062bba73ec1431f8a27ce7ea8aee91fb2a5c7428ab8828729b4ab888fd058e295416689f3182e2a5c55c814316062b4c8af8e7d015e542c3c28a8291fb27cc60b8a9717e21dcc47e8ab90fa22b4c8af81271dc7295473e950b1d0b1e149d3800e982f0b2c1df912917e206ea4f9ca6d13e60b2c1df905317e23cac569915f02fa2ae43d58ee312ea25e45ae8d43182d27ce53689f311fa14ec166873b0ee127ce54b8a6d15ca2b4c8af93b91ef614e40be8ab91b92305c77189f311f223d452a88fb170212fc3f993f107a23a127bdd15f15a62a5c5368c3d14aa3bb40be8ab91dc639f2148d0531ac206c41484ee38ace3b64a854de7846e53320cac13f03290f2e1e5863a9baf1bac8e9441f80ba07e407d8298814b1d3420f8dd7014a379c7bc82d10eee4ba40dd853e9d470b449cc4de7883e38f4044874d24120b2c6f3818b16632cc41544de79c7a1e140078dd7077902960528dd7883e1d3471e80890f0a2fb462d800e883f1d346f38b651bce506c3a687890b7638f405288050f0a0b443bb93cb1e6a53c4aa58ea300da147428f93b52792375c2b2917d00ea01cc96e841f032651a2751c2d123d20a6c7ca86390a550296a0d80a49bcf38f43a68ea305aa281c8ad8bf1264648243f4866922b902968a8915b0cbe457471e80a50cee379a760c85316111bf61fc85390df91d363a68e3c887f05ac5c98ec10c8210fc6244e5981322c5a63bc03924ed1d36904874d0f0247923a6c74d16821e140078357061231dc8ae909b12e62ed409e8cd51ef255f48a84c778e9a1e140078e590f121f4471781cd1ef11d363a687e901111d3672c87890fa22d043c2800f06ae0c243c090ff007247943a6915d213625cc5da813d19aa3b8a3a6c2cd18ee1d346184ee39ef24de48a84e59a4122f6c72c8e3d1d471e147584e59a13e48226f3c5c3145d36ae54e947f159535ce113837e9a3b52446744ce18ace02441ea47bb8832139c22446fb8636345c70641b38eda253c4a88bb5191a13ec5a68bfd2952280c58783590df505de0d98177085e2aec91b87bb15852f968c384e909de36ac00648478d9241c23ddc1b3145a05dc55e867d16062a6a217c5db036610bc00787bb015d10be21787751556211c5618be1153606cc51681770cfa2af2217c76b108e10bc5638177157a1dd455581b3145a2a243dd8a4702aa0abc18c878315824b4c3088cd512ce19f448488711ae634723ddc76b108e10bc5638ac317da1eea423c1b302ee48da3baca5f02ee2af40d98a2d0eea472a3fbc8fb10423a8a3bac7750f772afc0d98a2d02ee199455e47758bb638f42838dc902ee06cc3b587750596) (ReplayFast.packedGroup 6 0x1ebc380835319da098c12e852d0f1a418c35a83010eae1fdc27684e70752013c006452d8a0e13f429647f78f1a1ad43ab84ed09ce017400680c1021909262df84fd0afa25d44b9824911f62ed45b7851314c61e3483192eb11e116be0a4819700221cdc283817d02ee16fc27e87890b5e15f43fb837705222d943e28c5b16c620b44ba8973049223ec5da87f316de144c3c69063090e23c604b8322905b16fc27e857d0f561c04676826307520e847fe805d105a1ad46ed955512c2024444d8d1f01fd20b64da87568fef0524008850702fa05dc2df87f70afa25e46a193e88fef27643dcc78324911d3e51e8c8314b11cde28381bb2429004600881970f12141c05287370e9e17dc39cc7831d611cde00881970292141c2be90a7015e003c3c28dc90e6e3c742968f028e6f100c6af83978f06006a008c011032e05243c485070afa06ec14890a7014a316c00787851b92438c3d587010caa195c2198ef48023065c0a485070afa00440dd90a7014a53a427d89810f0a438c46d8e7102ed00463228197084605243c485070afa02941cb87370bee1e145318d2102ee372400886c912ce553c51e8d5f2aaa20b400f8826872f1914283857d214e298ca7484fb0f0a05dc20695330806000478e801b1e06553c51e8967105a209a0cbc7b90e7205243fb878502ee16fc1cb81970f061d3e0a4857d0a0e1d3a0cbc1490a0e1fdc3c281770b7e1ee413a87890afa09943e28ced0e02065a3fbc00f02921ee4654896711f6141c13a857d22e24dea3dcc3970a0e05243dc817d014a1fdc8538a3c8fef15f45348e2514c51ee61cb814902ee1ee45038a692ace298a3dcc789147a1fec3e8814902ee0e5c28390a714ca263c5318cf114390e5e0a485070afa0e5c50387390f721fdc0bb85bf147a045c16989151a451fde0be812714791ee65038a588e731ce40a443978f1205241cb87d10ff628f439cd08d14b10e5e0a482d5014a108c2108a69072e28f2210cb7715fe0fdc0fc43978c4615f426b89810e7232c20a4ca61072e0524210850703761e24567909f0fa244a43dc4397884223c42108acf15921b2428387f713fe29841cb8a49193a23ec4b38b110f2a2a2c18788fda18a003a1cbc421159e2b2436485070fee27fc530878917b60b1c65d878d12ce23eca4e809111e6257c88f839708a11fde21087890a0e052426d8a6088431fdc56588fd1ede141c0be89ff014a10845458bd31d3d23f63fb850702fa108428389ff02ee029454595891a562614524830112ea23ec5308ef929391fde2108a8b11fa05dc28390a70fed23f628380a50f0a429c0078a49008625cc21088ab9e2e2a2a0a4c50711fa05247518a48829323f42108acf0a0e22ac0bb8785001e29840a483bc91fb269c54588fd14922cac48687851c02003a486c50721b205da47ec5070a7e54b2468c2cd14c122ae2a3850711562a2c3fb87890e6a22ac3e893c70ee522ae455857309fa2cac289955511f61ae44b38acd0f064c2a455c5071d451ee6565850702fa05dc2b987351e321ee40dd80a51b0e34ac524830121911ee654e850702fa1ee40bb47f7ab1229223dcd0b31595050e1898c90826f00f409b81430fee1ee44558a4317b6296a455c8ab0f7228f484f8683144122ae5ee87b90ee60b4c40cc68314451fde0a1803d0f72001452880051da1050e2bf8143007a003c181826d0f720014a8e877b00ca2d241de8975213e21c475e8a5c8baf2e04845457f8efe00f20a1c03d0efe00f409b81430afe1fb42eb8a63000a1b2c53487a394b619a453246cb8bd62e6c0c645d7807a04dc0a187b9170515fe3dc8bc1000a188c63341438efa1ee400281430ff63db212fc45908a6074458b4143800a2a4c542877b0cea2a440028065001e29041368177132e2a34a8e93d9150e025c0a1830b061a3c6c15685c904be187430f827f1702226c3da891d06b6304a13fc8cd10da3b4a12fc5c904da4cdc8838c4b119a10246988c908287003c520826d132e1ee427e814310da2e0432494ab0c3a187c2e490310fb232ac3da414396ea3ebc84f8a26826f262401e4129877a003a01ec25f026e2c0c0a18ad3152e04dc01e8129214e295455c88fd02ee542c2eb955a82873f1409b4129825204dc581825e8253050c56e8ae5025200f40be8ad30bae542c13f8c2d17a229b209bc03d026e097c0a18a6d09b71e146a085f7038909fe4bc8d4312ea00f47fd8ab8826f2bbc0a18add026e09fc16a865f15ca3d14536440d91b620845ca89750fe6144c1ec8e5084ff2bbc0a19212849f25d43fb8978826f384c09b8a9702ee3c5c4c2857f150504de577814312ea20843d1813708222b945f49212826f050c56e803d157205dc4ba88fb081a476c709824910421e8c20189791a8625dc49c8a9715de097c21189bf026e2c64365824f27362b9413f841311522314756874509b6176c2b493b90bc109fe41087a311f600f48ed825f1572050c56e89bf00060f64309827f077104de0a18add007a2ae40bb897511f610348ed8e13049220843d18aef04be108c45581370d964e6c20983d90c26145413fc7f304fe542c909940314a910361ef85710fe509264b988bf12ea23ec2ba851301b2156a09bc97512f61fc44bb8a97007a476c5778ab902862b744df8c2511f609245848f210e1e0d6443081371ace)) (q (ReplayFast.packedGroup 6 0x141c2d7818d0b92489446d8821176a22fc4ba906301ae1e322d7c0110bd614b224bc0111ad20a440bb8573009e16bc84f87c3092e1f3436587e9150a42cc54747cd8ae6004484f87c3092e013c52190b30fd229322d7c29102ee15cc27e804f1e8216bc5218a21148200cc2e48b2117a61dd4466896121be1fca3bac5c91702226c5a683170ab610a405d45af82ee15cc27e85af0d9617243b7cc9d0e6f020446646cb8ae6436a2d7c5070f120b7c8e485e321e50a460278507002205f43c28781001e0a441e292630b5e4f5c0c78ef528960f441e486550e022864365826d21a51b2e4c58a43149e29041ab8b4924d232d427d897512f6161436388210fe240c472145af809e141c0be829103190f166b486ca852300442f585070f0a003c0be804f05221f0c84f8773078a1c043b743c58cae19540d6807c8523141c3c280110bd6498c007878102fa019414889730fd2497a148c789176a010ca41404f8f12141c008853b009e2d3c0dd829121c20f142d781770f0a003c39b876f80fe25cc0218a3c8e6f1e0407045af8f12004429d804f05222d3c28383c503764384296ca3d0ae6436c52c404f80222c0c3c48507002214ec1e2804f001e14b493185af1496294452086c906ae1ddc60e82ad0b92211c0bb8a211a8228f22d7c7890a0e004429d83c5009e14b4931800f025216bc13680970bc62a3487086c903863fba2f1c26d1c020ac401189c28b5f26dc7008a928a5b414c008404f80222c0c027449794a24224549404f8f0a05dc2b985c90f06013a1e2cb930bed0dee2ef84cd19fe3c3a124c89b0da90526093843e80c3236c78740419a262a4a018c57d0ff1004601880110082281c03080af11f9010600881490afa0f1424b81770b7e2f4c00780410bc616fc2be852d0f5e092447b85e106f616ba124c57d176a09222f1c4fd0afa438c2df8c448b5f36248314041829215f41e2849702ee16fc5e984fd0a0e01042d78c83063225846958b8111363d9c2ac855b095e2004415819721b116be2be85bf17a6003c5a984db8f56133e3c18e18808305242be83c5092e05dc2df8bd3001e13f401887350c8a133c26d85af1ece178c64189610f06226c5d6801b0ab2156c34d845908ae285c584826f08521f6402080ba8bc7133c32281490afa125c0bb85bf09fa00c439a8a4b1a2623dc47a8bb51b162eb22d7c5bf0a5b15f45a944db8b7e309a267c011029215f424b81770b7e13f43f484cf0e0253b2267c0310022052428386550cae100c0c78ef50792420c79c816f0f9a18f224bc0310022141c24b43c5806200440a48507078a1dd424bc17d0f0a429c0078d41015d0f164cb80310e6a05242be84fd0b7e125c16f84cf1702226c3d787ab1ece15642ad84af05de2c2442f869b078a2eb430d87d8899f00440a4857d119a25843c892650602133a24bc1490b7e13f4008857d010223344b087910602125c52084cf858e2ca224bc149119a4fea040cb8111361ebc04087aa81b716fc5c087af1ece34b41bf40819ece1564257837e806300440a480a500c2020401880db0292004405280610102141c0be8dc90afa1eac7bf84cf0a0e05f44b388fb16e21c2c74b40318a0e05f40bb8cd90062108c24b87ab09b644b44b344db8afa133e6548c83001e43147a744978a0e05f43c4857d12ea25cc47d8bb516e2125c26b417592f2350c68784d71485036e283808102fa37240a4857d21c5020628381490afa0044052806101b61e240ba87d10ee214fc0dd84db1a4233bc04041758022141c06d82cb170605d40dd876e82eb004428382cb2731036e3c482cd03161dcc59887d080c300440a4857d00c225d44b988fb176a1e44180933111e501860088bdf029100c62be956300c200c4684920e80a3343c47c88fb13ae3a5a008c5070292036c3ba8785001e05f42be8011214e02bc503874d29d1004605280110292036c3ba87810afa01444e940db829215f40ba8973176a1e342df84fd117e156423e879103fa156c06d89791a86004431184cf00460eec02688a707c610ac87444cf82ea25d447d814909fa15f42884175829216fc27e80110afa05d4267851107a248fc4579248899f052400881750b7e13f42be87ab0e02195420190d11abd0ea631d83d10a21065e06c80ba82eb16fc27e857d119a23ec44d89670f1a1e4406bc1fd0ab6036c2ac847d0f563d9c4118691095e003c3c193b280c315f44ba897312f223ec5da8d431e5a343c030404f80ca34947814011809e298c0088175140e3252027c0110292013c06b87750f0a30ba05ec0bd08522c2206bc04f0afa16fc5318a5b164a2e5447d88f712ce17843c6879103fa1ebc7b3837b132e133a027c57d12e62ed406b804f02ed035e283879102fa1e1493190a726d9013e2be8973176a3c0c34687910f1a07f44bc8d43117e13f42df85590ab611f406d804f153e26ac6878c62809f15f42df89791a8625d447d8b251a262a12008c1490afa141c008817d02ee16fc2d7804f01ae27545e98a8f132e33c454640d78292065c00887370e6a141c0be81770b7e13f4211857d001e0ea44b0896b1702226c6a187ab1ece15642ad84af161210a405d804901ae0db42f143a9829216bc2be82498f063c0a027c5af0a0e00440be85d30292065c39b81770b7e15f41bb8b650f8a02bc00782490f56) (q (ReplayFast.packedGroup 6 0x6f6605871282631b2455e86b517b2291c0bb8ac5134606ca001c177158a2aac04b8b950a2a0ae460585130b0e161483c8bb513463f6464c8b1912b220bc60280030e26208c1e98131003a3e72098c1771d25000e0bb8ac51556025c5ca85130b0e268c2c28bb51fb21ffc41e85150262000c1ec868102b504c604b8b950a26161c2c28bb50572302c7ec87ff114a20f458c882f184a06f414381310fa906f664c8959180a025c15c8c0b172a144c2c3858520f2145418c827d118208f409983e3037a056a411c2b9012e3444146826f0faa0c7c61241bd82323182034c4e909de1f2498b81f90506040c0908069037920064d887250ead1fde58e8721192d04be4a8812f1a9e291a03fc07f026d1f3605285e08f7338242a1476f8f062b7a3a9c5bf18311cee1fc853509e21b2c2258169006d1b2e29a8f111f5917b67578dda8b5f326415c895112b238344758bb51c0e350c18f87190e2e01e49fe457188a615c42ac455585864b7a251d19913790eae1d58753075d10be3e4826527ba42820a6c7af0f560ddc928807f0ac605342b6842e829b1eac1bb807f0ac63c5c251814d02ed128e1bb87af0f561e14928414d8f560c644d98553029a045608a8d22829b0c5c2148c8312d6350c4b0889b12ce21c47b383190a5e09bc05d82850aba053425145539a5a1c5c56f452f9906258444d8f67062e202c2148f7716f113d602780110eee43841568a5d0aa60294008852f0632297427a897512e621c44108bb51906159c2938091050e299452d8767191d13d602784f50f72003a2a9c789009e1dc43e890e1014a13d400795710f06032a29ec1691f7d01e62c080788a5f0044543822f151e14e452c90e1144e3bb43328a8c8a5b30fc28bcf6709f30dfc3d744f584ea0b7c057804321c225cc4ec422f809e09d4052822f001e02bc021897313b22f443d7422f809e2a2c117842f8f0a10ba117c04f014a2a145478a8b0a0242dc4378f8d11b62084021897501c33d9c1bf404f809e01fc070822f0bea46ac148c53721c21cec5b6422f926a013a070ca5900ff01fc3c08e9f02ee0d5c0218973211501fe02f804f0a6e006c5878961170201fc5a784f90a2e4a4203fc07f00be4f04581901b0cbe4daa03fc05f15aa01fc4f78ae116064f0203fc05f009e14dc5a784f902ee006c5878961170203844c2405f809e14dc02f90e1045e01fc532422f89ea12da03fc04f0a6e017c870893514d2013c49a805f033214dc8708777178e185c07085db0d724a2465a896912c2263c007892317021e144e892492696232422c84570aa615245848a1704de1f6202fc04f126a017c1de800f0f0a370c3c180e100fe08bc3358a34845f0714944407f809e017c49a83bd001e1e143c1822f1b8626dc51b8ae7106e0a4418c896712ea320c3c7807f0af23b9a148c8211db235e2117c93501c20ef400787851b860c642b38b0680bf017c02789350a6e2b8451982510522003c11785670f06320c0708adf12d21ae449c874503961ddc26683f92202112a117c04f126a08ba148c043226108be76c81ca80bf2994027893520b9013e008817d1562017c0278011150e08bc0088a2b15560a4455a8b030ce22a62148c0110e6a06ecabc422f80222aac1178a0514ba55ec870422f8f862d3c84f8cb6809f00445588aaf25fa013c00892fd155e020e5818c5880ff39743eb405f80222a1c6418967104200440be8aab1562017c557807f13422a6203fc0110a762d3c0dd90e114b9017e0088ab10c46199497e8a2b009f1f0c3318a990a7625143bc40118022020c3f6808300be0b1c40f805f009e05dc845829112e5013e02f822f00fe013c2838d4118cd125e4c1908a80bf125c117804f0f12141c29681771b92017a296c22f00fe1e1400787810036038465a8a58892f01fc534422f80fe08bc534822f009e020c03f8c49174908be04182c7045e1e24283807f0022125c3bb94410bf214bc0bb8dc90a5914be16387850f023d8ca3685648a5b020c16385730b92438c67d449781060b1c283853d009e01fc62490748523020c5ca8bb51d9d08be041804f00fe31245ed8ba514d10636925908a80ff020c28380110f8636fc0be817709fa15cc0c68b6517b6438c03f8701045e1724924424580b63cca0e2d07112c1063604180111b7e1f0c3fd804f2781035e07d860c8107013c008878901ae063404187c3213e07140bb84fd0ae609141488a31012e0ad42aa9239001e23ec4b38c83218a2a32148c245038a05dc2b98083031a00443e1909f1b0a05dc2b9804f1a6e320c00790c50a5d0916041818d00221f0c84f80d7009e09120e2c083031a00443e1909f01ae013c3c28773001e35a4156878124c6006c9a9896710e20714122ca4b144219f452141c58a0e09b41228c468107035c14880830f0a0712041c0d7009e05dc0418aa521ba2a7c3649554810705dc2b984fd0522035c027849718ba020c6bb837724ea30ec3b744978ae613f45258d7714a1020e283878918ba321c0414291809e063406b85070f1235043f4817719b213f42b98097247223ec4b38d371906003c86285f4831b00440c687c717820a4406b804f18cd0a4606b818d009e00446f88c94831b0634296878102ed063606b8507002214b40bb87850bda003c51e82d723060ef206bc497052205dc2b984fd009e) (ReplayFast.packedGroup 6 0x28fc5418a7d14ee264c2d74123812246d41448b2d292d04161b794270206041c32b824106a61c0432d841707f219045c786b5227e1aac39786e910b61be43a3874b29fe0d54091852b117a210c62083b5176a29640828a6c8247159c2cf80fd0fea430c0914355a79601b45b442d7854e0fe49da8641171e062c0c7903b006e2da4051806d07d2017216ac7210eb5095e4ac8d431d8a0dfa116c265286e01c20bfc265075a0a0c85081032091048e065946b14d5032e0bf80cb14ca298c0918ec282ff05fc0658a650246288cab8867114b505fe065812314ba00445368005045a06ec0bf8a5a845b2974008813714da001453480cb02fa297c27e920904ae08b452c4257819629945318a5d002229b4002813702fa297c30792d909fa048c1d3877f147a4dec8ea8a568197032c09b801114ba24d45cd82d6845b297c530812314464b6468988f711fe1dfc45f87f114ae156c0d8c5d505ca3b7a065c0cb0e6a06c4536825706aa08b212bc7352412048c52e917104ae0ddc3be8a5f25b20b54493834b0a7d0b5609180af0e6e4dea12bca610efe29640918257144508b60d88a6d019648245308123144608b43bf91c514b2095e925915913b108b65368123192a2fc47dd8b6c8363032c0918a2320aa048c51180cb0e6a1e240088a5d100a4162065ca612412095c039812314d200145368bed00222974057800f0f0a297c2b680cb1de255c40d8903527ae1c042f08ef5032604fc695810f0a36147c4c88301018203fa065ca69000a29b40918bed0022297411680ca84af0f5c52e801114da0b5412b91c51479095e1eb8a5d002204dc9048a6114da1df496c825714d2048c5118c9d172a23dc6878a5b0cee13dc53143d785aa095c5348123006e288c1eb9053194241521ebc25707ad0b5612b82d505af0b5c1ebca5b14d2048c40c42d7826e004452e853714d2048c5118bf105ae17f482a42d584ae29a40918a2314b2094453082d514da1dfc52b924b1fae16ca1aac12314d200dc5d7812317490b560918a69006e288c3c4801114ba0b5437e905885ab004452e878914d2298ca2a87d116d9095e0918005209229b40088a5d0362032c5f6822d926a1ce20d8c00514da004452e89350246049cab8885b0caa195c41a8f39207618f435a800514da004452e8935241255c452d812714c206c41bb8c5b001e1e1452f87930ada376c0408960836300140918a23147a29b40088a5d126a29844c78a590b822c3a091c1b103862984904812314d200149b08a0714da28f452c8319022e348c2b681770f0a0b52091c1c314c2048c536941f045a296c12b9451147a1dfc16aca5914ae492c74d4257838629840918a6d283e29649048a5d0efe295c2d989791a86344c3be92d8845b048c536941f0386482453084d914b2045c2f288f517021cd43be877b1d0a297a091c7350246298ca2a801114ba1e240e18bf10f2e2db2091c01114ba048cab88a5a8247004452e81b11e6a28f439a81c314c248240918d0f206a08b40bb41238f1215b40bb87310f0a048a116c8f517021cc465841c3826e004452e8b9b0a6e2e4c51e8a59126a29a40e18a63162225845c0934b0b222c2409b801114ba24d45348537172628f45cd8a590386298c58889611702164409b801114ba2e6c52c8537172628f449a8a690386298c588896710e2263c7b888b9114625845c0934b0eee0ab412b8423113625a4491882112121b24116892f070218dc5a5826f07a20f5c34392bd0096238c0438a5e845b04dc0088a5d1736296429b8b93147a24d453481c314c62c444b3898f1ee2214c4b08b81269625a44918157029e1f64281886123fa09b40ec8feb12c9070e0d88137002229745cd8537172628f452c8777055a12dc35a8b0f12c22e044b388711dda0c6449a8a69033210149a58ed7161220ec0e185931e2211b437380648387188c29b848d2226149c13781eb0122533a0d8c4af0386298409b853703622e4c0278a3c838712bc53281c305aa281c5f893b714d1070e0e184af045a514429c8a3d06aa13d453643558ace3b640029214845b176c9048a59022e296c116800514d213642f2924111e908b65328a5b0072070c2578a6d0ada05dc3348a69045a0b4c1aa8781019508b65368a59147a0c6474c87852495070e21e8a59022e08b40e18a6d0bb612bc90485e111f223dc4108bb5244a51443a7443d845a176c25782d5140e2fc4534920914b63b2c912422d8bb612bc532822d05aa281c5f88a6914b648244eb422d838629b42ed80a514b2045c0e18a6d0f26348c3c290a2838710f425785db241200145348a650a5e29640e1811728a208b452d452f895e001453482d517e21e8a0e1ca3d095e176c904800514d229944c78a590386045c2f088f911ea21c44108b81244a14cc29c8411081e46143d981772ae22c2c4448a63012200a2257ca5d02fa297c008813725b212bc52c8a61022e29b4002877f1a9112be52e8011283e29b20bfca5d002229b40028a69026e2984532817d25b2549c4eb400999062dcc18c817f00120a343b3826f0ab6156469580d9095e14ba479ca650cce524c45a8a68890723e44b389751b76177c3c68791200e120c19148f18c2e195457148c990c231fa41ec6e91d1a05b4ac3482d855a41f4411c2bf29a104c65558177158a1a045168d910261))))) (q (q (q (ReplayFast.packedGroup 6 0xae40978393158613a42464393873e1b8a097c12f073e0e4c56186e38dc613da097c39f158e06d44d187c9158604bc27b46e3958e06d44d1812f825e1b8a1c9c3930ebd0e7e1c987c1073e1b9c3af8ac28dcf0d4c0bb8ac509cb1b9c5c3439f873e12364fb8a5e86c30d84a8f439f82ee2b1427484e5091a2b0a1c9c393073e05dc562826509e212bc51646fd82ee1abc56246e7970240bc739439387260e7e561839f096f05dc562866721622afa1cfc177158a2b0c3408a2c87270e4c1cf8353036a291c1328a2d0dce16ec52f835f14ea12dc55e86fd158e04f474a46fd89463e12373c265145a0e741cc839f02ee2b140da8a470c1618244d28ac71cf2254409e86e39a6629d20daca5f0a5e2b0c2aa82c30f9205dc56281b5145a1a14337867b15362afc55e8ffd18ca048c2d7c367135106d62978ac302ee2b1413285af109e2afc45a81b48d570dcc55e45d382ee2b14342866f0cf62a6c55f80f11579170613282cf075916ce3688b188b5f14bc56187c902ee2b143af8dc715361a1401c8069145914be39a8177158a1abc0bb8ac50d0219fc5168a9b08430b3c210451b80ba26f444b44f782ee1db456244f5916a28b209fc177158a08643b68bfd0f12268c55d950b09050406516810109722a6a080c177158a08643b68951176a0b0c09f8297053645ac18083f50f1e1e4435a856709ea01b432186b502ee2b1455e81010d92119c97b8ac289eb0b0c15386b502ee2b140c78abf0c8606d20f8d3630ffd04fe0bb8ac504321db44a88bb5027e429418081f90f220fd466f413f82ee2b1410c81f115761db44a78b81058613d409f8379054513d61618e3300da13d479892c1082a2f1227ac177158a28b433d8abc83e30b0c7198a2d09ea0a5c0f88f31157a12de0bb8ea683e312dc2d082c303e20fba27aca2d006e07e425b84b915360fd4275844a897305dc3428ac4896f05dc5628535095f1a1454d448d8cfe2a6a236c0710b4215543e489c10c0611b41ca8d3507df0fbc7f0446d80e209941d689f7123212f221ed0510fae387a112c177044a2b1210cc177158a08641608a2c87cb199c56143a78cf22af210cc21902ee0ab45628a5f12562af47a283738cc22afa112c2bf151108660bb8ac50572291a06cc17701b22b120d1c177158a1db40bb82bf158903667708a2c817b0c0c1368893112221c443d828705ea46a411280d90179037e181826d056625d44b9897b10e221ec3f88cb3050e0bd48d4838903ea0e1c0d180df04322fea0dcc2df02ee2b1415981b90ed90b5e4318252837305dc56282b314ea09b4181895118160a1c4ad87f1129e2e0443d837720460e1c1c491a901be3da46d341b58cc22af20d6c585056604ec3b6848707ca2542092c76d129e2d349768e82820b2ae455b94a9150d03e6a548a3c81e32e3c35a913f01e243e408286e316fa04940d6809f05e603e41a9846c81f306b40928b8f01e204145be80f90db61b8c1fc8eed0a7244fc32086b50f9643e404f82f301ee11b40da87832495049608280f1171e1aac618410581e243e41fc8aff1dda14e489f8641028e4ed45c786b505ae425417980911ea204140d6809f279230e445e8125195a06dc18081b915e2347452a41b98f1e25845c087ab1dd6524470641b787ae0bfa092ceed0a720fe40788aff276a2e3c16b909505e643e40d6809f187204149e48785227e3d4445e86b506a61ebc4ba897317fa2ed40929425186229b43c683a71c7504967768539035a44fc16b83f9276a03c45c7909505e643e404f8c3927922bfc7a888bd06a61f2c02e86410d6a01d420c94f5024a2c140dc81b714da0dcc63d8dd8835b0fe407882d70c82105c21e81af0cb504160788b8f07f24ed416b909505e643e408281ad04620fe40788aff171e4ed416b909505e63d449e48c390aca1e1a0d6c0f1171e0fe49da82d7212a0bcc87c81ad020b01647f1809f0efa0414a4441ad9dda0fe40788aff171e4ed416b909505e63d4429c913f0c821ad49e48c39069e32b40d6436f8eda53820dac3af036a0ec20d6c1470f0e22f43e5856506de53648ca8e2d183a51a452c81ad075d11b62b3859f1c7a3fd453643a7a9221db216bcb8f01e21be487c881702460b5c20b809f2a610b5e07883f90c822e3c32a865b0e923852091d0490109041669c847081f303e47ca82f281e33bb429c913f07f219040a38b8f0d6a048c37486f90db60b5c0788165028204fc16c90cb074e1e1408294350ba60304a6582fe874f02bc919836e81e30b5c09183f91dee2e3c37c80a30a5603c48d7808e85af2e3c09186db0df21ba41fc93b505ae0e9c77b80a3258614ac3c380f107ae54d4150836b2092195a1ebd42b03c90e9e5c781230df23bb429c83f90c8205940c78c7305ba195c865800d13ee046c3a3874b11ce3cbc1d841239dda00dc29c83f9276a19045c7843d074e1bcc3718ba7139e14ac051809f108603cc09182d718da0b743cc942d06ca0ec2091ceed0a722e3c1d38ba707f24ed44e7852b014639043798641028e0f5c51e877f23fa048a1ebc0a310861e6476443a7806e10f41fc8641074e05941eb893d1cad10f689f83f9171e53eca4484b928250f5e1fc864102ca4ed45c790951fc614ac9e4948900d90e9e1fc93b50c822e3c81d8ef7074e42547f18efa874f27ac5c7436f9502) (ReplayFast.packedGroup 6 0x253c5c0823700062aec0bb8111158e2b1410c876d12a22ed40808a47044a380c4d18ac100f2068458c8257990206d211bce3d1ecd08960808a4702222b1c0bb8ac504321cbc3b641b592a2253c5da8b8103671ff43d5413f83160d4c638411194be044455f810100061dfc89480af14e904460888ac70efe04fc55e81770cc22b1209fc13f02222b1c0808a750c8a05dc5628003015e06cc54d877b0cce2b0c3df86e904ca1edc850908f186e09044ca805d18a21e9a09fc13f153606ce0bb866d158904fe0888ac702ee2b143339513158504460808a470d4a05dc56280030726253c5c08abb1a5a0b7c10c8377022223ac115837e82633d9c12b41018202297c098852f15861efc19e800302ee2b141618c29145a1a142e9867b15361edc55e86e91ffa107c3d34101826205dc562800304ea0ddc55d8ac704321db44a78b8114be38f4616813f06a6447c08041a3916e104a0adc6c706223832098cabf02ee2b141f28177158a2afc330866f09ea2af2088c21900062aec0bb8bd51589000e0bb8ac500062a2415f8111158e04c40bb8ac509ca056a088c15b026208640018a8902ee2b14088876d12b61fc46b8894f170225445da934b0e7104c61128131158e000c0da413182ee2b140018a8902b604c41808319148e1a045168177158a056c39a86af02d648bc52f413182ee2b143b68951176a1e440ad811100062a2428381310f1d056e0d98ac102b6000c0888a891346068c4a8894f176a2e040dccbbb1cd60c6c6f941b380062b0c0dc8abd0db6056c10c817702222a242ed8ac5134608dc5ec81b3148d08de0bb8ac5158606e455e8237157e19bc51642378db61c8432b8b1d046e1e0c11ac2810c7906e6561815b0432000c0bb8a5f158a044454489a30eda25444a78bb51702009c5dd86611cd62afc56094230371087600d90a8837305dc754415b958e089400184f7129e2e040ad81b58efe408a0adcac314be1ef43d687010ef62b043888abf186208d2088c225036a2a6c0bb8ac50cfe000c5448ac3074e2af452f84af145a24ac5238177158a06e453a877f158e0c640da8a9b0bb6268c3b694a91c1a25444ad8489176a302c3f8811111de068456094230e61044618c804702220e046fe821d04de219441d815a895f05dc56281b5095d0e9e0da83a715350dce14e829902d60b6a0dac1b5157e05dc56283e5155614d41b98abd1f5a3c4439d84b78dda3efa1b9c177158a0dcc0dacaab036a000c5448177158a03c452f84b701422b1c10c84b928464b4c7f28b0f1852291a25ccaab0ba628b225bcaab01e21bf20dac177158a08643b68003151216ec0da86ab0dc612e43738abf0e6e2af42788177127612dc4a8894f176a2e040138f6714be1ce4555853508821954262800d1afa0a946568109011e1d2603682dc8e7308640bb8ac5134613ec64681248e6f08640bb8ac501e22aac6ee899a8dcf000c54485bb0346253c5c08f171baa1b9a07ac0f51fc112e60bb8ac5153612e4398412d825a211225cca9b14be06d425c8c3114591cc63368abe8dc7000c5448177158a0afc5638003151216ec27b894f17023c5c12546ab82ee2b1410c876d00062a2456185bb129e2e0478b842d0dcd17c63ac85f10eb512de1a985bb00062a245ac81a284971dfc53a4235945a000c0bb8ac50d0a19ec54d8abd09e21ba47468e4b270906d638085bb0f5625d45fe81b4844b000c11241b58006068c544400380062b0c0bb8ac50d02199c5168abf2252297a001c003036a12dc563824b0ace08640bb8ac5046a225225bc7490e961f243778999132a16a409083b10c12090408584c90019092e10c81b50d6a05dc59e8ac4846b06d40018177158a048408f86f920921aaa0dac1b5148e05dc56282351536382451682b7096e159c2e98aab1b92092c64244b7846a2a6c27887c91c1228b40018701036a291c0bb8ac50cde2afc824811f0c1235b464c43a782ee19e45624235846a0e9a246c7c91c1641021d3c177074e2b1211ac7c9000605dc56281b5148e1a143368a2d157e09944f490490ec22b1c11a821914ea04be09e822881b3099461a400380062b0c37180d915821b6c09740d981b204ba217c4f10ead04be0978003158612dc371842f145a1f240bb8ac50eae13c425740d9825e000c56184b70dc610bc516848d158e08640bb8ac5036a291c4d186b50df203542e98aab01b24bb47068951129e0c7c5da880917022eec6128b190f1a355458487ab0f5a088c1cf46e38dc62af2397c951027a5432373d07b14e91b8e0018ac302ee2b1433c867b1536378451644b7836a291c2468ac700062b0c25b84ef06521a9653a813d12a205dc64c8ac4896f0c0425b86b5091a2b1c10c81771c1a2b1225bc00315861f243ab448d80062b0c2468abd0dd233e2246c12f00062b0c22d87c9091a12dc67c85f30eaa0ec225bc48d00062b0c3e4812f02ee2b1425187a7133204841d882650cf628b2246c0031586265427786ef2b51116e3e4845b132a169c27786ef0c120e943ae445b8f92116c67c89990eaa37a222dc7c909461e9c9aa89988007000c563877f14ea1cd40da8a47096e0ef21cfc6a30d4a187423d84ad104a116a001c177158a06d452383930cce254455f80030ce62af433f80f11535000e55584fb00050e4e10c84f6825f05dc56281b5148e)) (q (ReplayFast.packedGroup 6 0x25ca0e1c04f11a103760278ac90292001401e8011155a029402f800f15160c2403f8acb134e2fc454e840b06ae37644558bd3109a1b44369897512e623bc410887b01ba51f4647414982920b3402792a30386077e3be8002838701fc02f800f009e2a2c1ab918912ea21c40a482cd159e2b2c8598a9d21fe427c22f865f15922ddc0b587a48293013c530407f83be013e09b801100be003c3b5804f150e0d5c18482af00fe29140e18bed02922ad455786c9196a37647758781123d070e09b801102fa2ac40018b930a760e9c54c407f855e04dc008804f150e01fc09b805f001e010c448830906ae0ac41c38243038643849cb87ea855f04dc008804f00be003c5438a2b07ca2914021889106ae0c24157838904da267c0558e4c87cb04dc008804f14561e241f28bed089d0f9602783e50195013e29b8b4f009d0e9e205884c872f1fa4065404f809e14dc87080ca809f017c007804f077a3d4c29b8291987a032a027c5370eee013c094c2c70195013e027813700be003c931924f17e20ab40948a211482292c1ab8846809f14dc09b85fd01e2013c1488a3c80bf017c06543818a7206ea101c1410405076676081d8846f410c9eb8fc9032505362df82a11d1d020e2ef85e109b2546202fc78500be15fa040c7832521017e862814d010608dc02f82df0f060202150cbb51bb5020600d8003010225cc5da8ddb1b560a841a8c2c717e102063a680030f5e0d4c3a6801b179e0a844b0896b1702350c3d580810ac505363c18083046e000c02f9571029a2b3454e8acb0e9a557c6ea414d800616fc2b68083046e0e044958351045e320c18c89611a462e045ab837d02990e0611b957d046e000c2df856d1e820d44117814d1116320a1a8ca4d09b62d9c73d423781061e2402f823701e21fa43c190c506a238bc9eb818f1dea0fcc6c7905b0df10d463c480030fa22f6c69084130ada3d8211bd0c50f06000c0418397046e0a844b58d4312c2226c5c0896710e224243f48f4105be1d344c280811492269c5648a2f15162b340aa85010e2e184438c80090c6e0e0418b8d450aee0eec46e40818ada0d44280808086a315b468942a19bb61e3c5248319151508de041878900be38bc31687d1046d020e001805f0a6e002c04183a7126a0a8461e8a8d072e000c5258b0f12c22e043c18ad9133a2b5a150c05f00161e2449a853721c203c43bb8c3d0f0601949eb8191031e0a8477a83f306a2149c2b3841315261cb4528441388261a0ca798aa286a33d441a8809f08a618f21a8ce0506a20bfa229c94b256a0bfa209d4f314690e9e02f800b0a6e0e9c8708b4f0522072a1d3c05f0016013c0418537187a292a041c05f0a6e43843c1805f00060e9c041805f0f063e4c1d3c6230036002c3f4893500ca1e243118c671c6e12fc4c283a712e64b2452843a7930a25cc5da8b0f277d0e4e5d6896080bf1e0c3c2805f0efe0e4c01e801114560e9c5228413089f17dc22a8ab4874f1e14001805f0efe00f46e48011123e0e4c1d38ab3145609d42278ab50d7226744b98bb50cee2c3c6e0896303760f14254444f8efe00f400887c3209e2a643c28003007a15e42bb805f002228ac4cf844f218a258a227c44f161e259c4b0887110422e045a68db911ba0c5a1d3c011156628ac4cf8cbf074e1f0c8278a990576104c52288371906259c4b088211702226c5a68db90012052c58544139b7e0f961638100872700f4008891f1b922acc515899f0006542c65f83a7072629141638bed271230ac3148aae874f00441df8a868727320c18c82af12c234ac5c0889b0e2e1564004831708b2346a1c8c8f911ea20845c08e771bf10e0e2018d5283032c7c55a405f8efe0b347a2803d0022378c0c087df155a1e14a85805f155e267c5438003156238fc6c492eb0f222e7418e8b1916a6397418b418180be00f40088de303020b341c192fd21c24e5c93b4383807a00446f182cd2545017e0c0803d0022378c02f87851c7e0e0a02fd0e1213e00f40088a870a761f0c02f8c4914890e0e01e80111bc62a1c1c187852a161fe4556405fa1c2427c166853b0f8631dc02f438380220c0418c909d14890dee2b485bf1ff50c962b4898512ea25e447d88211a861fcc1e8837a8497007c010828c846f1dcc3b882cd0a72319a10ac00f150107de22c8453162d05de130821481cb07dc0724101854e340c83a40e5963242f2001c003046e2b02001c0e5148e092c5638101151205dc56280031576268c12bc319056652a43b68e0d0b0616045fe86c701c62c641ac8256846f08dca8640e582ee2b140808a89057e2e1c0808a8900062aec08b8177158a0afc4d18b8101ca0d641258ac70eda25444ac895b17fa2ed46a187f118221bec3eb83251b76400c612424b846e092a072c2370f5e1eb45fa838301ca2b1a1c1c1011512000c55d811702ee2b1415f89a30eda36bc3a0895912b60c6c6a187f1071a087c192cd9d12a64d12072c1011512000c55d811702ee2b1415f82750f121db44ac895b180a350c3f8838d0712087c25a81f710c6220c46283250092039407485e70e7e137462f8252846f05dc562810115120afc11b41ed86ae369c1c18429163207b476a423782022a240bb8ac506ae2fac0018e3c844b0d5c5c485dd1e2d08661c88b08822352341f0410182ee000c56282190eda) (ReplayFast.packedGroup 6 0x17c0078a4d15c204f447b8d0080170144020800b159600bc211804106ee3d64334803f145d002e0058b9b1489002e09b8051000600bc211804100be003c09e88db0a0217240dd8ab1001648920ddc00300be003c09b813d11b62684017418197360102028c02f002200f409b800500a22b3c3348aca80ff56440174051800615a4008803d026e13f401785bf0ef60144008803d000a04dc283800309fa017c0078ae1030229448eb8ae6805f010403f802f1532004401e80cb238204dc29f402f80fe00bc065804100be003c1658c17077e2e140be81bb007a000c0088ab1156a55744b9907d027a2912017c07f019600bc0e1805f001e072c05741c3808200bc1df834a805f00bc0208a07170a070a017c04105962f9c117802f185217da117c04105962f9c01e801103962ab402f800f148a02bc09e818b12e60de463841cba76201020e1c03d00224bf203fc04100fe070c5cd8a9c838714e4020877702930b2c065407f819601fc02082cb17e101fe02080cb170a032c03f814900820b2c3b9818b007236a463c414980fe010406582cb16c6017c00783bd148602266338041059638cc798954b07f612441aa8eb308364b0203fc04101960efc0e58aa1007a010406582cb00be003c5038aa52ac641f4521870b00cf04f44b98cb080830104065404f827a236a020c149009e017c007808902fa000c6e4804104da019c03f8e3d045e49740e1856912ea2184000860f1a1902263f48088845f3a745434041809e01047bc8149148a290403f805f001e3c5c05789791a861fa40be80030ad2344a0a4c0670082022487f822f029245dc52841cf88161404685414980ce010403f805f001e0524549937506ae3a620a4c22f01121fa487f814903be017c007807f0cd2073c542422f81121fa40208a4d01121fa40e1c05f001e01fc54792451d3506c66c1812680cf0104027805f001e02bc1cb800500ce02240658149809e010402f803d24c6003c03f90ff014a0524520898b149a290c98e8357022e21bc4b989791f2e1d9c5da887b1a86406480a82f71dfa3ae20a4c05f001e08bc09e8c9a8113013c02082cc80cf001401e804f02fa06c2032c5bf17a50106044806500720524020805f001e0b1c0338005007a3cf400d8c1d0385019e0a4804100be0224163925512f2350c4ba882100ca013c8d582d300060c94ab189a100cd0c9621f808885a70b4c83e8434858f170c03f41298a02218449080828113022401e804f0082019416380a5029209d403f805f001e032c92a81291fda25ec3f8925b27823e3c5d5840b203a28a2163c04100ca072a044c065008200140e540658082019404480cb058e2fc40be8325000a06ea044c06500820b4ca2887fb16ee05ac0be87a50649019606580410292022456f8ad5135e2a3c6cb807f009e017c007835128a205f4558894322ba000c19285691a26001447a806515c21adc6794351858e010456a8351007a00445f88ab086a30104002926e811302240018351002200f4002800300fe0104027805f1c7a46e44ba89791a860dea044c041009e02240948bf086a3151c065838106a22abc5158325000a19dc55a43818a8e51445578325000a4d020a4c041029205f43bd8325809e00f40d8d50b009e004402f800f150e2f2c4b58d4300fe045c3e6414981960d443bd80410072052479e81c300be003c01e8309009e02940d88973176a01fc157cb6b05231e0400141c3951e2a143318a8c8363017c62289d8829300f402780a50082017c007827500fe3fb43c080030ada052467b8997150a42dc4108482829300f403f80030082017c007804f014a3fb44bd87f112ea208428090b707fe407454241279db615ac2ae40838d46404c35040418292049c027800500820a4429f848b0195010609380050386000c03f85c301062ad42b480cb00820b1c65d88f911f6233c6684083824e070c001807f00be003c0418a87019630a490f8a2a8107020c15781b1006e30a406542af8386000c03f85690b862a341c88d128363070c00181271b9201fc2b485c3081a31f41924083824e013c002805f001e070c001807f0b8614fc5c9943d0ad2020c47c88f711fe23ec45f87f119a21fcc36a8091055e0f7451481b115090abe0278a631d4a25f20e1c77d0293049c8538129009e11442fb87d12775049e157812702921e0402784350efa1f445b68c66824f052402781270efa1f445ed80ca8293032c0e1804f058e38bc0a441c38386032c3f482c71c5e272a0e1c0030196049c5e7805f06a60dc44268403283101fe0e18129009e01fc166c05f1d610abe0028bed0079070e03f804f1516017c00781c3055e2b3c002803d015e00440528bed155a0b347f642af80fe0abc02792b6855f013c03f8a2f055e2b2c1f2804f055e2b2c0e18a8b00be003c002803d0022029455682cd9e2e2fc44ba8fff15390abe027807f00be003c16682af159d0b363bb804f00fe28bc39a83810d062a720e1c04f03862b2c03f8a2f059a0f963358ace819b033458442cd809e001401e8011155a070c03f8a2f17e23d620e1c07f009e017c00781c3055f00bc05741c3809e01fc06e803d00222ab45f88f6081bb1df406e41498ee61dec3e840dd8a02000a03fc04f00be003c03f8149000a00f400880a5155a070c5f880dd00723cf452488ab027a))) (q (q (ReplayFast.packedGroup 6 0x1a4c3e1957505f50bae3bf821503be0ffc36186c1078a0efc180833d059609b417887170d260bec43f889f05d50bee17d82f501723242175c7190e2e1b0c36082ea85e3140436186c1077e09b4308850510d621841ad889f1242189460986a905e21582282c7b5189625cc282887b05ee3ea417a46b78a02312a093c6230972049c0ef456f8cc60b1a2abcd130789049e31184b9024e15463bf8214824f0f141cb812712e633da093c3c5077e0dec36086c3024e22fc2df87170e320bae3e1856f1d05049e40488bf072e0d5c1e285bf06f61b0c36086b70c220efc3d8897b0fe2154435481b103aa075c2b7812710060bac4348d65022e0aec9f64551917e21ec1cb8357078a16fc1bd86c30c220efc34c85570c4a1f142a882fd04e207da3e2c3c50b7e0e5c1ab887b0aae22fc16f855b0f7242b22abc7670aae0bf20d8c6a90ab2075c28281b08f871c5c38c86910aba02e474147b9842a09c400747b3917e1ecc22c85588f6f103c1ec834c8f6722fc46086d504e2360a3d2d4c7207a28da39dc37b06f21adc11746cb9886344a11dc37b0d720de20f4c34b13362ae20bbc26128e21d640f4816902ed07a611d81e8896f1cec25b86ca8f470b24132879d0d120eca3ccc4fd197a418a2bfc2cd0a0217241e285690fe60d3475a88cd08062e045ad857e8bb309b49ef440d8b92103208ac583022908f63b2823c8a8f151c2ec47878a8e1e1a2dbc5470b6d16c62a385b08027151c00947978a8e54a200ac547002911c62a3847088e7151c23940d18a8e0342001d21b0005031e063800288d711ac001459b8b36000a2cfc59f0005030e06180028b3b1674001446588ca000a2e8c5d10005173e2e780028b33166400145978b2e000a2cac5950005164e2c9800288c7118c001446988d2000a3c2c78500051e4e39a81ca826f160409b440d8a021032125c24b11191e0636d87f68bc70c0c2f1417f859e05fa00bc01720851df627e8b208047008c7294779a5d637ea032c56d00c9050e188814288db0b3c2364211800208423bbc213181d1dce1e4950082fb05f41df450b8a6a142a23fc47f1bc915c627e85708ee3007c72c476b80022c2a3a9cc99058d00860108e628e9f1f046b7474d8046359a3a4d4b704291d060118e748e7f1c9c4a347399f2a2c32016c7c100591cde682804e8e63466c166472fa90e0b2a396d4a707891bf6a5f83c48ddb518c1a546e7a2720f12371d0fb06f51b2657d82cc8d5f2bf416546ab8792420a352d5a507c918a68248c308acb15940014621857235ea2fec2ad1e8917de33583e48bd72bbc802834a871f045c15f85e521320e3a2f3c8f328d50016002891a8bbb00143dc45d3800a1d221b7c00506dd0dce00283728aff00144784105800a04122b5c0051805151600291548a8700147744541800a549229fc0051b3114ee0028e7e869300141a44019800a006229cc0052a9914de00286208a5f001497a44f7800a531227ac00529c1139600294c289b700148d244d9800a273225fc00528b512e6002945e895f001497d44a9800a4ac2245c005251511de0028d2888bf001457c4455800a44d2228c0052505113e00291e0887f00148784435800a46d2035c00500d5104e002902887ff001462b42db800a0b6a16ec00505b90f960028a38878b001456843bf800a26ea1cbc00515290e4600287d2870300142a0437b800a2ba216cc00505b10de60028aec86ab00143e54351800a1f3a1a5c00515e10c960028aa685a700142a242d1800a389a166c005156d0b2e0028a52858f0014571422f800a2b6a0e5c00515e906ee0028ad115e22adc8aa81ba83873d9c3eb41bb8afa2f4c0c0c783042905f64d58661135d052652a856d1491045618e8114826f1b44150954f11ee11dc2ef40cb8ada1d4a052c005110e2bc2044c00515a22bc488c8a8080ff02e4612405f800a43f45354051800a150a027c00514d501060028af115d243b456d402f89d61112008c7e31265003e00289bb15022ba405c81f680171db464c8d7a800b002c0178423000a004400780cb0fd20222008c011001e2b84002800b005e010479a868314650106008800f005e2034570403f867a00f65eb8b50802300bc008800f10510046008800500163cd400785011bde000a008c041000a0b440088353054a032a008c02f001e0104002800b1e1a004456790b311b2000c052877d00790046437802e801f01045b280048017002c017842300823a8c002400b80821fb4002c05f001604dc01f8011000a01043e38bc123a1002e0658041001600bc211803f0a7e4702005c005007e00bc211805f001e00f40088a45156a04f447b8973014a4abc2168fc6800b013c005802f084601041e2803f000a00f4008802f00a250ec51540518bd60102027c03f00821f14027807f0ef1013e0a48040807f002c1cb803e80871fd43d3403f80be0604758400b808200fc6b08041001605f401f8a0700be003c29b80ae807f002c3c0800b007e06040be403f801600fc3be803d00be003c52480a5008625cc948403f80161df401e802f0846017c007803f252245e40218972807f002c3be803d0bb60292005c0cb008200fca0f800b0bb60b3201fc0410016176c02f800f007a00fc3e28fa2807f002c001802f007e19a4017805f001e42dc0278a50807f000c005856d005e) (ReplayFast.packedGroup 6 0xf120d9c0e701f608bc4f6834882bf16fc6cd40e781ce0d2c07d822f01360f141bd86b505d60b2c3bf8bd705ca08541c8815f058e03c4169870882bf08bc0d9839706ae045c44c909b060e25e40af8d4312a50bae175821501ce1aea175c3971d3a0f120afc735077e057c0fe862c85cb00f459f800707f62f342a0415f872e0d5c11783bf0e6a06cc3168d6503e638d2073c0fb045e026c1e286b50f1208ec1a880e70ace1e2c2b682e502be0b2a172c2e501220baa172c39705620f141438c0b112240340f8c7850429039e3c4835106f61b14363823b01f608bc04d83c50d6a039c0afc15f058e07c43388bd907c907c65c7832483670e5c02f81b1857624ac1f2415f81e22f6439d40e7872e045c1df82cb09520ac469188c71f2217141ac80931d05026e07d837b05ca057c1f281b10366039c1cb83c5022e0efc04d835706b208543bf86bd06961b1c2ea876511ee2ed43c88d9d063a07c23b2c11713b917564b98979176a350c6ce85e0813709d4283839705760f1408b83bf0baa08543bf86bd06961ae436388c7063a1ffc612804d102a04ac465897512f220746a1809b0066129a2eac2bb078a045c1df93d506961d944bc897b1a861fc44a985d48ecb0ffc3d740e7836609d40d8850705ca0e5c0af83e5057603ec11783c506f60efc2448765042a0d5c2ea888f01ce2e04019909b064a03c416345d58576045c68b85d520120e24183862c81cf045c449888f103a2e0405a812b01ce204c04d476581f608bc24481b303620b941cb815f07ca0aec3b383c506f60efc35a877f06960d4411d86c70f16160c6128765058e03c439dc63d10b61cea3b2c397022e22641ac86cb9f1a1f5a0d9c2cb02be02bc10a877f03651af636286bb8efe0d2a0d8c2e502be0b340d882cb015e0f141cb908d0aa20d2a0d8c2cd05ca1d941bd86cb04760de41a586bd0d7606c2365c0fb045e0b340af82e5072e0f1408b87670d6a1f140b6863b07a21b2c1a583510afa4e1428884cd18351b2e3b383c50a8a1b2c2b481de8d971b2c28847c581f634ec11746d986ae15420afc2e5072e03ec11783c50d6a1b640af82cd211a2f6416547b19b6a426a0afc0fb045e1ad45ec80fb045e1b643d8837b0d6a0b2c137863d02be05a43e28f2500b91f161df80d51dce1f541db905a8f630854027826d12560b2a36cc34b0f621b6416547b181f608bc35a8bd88e7705b427941b18efe06c410a46d984da154235bc6bd0d7630920e1cb81169a070a316c04d125a1b62172c2e5009d07862cd859f00ba05b495581e11d7646fa2dcc5bf0905162e276858a8abb0b0c7198f3107f60da62918b8f05a50bae295852707f20b4a172c37b05ca0d2c36383770ece0f141df82eb0ace1574165826d04de08543c285bf06d207dc2ac88bf11ee25cc76285168abb0bac172834b047603ec11786b505861574719954a8abb16e41e9cdd7083d0bae172834b04761d9c07d822f078a0dec1df81b305960bac1808327067207e419d82151ffa09c41928505059a15f43c8896711f6144c288809507a6417a282c3fb1f6a2c520d9c37b06961b1c3b383c5077e09b413782150f0a15b42df836903ee156445f889f12e625ac0d9436986961d9c4b8832112c214bc17dc89b1d990bc6393875685d703ec11782c3052e059485282e506960dec1df86b50c5a085413882eb01aa027477383b70fa90bae161827506ee0f141df954b059a15f49e688fb0a8a120a172c0fb045e1ad43bf821504da0b2c19e82490f4e1efc1a442498a9605b416191d3083d085e12488cc81f7188c25c80fb0aa107c60d387aa8323205c1b4819105ba0a8a095cd550f59049e3df92e281f7151435a837b0d821b0c31184b90e76049c07d8611009e04ac16584fb03e20d4c1ab864d072d07c643088e5078a0efc62581df0ad21f0a095c6c30d8218441e283bf02561c5c38c84fb10d62e8ca028e82825704ac36186c10c220f141df84fb297621844358c4b12422e8c597940509563242095c6c30c220f141df869303be13f42b48861189623941ad8edd0ab103ee311850706f618441df8767009e09b4165812b000a07c43df833d214a0b0c2a587a707fe077c2b380fb0b621ecc02d89730f6a0d4c9728c4d1ad507c60028271072e2d244bc8d430a8a0e5c1ab82c7078a0efca9b8c0703e104ae3118611025606c61cb8767078a0efc1ff81df1e2e15a43d989728257013c13682cb0a0e1efc19e90a50586152c3d3817f03be03ec2d8805b2b59049e311873b09720dec35a82cd024e1efc3bf821505d61e9c4e782630256013c13682cb0586010a095c6230e76049c16684b90f7e1ad41bd82eb0f4e273c131812b0596010c161804e8257188c39d84b9024e1ad41bd82eb059a1dfc10a86c30d820efc0d8830d184a35543df87a70b561dfc10a81df07fe0dec308812b263e1ada095c3bf0efe085418687ff04ea1efc3d389cf04c6159c0ef83ff06f6184409581df03ae0b8c7bb8c4a825708541bd812b08ae2cbc4928923113e25dc2ae82e50f6904ae1df87ff184a0dec31187d7042e46740958f7703ee2cbcacb855883631efc35a87a7139e098c2d585670efe08540ef83ff0d861b0430883c5077e0bc428283e502aa1ec4142887310da248c5bd889b0362115c34c82fa8f630ab43fa4505877e4c7c28242f18e2e)) (q (ReplayFast.packedGroup 6 0x2ffa19cc7c90c1213a44fb84ef0762097406840fd811a026c3e48507074614dc07e86b501361f241d187a709720234027811f002a0854683833906ca0e7484743398242141c19c82cb0aaa3cc47fe848a86730dec16386170f921e9c1a58507027a0c3c40d86dd0c0617741f284fb06711b76090810f0f9213c4277832500ba06a413186dd07c90e8e07e809b009e1ad41d185f3937a098c24cc7c90ec2386c2ff85f28747159c07e809b0f92013c35a834b09320e8c68389f7023e0ec41d78263055a0b0c3e882cb012e172464e8ff10fde233410a84031136332c36a80b7036d126607e809b009e1ad424c8325058e1f3c3e647d18b2a166402e47cf89d217fc4fb929d0ab91f3616387c90ec209942ae4499858e026c3e4837b0d6a13c4217876104ba1ccc38086b51c1213c41a586c50d8e159c1df84a1098e3ee424c83d101aa16643f98ee7163217244668bf91702226c3da86d5195602ea3e5c0391c2201723e3ce0900724e748474339812e0ad42ec40fd811a026c35a833909d21e8435a809b067203f41d182c7093313a43e48e1b0eae099413184c707ca017424c8fb90405132672f82ca8747026c27487c90d6a0bc219cc507011a026c1bd86b5047e14ec30b82c7067203f431e8dd70fc10ce63e487651a0d08fe11f84fb099108fe04d82cd047e0cf40fc833b067212e42d08504847f0b3435a809b047e168c78884b9041e18f211fc2cb059a0e8c10a86b50136013c04687c91dfe08fc82084b902f218ec31e845b802e46841078b0502dd08fe4fb87c909de4514304845b047e109e08f90488747026c19485a1002908fe4fb87c906ee116c4ca84270e6613bc246823f07460a8a0bcc2c7009e026c1bd84b9069612dc09e8325121e102c3388c0107ca05e4164913689930234027809b0d6a1324165833d0aaa07e425c91d30f431f2430485a7874a1d82264c30101361ad4264821506520cb425c80d907ca005404b82b50ace126464e88d710ee544431f44c98602023404d86b504da4cdc466886d09923d5c25c44c98a0e0c043e4899509de169c30185dd1f5e0f92046c09b009e1ad404684b90a761322323c0970bb117ce4fb83b089931dfc10a81df045e1f2428084c913ee1e8c2a383e5023e191c15282cb055a09b499b815510da0a14688830125c20b32264c77f042a1f2427484bd0992099425183e52b2a1e9c1658301266e055415a8f80824f1f242788ffd0ec22794820408d809e1ad404d87c9011a049c16387a1001a09743b084f10be60c948a0855c811b13a404647a1858e1f2494290a1085e1e5e1f282038ce20c92093c7c91a0e08c408f864d1afa439c5ff863c81a31f2406889f709d218241ce8e1a81a303443e492bf001a13a49aa805d04c6386a068c215024e080c00680d109d24d52101c7c90f4e0d2c08f83b1075e182413182ad058613c402e82cb064a3fc409e82cd11b634fc88680bf1342332c16341278f92049c08f80c30f41049e3e4800d09d24d5402e8d4704c624a41d68727059241aa00ac0150f0903663e480d8802b1ad4093804f0972026c1018014847f097411f875c84070ca43e48c35074230ca00ac09b009e1ad41af87c9002a0ec4090811f04061e5c6e682fe84070d7c3e483ad05920ec408f82030eb201dc855420386be1f245f2800d0e4e41aa00ac09b009e1ad409384b9002a09741af87c7001a030417f82030c791f1e3e484e926aa02362648756802b0054132826306be1f2402e84ef011a373417f879702122cd2046c16f0c7900561af87c905860c9c5de8811075e0eb414c816d02ca047c12e81e505fe1e1400a808c8f8b1f242e88765823e14da39dc4e90b9e182235ec2d9075d1aee30e86ba8d331f24132811f186a52e234acc9d05950f9e0618564879b0f341f3455f89fa18b42ba80b90d2a21f447282fd0d32157a35dc61f0ee11a5627e8f4910c2187c34b86951b06566217bc87d12ea0bda35cc2cb042a0b3427d85d885ef0bdc17a80b90d26075461287b50b961f5a0e0c7c904ca428401c908f047e07022eacfdd0cb117161e28d13072d157633883e48a83386c77941cf8a8a073c19244bb8ab23edc2f040fb9e721d6c0d5903a81cf0b74662409b81f6026c1bd80e7059a12ec35a822f0c760f442a284fb0fe60c1c46644bb878a15f42b481df06950c1e5c0885f0d1e1eaa175c18b28d10b96894804e83a70c0418193d3059506ce1fb83ed02bf07e46ae8f3081cf03ec11783c506f61ad407381b3069608ec0af821503a62e3c19282c727e225cc338813d07ca22d416541d381e234fc0e982651b6e2c1402741d38c7a08540e98165015d074e69f885b042a02bc03681f9214a013a0afc1b3069608ec07380fb045e1ad40e9815e828318f4a388141286a017406082fe83a734fc42d80f103a6013a0f0c0f110b634fc0e9863b0c7a03c40f091a12a2e3daa0f0c0770e4e3f7432b41d3865218f41af8fc9002e080c17f80c9018a4124a26805d0caa12ec79c415f83660d2c11d80e701f608bc04d83c506f61ad4163815f0a8a074c0f0855d009d074e9f88973176a25d448886c50d8e1ae41df82cb1c064fdc75b8ee71c2e337447081d307ca1a2c2058c0102f243ac02741d3a7e225e46a18975122225cc30b83bf004205ec4078c0103a610449fe41d9844607620afc2c702be) (q (ReplayFast.packedGroup 6 0x39c07781870f7a001c16284ef224e0a8a077c6b50f7a1e9c18083970efe185c16582cd012e0ac435c40e7845e0b1c068c66507c9028604d84b9045e01fc16381df0a8e0284064c663064901fe03f84b9051e039c0b181691f62015c35a809b009e005414d8075069601dc31d8d9501920b3406886b50136013c00a807700fe12e4147829b01ce015c7d8816902c60e5c1a580750c76365406483e50596104c0a3837b01fa08543c383571696159443680b716f646a2064c0751a7e03bc001808f0aca174c3c384af0549000e00180c90f0d03be2e881090462114c3c340e7851e1ad404d804f002a01fc25c829b01ce01dc046863b020e216c02e80ef023a332c17b41078d6a026c027801500fe12e4147829b00ea0e5c1a5808d0c76365403b837b01de332c07e87870ba2159406194f7000503f616687850ae603f2077c0751b2a194c07787870ba2159408382aa81a303442e842f79a7e27d2046c29b00e601d461882670eb613c4046429ba09230c464f800d09d2562c3ad428f80fe34ec25c40ef86d60aaa073c07f09721ad431e86b50136013c00a807f097201dc07340d18ae60342073c63b041e021403a8d9501ce0fc41e4805d160a196c077903b20721e1c2e8856481cf083c31d8085019a0a3c7fe884300ba54c40b28d9f01cd0a3e03a83fd23263884257828f054902168248c310caa327c04291a10836442a066c4b710b634fc31e820f10860174a8b8ebf1f9254c40c58267001a4124274875a80ff013c03b801501361ad43de87a700fe077c066800709de0bdc14d82c504890a6e14d8e6d0c1233342a342f786860a3c7a29586819b026c35a80cd059a077c027801500ee1ef43d3807f0efe14041cb821506ae0c041788e8d096e116c31d42f1859609b41bd83bf045e14ec36086c310c20bda066c4fb00ee1ad404d87bd0f4e013c3228015019a0cd410783430416085474682cb045e14ec0f983e500d63604a3941f3a7060e5a066c6b500ee026c3de80150f4e013c18080cd09de0cdc0038215059609b41cb835709de017406a84f1064a1e2439a83bf05e20a9c15680971d7a12c4436887509122dec5d182f50a2a07cc1ee862c85e31914035818b20763a34154c67d045d096e15582a503160b72066c6b501361ef43b086b501361ef403b807f009e033412d800d0552042c65642a98c12040c65640cd8d6a026c00a87bd00ee1e9c03f826700e6332488e860880ff13a41784077802a013c04d86b50ace01fc27480cd0f7a168c2cb89bd059a07ac27e82a900ee1cfc29d84e50b923ad43f988cd11361b542ac877f0f710aa604d80cd0b2e168c16689bd06f6159c00a8397058e00142e4861703d60efc2a8823f89fa0d5c3da8973117e15c43d940cd813601fc2748015009e1ad425c80cd00ef01dc3938c310eb63ce413340cd802a12e403f804f01360dec1638005055217e40668339047e164a19cc09b06f6013c00a807f09720b1c00282a90bf20334192834b0d8a1b1c2508397077e0b3417d882106720e762e4929686730efc1bd8015072e01fc250834b0d8e1b1416382cd05f623ec2b380050a7212e404d85950fa20ce41a58397077e0b2c2548ca306b21f5c7408ee6819b0dec1638617000a0d2c36286c7002a12e404d807f09d212842b38397009e0efc35a84b7059a14e417d88fb019a16543e886950673159c0b68641237e0f4404891d8819b159c29c82cd094201dc06684fd10c20ce442a82670eb6131c88b433986960e5c93482cb0952320c1378ca312d20d6449181d90a7e116435442a986961b1436384e90942159c1cb83bf0d6a0aa4166853905f6208419c83250f0a0334583938510aa12a219cc67113420f9474387d085f7259c4ba87b08553164c25b823f864a14044c285c9200106566dc832481a30dec1668015072e03f41a540cd80b6015c2db407f81a201fc066834b059a159c00a839701360dec07e87d1032a2f2c0f84195802a0e5c1bd834b01fa13ec4b08785042a14e434793371f620b2a07ec4fb077e17245e980fd063a3b9c5fc817912e622fc5bc41799ece38e207ec5c9160e1e4417d8960819b188c16684fb0ace00541cb873501360dec1df87890b2e26f42d4877f03d608542e483571f160b2c181826d0abe03f42b8869711d2220417a407f81a20b3427d8567002a0e5c04d837b077e12e4117853b0b2e1b0436185c90efe08541ab87b312e61ed434987190e2e1f0c4748881019a0be46aa807e81fb218447285590d221b6462540d18ace005404d86b50b26168c78884b9096e03441a583970b921eac4b98bb51906535416540d18e020014046c63b002f468432a4015813603f416680151e22098c02785a30972169435a8499041e264200ac0fd059a023404d804f0d6a005400b817906ca27dc1ca839d09d24b848c384b909863ca406841798136005c3e486b502f241043d384ef0b4d05e611f86b50136005c08f8d0701fa0b343e48015042a013c0ca800d04ba0eb40bc82c30595065611f86b50136005c08f8d0701fa0b343e48015042a013c03b817905960b0c8b485c1032a0aa211fc6b50136005c3e483a50ec20dec35a809b002e047c68382c70c2e13a411f401781fa0b34046809b0f92005477f804f06f61ad4304848d0aaa13a425c89f7067208fc30b82c70c7618f400b91a1160a) (ReplayFast.packedGroup 6 0xe1c35182431a99044e3de92e1007a1bc44cc86ef0146284414e929f02e103961a4844d08461cd41e28397022e0efc0c3877f042a077c1ff8357185a14044ba897912f6044c4108d430fe2400c6d685e51aca03941c6444d864a113411782d3078a15bc1cb8117009e061c3bf81df042a33dc2938975012230a440e8c5f07c9113637484c30146552a0c3c2ad00be061c4118f4512560ede15f8371951a198454742a785a6113214bca930ce62a320c3c39700be0ab415d83e50932061c003805d01460a620c3c2ad00be0e5c15d83e50932273c0c382990b2e0ccc2af418780b20ab402f839705760f9424c89cf0b4e30a41db82970ef616dc28585d30efe1e9c15282a707220dc40c381ab09da36322e9c0591332072a2dbc77f0abf16dc10a43b780be0e5c15d83e50932273c156879f076e147c226c55f07dd0ede199821500b20ab402f839705760f942d3822f18520b1c3078499139e02c42db83570a160f142a28c2d12ea25cc4bc88211012350c2f284cd093e113461482c70abe01b43bd81df076e0dec03b8b5f04221a9a2dbc39706ae0c9402f839705760f9461482c7074e077a2d3c2bb07ca41a40b593d30146368c0034597853214ac1fa80068abf060c153455b88ca01b224cc34326ed104e3b382ef0ab5097e3468077077e1a8412f86a281070b3427e868d00ee0efc42e88611246239435180830aea2f2211fc3570f6a08fc4b981d11012501a0cfc68d082614ec3bf82150b2e168c16684fd137a1bc42b387bd00ee0efc0cf84f1093213941f282610eb217243808cf3119a14420cfc68d082614ec3bf8215137a1bc40f585a3059a165c2b387bd0ec21d5c1318701072e0efc0cf449989e20aa2209c04f0efe08542cb85a3059a13f44de86f10ace0efc74693e5028e05b4104820f07ca0b2c24c826d072e104c1ab83030b920a144388c7e82ef1ef4163868d0abe0c942d389bd12aa1bc4331822f0efe05dc2ae45a7864a169c374904101b215722d3c3250cc608ba2afc2c709e2157c2d3899902424d540f785bb059a13ec75b85a70dd21bbc997802d0efe0854027826d05960b0cad6916a8b4f00b41f281270cca08ba2afc4f10f7a26f413186f10ec1134642081de87d70faca4444c385a6149a154c2a9064912be0518bd915fe0fec1f9805d00da061450740d780ba0a6402880d6892b16543e881f904c61b8431583b4891b43d4036448b8ae63f0222dd3430df111563df839523860dd43d38495224d114e3d594750bbd0ff62b9873a87bb17242b98dea8793524402743a38d9a2c621a0c34118710e7609e8a56867314044c28f6720ca3dd445b43378cd6199c1f2427381e20914139828f227e1db44a78b81066b4a448ae866722b50bee2c99092851f09d415b86a484e709141f280f1058e19ac1bc424581e20fe487c8273207e16b41798091171e2bfc32086b5174e051c04f8245051e0dec16383790596151430b8703252225d44b9887110422024350844d1d660a2420187670a650a3e12282730b5a0bcc1fc8641028e2bfc04880f1207e1abc3b68951129e302c5c0828904da4a444ae9232848b03c41fc8aff1b7a03c413985ad07f22bfc291903f06f60b1c16583c50efe13549f8897517fa09140ef427381e209cc14782f31ea2424c1fc8b8f287e2e8424888bd252217ac4ba897317fa2ed43c682f1078a115417bc56d0f090a3e1478eec85472ed415c878d14a90a3e2b3827301e214d414782a305e336f43b642a392a2253c5da8b812522457c2e1895d26150a3e1bd8379069615146f5427387f22bfa122c26d0a6a1d4c15c83bf06f601dc1bc83c50a8a1c0c28081130c2e04a210bc3e5207e074e3418324813708541bc87030c2e026c9a4893f0595067e2e4823e833b2c148d0863a82c7172422b840909a240c4410883880ef01dc1a441078aea327205cc5750172085c28840a18d060f9204dc5f706f101fe0e9940e80ef01fc1bd86b50136013c00a8077014203bc1638397000a041c1f2817b02c60b320bdc4b70405058e1f282c704060d2c1f28163042a1b1436382c7077e13c40bd840308223ee417d83d111f613ec3c285730a2105ee1df82c706961b1c3628617033a0bec0bd8f42833b0efc1a584fb0b9a3adc0bdc17b06b213ec1a583bf033a1b2c773419d842a0d2c2c3831d160e1e120bdd09b12ea25cc4bd8911176a1fc46008c8d033a067c0bd8ee7206609ca0b1c2c70c2e0efc1848357169225d44b9897b12222ed43f88671064a12dc1668f43191a09c477387d5081e30040ce819f070d041e1a58397077e041c25b82cd09f6091410a853906ae058c2c38e6f081e4cec773424590aa04262548108820f0d2c1cb83250816058c083821482c72d244ba8973122204f46008b9f0595041e192840b020d04265798784820f1e142e4898512f222746fb40ef86f60b1c30b83970f7a1e9c3bf8215000a077c1ab8107059a13f42e487b5189625d4136882101dd041e1cb877f042a0d5c16384b7064a1724aaf87b481fb268419240ef85963e641ce832481431ad404d804f002a01dc25c80a101de1ef43d38301072e1dfc0ef821506ae140417840ef8f7a1e9c3bf800706e22ec412240a1845e01fc16386b5013612e43de80a10e6610bc06440a180fe013c04d84b90d6a01dc3de87a7058e00541bd80730142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1db41ff894e8a0b1dfc3b6894f170214140ef446989d60fdc23444ab8b9612ac2ac451d87220b2a25fcd730f5912ee1bf908a88d311a424f43c18ef60ba63bf800707820ba41cb82cd1dd614ec1658215169213ec98342e98c420ba43398a8d1e9a29e4204cb8916910f060e583c106f2102411743c18efe0f043398a8d1e9a4fbc53c43c1878215aa24ccc250b1a05e62e48178889b0e5c47d8871012e0ac465c8633004510ce1ec838f10150ba654989b715ce2ad456c84bf14a218440cc86210eda43544a8895b172a302c3f88cb9012e0f640118e91071e09f417488671281102633b83e51852013a1e0cc2914d10e4615883968673192427d8db913c61f62159c38f21a907362e8800c81431dec050401180221c7a079c575292902863bf84f701e6073419280a1064a0e5c10a8669058e0d5c0278b05080621340ef41cd8efe13dc07987a50cfe2a14acf897517fa1db41598a431256296a079c3791526068c3d280f30f5a25d45fe876d14d20acc4958a5081e73c5453440ef8cfe296a01ec7010806313a005c357060609b4142910310da090c5c08b5b0eb5001e00583970efe085400380f30595002e003800b0c4200f4077877f039a2a140788b410eda1dec2f541cd81de002c0038a410efe29bc0e68a8b0c421db44a78b810c92077c2df89d90f561c0461890b7151d03be01e83390dd22e3c3bf80ef03be001c3108b8700161cb45c0864919ee4d6c53d438f84de1f7219cc0ef000e00f419c877b0efe09141a3c0fb077a52d492740fb94a21a0451040ef800e002c310803d01e20ce4374885b1d1a051c077877f03be03ec2e38cb281f7188453b85bf0eda253c5c087ab0e02195c32a883501f503be01e80f106721ba469f885b000e290c3428a211b3e27ec04f80ef109230c219cc00b0efe0ce41ab83471ab213421a3cacf0cfe2a7219cca7f0cfe29c2143c06b055500f6003803d05960e5c3bf821501e70c0c1ab800b1d320f1201ec007001618843bf828708461db44a8894f18162e0432481df007a422c4c28b7f23ee004c11580f314de09b448185011eea2304405860f115a3c02079c22b0f5222fc78b89030a023dd434e80f316760ce21a2c403189e0b741524343917e1a747118d4481e70f046a240ef800e28f2072cac90cf22a72009c0131515033633c8a428017002c3bf877b01ca168c00380f3050e1ba497080cd03be03bc199c6210eda253c5c082ef8b924952079c7bd0b4614d40794287800e1dfc3bd8287072e0b2c10a853b04da0d5c85681de850f001c31081df0eda253c5c0877f0ba500f62e4931c80170bbc29a8007208a1dfc0058215072e0b2c136830306ae0b2c04882b1050e00f443642ef800e002c1cb80e50efe08541ab82cb06f20c940ef85c92166213481582c708062c141f2400b8efe077c003800b129e2e043bd855e81e713c4458860d01e6149a0c3c04f0ef6077c24c946a81cb1dfc027924b000e0f24089876c80270d5c53b40078026001c2d58347066603940c3834303be0d144cb8a8d151629bc5a0876d20da0d6c2808951129e278c5a688bf0c922c24481876b1ee20f04177885e868b077c1a18013000e0ccc18080e5030e1db44a7895912b60d146a187f10ef62e041c742ef85de15821c7c98506ae157c38087a914ee1bbc1c743458bae253a1a1c013068a0d0c28584bb0026001c1a1833301ca061c1c8877b0f7a077c37784ef0eda253c3248b811bf217244c2840324aa1c04614865d25290e4600980070b5611320d1c35714fd044e4a7803d97021022009c77b007a16740d18013022603940c3876d129e2e0432489850e0237e43bf8ddd07d100f60d18013022600f4072818703be1dfc293852b0866063494f90e510ae1952089c5a30a6a149a009c1a301ca061c08984bb007a004c2ce89cf0a4214749bb80370eda253c3248ff31bf100f601e95130721004e089877f0976068c07281870c5a077c3b6894f1702004c1f4d255211648d45a040138c92028c3568c29006e0fa41f5806d0026332c45e84031bed0fa623983e908e118b62b585b79852072a204d08b03bd044e0d185a30a6a03d481f85b7022610242b545b78b46068c29a91332042341407241a38b6e273c5eb80e503464ddc50a41a3830e03942db85a30b3a1dfc0d1418d8eda253c5c0818c8b6f1dec2db462b8e0226122fcc5bf24a917de53b8f5b1691177678b8f4b0f5516de0ef877f097603940c385b705a6149c05185a713320b4c38485dc8bd74a6c4a745dd9712174e84591f70cf249622dbc4bb01ca044c2d3c4f70b2f24ac3d2455f8a0a2a444ce8a928a0b17248458f1723e2267453f44bb8efe492c0ef80e5030e41b224cc94f17020e362e489d2834729849258b89108103963bd80e50b460f141cb804f139e0d0c08b937707ca2f5c117837b0b3a159c2df8217084614042f084bb11f223d422c845710422e046fc8f651ece068a10bc67d06490396072804f071a085c1a183450a16013c072838d042e113627b8347800e0ccc37983fb068e14aa10bc379042e08bc27b853501ea19dc1f2840982ba48ba203c3ef00b9085e1bc93d3042d0ffe5c0899d03bd0e36072807706f6013c1cb81870f7a1dfc0ef821506ae044c180800706860d143cf84ef141a1414192853b211621344b9897b0812101c40487f10422) (ReplayFast.packedGroup 6 0xcce382914285eb5034351423f8cda2a62089c6170c8d02360a7828480ff1dc43138288807b15a42df84fd12a2253c4ac8b95117e2e045d68d43032e14442ac8f671cba0eec22e40078ef6044c01e800703be0e5c03f808d059a13f41e285690dd218ec3bf83d1042a14444668b8119ed065e2bd88ec82271dfc11f81df00fe02343748735007a001c17a84fd022616fc2b483330eda18840cb8a91040a17e454789751d6e19bc47d8da11f96289a0cbc6230dc615a42df8196866713f44a88b950751044e01e8a8b160200f43bf801302250bd65568a8714e6356467b423f83be51ac4a88b95000e297427e807f011a1ba401e863b07a242fc28840ab95164fc4547408d8156077c01e83c5000e0b342b485bf072e023411f42e998162e546888097194d08fe78b8550833f103c59d87dd03aa1c5445d8cc0832f13f40cb897512e625e447d88bf1a8614442ac85df0776115c215847e832f15a427e87ab0f5e3c5c38b837d062e178421488f911ee23ec45f8513032e1b52055c0ab06e22c04055819f129e2e0411f8ad71baa2b5211fc03d129e2e040cf80ab000e01fc39a825f052e25646a1894f12a22e047b38b9509f608fa14bcacd1baa2b2a12fcaaf0357198455840ab83562a3412f80ab0cf61db42fe8a26815706ac5468a910c2200f45458007150e265c0cf807f0e6a25444a789591702350c3d787ab0e2e2e047b38649172a13ec78788c11caa2c241bf827106720ee41b680ab0bc9097e52c81ab9602067c0d5894f17023c5c0d8c77f14f106ae580819f035606c412f819f129e2e0478b87af0f560d4c3808297129e19241a28f0e852f447c3bf855e84bf01fc39a8007160225646a18951172a253c5c08f6722e208fe72a867903e7045c1b685e48363067c0038aaf14ba06c433d876d0bfa28aa0d8c007129e2e0478b877f14e506ae01e819f14c200f456481ab0cf60b442fe8a2e835700f44a78b811e2e1dfc53b419f8b8600f45668ac9033e1984565419f807a2b243088007155a1dfc0cf8621264a43520cfc03d159219ec5178c29241101fe3bd807e811b25e46a185c480ff00f4003808d06f20b3403f82c705d20dec30b83c527e213ec3bf8973042a013c0d884c880ff067c4bd87f112f2350c0d5803d011a0de41e283970a8a013c3bf821500fe0d5c3a141ab8c8a00f4046837b1dd601dc00383790a7608bc33a819f12ea25cc41088090d421a8c16683bf0a8a13ec29988c10272209a0cfc08d06f20dec01e8ceb078902360d5819f03e600f4046420fa82e4b520cfc1ab0efe00f40cf81f392ea2ff43b681c3905a18820d5c77f007a0a5c6ac819f8bee47ec675915b0bba29fa0c5ca4f2b0a2922050c1c3184902367a59200807b1dec0c58007059a0e5c3bf8215007a0b1c00281df0b9213f41bd861706ae01dc1df823f18961ed42ba827112e6202412f403d83161dfc10a837b03be0ccc0c58397060609b400382cd09fa0d5c050819f03561ef42e4803d045e1ba4746863b0f4e083c1e8808d0e02020c3da861f0c3a25d44b988fb10f622fc28a82f50ae207443b8403d84da0e5c1ab861103e652ec625803d07c90cce0c580a103560b2c614877f03be08541bd819f0f7a0ccc80887a68667172461483ff045e14ec00382cd072e0d5c1bd87bd1332035419988db12e637e46ef87b486670f9427e8809118219f4138832504be13c43808fda83e718440f942ef98122e5446093190c6d008e04b802283171dec050818b03be06ac177877f066602841ff818a85df1dfc37487bd000e3a341ff81df0c420bbc5438a9114de290431d83d1028e172425288db1bf2100c5828ccb144e05bc342858f09e22a12252c4fd172a302c45f8e5f0a2a25bc2b8830b0d750bbe3de86e90c76077c003877f07fe3a340a3862105de13f41e8876d12a2253c5ca8b810a22159c3d3820f0c560232177ca73148a0d5c13683031966440c436824317021d6438092d48317062c1b8877f03be062c6ac82ee857b45944c2418b8356077c3bf8007057a062c5438a91151a2904537862109fa18441368343812e3f4a0c5c1df0efe12940c58e4520da47dc1ab8343147d062e0c58621171a41b2252c00714e60d5c310906c857b06ac15e8a8d035630a433d8a26857b30a40ef877f094a47dc51882bd20d912963bf8c29094a0d5c2afc67b144912960ef8c29104641b2240caaf08a319ec515434388a219ec1ac84fd130e17243b68951129e2e045dd8343062d06ae0d5804e84ab1c0421782548783396c52541ab8ef602840d583c107923fe44e443ff9ff220f20d5c1ab07920f063bf818d03bd06ae05094650efe492c0d583c129b61eb21e0d165060b198453241ab80be13c43de8c6503560c1489141ab89e21ef40d583058e022e2a0d5ca0b0cae1d5c3af86ef0356419a128c4590a7d06c64958336830f47ac5c540a18782061c050877f0ef601fe0038251072e0b347758215169225d443881b100fd0946310892b104508161568f45104502860c383c10142176c1ff877f0ef60e5c10a835706f20dec817897b0fe225dc49c8975104221c447d8eeb00ee001c16683bf084601fc0ef892b2b060f9461c825101aa1d141c383051bf21294102407f842a0e5c165807f0869081624082048a0b037c4a887af1692302c43d894887ff1dec2828a911526)) (q (ReplayFast.packedGroup 6 0x1ba43bf802d145e292499282b713da3a3431d8aad028e0f449148e8b11ad0cce9ff8177944a19bc53d409b8efe05dc04d41cf959219ec5174177805a02bc72441338e2e0dfa054c02d000e0ddc0578a3f14e60a3c196409b8ef60b2c117853b0aa2077c28083c50b7e010c003877b06f600b41f2801504da397c43588db113e199431282c7077e37dc6ef8128808700641e280430ef60dec01683e506f2077c2df842d0d060c944ba88fb00d6001c9fc80910a0202a4078877f01360b1a054c501078a3b1c166406b805a15aa021c019005a1dfc21a402d80d600b41a28133000e01ac01686e91b62367c3df877b04ca386c0ef8347008630dc4ca84710f4e0ccc2d685b1015238ac49b4133800e01ac01686e91b621efc1328e1b059227dc1d68c75132900b60358007039e00b40bb946502650e6e33c8a5a839f1dfc0e7432d8b9215a43b6906d171204c20e7c06b02ee010c1e4813303be298c8fe877b0a02299c3088fc28207170c4cd876d0806253c68a86548087001c3df833d059e0a0c2e0839b0efe040c4cc8455000e09943df8c37132a010a0bbc133000e01ac22e84a500d611740e78007059204cc13287bf03be05dc56a8acb156245742b48679154230dc4ca8c4d06a621041c0824e82ef077c322877b00d60cb400382c9026609943df8177067a338c9a189990f3a423a0bbc64502ed0cb600382c9065a0d7c62641cf800e04cc0359129039e129601694a4839f001c035877b2252365c0ef82c90efe04cc2528177149a29ec2809337129e1d4a0bbcd9702ee19848b241778b9214043308a4b269229e2099c04f039e0b34003877b0a7608bc0998007059213ec035877b06f609943df86450e22198c0bb83250a8a30dc4ca8c4d076a0d4c1af89f71896085470d826d13320e6c16541cf809e001c035877f042a1dec29d82c9225205dc25282cb04da073a252c00704ca1efc19e80710dde010a0e7c06b000e1dec00282c702ee077c2e485010efe085413287bf1896073c61b931e80d700640278019000e01ac099d129058d01ae00c8007094a24fc165877b1dd60dec035861703be17243bf821504da020a035c4a5003204cc19284b3009e00641638199000e0b240358b30896700643348378894b072c0039129085700640274347800e1efc3748540868b001c3df89e88667001c13287bf186e2654850908f0f4e4a14120920685d70ae45274177800e05dc1bd42e3823e0d9c1d9425986c20ec20ffc4fd0ad239a20d8c535089504ce3bd824481bb0fcc063401983be04cc00c800701ba07fc49f8a370582152c0b293f901220b0c1998acf13fa2ad45eb806d03623e9a0ffc1df066604cc5678a511932253c5c080dd000e0ddc2df88410f563d9c3bd8ae71e2a1c5c0c5c0af06fd04ce0ef80dd000e062c09993f90032024449f83330ef61b9c2df81ff0f561a044ba8a2b11f6393a0ffc7050d0228d2099c333026602bc3bf844282671dec199818b01ba001c78a91290efe07fc357874904da096415c8c991f56061c4a8894f06160c34171835b181620245c08d1116fe356c6678c910266199c79b8ade84b3199c55841ff959a29245568acb264a0ae430b90d48317037400c8333000e062c49f854b05862f5c71981651e620fbc0d8d07501e20b4a0c5c1df03fe0df40d885bf0ef60ccc00383770eda253c5c084d11ab6062c7b383bd06fd07fe0d885bf0ef6037400c8007048a3c5401c87ab12ea2ff417882c904b20baa0d8c77b06663d6c52482b92665037606e8e310eda2e443bd834681bb0064215877b07920d143b6401983622b64a2b8d050b6e06c40ff81b114a232644a78ad91a0a001c16480190ef62b9c30880dd10bd06c62b58d05036219cc614866715a9128615c8a44827f04fc3d741b18ce60ccc25080af036112863398333149632644a78b8109422b5438591510f551286682845da252001a1c6ca790cf229c21a3c33324850d16199894f1702274c53085bf03bd0cce1a283330efe0e34119845d068d11fe8168ae088bb08cc003877b23d6077c16482f1129e2e042e4881f0f6908ce119842b800e0cf486443718faa07dc35b87068667001c1a281df0efe1dec199850106e20e34894823301f610ac22bc3bd08871a04512442b851e19144db8ae714fe28dc2e4826d05fa236c4b98df90d0a100ca0c865509421c043da835b1016025c456827f1e024cda17ec26d0b922e54605887b117e397c9fb81071e2615c430f891d1632360c22b869f19560bf2119c0070f820cf42a582c302da08cc090851a871b0d140ef877b071a25d45fe876d055a0f2483e8e3086e32ad4a0b898512ea2ff433f876d15321a041568a2b1e8a10841e4434583960dc41a283b9068a0dc4339934686e31dec1b843ff86ee17248458f6706a60dfc87383bc8777172455a933320da266c11584b300210dc60ef83711e9a4cca1b8c1df0666140468283450ce62ad4528837115cd0ee615c8a4a86fb0b043524371800e0dc400c82c90ad50dc63088342868b0ccc00387c1067a519c68293f90a960b0c894823302424cac84380372a8e565496085fb0bfe31a420c84428667001c1a2903f06660dc489494a086e30d1481f87a4868b072c19980072252282219cca690cce2992199c1df000e1dec3e08d05007e29a453383c906661db201fc03f000d) (ReplayFast.packedGroup 6 0x25445ca904d052100b60078a3c805328f452e802300360f24706898f0eda0c7c1908951176a3c0c2c28c2514c61db44a88c0b172a025c0148f0b0a2a08f40164023800e29b2007c0070bb6003c01183bf072e0d2c11782cb059a380410a808301171e0c03b4083812e0ac418c8b0f1fde259c13788fb10e2327465c8e9100a7161c3a6402380a6508c2408053010618843b68951172a302ca118023027a0b740008bfd142a1c8464f80a7054a0d4c1b58a0314dd008e003802315b9020e00386210eda00044a88bb5129e29545208a4b148a009c5dd92ed1b6a41b41484053800e18840298083150e2ae418c84da810718843b68951176a01ac5ca80830e7a006c5878a91197213ec308802c8107001c310876d12a22ed4035800112b61fc44a78b8118162e54575948b23b62a5c9b3921d1776230404b8e9107be10cc24c83591f4901ae0038a8d15ba006c5874023800e47bc54b80232439014e00386210eda00044a78b8112a22ed452a8a411496293c522803f804e2eec735400f800e1f24007834b045e0b2c166809700860f9401f867d0e420c94356865509e227dc2018417183e327c3ab818f014e26c405f811f021a16ec6ba85d080871f2413282c905c618a201fc0070a760dec16684fb012e08bc1a583bf0f9200dc1f282b50cfa0c94278803f0ebe1d5c13186ff0136126c01782150806022c3c2403f8f921914380904906ce047c01f85d10a6e0c543e8403f812e0ad433e81550b9241342b988cd1c8e1fbc599826f104e2ce2007c00f28462854a1180370e421f2427886ad0caa307ca5e8c9f0ebe1d5c4fb8417031e029c35a89b1080202fc08f844b021a0a942f485d1074203fc048803f2aaa120201fc007110d00661328c78801f44a4007848122520df400c928115ad00660039129003200fc56e80971f3655543c28a78807f001c308867b14763a243b68e0d12a20c7c177802d86860086a95826f0e990066003801b0149003e525867b1441001e010803f001e001c00c8233009d001e003800f067a00fc01086e9024e4244aca400f800e00fc01081df0efe1dec016800f207e168c02181db208200641bc86b5174e0efc1f282cb06f6085419280d51dd614040b185c9056a09b4094861d0c3e014c3da897512e621c44048eef04220dc2029c35b0ed5010e01f8021001e168c0168052801f010c00c82cb00d600643bd8eeb007e26f40f5856703be1dfc3bd802d07ca0ad410a826d059a0dec1df85c91c8e3274041814b119a187444d891d001e1b52035c04300320b2c0278007007e008400c837900d62e9c09086f50f3e00641668097005a0f9415a8007007e00840ef84fd0f821dfc10a826d0ef63bac2e4827f17021ed41a982ab220a0ec2035c2cd012e00b41f282b5000e00fc01081df09fa1f043bf821504da1dec1bd8077077e176c1bb87a720820c0423a8faf10ea21c45d18c0500d60c9463088d5020e04641e8882f0c862c640a3824d03a220ca035c007067e0d040104043800e00fc3e0802100d61ba409381df005a0b6402180210dd2001c01f87c10efe25544de874f04c6047c2ff83ad224e0dd205cca250d0a29c2035c021007e001c374806b12aa17ca035c021007e001c374812703be1f04021c7a7208213bc02887a11382047c1d284bd0a8d0086035803f0042010c0b880b9009d010e01f8021003205c40218a63017302e4003932f005a152c16195ac82e3001c19e802d0b464b8499789990dde028c50881710539010e33d803f0042001c00c87c1005a288c1a28367008502e62d48007005a0d149fc82c30aaa27dc99584a30e4e41d2010c0210ef602e4165822f0a7600fc2d1877f042a00b41f281550ef601dc0ef82b50a0209b43b4933710ee241414488790c6d02e601f80210032001c2d187c1005a2854021853524090086035877b005a00841f282cb059a08bc29d82b50efe085401683e509f6026e0aa826d266e1f6a010c02103bd010e8728a15209213c442c4021805a0df40108a31146a2884515861109fa025c7e9877f22910086010867b15ad008601f877f005a0df401b867b1356292c5578a7909fa025c1368a150b920bf446d8df9080601541e885150172233446b889b266e21dc2b8861d00420a2201fc09b0666010c0038249007e1efc2154249856e0922199c043009e010c0168a23056e010c04d800700321efc19e86e90f4e077c0168a6114ba16fc3378fb10c7a375c5328165083e3dac156840313350ade021802d144619ec531409b81360926021804e81530adc1bd409b803202a400389ed013502a6021877f005a298c0e78cdb005a4ffc2af409b83be092402180a905be026a124c04314c1026e1e4800706ee0cb452e4043800e010c3df809b067a0ccc1248007005a0f941a2822f13ee19f419286ad0cca0b1a199c0430136001c19e87bf0666092637482490f4d0cce021809b005a43941998a14868b001c161854b067a1efc01692e5075a098c6b54333800e0a3e16186ad25b9026e0218007013627b4021809b03be0a3c280854505961ba43bf821504da0f143bd837b059a15a431d83d10afe3ad43f9834d06b6187430f88cd113612ac29f42b7858e001430b8082851f1dfc0168cdb0086026c00389ed005a010c04d82b70efe0ccc14793ff020629ca199c2b70efe00b419942b7800e))) (q (q (ReplayFast.packedGroup 6 0x2e5468a3102a2002c13cc78314f109662e4850118c625c42bc83928493001c2e4850115ba2b242b6876d175a253a119c053001e08cc052856b0cf62854124823d144e3abc587424d83d6055c7488f11116602441ea8636849317b4517423d83b6159c788878d04c6258485a8dc68467014c052801b0cf61db44a8813d0f062892052c0070149089e6aa91b31c7104c6098884084231f240ed84f11f7a3c420d8c4f10361014e0298a3c83df07bc2138de0805b04840164053a90a292c52880530cf628840ff800714aa508c00d8e0d0f0a498a0ffd18b20d905e65c081790051077e2788c9680a7014c52541db8a6a481401b90490f76371c066c25d001900a63248b810a02422c4c2903104560042007c00f0052033422f40e5a11a0e5a071c04907910336007802906f215ac16682cb045e03344b3844d05ca15aa066c00706962c4490c8215072e020e015804e80ff025c27a40298052003c3984029801e00a403f8a4b0c42020a05ac5732951020e64c8007151a2b6456e89ab12a2253c5fe8bb51702038c7ec88850b2236d203fc00f005201fc31080830ce62a4c18c80971c1a18c46744083800e003c376407f801e19cc5284029801e072c014800f057201fc531800715ba1db44a8813d14f200ac2b5407f8052003c39b800f0eda254403f813d0ad619cc0158a7e80ff001c007867315dd00a6397800f810601fc01482c7001e0ddc16682cb045e001c307834b078a0efc2a284fb19e23e349fa851680ff01fc1e4802900930b2c894804880ff001c014834b059a003c1e2857d059601fc99a83968107001c0148397001e0f141a582cb211a0b32018c007078a0d2c2a2803080ff00a4166800f045e0b2c1e2807f058e183c041800706960f142be809703fe3e4418781f08107001c1a582cb0ece09b410a907906ee233406d878480ff0b2c03f82e507c901fe1178155000e0d2c1e2857d045e01fc03b853b1e06259c48488fb10e218dc2be90730512143450b407f85221034041402980fe2abc0148679153101fe03f83b900fe00a415c80cc80ff001c00780290e6a01fc4d58add229e292c54f876d12a22e545da8c0d1e061e443c6868d063e318c1ed930880ff003c01480cd016a1db44a88bb500fe039433c857d19062a1203fc0070cf22aa2014c029077200a415c83c10c420f24029c67b22522882014c00700a62ae40078aad155e2914014807f020a15b4148407f800e2ae4522876d12a204f45398de308a1014e003800f0e6a014c03f89ab15ba453c3b68951176a30343c88f030f1a0c7c34692ed18c501fe00781df0eda25446058bb5172a014c0ed873d00fe001c3b68951172a2ed45e1873d0ece09bc3a6922b0a2a411c59541db800e003c0ef8053152e076c0038ad30eda25646a18951172a253c21187350ece39540038ad31702457c7b381f283bf003c02980b5816a001c3b68951172a302c09481df0cc22b2c9108d4b012e3e0a0efc0070eda25445da8bc30e7a2e543b3826f0e9a19849108510816b003c029876d12a22e545da8c0b016a077c39e807fa1aa1d8c30a807e83bf02d4007805303b7001c3b6894f170225448af91db03d23d9c34e88c117760f0c3b5407f8c2600d403f40b5801e1db44a88bb5172a014c3b3826d04de02d4086873d17861d3428885150afa2caa086c007150600ac53640b5800e1db4052867b1b2628ba029ca490eda01160038d9314a900863e4835f1c12378413282c918e21ce4171817313cd003e010822f001e0b1c064800f00420b1c16682cb045e011402984fb07920ab416682cb000e183c42f886d12c20d2c33283e5012e3ecc3178633161e0a2c1cb8301061e1f2413283ad06be0852029c007059a0d2c3b3826d04de09e413d827700a61b4c67a81f080a7001c163866507ca183c1a580530d6a38241c8405380a6259c3ca85870e9a0e12029c90911f618dc029851280930ad41f24045800e003c010822f058e183c16682cb0696011402486d3063e055c142887310da21c4593885f12ce18dc284879480930114010800f045e0b3416580070696076c163860f077e3d0c27d8f8d12ea230442f890f119a00d458c8b090e3a3d9c3d682270a621942022c007004208bc16682cb0696011418f81570e7a259c4388cae808b0084165800f058e08bc3328007077e0d2c11782cd008a1d9c1638f8d01690116137876700922f0c2c38099021a011205ac00704de1d9c11782c70c1e0b341a583bf0e9a02d41cb81df0a2a23ec4b38df50b0a320a0efc097059902d6003826f0e9a013c13682150ece0f9421187c91c1209941af82c90d6a52bc1d982ef08ea043c40d8097003a02d20edc3210b0e02647c8410d8642161c0868512808b011428c41718642161c04c84b0821b235c47d887712ce0a3431a879480430084007825e804304340108c9912a2001c56e813d14f20ae427d8097190a058e2b9878482972e5404b904d0f090086086800f02520ae43b684fb12a22e545da82e919721cf40104129800e049e3308ae4821b003c1e041078f9238241328de10d6a26c43808725023627c2053c56707f9026e9768bbb1bea2962041c72105223d1c32a4029800e2ae400d8aaf0cf628ac26d8f9b063229cc6f18a86801f003c014804e805b0cac12c4029801e2974016800f0052008c04b83c90eda) (ReplayFast.packedGroup 6 0x151478b87ab042a1e0c00243d592e62ed409e83d5042a0ff63c1837a84fb1cf49758e031631083603583c505960ccc007827d07fa0854045820d12e60a843c2420d80d6003c2a282cb04fa0ff410a878306f61ebc7b387ab0e2e083213ec545078a08bc19983bf0a0e0b1c3078663085601dc1bd800527e230ac4ba89730b02160c4848bb510120f5439e8b39184a013413e88a7210110ae0c08545078a0ccc1df826d027a25cc69687af1ece1de44b3941110e21dac0a78b4a87fb0b9405743df800a05343c242a392ea34b418b4007800e0a8a001c00700050f6e003878683d3001c0f441bb800e06ea0a4c0070291022600380888083001c0204105800e04121eac0070a850f0e00391f48773001c29c43a5800e14ba1d1c00712c50e8600391da8737001c8514393800e49b21c8c007295d0e16003946c86ff001c3764375800e12e21b8c007287d0d760038fe286b7001c9b34355800e457a1a8c007233d0d3e0038476869b001c910434b800e47ca1a3c00723610d160038b608687001c4df4341800e2baa19fc00706a90cf600383508667001c1a5432b800e2a5a18ac00714a90bf60038ab885df001c57742e9800e2b9215ec00715a50ade0038aa88557001c1a7428d800e2b7213cc0070ded076e0038a3a820f001c54140878da616ca035c10700162b5457b80070016041c5258add04f22a340439165003601ac65a896114f22e0415e8784810f08a4003868d020e09e454681db0bb62b7439a800b15aa292c00785070eda011e5da8c83161e122409e88bf129e2e043248f2316462c2445c88c311be1b5c02380870b1109e6003810715ba292c4d5800b04f20aac8b28d9715ae0af414689728557076c083800b15aa003c872946f04ff382487b827e851b006c5da880912e23c0c0d086a10aee1ffc22c854d071e230213cc1db0f92041c0058ad5001e164c872946f04fe3bfc56b85bb0eda2e446ea41db800e041c5648add0016292c3b688eb12a2459409e8278824f16fc15541078cc2049c083800b001e141c52689af159645743b68951129e25645fe8c09176a302c5c08d431b764bac39e8f670ffe309445292b90ec61d9c2818cdd029e0a1433c93fd07c23b143c58636820f002c0e58661020e049c114800b149a2a3c18c8bb5027a33543b78a7a82a309ec4a74107824e002c0ed8151294a041c3b641db8cc2054413281270016003c28389af149a2b7c3b68951129e0a345c085c91ece076a146c01b0bb62ed4404873d1e061e3ca528f071b8e11ec3808b3883b7365c28081db12e62614a5287011b8d076e00d8bb5101204f434e873d1e0625c42bb81da824f001c005812684ff14d46f092050e4908463e487250eae1d6427480cc841b0ddc1bf41f5a93601720edcc2503ee2144a6e415180164392099c53509e2076c1088f11042608343af9049023e27e2005c15105222e240058151026619cc56b902f0f0a09fc8fb40e181c2422a0a8c00b02a219cc0fa91911356002c029876d04a717244a8894f176a2e044b88fd90f1e16441d1831683eb002c339827f026505460039461001504ce26c800b8266002c0fa8150845729dc5bf8a6f2466095c4ec942323f507d63c292630522006c70640eb8b2618140758565052234e46ca852282a3014c005813302a206640f7c7850097001c54b89bf150647cc136830301be2d2478b8bf5017a4c9c1c4821f096a218c1298047009607d47f481ec82a304cc00580a504921e146374133826609fc099800b00a60544894800f0a0e1db44c78951176a09240f792eb045507be0f7912914c105460038151026507be0f7823305131db44a8813d051107be00791290b2607bc1cd4133800e003c005805302662b7456c8a31051a09240038ac915ba26ac8a8876d1c1a25444a78959063e0c845da8c0b1702350c3c68f670b020adc6128cdd1eba3dcc9fe42b7969a4eba099c2b70016014c322800f0a0e04cc124867905d108ae3b68951176a1e3c3c6873d129e2e041158f0685d31db44a88bb50f1e1e34074873d12b2350c4a786491702302433d8987145e0ba49758c25115209f431b87630c26419213ec14f0c4e09f49ac422b985a23ac115835c85d303a42428f070ffe170c45289df022104ce00382b70eda253c5c080af0016457c3d58f670f5e001c1bb829102662baa15bc00b056e002c3c2924e856f003c146c59303b62852124c2910035002e029800b04920a3456c876d12a22ed4035942314c50a36005824904ff44a453142498eda09240298951129e0a345da873d12e22e0415b8b0f0f1a265c2bb827f034f069c4c242b78d7e09fa014c02914b50a36124805312a204f40058289051a0994894894f1702261484587a914c20aae4ac8d43129e2e044a88bb51bb615b435a8452851b25445da813d0cf20a3453f802b0e6d0a36007912904b21e342b381ef14b50a2653f802b14d109fe322827b970214042e48985169a3d9c00842598d6a006c3908d7e8493002c3b6894f000e2e048458353195a29b211ec94f0a0217248058bac8467001c0a8d12914d9002e029800f046628c40058151000e2b745468ee5161d05460038ad915ba28540a88ac91fca376a0a8c007047a2b72005c00715b22b744d58645001e1ad400d868d142a14042e48249042213c4546800b04b2122423e904b1905)) (q (ReplayFast.packedGroup 6 0x27f42b48951129e256404c88bf1702350c36a8cf71d8a02ec214831683df19140f741f3801200f4078885b036a041419e85bf03e61db44a78b810f56008c380821f9862327c807865483e700f40da86450e6a07be2b6876d12a208f415041b583de06d4004803d03de049c0828785015e336c537899304ae29f20f7c199020a1cd40f981ef062907ce01e810503031e143b6894f170225446058bb5043e04f41154105820a292415e81f303022ab416881c912a106060828009007a07cc0c08127159a269c15e8a490c8a1cd40788a9d0eda25444a78bb512e20f0e0d08179073b3b9c2878c2483030af45248181155a0bde2b984fd191507ce08282bd14921db44a8813d03e50b5e05781f38f0a29da0c0c00901e245ec5304105820a16fc01e876d129e2e0432487ab0e0237744814105820a00f40c0810305f90606082803d030206d60578785020d060600480f102ab45ec011410586ee00f43228735020a00443b641058f0a0412008c56d12b2350c4a78b8117fa16fc3d58f671d8a000400881b509050416004803d020a049c057876d19b6264c53e92330369049e58e894b17dd0416082876d024e364c6f141278eda049c6c98a44824f254409e824c820b0994004803d01e245ec3b681270f0a01063b68155147900f6020803d015e041419983c5059a15f40c08397095206ec00285451a55060616683c506660b1c0c0837b002a41bc4694105807a0abc01e810505d2055e33781da820b010401e815701cb2ac4022c66f145500f6020803d06660b2c1e282cd01ca0b341e28333008a1e0c00a80051912234a022c3c5066615f41658f55042900f60208735008a00f408282bd155a292454581632951041639a800900820114311876d12a2253c4ac8b810c92350c082815705d20cac5918b9506aa0e8494b819703e5055e6c9876c820b1db44ad87f112a22ed452282fd133e2a1c082914d1c06095c2c08c63022e1bea01ec157033200f43b68951129e2ed45c0821f07d20b5c143403d83321a343b68951176a087c143803d05af52b4025428785fa04f4539404580820ddc02282df1bc61db44a88957129e2e545da891317022f8c1438acb14920af4a9c8bc325da2eec3c18563159a068481b84bf0ffe4f141c74287808201146f1876d129e2e043c18d93052d011602081570eda0934143804514890a1e3b6894f0c922e04136812f05d20d5417e8f0f0f56193c86a424d94e6364c083415794920af40978a7680830024020833305960f14163824d015e08541438157072d0a1e0208009059609340578215078a0ccc3c1801507bd093616383c5066601e41cb8135042a055e3c1837b00ee41fa09ac333027a0d5c4b98c2c80f3066416383c5077e0ccc3118735049a0b7c3c1837b002a00149f8861712ea25cc4888bb51012380c03c81a102ae1a8c58c8851122e04d4600840b0d15055e701807902ad093613282c7078a0ccc10a813d11ee25cc9f88cb106f61c0436d875b099a43a41484041849a010405781770eda253c1578b810f0602ac14b82d7135e293412b8ade849b1db44a78b8106ee0104057824d050e1e0c14b42d78cde4fc451a428780820a1c157cacb0cde28ba143c041015e0ddc3b6824d06ee04c43c2424d929e2e04919852d14f504c64a78b810b7e15b4098404180821db44a88bb5049a292410f84cf11d509363b6894f0c922e0402081990e6a0a1c12682bd05d20f0c14b89030f06012a126c2870eda253c5c08951176a010409e824d17021e0c055872d05ee320a126d26314ee0abc12642878eda253c5c08951008200241fc88af050e0a5e17483551baa0d02143c3f9115e02ac5da8b0f0d6a2e3a055c0ab1521093696d923c843f29045248315147e498c1129264808309940208315149223ac3b6812705223862020c00900820ba41aa876d129e2e046ea83410db62e3c0ecc66d056d055e0d08c2482ab0e744a8404184ca002402087830eda25744a78b81052e049c3c24041825e29ec53b866d14e20fe445792db11d50026020873500d6022c165822f06660efc00781d9072e12a40ab8215009e087c1f281550cfa0c9429a87850b921e0c03b853b161e259c4b0890910e22e0444d863719ae3384004421f80d60efc199822f059607641cb87350952055c10a94230f0a01dc2e4918b1bb10766045806b045e003c17287c907ca04cc10b408d93ce330a020c06b009e022c007806b045e0b1c33183250a6a19941f282cb0666087c10a8021072e12a4143807706f600140208b0f166e259c4b0890910e22e0412687ab213612b40ec826f01190a1e16583e50a6a087c0c040218a6a008210fc4f10e6a0ccc1df813d12e6055c1cb87c91bc2382416487010f561eb42dd83530e72180a0abc26d027a0d5c44889730f5e40cc3d689c5096a087c0aa815705ad08368bd804e811701ac117820d01160e5c19982cb06f22c444b08b810cee197c2a287af009e0d4c143408b841a01ac19984a905960f54007806b045e0834215833309520e5c1e282cb0a0e151478b87af1ece1eac027821506a6022c587896712d225b4484887112461fc43c1837b0a761c5c6aa8b091142214c65683e502aa19f431b82850d0e09bc3538b47129910ae39a833309520e5c1e282cb077e0b1c332842b12e625ec5da87f10e7a09f49ae442b872e) (q (ReplayFast.packedGroup 6 0x262c18a8a4d147e044c522814789fa15cc976876d20da3e344a881431765044e5268009096e0412047c031002a0024089812f05d207640a3812f05d2023c36d8e0902ad051e25b812f0301044e083811305ee29ca089c009096e026206fc357211502f67c6840f0431023e280808f04da04bc1a182e905fa0d441a085c9012e185c88385d910c2312c208830d061623942b88c90811f4b6c999404b820e507453940158f0a012c165833300620854136830f002a159c2c990270599005601880bd0ba2012c10a82cb0666005406f82cc802b005402583330596085409e8031017a013c004811300ea25cc13683bf011e0e5c1ab8b49138a1c040a386010ca9023e2e887c90176023c08f836727ae181c0c78ef717fe0fcc28f95311321044e1998215061e09b407882cd27c203c416685d10666037e2f183970f921d9205ec04b06660b2c10a83bf0012005401880bd01be164c2cc82cd0df2341c08940df802a41240258031009e327c006800909d2173c0278657186226b432a818f0aca106c0638f3902de264205ed0492222013a025c7850095018e0c493288097005401885db0012188c39a804b13160c5451f80bd1482498c1ab80630a0e1db4706895112b634645da87f124ca433424488ee80c70d5c18a898b148a4bb43b68e0d12a2253c4ad8d19172a2ed43f88063219a318a05eca3f001202ec527876d12a2253c5ca8bb5147a010c510806301e2399a031cb81062a056c4c58a45143e4bb45dd8fa1024a324478f404b802a1914018873500c605541a1832b020e0d2c025830301be2d241368bf5017a4c9c1238da712621db44a88c0b27ee346c4b741558062005403185db0012498c0aa876d1c1a25444a78bfd0d6a2ed4605813d0c9249945bf8a6f14e2280c31e8359028e381c142824b0ece40c43eb4155a4c60024078876d12a204f4148899314e629bc53e92ed0eda38344a78bfd0d8e030e5dd8df480c700240318155056e1a1406141558f9213c43568c65001a047c2e886090b321f4437c8fbc818705540ed408f8b261f2442d89fb02421cec07889fb102e0034061856529fa26b44dc83ca81071a140ed407b818e023a031c22902e2002405d83770bb6188c5ca8bb5101204f41438be3178629f48b3807b03421db402687e5024a253c4ac88a71062018c38c8b81180a04643d68a570446010c5128cb90352020a0b8c229001204f452b80f114e2010c3428a2481772c7436d819b046900563c28014815f07ec3894047808e2542041cb4507c618743544015810600c400480af06660efc16582c7059a0854136813d11b6243c0f580bb064a13ec205903102e208341bd8015000a185c60082f510be08840e888cd16122e5c58c420d859a0ccc165813d11b6002405d8325058e4a5c2dd87c9061e09b402890270ace181c08f803c83e71f2413282e3007907ae19983bf022738041cb40bb86660c3c163812d06f613ec08940af8176060405781348177020c0188735017607ac18a832b05fa041c1a5876d060614120f5d26303d6262c5228a4d148228fc50f83570eda3464706894f12b62e043f89551219a04920f5c12f24c629bc8b38a7b132629cc0ded2ed0eda3e34706895117fa37d40fd81bc8177176c00480bb06860c5417482fd0742041c136812d06a20d0430b933710ba233443689231e7e19bc0ed8e090d6a1a8c35081d106b611ec2c6412d8f9213c436d803d1b02047c2e88263025902ee3e4800909e208a45ca8bb50176262c5228a4d147e287c3b68fa1129e2e04aa8812503d6056c3e88a4f007a047c2e88608817704f43e4876d129e295c5c081f325b602ec3d680d904ca38241648353072107ce3e484f10db600f431e811f0ba20d9c9c3812d8fa2182205dc951027a05da041c031001212dc04180bb06660b2c1638325072e12a40f9878306f601dc205878f12ce25844b6887112222e043f88c010ce23c8c10d812c83e70ccc1cb82cb042a04f44b98b49052200120f7c66f0cda28a20dac1ed070d020e0188009096e02ec16383250aba020c02740bb801200c425b80bb0303076417440bb8062002425b80bb026b2934082c66d148502ee25b8785015f1db44a8813d013329ec3368a708107099406c8593096e0b2403f81210f9501fe3e4873b13ee0eca01ec6db042100c604c8333015e00c40828099015e0b3427e83c50b7e0ccc165803d001201fc093837b002a02ec0a6954f04de1c5c38c825080ff026405782cd020a0f1401e808300fd02ee27e85bf06660dec00a814d09161a6caa7407f89fa16fc199856d0596191439a8215089e0c3c9fa8961074a2eb4347807e815f02641e281050b7e0ccc2b68009007a216c07880af09520cf41d28701043e013a057c3c50b7e0ccc1bb80bb015e049c1bd8015029a0a8438b871912e613e2082c0990666041409a8031872e12a401882cc826b026419983c5020a0b342be82cb001200f409a8127002a36144694135859a0a4400a808300ff0b2c03f8332820b02641e282cb020a0e5c09a81f0820b026401e8105015e07c2082c009017703c41064099820a026452482bd151602ec0c080b51559060604c803d001203c454e81810d0a28ba0c0c03d0176026499987011862298205dc099020a00f416b818105790266082803d0e6a06d40f985bf03de0c5419582fd0eda) (ReplayFast.packedGroup 6 0x9943e480d9062a25cc3368a43096e382425086b50df20e440038121014e27da049c07d078101e61af8524808b002402282cb078a151415a82b107ca0e5c03c82cb00120b1c007822f0cc608bc28382b1072e0efc1998093013e0852049c60f04da04f4187941111ee25cc3d78c3f19561de445189670222242443887d9029e18dc1458093010d027e1bb860f0f0a15b428080db12c209f43c882a304ee2182022c07d149a0414004807d149a198452586211492170c18a898b01760fe445782eb1c324fc44bc8d43008a002452480b10bc205243c2404580120df41fc88af05d64fc44b9880912ea244426a80e10a0201142cf859b0df214f402e40458c2e002415683c904ca01147d682f3013e100c21d8dd10ca1027e1fc8b8f0d6a1be43509125013d03869f889791a8625cc40489751042185c7c68eb70a6609c4058819f0ada178205dca490b860c544c5862106ee287c1c084a10afa120c12788211962192c299407d85720022025c951027a093453b404583065052019c56d1559005e37c8e0f00b900566ed8a6080130024027803305be002400b8015004629742b980f9009e00f6280876d0b92253c5c08b4d01c100ce0048017008a191400a87350066012c1994033a3fa14043b68951129e172413d8bb500620c1c73080228013005c0228015001200f416f8d2f05ba01f428080bb06660b2c1cb832507ca0b3401984d30ae61df43ba89608177207c836407d80860dac1524043a0924442018c2871489002600b8009008a00c407b80bb0f9200a41b3811f00ea010c9eb818f17fe18f44c8807d005a1d2c32a40f7801200c402280170f9200a408f80430176049c1b380751ffa52e4194826300ba03040db818f02821d2c32b40bb80620024022801501760f6a025c21505963fc41664029a092444464f865500a2003420d84c5221a180c305875701ee1be200bc009008a191400a873501e2005c02580fd0052035407886f91a7e08da07ec04b002e002402280f110b6191400a873513f60354014c04f131e51ac4a8894f176a28f40118a5b078600a2025c017008a00f4025836b04b5012e00b8009008a00c401e819110b6412400686570caa13a40c7841b1e72416c02e403d8012011400a803d28460f6a01ec12707b5005e022800910b6005401887c9007a047c00b804b0d320d8c19486bc809700240188015008a00f400b804f001200c400a8045007a005c02582d90eda253c5c080230c56047c03980750f92216c06985a501fa1ad47068301076a0ebc3aa810b26a903f60788d3f0c7a10742ea40d38df207d2025c00900620054022803d002e013c3b6894f00462e044a88bb500621f2400a89850e02428435a94e2802f047c03a87c901e2216c02193d7024e0f6c0c794b903c23bdc3a58016807b00c43e48009008a216c01e804b01a60ca40f086f90b4a04849508113001a1d54a18935481a700240188015013300f41ed404b801201140788031002a41243e4885b22f609944fd90a10ebe169409086b509d200342a3802d03123a841358773080614ac048804b06de008a025c94f0c9237e2022c0150096011419982cb01320e5c2548783058e0efc199837b00ee001430b8b0f12d225844918b81280e034c3508dd52136088c22c854910160e3c6294099808a012c00a8099059a0b2c04b80478f06011a05ec9830f55026602282c7009600c400484b7064a026434c855c813312dc19282c702aa1572023c333209a233459984fd058e0efc1bd8077000a185c67a885f0d420c7c190826f03ed011600a80310bb600243118735008a02f40c0813501fa02643b694a912a215cc023817081fb1cd409d831901fa26bc550876d295238344a7857904f605e477340fd8276141c07e413b951e19b454240bd808a005401880090c46108c25b850102d20c545268a41148a15cc2e492ed20da04ec4cd8359017905a625b850102d20d0c174832b05fa17248368f8d03d21ca41ac840f0c9e0acc4054169896e02640b480b5156105a625b8099016a03f62ed86230e6a011e3b693330e22011a04cc2f7150d023e243831b18c501160258015006200240478315149a19b452180450131023e0258015006203f4047818100121a640b4408f802a03f40c0804b02de1db44a8808f02e30724558416f802a03f40c0804b006200240aa81698e6a1db44a8894f176a25c4000878303de2a841e18ade82ab1f2406c878304ca05a42d28121265a05520b4c0d90df201740b481c082ab099406c87c9001a27ec2748e1d26a9023e3b68951172a41dc0474113876a0ec41af82d881fb00c402580fd00120ba40ab87c901b2382413283290df204841da82c9004503f60188009096e012c00a811301fa011601880090d321f24022876d12a22ed473086b5085e1e0c9424045896e0112089c4b7013203f617b8ab0813300f425b84230f92023c3b68951129e2ed45c08e610d6a09544c2408f9bc60112025c04b042a0ccc165813d11b60b1c00a803101fa085419982cb061e09b400484b729ca0b32025c09905d2076404c83150096023c195830304da00c400484b71f560bf204cc04b011e0054018926301322934520810506ae002427884b7148a15cc831926912da1c0470c87f10db6425c1c34099825e012e04780150062026400484b70095023e00a8031011e))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c35a801b0e4a1d72009c00702ce05747888406801715b42dc400984ea001e00383490012002c6bd800b000e29440048a41062a262c00980530cfe290c0788a45143e1db44a8894f19fa2ed45c08c8d001f4d2c092400b8016001c177868103b60024310876d129e2e0401180131a5e00241958013000e041c1a389db1691002e00486210452003c0188009176a1884005898f1fb21db44a78bfd01362972007c0090c4201ac00980f1001603bc007800b800e002c015804b00420c6400486210d02011c3b6898704a5011e0ff801280171e14005403180560c640048621000e26dc55a876d035a38344a8894f17fa302c024400b8096004c0058681008e30c43808031001600ac00486210eda33f409781ad0e522ff44c985cd1be900c6004803112e64b52024cbbb0091012e015831900260024310806b000e03c43d28c31160a131c0ce86b51c19011e00395a280170024310800a8057002452c80090c4201ac0098007152619fc54280f1150e1a04513802b18622c147d58d2724c500ae00380091526004c1368a6f14b21a046978a26804302d455a40138026008416382cb00120b340f58215000e0de438581090665004e010808100250086003802100121884015876d008e012c0048951129e2ff45da8fd90cce26bc5478ab1110a030a025c00700122b844db8a93156a45bc18c81bc809302bc6fa4047800e1aba022c66705dd01063338a9280570024310806b0026001c89f94a08027004c004839705960ac40224013800e0024310876d129e2e048c4802b1596004c567955d0f0900ae0048621000e1db44a78b811962170c8f5878323710026004804101c600aa020c009058e001c1bc804b00120b2c020808b059a025c00383790092188c211809f008e085204fc2c709f63e3438583bf066609b409e8f8912e616143d6843d1956259c45188fb1e864dc465c40498012001c22f404180560f24004804900120b1c1e2800706f2117c385865f013e0b342a280411961027e003800906f21c2c1e283330cd20c941fc809f1842053204fc00906660b2c6588973027a07c2015c00901b2036c01582cd0012001c19980bb06f100ae004809f07ca02c4015800700ce0de2070c35312fd0366015878501b1027e004809e81b3001c00480d881b70024015800701b30b9421a40b18012001c1bc84d9013f0b94015c00700120de4165833300560b3404f8215016202ee1ee83fc81630024165800706f200ac166809f03e1029e2ca86e508d1027e16383bf066609b409e897320a2164421e89671e86186430d853e80570024040802a81170024040c00706f20b1c22f913f009719a4192402b8116188c00483c500560b342a28041009632c2020c3330afa001c1bc82cb0082108c0ba404b80120ccc2be800706f20b2c7af8c9c8057002401583e5000e0de4045804b00cf03c40e9402b80120f1402582cb009e0ccc0158c31042a1c040334047808e1e12025c009008b001c1bc82c70e16022c31183c505960ccc2a2866919620c944b9813d042a0104166878304e501062be84d6807b15dc58b400b800e04bc53f4009800e002c00482ef003b1a040ed4009801208cc005c04b0016001c07d801d0016001c1de8377007900760058785000e115c927400b801600248948a3c8017002404f912901de0024022800b2252027c0cc85db06ee108c078898f0eda25444ac8bb5180a3f640208de3010222145e1882f003a046498d409f8012001c1444045808a008c0038045057a0c5464c894f1702002417783771ab60d546168f67027e062a049cddb0f1a15cc5564045808a012e1e4837d22520022022c0070012002c3b68045149229446c98a4501e219fc521404580120114530876d0002253c5c08951176a002c03e80f1001e3f646ad89591a86253c5c0920914b63d9c6734045800e1db44a8813d129e2e040228acf14ee16443c28b810012001c1ff40458012001c005876d12a204f4022837702621e940788785009501f66c98a5c808b00ac6188a770e0223aa004c04500fa53243338008811b2ed45c0843c80fb02342e487290012023403e82df0e1a1c3c1bb800705e2253c5c084ba811b1e1403e40819fb222145e18b1880fb001c35780090cce04bc53d40798d02199c5194009800e2b849d6800714a20ae40038a510eda254409e8a7f0012052c6f14009800e1db44a78b8114a2254409e806b15c20ddc791800909761c749994009800e00242c99093294100260048045800e0086177866705d1003e0038a688013001c57e82b9000e002437e80070eda253c5c0812f001e45740408a7a801f1c2c4754009800e0ddc5678c99025e04c44a78b8122b60a4494840078012001c310851c800f00241e4800722521a9400782b50595003e0048007079244a41be400780120f241568045000e0b2c15a82b107ca0e5c13287c9001e07cc06c87c70f921be41c8812113ee16d41da400f808a001c163822f0c1e032400782cb00120ac41cb87c9056a0f9413283bf06660f24156827f1bc2382429a802106f61354136830f00f205cc2b385930e7214042e48353119101e600482ad0f920f2413282e30119001e022800907920ab403e8a4d06fa188413287c9012607cc06c82eb00f2001c84d835307660eb41c88121055638249e8400780120ab41e4862106fa) (ReplayFast.packedGroup 6 0x2be0038381013600dc3dd92c0813730a40034099800e00ac078808d0eda2564000894f1702295c6a18951176a298453192091fce48b497590191ece4ff438b8a67045a19ec511408d851e001a043cbd9000d01ae27e83a880cb03bc05a4057a0fa001a022d0a90745010618987948057010417480450082015c083802b05d2055c003832b17e60d44204404180ca023402089af14f62b846a7876c8083001c032808d00ae00ac0208087061238a403586c8810f199c53f406b9fca418a032c06514ca015c032924b011a00ac0358a5901320c2404380af12c23292043c00717e603da035c08d0056021c04c806b000e1b6c5f98b8f013d02660328a56810f015c52c8065811a015c032924520d9019604680570056021c032809b013201ae035876c8133001c015808d00ca29cc0bb85730131026e00383a30cde289c04cd3d306022ee2032c007011a00ac495809902ee019433781ef096e28ba035c35712a2253c4ad806b176a2e043f890a91796397484d9551219a12249d94099800e00ac49580572049021e0038735011a015c01586230d1a2fcc04c902502ee1db41ab830912a2256c0358bb50fe2418c8548bcb133e021a04cc00700561b6c5c780ce811b02340618a64811b026402b802b018626bc53d8ae10136036c558876d09f625444a78b4d0119030e04c80570522061c33381a31525026604c8a6500ae02649258291170e02be5c092ba8133026402b80af135e29ec547924515620c243b692ed17ee25444a7895b00d621ec5c087f1036902be337805700560a440538a27144a4a4c20440a79256001a04cc00700ae026401582fb0eda253c5c0809f12562fcc92592bb14c9026602b8099013729ec547924515960c241128daf17a5026602b876d129e2e0491e8711052247ea02bc05705d201140158057000e0ba445a81568117001c1618e33014e3cc202dc0c30161015e045809900ae016c04d876c80b7015c0578099011600ac02d876d12a22e540ee8d4f15c2051c55a405b800e0b0c7198f3100b6142c2d340a78dca035a02bc0990672001c05780990056029c090833b27a61db44a78b810522001c02b82c325960d4c4c6910525c9029e003802b013202bc79894a10b2a036c05391eb01f21ad4248884b000e1594076920b214903e600383f7291e03e400382c320e903e6003816b0c7d036e00382fb0b4d035eaa58006815f02641bb876d129e2ff45c080af130a3c64000800a815f1db44a78b8101320a4419a4099811600ac311873501b603e404c850101ae1db44a8894f172a2ed45c081dd130a29742b990171cc2418c2888311090e318c38b80ae81af001c07c88b501a6027a02cc00700b2015c090833b01ad034e0038555058622d401b80d300b20cec6ae89a907da27dc20a844481a7001c45a80370aaa1f2437c8f31085e36041fb825d088a22bc5cc4099800e00ac3b6894f1702261438080d302420cec05185a50f3614ac1f989f50131034e3e480fb07f6034a07dc0070df2523c321816d1e22017429584ef00da127c23383da819b001c3e482c30aaa38cc37c8f3107f61684a47852b093e01b4230864313ee0a541d783ad023e033207cc007116a0ddc3b68951129e2ff45ca8b810c92422c4c287a901f203ec077809e81f7001c45a8377016a1404a4f9223177e002a07cca61131e002a077c007058638cc37c8b8e81b7001c01588b50116027c07784b7025a08a45da802f0eda253c5c08a5d25da000480b8bbb01b64a4c3378a64805f036401740ef800e00ac45a809f0eda253c5c080ef016a299407bc66f144503be00388b5013e02c41fc922d14ca22bc337929281bb038c003859302420cec05180ff0a561e6c06e40e39fa2001a06dc7ad1922056c53340d9800e1f241618059024216644d4873b13ed00be00388b5006e0a442aa87c90df23cc46c0842f0b2a0fdc12e802f093e130439940c3800e15541618e330b261be479883fb291e02ee24f855b0a5502d61c080370b16001c01b82c303f23cc46ae83ed034a4b02058c007058638cc37c8f3107f6166c1b440af8622309463181430255027e0f78aa10d0a28ca04dc98f1a9e29a204bc0070586015c19d934327a609a2005c0090015022e015800714f619bc3338a25116a29fa015c02b00610206330828c805700ac0408ad50cce1db48fb89ab14f22a344a8894f12b601ac5da8b810fe2471c854909b010f43342448c62810300ac33089af14f62a3c92283090eda38344a7895b00d6021c5c087f11b4e0e1a035c3571a3100ae015803182520a32015c02b0062298a023c0070a6a03d2018c305005700ac56a8a79135600c4557876d028e13ec4a8894f176a2e0480b9551024a056c0234031800e00ac56a8377006219b454f80530a6a072c23690e480a700242e489ab159215b43b68bfd090500c6003802b15aa00c43338ad921ca012ea5280498a6a11b2023c29115ad00c656488eb05224592015c007058600ac33089af00622ac43b692ed1b2613ec4a8894f15962ed45c08b4d1fce405c6488125087a41b43d787ad0e322b842dd8adf0f92155424a860926aa047c4004031800e0b0c71981cb21ca5294132807109da016c23a850b0eda2b2c8ae8951129e2ff44758dbb176a2e043808fe71ece1d6c48086df0aa500ae3308a7a8043001c2aa87c90586)) (q (ReplayFast.packedGroup 6 0x1962020c57900810066007801909ed03ae3268006818f01c400340198032031c00d800f1c1a0e3418480e9950a19e454640198032003c50a40df800e213c6184019801e00e40158019001e5192063c00f018e13da022c99f008900f62bc803c818f031c0078291142a00aca11818c818f003c27b80070522003c06f86b50dbe26c40fc80c7142a001c99e809281bf00ac0078a150e4209946bf94370eb620d478e40c7801e00ac01f8a148133001c1618e330e421f242aa8cc523f224a48d381e300ba01b423386b2807f08b4003403380222ab2009c5730065003e015809901e200fc00980e90eda25444a78bb51702498406f802b013203c401f80130eda253c5c080e912a22ed45ca81dd24c2083c2c3800f0bba16ec2b380eb018e0e142b240eb80560264078803f002603ac3b6894f170225445ca81dd01d22ed4930820f0b0e003c9b490a90d02289a063c0070d6a0dc431e83f707da05b40b280c700b903ae00380e9013200fc009892b17b2492c35a876d1c1a25444a78da5176a2e04817936881d300ac04c80f100260a44280876d12a2253c5da8b8101be1e3435a863b07a20422007c02b013203c401f800f14fd026601f801301d60264a358951129e2ed45c0919724be468c53440998522004c075818c801f004c5378a7322ce33f40074013805603a4078809900261ad401f80fa81d3026400986b5007e03a407dc76d12a22ed43c680010ae60112074c007002600fc015806f0ad50266009803f0056026414880e9000e09e4210835d1e4e3cc401b94f525810266009803f005603c41488278808b0114539401380260264074c03f0eda00044a78951176a03a2075c02b007e026c2b5401380260f6c01580f1007e3414003802b01e20b0c6628053234e01b41f5846b2581014e003930500e2118c1fa84df0b36127a009c03f0056191434680990522004c1dd876d0002353c52b4013807e00ac078856b052202641bb802b00a6001c29a82cf00e238cc2d083f509d60fbc009849f030a1ac46ab4053805603c401f8a690ce6014a074ca57015f2e045348591087a297204cc00700560b0c8948099036618ea04cc03f0ad501166a78ab4807f02bc01f86b501fd00fe01580fb01d602bc04c81050eda25444a78b81007e011431d83d10a02037c0844045976a006c724804523d900fe00380af005603ac3b6894f170203a407d82db006e026408284f1007e3ff408594fb2796276402e87d1018e16eca7e856482173ec4003403f803600fa084c76d12a22e545da85110f224734539403f8eda38344a88da5176a00fc3c6410589e21c8416a8f1d03be50b47e740fb81f61ad405780ff81d20e6c70640fb800e03ac0578bd901f6006c3b68e0d12a236945da91ed01fe0e8c2b994b081ff02bc075803e81f700ac39a86450d1a1db44a7827b052103ae0158099015e03a407d80ff07b6001c27885350b26552402385230a16058416d80eb07ea10fc83385d10416331a07fc00709e203fc16a8a0d0416082421f40ff800e14d4aa489b081f7001c015809909e214d422080af01f62e244c2870101fa3c440b382610eb6081c857954300d903f66ab804681f7001c27885350b2603acaa480470ba2004c28581852092051413082070be103e600384f10a6a11043908d57008e01b478893a1215e0b52074c007015e0264278802b0136033c01b876d12a2253c5ca8bb5170203a43c08fb11ffa53ec02186ad00ba11bc039826701ee140406f878d0d6a18ec3ad83d10e02144496a40df874615cc06f8a7281ef1f442e883e681d302bc0158099019e1db44a88bb5013603e400d91ed1c1a03dc6d2803f9c1a03a43b68951172a07744a78b8110122ed401f90a906222a1c27d81251ece1c640ea839e807f2e045378a73007e29e207cc0cf013613c43908f1d193e0a4407b878d0d6a0b540ef8fce81ef15cc24040cf813614d405f80370f760f6c06740ef8a6a13c4023818f286a55b430282311af9036e29a84f11dfe22c4306811d0a8d033e29a84f10b2603ac02385d1286902fe00384f10a6a110460f8043031e011c03695311e2226c49d082d4815f001c0158099015e1f2406184f10eda25444a78bb51702033c210803729f602fc35a878d0ace44540038fb11ffa017409087c901861f1439d9049001a09746e240bf800e3ec47fe805d03f2357409087c9085e341c31e870102ca0a4c05f80ff130a1f42067c02b013202bc3e480c30eda25445da894f1702033c000801b1e0638342b380e90602035c01b8e490622036c3e285730aee069c55940dba092341c6e3834504ba098c02e800d093653d206bc0071bc2109c98640cf8f92030c3908291085e1ad488a878c8187001c099806f1c1102be046802a8053001c3e4912902660b0c0148ffd0b5d024e3b68bb70125026604c80af0eda253c5c0920913b102be0038099067a00ac057876d12a2253c5da8b81078e1ad40619357125618ec7d8938508623ab491e40c38e42508c78e8c9f0eb21d5c13384ed040248c2057c099067a00ac078876d12a2253c4ac8bb51702350c00080af23da006c3c78da501d2033c854831115162d0406140cf94de29dc9198a79004e030e91e85811ece1c5c9fe40af800e1c84a118c1f1e3a327c0c78417224601b421b84310a5102660158099015e1db403ec07d14c1) (ReplayFast.packedGroup 6 0x77452b8a670c22004c50d406380c6020420b8f1c8103001c132943703f2020432a8c1f087206bc3ad829f013a26c2031c00704ca50dc0fc81091752018ca3b87bb08f2003402e811b050602d420b92310802284a05ac44708921d442474071800e0204132810900de08b400d8071000e13b41fa875b0e0205342cd80ba81631c9c271875a8103001c0c28cd2808b00740078205000e007400782ad008a1f242aa80b1010200a402c86f902261d5a04cc9b10131011600e9129001e0ab40588081016a011405c85010b7e03ac1a98367108241244ba83830ca902e6003810b023a1be4375845b0676107c6ae90a5075603b41b3823128861592058c007001e0ab4719808110b63cc2040c01d01be023450a40578582076a00ec01d001e208c00e800f055a3c143308057057e2a3203fc0070a6a03d4aa4818302ba142c13081be803b001c007801d05d20b040ed88b50101012e00380710b4211b413287c905c601fc2f7879d001a118c2b2917d016101260248006803b012c0078e310096027c025801d01a64392059c0070b2614d402385230a4e0fd48bf40938b9e0732025c0070096024a039c00703f24c5c98691c304821a22025c01d00e6001c45a82650042012ca528dc70e0202e433080b3155d02e655880b38b9202f2025c007116a012a039c01d000e003c15688b504ca008403994a50f92378470487010166159c07087388167001c6f087010f9202cc2e089f70b9e02b2059c26500fe1f2418083950f1e25845c087ab0b7602b43d14073800e003c15688b500e65292056c00701b2099403f80ad08c6159407680b1a14a0e5432640ad800e07e49bb805c803b003c00e8e31000e0074049c8b52981007600e90e500ca027a00ec0070012024c45a8377001e02cc2de856d003a05f424188fb015a413412f401d800e01c400782ad1c66024c45a85bd0ada529428084ed003a365c00d8f03142e0534150896125b625cc44d841321150076003856d04ca26c400e89f70eb61c044c28d2b12f20c046a187e7021e1782049c093017202c405a809e81734394049c007116a024c059cacb0cc22b22049c007116a529400388b5001e0ab403e83810522170c049896712c225ac47d88211702350c65893890afa31aa049c01b1e06234c0d5914e81074b04003407d800e01c42cd82a700e7001c038859b04ca0fd4295852300e60a540e381bf0876060c0368465079d01ce00380710b360fd4295848d08ca0f3c20a92c0808b0b04517401d89ce1c8c3ad40138ece09c46d08e550a2202cc1ec8b13094d003e0078023000e0114007801305de24ac00e4013801e008c00380450026003c15b892b010500ae00380fb0216216c02e80a30b3e14ac1f9807b031e1e6c63981e7254d004e0078013069641b40078013065601140158107004603c417e810b1ffa017414880430eda040c4a782bd170203dc5a483cd1d590116007802b0046026c0524033984a324409540198f92030a009c00f00560234011400f800e003c00c803300fa1db44a88bb5002601142b980930f19004e007807d0eda253c5c08951176a004c039936905220372039c007003200cc03e876d12b61fc44a78b8112a221ec5da80130d6a2f64148926100e646b43c5820f202e479c1ab95a1070e0e2489d89b703d901f6015800f003203ec1ed8019002601f470680ff0eda25445da800f002602e48548111982a2a12001c007272218ec8dd800281ff001c495839a80fb001c00c800f006600ac9c880fb0216004c35a8bd90c7646ec03e876d129e2e04001924b000e18ec5ec87ad0e023dac32b86ab1e76064a001c10b0fa218f431d829b0ba203dc2b2805d07e2000a03ec33d2b0213ca019c0130032003c015803300fa1e94003892b17b22bfc1ae849b00720174257821306e501f600780ff006600643d2800702d6395c051807c81ff001c007803301260062019c0330032003c07f802a815f0cf427940339fca02bc14880330026003c9b4876d129e2e0406ec67f2b3d02be00380190066003c049c6b5012501f6905829c8067001c00c810b10b60174051859f0a560fcc3b68951176a01ec0b2879b1aa218f2009c0dd0066004c00c876d12a2253c5ca8bb503ba0424057807c81bb001c0098019001e165a049cbd90f4901f62218a7e80e71b343628ae68067001c0078013003200ac4f087a480270064007802b02120374009803300e61ad43b68951176a398403aca990d0a28aa039c0070056003c00c80dd2722004c08480330f9218ec683807500e6047c08c91a10326215c32c4033800e044437c81210f920cec08587d10f8a1cec006825d07620d4c29b85bb17d5004e015801901ba1cd41bb86450eda25445ca807d0026024c019806b8d6a01aa03ec0dd0eda25445da807d024a1e3203ec00f01ba00ac00c876d0d6a01f2088c63b2376044208cc007058604641b383ae824b0064007802b129e2e044a88bb50726001c962878f06020424161811d08b60eac3428353185a28ba03ec07d023b001c08582c307a6001c31d91bb02324294076856528624b0208cc00703f231d4ad481138e4e4b02088c63b02161f2468385d1023e03dc249805c8213415c00340dd8056003c00c80dd01ff03ec1ed40dd800e216c085805d014603742cf84c281f7042c3908b1d17de22bc23c82810d9e))) (q (q (ReplayFast.packedGroup 6 0x2e540b98784802f003c05c8007010e040c24d812701e200e40ae4015802a001c04d8736802b003c00a80870d6a029c05c86eb024e02440b58a5d2aaa004a00ac007002a005c009801d0136006c02f946b008a38344a8894f0ae60e8c2bc831b176a2e044cf8051156500760098017000e508c3468735000e191400f4017801e027400a8de301b2004c0af801b2aaa02440704011800e19143b6801114c1005600a801d002e03a40af82bf0089005e00e8013002a001c04d805f008a0054003809b002e032c52c401d8026005439a80070c8a15e42bb801d01d2057c00d802300be51ac706894f0636000405840238136001a00fc15128d500762b68567002a001c007809b002e298429a84f1008e03f422080b5030a1c9c239928f01b61d1c58d816900b9005e003809b01f2298200ac007007e01ba003c015001e001c17486670cde19b417781db056e05140114007802a0074039801700f21b24009801f12ce418c18080070671007e47d8bfd209a51ac0488130802f01cc00e80150c461cd400b882301ca418400984fd0ae6057c3b68c85177225444a7801f063a2e545da8b810049005e039801d002a004c00b808f09fa15cc04f805f28d632144a88091176a454c0a7409f814e0052047c23f1561005e0098015017201cc0078145002e017c0768091013e023c27e8c84811f0054007814500e6017c0098159003a023a04fc015001e0514039805f0026056400e8573011f4e249994017801e037c06e801680e7007400a800f020e004c072857309fa023c1bb82df0eda32144a8801f012a2e545da8f9f0f2200c608e878c803b005400e803100e65284122807880e7007400a800f02d6027c83083f9096e0abc03280cb01ad019605180e280630054007813f01ba028c0a780a700f2315404f401d802a003c1bb810700f2027c25b82af00ca1e1471881670ed9005600e83b70062005412f87930eda25444a78bb517020004055801b1c1a2eec039866115ae2a3418d8e6a80e700c400e83b70eda253c00a825f12a22ed43c980ab000201cc54740ab8eda00044a88bb5172a003c34687850ae63e7c8318e6101e6121c31781fd18c5007687281cb001e0364018801504be057c00d80ab003a1f240ab8353001e125c3c240ab9b96003a00ec031002a097c872801d1e062edc0ad4015a982057c00a83b7294a43940e5800f012e04ac0b2876d129e2e040558784802b529487281cb001e04ec04e815f0212142c07f815b129e2e0414b800f21ca072ca52809d021204ec285815f01fe056c4a88bb5003600543c240ff801e052409d80d906be03fc3ce8dcf03ca0bfa0b9d04d14b905c60078fd50f090406007810701b203c442d87830216017405181e101da18e4294852b0b4a0b4a047c2ad001e041c0808e30804b00940478ab28223042c42d805d01aa03c4007816b0e6a19145c0811104f60096113839d1dce00920b7c0a70e421e0445786ab0ca9023e2b990631cc2023c7cf416da0c641341808091029d02ae05589850196158a0b5c0b9010e3c2437c81698146049a08ec4870239035e06b852a82cf00045fe800a81e713f40794161801e055607d8c32816330945c0822704f501be00780d90292031c09d826500de02c40aa83610f9205840db41659e2201fa0b0cdcf01fd057e3c1800e80f301e423f40d78b36167c09380d700b9001e9e9800682bb12bc003415b8bce001a080c101000d05665f9800682af1704003415582fe001a0a7c373000d002600484828297155400341498a9e001a0a3d0a5000d051642a8006828735740034141916a001a09fce57000d01b60368006827b4e44003406f80de001a09dd273000d04d63bb8006826746bc0034131a0d2001a097d3a1000d04b6857800682574c4c0034129a34e001a093d1bf000d04960fc8006823b0024191411ba072001a089d085000d043e9e58006821338cc00341079ba6001a081caff000d03fe3f3800681f70b0c00340a38146001a07ac00902b103b614e800681c30a6400340df865e001a06ec331000d0366193800681af05b400340c382c2001a05dc165000d02e60b58006816b0574003409d859e001a04bc2c5000d01ce5c08ab103722b7a038c007207236cc32b40638d6a041400d4051844e0e72022c76d176e3c0a00ed14f0cc20d32009c785001f003c00e8823000e003c00e805f1256001c007801d00be004c61482bf0be900760038013001e0ab400e8051008a015c7188dff00e2018c03987a50d0201a42e4857307ba324c66887f3146a02441e88eab214901a60038291070a38ac0408069258102060af800680e7003c009801d00f237fa038c007001e004c00e8e31006e0114028833f012e3cc41c087a507ee3e1a034c4e108320fdc7dc4063858228aa028c01d00261e94003800f0026007402280f11c520b045194045803a004c2b5401d821200740098d04803b44a4009801d0212485200ec0071256072c009c00f008a017c022800f1c62001c022801d04ca004c3e4802300c600e4034875f0ec24124039806f093a047c02889c080c7001c08482590f92035c7048de101860c040fc849d0e0241243c781c50f89004e084804528ca00740848045001e0ab4211802314c201c41c080130e42018a009c00f008a29840118a5d0afa298c39a801b1e06259c4b588fb1a86) (ReplayFast.packedGroup 6 0xf6a00cc14b000a03ac1b289f701261c9c20d846b0995005e003800f042a0f1400883e5002a0e5c1ab82bb1fee02241244015800e013c009c00700220f941178005011a085a008c007009e003604d80048017001c2a28556800b001c00780110016003416685c90f0601dc00280bc801b003c003800b00220034163816b07ca004c3c1800a802701dc00280168017001c0078011042a002c1668573002608e41cb4013801e001c008800d058e05041f2801300ee00140a6804f078a034c1014013800e00340a083e5058e080c003800d0022002c00980d3009d004e003800f00020f141bb82cd0ae622bc1e880191f3d002e0038215001a0b1c0058013072d002e0078007002a004400682c70282002c1f28077002f05340bd83c4802b001c10a8011001a0b1c00286db171e0c94005839706ae0e9a005c007001a1b6c5c78011058e0ddc0058007019a013a005c007001e00042e48501064a0f146478821001500463c28007042a004400b83968027005400386db02b22e3c3cb4011800e004c163829106f6001403b821500220f140278007001a05041f282c7005e080a009c007001a016c0274011800e00040078617059a15f4469897f12d225844918b810d4634b40eb82ed195613fc50b400d801e0004003800d072e004c117801b0b920b342b9801105be00745798985017a0c6c18e89730da21f9445f882b2a890076003800f045e006c00982cd0ae60b1c206864b1bf1004e003800f0002006c2e48501002200341cb82c7045e183c283878306f601dc00280131baa3adc2bc857712ea25cc4848bb5101215bc013803b0d461a84026883f0272116445383e10cca03d431b401b8f0a004600382c7045e034400382c7045e0034008801b001e001c1668397042a0c2430787990ae613f483182710772259c38d871d11f614fc1ec8510802300040078007002200341cb821506ae0b1c117860f003a1724856908b183a2f4c027827112ea1b4c2b38097104201fc0ca803c803b001c006801b872e085400bc291002900460068010802b001c0078077000a32d2008c007001e08541cb83c5067a0d5c18481170a8a30b460e897912f61ad46a187f10bca0e2c26682430ec10036003800d02aa013a006c00701ce001c000800f001a005416684fd0ae6085400887c9058e08bc307809d04ca17246848017064a00841718de10e021c943db837b015233cc13888cd12c21f7401a879500820c443ff4017800e013a00ac017000e0044163822f009e001c02480c88023003c003800d045e0f142b685bf00261e0c003800d058e085400a8007001e0ddc1e282cd09fa16fc1178735026e004200cc8fb0015005600a8017800e039a00ac007001a0b1c003821506ee1cd406384750021004e003800f06f600146154011800e003c00083c50b7e15b4117860f0a02002c7c6882110c237dc6478271081e1f543ec88c5195613746168c2316850036003804f000e004c00882c7045e0344003822f0cc60c9400a879d0f9203ec13282e3012602b400640159c1203ec09a87d080271e140038011009e001c11780fb009602cc62c40118f0a001c0278007002208540038001001e0f14166857d06ee0b1c117860f0a8a13ec678800910c21ebc5ae82e11a45004600382c70022001c068822e802303ec03e400f8666001e0078011000e0bbc1bf868103b6021c08380b90206005c24d81c3024e0f4417e80910eda25445ca8b550f09001e008801306560afc003876d129e2e04324817080270044003800f05be0ddc06c8013002a041c08581db00ae1a1415b80f11ffa0bf40b0805d065a0af43e4812125420064356812306c200b406082ff0e96379c32b4019802a001c0858011001e041c0ed8685056e3ff402e80d9006e004c078805705fa0b7c1bb8161065a0af427894fb02861f2409092a10c7a360405d8fdd073203140384015801e001c00882df021a0292008c0150022006400d88230eda25445ca8bb5002615cc035878c803700540b0801b0d02288a00dc161003629a200cc01b00320054500401b8046007400f8015003638c4008876d12a22e545da816d0025008e00e801f002a006c718800f05be0ddc3b68951172a2ed400080130ae613f48268e610a22418c04a811c803f006400a8074803b0074008800702163ff402e800f0236006c00a82db0266050a00ec01102163ff402e80d500360ddc00980190a020054718800f05be1db44a88b95176a077452e85730a2200c4831401b8022001c39a8019002a1914007816102de1e14411876d12a22ed400d823d0f19006e00a882300221db4000894f170225445da8b950032188c2bc8025074500660088015000e003c07887a510b6019408d80e10032040416d4019801e001c008801501e21e9442d811b00ca0384156876d000225445da894f0f0a03ec0884011802a057c00884810032208c02285730025006600a80110902057c00781611c62058c0224011802a28542b58037000e003c008801b05b6006429a84f1036211041fa811b02260384051806d0186142a00dc0150022208c0af8a150ad600dc00380190a6a1eec07785670089006600980150022208c0af80450ada073a008c01509b228542b58007001e0ddc00c808d1c6200443c24015802a005c00780b9010e040c24d81270122041c053946b12a2)) (q (ReplayFast.packedGroup 5 0x1c10a8011072e0d5c1848291001a0f9400585d7111d00460038005001208540098325002a0b3427d880700221cac0414011800e0a4416682150012001400780010ae613ec00890e30caa100c21e8ded1bf1005604580108027001c0078009002203c414882cd09fa15cc2e48bd3072e004c380911a8027002432a841901050046001856b001b001c027809b0011002e003800525ae0e5a004c007009e001c001800508be0b1c0538336800b000c00383788007001c0078009072e0034002810b00220b3427d80030ae617245e98215001604f487187af130a013c1a9870102de0f5c32a95ab08060182005c0070012000c00a8077002e013a001c007009e001c007800100220b340098325001a0014085800b0fa213ec004839702de1e14001837b00ee085437c830906ae42a460e8cb501aa259c4b085bb0b9a1c0447d8b8116f626b45cb80330aca074405b82f88027001c009804e802b002c004800d000a1b6c0ac810480270034002810b1ffa017400580090022029c0b780430d5a03dc1e68d95006e0152005c00f000e00241cb8011059a0f140dd857d00ee1e344b58d4300150026003804f00121f24002800d002200a407d814b00b21be4683811f023100260038001001e004416683c50afa0ddc00687350a8a13ec4c0800921c6236c47b88fb1ece3c3c4838197084a0db2006c007009e003c0038011059a00342b98015002613948b98f9e80270054009800d002f003c003800501360e5c00882cd0ae61e344b3896b11f620846a187f307a2002c2788f471f710056007800700260e5c008800506ea508c0dd83e500c60aa2006c007009e001c0088015072e00341f282bb052207c4003800f000201dc1bd82cd09f608bc10e8357196a259c4b4896112da1c5c47d815317021fc47d2803500650046003804f00320044002810b00363c4400b885b00ba0194078852b07e63afc0c79531010a1b6c31c812707b5006600880050216006c788801710b6017403280f1003214ac1f9807b021e101416d401b800e013c0078007002e0f141cb8011000a042c42d80f1014e02bc35a80190ada485a00cc005002203c43c2802a802f001c008885b00ca04940a3804e8023001c0278007045e00441928005013619f41f24011800e003c0088017045e001404d84f10a6a02fc01b87bb08960dec2e480ef0ace3c442908c2b025e04b448540118f0a004200bc007009e001c0078001078a00441178155072e045c2a281150f0a15b4280800b1a4604dc47a831b01410046003804f000e006400883e5002e001406782a88033001c0278011002e001407d8109198a04a403680190132) (q (ReplayFast.packedGroup 3 0x1c00080130012001c00280170012026c001856a80031e1400583db0001004e4e382cc8003002c006800f000e000c10a8eeb002a001c0088005042a004c00c82cd014e0f94000861d0c3e074c00480030016001c07d80a70c46108c1c28e2b00d202041a784750e8100660048007000a005e053806707c9004e0058007042a14ec00982cd0003000c0058007000a003c0008011001a3bac27d82e70b2240bc21e896712d2218449182ed0d45004e006800f000e000c00582151dd6004c00accb5072d004e00184f700160024001827900a615aa008c00b000e0dea006c00b001e000c003823a80171e0c003804f001e) (ReplayFast.packedGroup 0 0x7009e003c0068011000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474025 : (runProg 6 (evenMask 217) (s2474025,get4 s2474025 0) p2474025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h11 h12 h43 h44 h52 h58 h63 h64 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2474025 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u70 Z1086 70),Z3997,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1744,Z2479⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3596,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1286,Z4087,Z1286,Z1286⟩,(R u6 Z1920 6),(R u52 Z2665 52)⟩,⟨⟨(R u71 Z714 71),Z3773,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R u57 (R u43 Z2076 43) 57),Z2806⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3900,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1598,Z2343,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3437,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1122 7),Z4032,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1798 u107 107),Z2511⟩,⟨⟨Z457,Z3632,Z457,Z457⟩,⟨Z1353,Z4107,Z1353,Z1353⟩,Z1958,(R Z2721 u61 61)⟩,⟨⟨Z781,Z3805,Z781,Z781⟩,Z1500,Z2161,Z2833⟩,⟨⟨Z963,Z3918,Z963,Z963⟩,Z1624,Z2366,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3498,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u71 Z1156 71),Z4050,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1846 u116 116),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z609,Z3683,Z609,Z609⟩,⟨(R u12 Z1395 12),Z4135,(R u12 Z1395 12),(R u12 Z1395 12)⟩,(R u71 Z1997 71),Z2759⟩,⟨⟨(R u65 Z824 65),Z3833,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1523,(R (R Z2272 u76 76) u107 107),(R u52 Z2871 52)⟩,⟨⟨(R Z1000 u116 116),Z3936,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u1 Z1653 1),(R u43 Z2387 43),Z3306⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3540,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1202,(R Z4069 u27 27),Z1202,Z1202⟩,Z1879,(R u52 Z2649 52)⟩,⟨⟨(R u6 Z647 6),Z3733,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1429,Z4154,Z1429,Z1429⟩,Z2039,Z2783⟩,⟨⟨Z876,Z3873,Z876,Z876⟩,Z1562,(R Z2302 u61 61),(R Z2911 u116 116)⟩,⟨⟨Z1035,Z3974,Z1035,Z1035⟩,Z1715,(R (R Z2458 u44 44) u64 64),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1095 70),Z4001,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u43 Z1751 43),Z2485⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3608,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1293 u58 58),Z4093,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1925 6),(R u52 Z2672 52)⟩,⟨⟨(R u71 Z727 71),Z3778,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1485,Z2122,Z2810⟩,⟨⟨Z931,Z3906,Z931,Z931⟩,(R Z1610 u64 64),Z2351,Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3445,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1129 7),Z4036,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u52 Z1805 52),Z2547⟩,⟨⟨(R Z473 u76 76),Z3642,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R (R Z1373 u75 75) u123 123),Z4111,(R (R Z1373 u75 75) u123 123),(R (R Z1373 u75 75) u123 123)⟩,(R u7 Z1968 7),(R Z2726 u61 61)⟩,⟨⟨(R Z791 u76 76),Z3813,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1509,(R (R Z2167 u105 105) u122 122),Z2839⟩,⟨⟨Z972,Z3924,Z972,Z972⟩,Z1630,Z2371,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3509,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1172,Z4055,Z1172,Z1172⟩,(R Z1850 u116 116),(R u52 Z2598 52)⟩,⟨⟨Z618,Z3692,Z618,Z618⟩,⟨Z1406,Z4140,Z1406,Z1406⟩,(R u71 Z2004 71),Z2764⟩,⟨⟨Z846,Z3840,Z846,Z846⟩,Z1529,Z2278,Z2888⟩,⟨⟨Z1004,Z3948,Z1004,Z1004⟩,(R u65 Z1670 65),(R u63 (R u43 Z2394 43) 63),Z3310⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3550,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1212,(R Z4073 u27 27),Z1212,Z1212⟩,Z1886,(R u52 Z2653 52)⟩,⟨⟨(R u6 Z653 6),Z3741,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1434,Z4159,Z1434,Z1434⟩,Z2045,Z2790⟩,⟨⟨Z884,Z3877,Z884,Z884⟩,Z1571,Z2330,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z1056 u69 69),Z3983,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1720,Z2462,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3390,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1102 70),Z4005,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u43 Z1763 43),(R u57 Z2493 57)⟩,⟨⟨Z421,Z3615,Z421,Z421⟩,⟨Z1307,Z4097,Z1307,Z1307⟩,(R u70 Z1941 70),Z2703⟩,⟨⟨(R u12 Z751 12),Z3787,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1490,(R (R Z2138 u44 44) u58 58),(R u63 Z2817 63)⟩,⟨⟨Z942,(R Z3910 u27 27),Z942,Z942⟩,Z1614,Z2355,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3472,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1142 71),Z4041,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1826,(R u52 Z2554 52)⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3654,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨(R u12 Z1387 12),Z4117,(R u12 Z1387 12),(R u12 Z1387 12)⟩,(R u7 Z1976 7),Z2742⟩,⟨⟨(R u1 Z800 1),Z3824,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1513,(R u43 (R u11 Z2188 11) 43),(R Z2857 u127 127)⟩,⟨⟨Z982,Z3928,Z982,Z982⟩,Z1637,Z2377,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3517,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1181,Z4059,Z1181,Z1181⟩,Z1858,(R Z2620 u59 59)⟩,⟨⟨(R Z630 u69 69),Z3710,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1414,Z4144,Z1414,Z1414⟩,Z2017,Z2770⟩,⟨⟨Z856,Z3859,Z856,Z856⟩,Z1533,Z2285,Z2899⟩,⟨⟨Z1013,Z3956,Z1013,Z1013⟩,Z1693,Z2412,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3566,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u57 Z1234 57),Z4078,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1902 u69 69),(R u52 Z2657 52)⟩,⟨⟨(R u70 Z668 70),Z3749,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1442,Z4165,Z1442,Z1442⟩,Z2054,Z2794⟩,⟨⟨Z894,Z3881,Z894,Z894⟩,(R Z1584 u127 127),Z2334,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u6 Z1065 6),Z3987,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1725,Z2469,Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3432,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1113 7),Z4009,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1778,(R u57 Z2502 57)⟩,⟨⟨Z440,Z3619,Z440,Z440⟩,⟨(R (R Z1318 u89 89) u122 122),Z4102,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1949 70),Z2710⟩,⟨⟨(R Z763 u15 15),Z3795,(R Z763 u15 15),(R Z763 u15 15)⟩,Z1494,(R (R Z2143 u44 44) u58 58),(R u63 Z2821 63)⟩,⟨⟨Z951,Z3914,Z951,Z951⟩,Z1618,Z2359,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3486,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1150 71),Z4045,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1832,Z2586⟩,⟨⟨Z590,Z3663,Z590,Z590⟩,⟨(R u12 Z1391 12),Z4121,(R u12 Z1391 12),(R u12 Z1391 12)⟩,(R u71 Z1988 71),Z2755⟩,⟨⟨(R u1 Z809 1),Z3829,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1518,Z2263,Z2862⟩,⟨⟨Z991,Z3932,Z991,Z991⟩,(R u1 Z1644 1),Z2381,Z3302⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3524,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1194,(R Z4064 u27 27),Z1194,Z1194⟩,Z1869,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u6 Z638 6),Z3716,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1425 u76 76),Z4149,(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2028,Z2779⟩,⟨⟨Z866,Z3863,Z866,Z866⟩,(R u63 Z1543 63),(R Z2297 u61 61),(R Z2907 u116 116)⟩,⟨⟨(R Z1025 u5 5),Z3966,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,(R (R Z2434 u107 107) u127 127),Z3319⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3589,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1271,Z4083,Z1271,Z1271⟩,(R u6 Z1912 6),(R u52 Z2661 52)⟩,⟨⟨(R u70 Z676 70),Z3760,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1452 u61 61),Z2062,Z2801⟩,⟨⟨Z898,Z3885,Z898,Z898⟩,Z1589,Z2339,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u6 Z1073 6),Z3991,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1733,Z2473,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u70 Z1089 70),Z3998,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,Z2482⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3598,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1290,Z4088,Z1290,Z1290⟩,(R u6 Z1921 6),(R u52 Z2666 52)⟩,⟨⟨(R u71 Z720 71),Z3774,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,(R u57 (R u43 Z2078 43) 57),Z2807⟩,⟨⟨Z926,Z3901,Z926,Z926⟩,Z1601,Z2345,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3439,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1124 7),(R Z4033 u27 27),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1799,Z2541⟩,⟨⟨Z466,Z3633,Z466,Z466⟩,⟨(R (R Z1370 u89 89) u123 123),Z4108,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1962 7),(R Z2722 u61 61)⟩,⟨⟨(R Z786 u76 76),Z3806,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1502,(R (R Z2164 u105 105) u122 122),Z2835⟩,⟨⟨(R u52 Z964 52),Z3921,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1625,Z2367,Z3198⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3500,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1163,Z4051,Z1163,Z1163⟩,Z1847,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z610,Z3684,Z610,Z610⟩,⟨Z1402,Z4136,Z1402,Z1402⟩,(R u71 Z2000 71),Z2760⟩,⟨⟨(R u65 Z830 65),Z3835,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,(R (R Z2273 u76 76) u107 107),(R u52 Z2878 52)⟩,⟨⟨(R Z1001 u116 116),Z3941,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u1 Z1656 1),(R u63 (R u43 Z2388 43) 63),Z3307⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3545,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1204,(R Z4070 u27 27),Z1204,Z1204⟩,Z1880,(R u52 Z2650 52)⟩,⟨⟨(R u6 Z648 6),Z3735,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1430,Z4155,Z1430,Z1430⟩,Z2040,Z2784⟩,⟨⟨Z878,Z3874,Z878,Z878⟩,Z1563,(R u125 Z2305 125),(R u57 Z2926 57)⟩,⟨⟨(R Z1051 u69 69),Z3976,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1716,(R Z2459 u64 64),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1097 70),Z4002,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u43 Z1754 43),Z2486⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3610,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1294 u58 58),Z4094,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1926,(R u52 Z2673 52)⟩,⟨⟨(R u71 Z732 71),Z3780,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,Z2124,(R u63 Z2811 63)⟩,⟨⟨Z933,Z3907,Z933,Z933⟩,(R Z1611 u64 64),Z2352,Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3446,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1130 7),Z4037,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u52 Z1811 52),Z2548⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3644,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨(R (R (R Z1374 u75 75) u89 89) u123 123),Z4114,(R (R (R Z1374 u75 75) u89 89) u123 123),(R (R (R Z1374 u75 75) u89 89) u123 123)⟩,(R u7 Z1971 7),(R u125 Z2728 125)⟩,⟨⟨Z792,Z3816,Z792,Z792⟩,Z1510,(R (R Z2168 u105 105) u122 122),Z2844⟩,⟨⟨Z978,Z3925,Z978,Z978⟩,Z1634,Z2372,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3510,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1174,Z4056,Z1174,Z1174⟩,(R Z1851 u116 116),(R u52 Z2600 52)⟩,⟨⟨Z619,Z3696,Z619,Z619⟩,⟨Z1408,Z4141,Z1408,Z1408⟩,Z2005,Z2766⟩,⟨⟨Z847,Z3841,Z847,Z847⟩,Z1530,Z2280,Z2889⟩,⟨⟨Z1006,(R Z3950 u27 27),Z1006,Z1006⟩,(R u65 Z1673 65),(R u63 Z2396 63),(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3553,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1213,(R Z4074 u27 27),Z1213,Z1213⟩,Z1889,(R u52 Z2654 52)⟩,⟨⟨(R u70 Z661 70),Z3742,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1436,Z4160,Z1436,Z1436⟩,Z2048,Z2791⟩,⟨⟨Z886,Z3878,Z886,Z886⟩,Z1572,Z2331,Z3052⟩,⟨⟨Z1057,Z3984,Z1057,Z1057⟩,Z1721,Z2464,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3412,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1103 70),Z4006,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1769 u3 3),(R u57 Z2496 57)⟩,⟨⟨(R u12 Z433 12),Z3616,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨Z1309,Z4098,Z1309,Z1309⟩,(R u70 Z1944 70),Z2704⟩,⟨⟨(R u12 Z752 12),Z3789,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1491,(R (R Z2140 u44 44) u58 58),Z2818⟩,⟨⟨Z945,Z3911,Z945,Z945⟩,Z1615,Z2356,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3479,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1144 71),Z4042,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1827,(R u52 Z2557 52)⟩,⟨⟨(R u12 Z539 12),Z3656,(R u12 Z539 12),(R u12 Z539 12)⟩,⟨Z1388,Z4118,Z1388,Z1388⟩,(R u7 Z1977 7),(R Z2749 u113 113)⟩,⟨⟨(R u1 Z802 1),Z3825,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,(R (R (R u43 Z2191 43) u44 44) u59 59),(R Z2858 u127 127)⟩,⟨⟨Z985,Z3929,Z985,Z985⟩,Z1638,Z2378,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3519,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1186,Z4060,Z1186,Z1186⟩,Z1860,Z2639⟩,⟨⟨(R Z631 u69 69),Z3712,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1416,Z4145,Z1416,Z1416⟩,Z2019,Z2771⟩,⟨⟨Z858,Z3860,Z858,Z858⟩,Z1534,Z2287,Z2900⟩,⟨⟨Z1017,Z3958,Z1017,Z1017⟩,Z1695,(R (R Z2429 u107 107) u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3568,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1237 u9 9) u27 27),Z4079,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,(R Z1904 u69 69),(R u52 Z2658 52)⟩,⟨⟨(R u70 Z670 70),Z3756,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1445,Z2059,Z2796⟩,⟨⟨Z895,Z3882,Z895,Z895⟩,(R Z1585 u127 127),Z2335,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u6 Z1067 6),Z3988,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1727,Z2470,Z3341⟩⟩⟩,⟨⟨⟨⟨Z35,Z3433,Z35,Z35⟩,⟨(R u7 Z1116 7),Z4010,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,(R u57 Z2503 57)⟩,⟨⟨(R Z446 u9 9),Z3620,(R Z446 u9 9),(R Z446 u9 9)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4104,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1950 70),Z2712⟩,⟨⟨Z768,Z3799,Z768,Z768⟩,Z1496,Z2154,(R u63 Z2823 63)⟩,⟨⟨(R u52 Z955 52),Z3915,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1619,Z2360,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3489,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1152 71),Z4046,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1834,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3665,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨(R u12 Z1392 12),Z4132,(R u12 Z1392 12),(R u12 Z1392 12)⟩,(R u71 Z1991 71),Z2756⟩,⟨⟨(R u1 Z811 1),Z3830,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1519,Z2266,Z2863⟩,⟨⟨Z994,Z3933,Z994,Z994⟩,(R u1 Z1647 1),Z2382,Z3303⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3530,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1196,(R Z4065 u27 27),Z1196,Z1196⟩,(R Z1874 u5 5),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z641 6),Z3718,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1426 u76 76),Z4150,(R Z1426 u76 76),(R Z1426 u76 76)⟩,Z2033,Z2780⟩,⟨⟨Z868,Z3864,Z868,Z868⟩,(R u63 Z1549 63),(R Z2299 u61 61),(R Z2908 u116 116)⟩,⟨⟨(R Z1027 u5 5),Z3968,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,Z2435,Z3320⟩⟩,⟨⟨⟨Z315,Z3591,Z315,Z315⟩,⟨Z1272,Z4084,Z1272,Z1272⟩,(R u6 Z1914 6),(R u52 Z2662 52)⟩,⟨⟨(R u70 Z677 70),Z3762,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1453 u61 61),(R u57 (R u43 Z2067 43) 57),Z2802⟩,⟨⟨Z902,Z3886,Z902,Z902⟩,Z1590,Z2340,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u6 Z1076 6),Z3992,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2474,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3380,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u70 Z1091 70),Z3999,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1747,Z2483⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3602,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1291 u58 58),Z4090,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1923 6),(R u52 Z2667 52)⟩,⟨⟨(R u71 Z721 71),Z3775,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,(R u57 Z2081 57),(R u63 Z2808 63)⟩,⟨⟨Z928,Z3902,Z928,Z928⟩,Z1608,Z2346,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3441,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1126 7),Z4034,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1800,(R u52 Z2544 52)⟩,⟨⟨(R Z468 u76 76),Z3635,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R (R (R Z1371 u75 75) u89 89) u123 123),Z4109,(R (R (R Z1371 u75 75) u89 89) u123 123),(R (R (R Z1371 u75 75) u89 89) u123 123)⟩,(R u7 Z1965 7),(R Z2724 u61 61)⟩,⟨⟨(R Z787 u76 76),Z3808,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1506,(R Z2165 u105 105),Z2836⟩,⟨⟨(R u52 Z967 52),Z3922,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1627,Z2368,Z3199⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3501,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1164,Z4052,Z1164,Z1164⟩,(R Z1848 u116 116),Z2594⟩,⟨⟨Z612,Z3689,Z612,Z612⟩,⟨Z1403,Z4137,Z1403,Z1403⟩,(R u71 Z2002 71),Z2761⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3837,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1526,(R (R Z2274 u76 76) u107 107),(R Z2883 u64 64)⟩,⟨⟨(R Z1002 u116 116),Z3942,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u1 Z1659 1),(R u63 Z2390 63),Z3308⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3546,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨Z1207,(R Z4071 u27 27),Z1207,Z1207⟩,Z1883,(R u52 Z2651 52)⟩,⟨⟨(R u6 Z650 6),Z3737,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1431,Z4156,Z1431,Z1431⟩,Z2042,Z2785⟩,⟨⟨Z880,Z3875,Z880,Z880⟩,Z1565,(R Z2324 u105 105),(R u57 Z2927 57)⟩,⟨⟨(R Z1053 u69 69),Z3981,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1717,(R (R Z2460 u44 44) u64 64),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1099 70),Z4003,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u43 Z1757 43),Z2487⟩,⟨⟨(R u65 Z399 65),Z3613,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1295 u58 58),Z4095,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1935 70),Z2700⟩,⟨⟨(R Z735 u75 75),Z3782,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1487,Z2126,(R u63 Z2814 63)⟩,⟨⟨Z937,Z3908,Z937,Z937⟩,(R Z1612 u64 64),Z2353,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3469,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1132,Z4039,Z1132,Z1132⟩,(R u52 Z1815 52),Z2551⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3645,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨Z1375,Z4115,Z1375,Z1375⟩,(R u7 Z1973 7),(R u125 Z2734 125)⟩,⟨⟨(R u1 Z795 1),Z3817,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,(R Z2169 u122 122),Z2845⟩,⟨⟨Z979,Z3926,Z979,Z979⟩,Z1635,Z2374,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3512,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1176,Z4057,Z1176,Z1176⟩,Z1852,(R u52 Z2601 52)⟩,⟨⟨(R Z627 u69 69),Z3707,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1410,Z4142,Z1410,Z1410⟩,Z2011,Z2767⟩,⟨⟨Z850,Z3854,Z850,Z850⟩,Z1531,Z2281,Z2894⟩,⟨⟨Z1009,Z3952,Z1009,Z1009⟩,(R u65 Z1679 65),(R u63 (R u43 Z2399 43) 63),(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3563,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u57 Z1223 57),(R Z4075 u27 27),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1900 u69 69),(R u52 Z2655 52)⟩,⟨⟨(R u70 Z664 70),Z3743,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1439,Z4162,Z1439,Z1439⟩,Z2049,Z2792⟩,⟨⟨Z889,Z3879,Z889,Z889⟩,(R Z1582 u127 127),Z2332,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z1060 6),(R Z3985 u27 27),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1722,Z2467,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z4007,Z1105,Z1105⟩,Z1773,(R u57 Z2497 57)⟩,⟨⟨(R u12 Z434 12),Z3617,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1312,Z4099,Z1312,Z1312⟩,(R u70 Z1946 70),Z2706⟩,⟨⟨Z755,Z3793,Z755,Z755⟩,Z1492,(R (R Z2141 u44 44) u58 58),Z2819⟩,⟨⟨Z947,Z3912,Z947,Z947⟩,Z1616,Z2357,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3481,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u71 Z1146 71),Z4043,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1829,Z2560⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z3660,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,⟨(R u12 Z1389 12),Z4119,(R u12 Z1389 12),(R u12 Z1389 12)⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨(R u1 Z804 1),Z3826,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2260,Z2859⟩,⟨⟨Z988,Z3930,Z988,Z988⟩,Z1639,Z2379,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3521,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1187,Z4061,Z1187,Z1187⟩,Z1863,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z633,Z3713,Z633,Z633⟩,⟨Z1419,Z4147,Z1419,Z1419⟩,Z2022,Z2775⟩,⟨⟨Z860,Z3861,Z860,Z860⟩,Z1536,Z2289,Z2901⟩,⟨⟨Z1019,Z3962,Z1019,Z1019⟩,Z1698,(R (R Z2431 u107 107) u127 127),Z3317⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3569,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1269,Z4081,Z1269,Z1269⟩,Z1905,(R u52 Z2659 52)⟩,⟨⟨(R u70 Z673 70),Z3758,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),Z2060,Z2797⟩,⟨⟨Z896,Z3883,Z896,Z896⟩,(R Z1586 u127 127),Z2336,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u6 Z1069 6),Z3989,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1730,Z2471,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3434,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1118 7),Z4011,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1794 u107 107),(R u57 Z2505 57)⟩,⟨⟨Z453,Z3623,Z453,Z453⟩,⟨(R (R Z1320 u89 89) u122 122),Z4105,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1951 70),Z2713⟩,⟨⟨Z769,Z3801,Z769,Z769⟩,Z1497,Z2156,(R u63 Z2824 63)⟩,⟨⟨(R u52 Z958 52),Z3916,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1621,Z2361,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3491,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1153 71),(R Z4048 u27 27),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1836,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3670,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨Z1393,Z4133,Z1393,Z1393⟩,(R u71 Z1993 71),Z2757⟩,⟨⟨Z814,Z3831,Z814,Z814⟩,Z1520,(R Z2270 u107 107),(R u52 Z2865 52)⟩,⟨⟨Z998,Z3934,Z998,Z998⟩,(R u1 Z1649 1),(R u43 Z2383 43),Z3304⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3531,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1198,(R Z4066 u27 27),Z1198,Z1198⟩,(R Z1875 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3719,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1427 u76 76),Z4151,(R Z1427 u76 76),(R Z1427 u76 76)⟩,Z2034,Z2781⟩,⟨⟨Z873,Z3866,Z873,Z873⟩,(R (R Z1555 u15 15) u27 27),(R Z2300 u61 61),Z2909⟩,⟨⟨(R Z1029 u5 5),Z3970,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1707,Z2439,Z3321⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3593,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1274,Z4085,Z1274,Z1274⟩,(R u6 Z1915 6),(R u52 Z2663 52)⟩,⟨⟨(R u70 Z679 70),Z3763,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1454 u61 61),(R u57 Z2070 57),Z2803⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3896,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1593,Z2341,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u6 Z1077 6),Z3993,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1741,Z2475,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1093 70),Z4000,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u43 Z1748 43),Z2484⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3606,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1292 u58 58),Z4091,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1924 6),(R u52 Z2668 52)⟩,⟨⟨(R u71 Z726 71),Z3776,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1484,Z2117,Z2809⟩,⟨⟨Z929,Z3905,Z929,Z929⟩,(R Z1609 u64 64),Z2348,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3443,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1127 7),Z4035,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u52 Z1802 52),(R u52 Z2545 52)⟩,⟨⟨(R Z469 u76 76),Z3641,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R (R (R Z1372 u75 75) u89 89) u123 123),Z4110,(R (R (R Z1372 u75 75) u89 89) u123 123),(R (R (R Z1372 u75 75) u89 89) u123 123)⟩,(R u7 Z1967 7),(R Z2725 u61 61)⟩,⟨⟨(R Z790 u76 76),Z3811,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1508,(R (R Z2166 u105 105) u122 122),Z2838⟩,⟨⟨(R u52 Z970 52),Z3923,(R u52 Z970 52),(R u52 Z970 52)⟩,Z1628,Z2369,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3505,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1168,Z4054,Z1168,Z1168⟩,(R Z1849 u116 116),(R u52 Z2597 52)⟩,⟨⟨Z613,Z3690,Z613,Z613⟩,⟨Z1405,Z4138,Z1405,Z1405⟩,(R u71 Z2003 71),Z2762⟩,⟨⟨Z845,Z3839,Z845,Z845⟩,Z1528,Z2276,Z2887⟩,⟨⟨(R Z1003 u116 116),Z3946,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1661,(R u43 Z2393 43),Z3309⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3547,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1210,(R Z4072 u27 27),Z1210,Z1210⟩,Z1884,(R u52 Z2652 52)⟩,⟨⟨(R u6 Z651 6),Z3739,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1433,Z4158,Z1433,Z1433⟩,Z2043,Z2786⟩,⟨⟨Z882,Z3876,Z882,Z882⟩,Z1566,Z2329,(R u57 Z2928 57)⟩,⟨⟨(R Z1054 u69 69),Z3982,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1718,(R (R Z2461 u44 44) u64 64),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1100 70),Z4004,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u43 Z1760 43),(R u57 Z2490 57)⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3614,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,⟨Z1306,Z4096,Z1306,Z1306⟩,(R u70 Z1938 70),Z2701⟩,⟨⟨Z739,Z3786,Z739,Z739⟩,Z1488,Z2135,(R u63 Z2815 63)⟩,⟨⟨Z939,(R Z3909 u27 27),Z939,Z939⟩,(R Z1613 u64 64),Z2354,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3470,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1139 71),Z4040,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1821 u44 44),(R u52 Z2553 52)⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3651,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,⟨Z1386,Z4116,Z1386,Z1386⟩,(R u7 Z1974 7),(R u125 Z2735 125)⟩,⟨⟨(R u1 Z798 1),Z3823,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,(R u43 (R u11 Z2183 11) 43),(R Z2856 u127 127)⟩,⟨⟨Z980,Z3927,Z980,Z980⟩,Z1636,Z2376,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3514,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1178,Z4058,Z1178,Z1178⟩,Z1857,Z2606⟩,⟨⟨(R Z628 u69 69),Z3708,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1412,Z4143,Z1412,Z1412⟩,Z2016,Z2768⟩,⟨⟨Z854,Z3858,Z854,Z854⟩,Z1532,Z2283,Z2895⟩,⟨⟨Z1011,Z3954,Z1011,Z1011⟩,(R (R Z1687 u105 105) u113 113),Z2410,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3564,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u57 Z1225 57),Z4077,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1901 u69 69),(R u52 Z2656 52)⟩,⟨⟨(R u70 Z667 70),Z3746,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1440,Z4163,Z1440,Z1440⟩,Z2051,Z2793⟩,⟨⟨Z892,Z3880,Z892,Z892⟩,(R Z1583 u127 127),Z2333,Z3097⟩,⟨⟨(R u6 Z1063 6),(R Z3986 u27 27),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1724,Z2468,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3417,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,Z4008,Z1110,Z1110⟩,Z1775,(R u57 Z2499 57)⟩,⟨⟨(R u12 Z437 12),Z3618,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4100,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1947 70),Z2707⟩,⟨⟨(R u12 Z758 12),Z3794,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1493,(R Z2142 u58 58),(R u63 Z2820 63)⟩,⟨⟨Z950,Z3913,Z950,Z950⟩,Z1617,Z2358,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3483,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u71 Z1148 71),Z4044,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1830,(R Z2566 u58 58)⟩,⟨⟨Z580,Z3661,Z580,Z580⟩,⟨Z1390,Z4120,Z1390,Z1390⟩,Z1979,Z2754⟩,⟨⟨(R u1 Z806 1),Z3828,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,Z2261,(R u52 Z2860 52)⟩,⟨⟨Z989,Z3931,Z989,Z989⟩,Z1640,Z2380,Z3301⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3522,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1190,(R Z4063 u27 27),Z1190,Z1190⟩,Z1866,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z635 6),Z3715,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1422 u76 76),Z4148,(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2025,Z2776⟩,⟨⟨Z863,Z3862,Z863,Z863⟩,(R u63 Z1538 63),Z2294,(R Z2906 u116 116)⟩,⟨⟨Z1022,Z3964,Z1022,Z1022⟩,Z1699,(R (R Z2433 u107 107) u127 127),Z3318⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3570,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1270,Z4082,Z1270,Z1270⟩,(R u6 Z1909 6),(R u52 Z2660 52)⟩,⟨⟨(R u70 Z674 70),Z3759,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u61 61),Z2061,Z2800⟩,⟨⟨Z897,Z3884,Z897,Z897⟩,Z1587,Z2337,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u6 Z1071 6),Z3990,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1731,Z2472,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3436,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1120 7),Z4012,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1797 u107 107),(R u57 Z2506 57)⟩,⟨⟨Z454,Z3625,Z454,Z454⟩,⟨(R Z1321 u122 122),Z4106,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1952,Z2719⟩,⟨⟨Z775,Z3803,Z775,Z775⟩,Z1499,Z2158,Z2829⟩,⟨⟨(R u52 Z960 52),Z3917,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1622,Z2362,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3495,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1155 71),Z4049,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1840,(R (R Z2590 u113 113) u116 116)⟩,⟨⟨Z607,Z3675,Z607,Z607⟩,⟨(R u12 Z1394 12),Z4134,(R u12 Z1394 12),(R u12 Z1394 12)⟩,(R u71 Z1994 71),Z2758⟩,⟨⟨(R u65 Z821 65),Z3832,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1522,(R (R Z2271 u76 76) u107 107),Z2869⟩,⟨⟨(R Z999 u116 116),Z3935,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u1 Z1650 1),(R u63 Z2385 63),Z3305⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3534,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1200,(R Z4068 u27 27),Z1200,Z1200⟩,(R Z1876 u5 5),(R u52 Z2648 52)⟩,⟨⟨(R u6 Z644 6),Z3722,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1428,Z4153,Z1428,Z1428⟩,Z2038,Z2782⟩,⟨⟨Z875,Z3868,Z875,Z875⟩,Z1561,(R Z2301 u61 61),(R Z2910 u116 116)⟩,⟨⟨(R Z1030 u5 5),Z3972,(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1710,(R (R Z2456 u44 44) u64 64),Z3322⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3595,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1277,Z4086,Z1277,Z1277⟩,(R u6 Z1918 6),(R u52 Z2664 52)⟩,⟨⟨Z682,Z3764,Z682,Z682⟩,(R Z1475 u89 89),(R u57 Z2072 57),Z2804⟩,⟨⟨(R (R Z922 u3 3) u27 27),Z3899,(R (R Z922 u3 3) u27 27),(R (R Z922 u3 3) u27 27)⟩,Z1595,Z2342,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z1079,Z3994,Z1079,Z1079⟩,Z1742,Z2476,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474025 ok2474025)
