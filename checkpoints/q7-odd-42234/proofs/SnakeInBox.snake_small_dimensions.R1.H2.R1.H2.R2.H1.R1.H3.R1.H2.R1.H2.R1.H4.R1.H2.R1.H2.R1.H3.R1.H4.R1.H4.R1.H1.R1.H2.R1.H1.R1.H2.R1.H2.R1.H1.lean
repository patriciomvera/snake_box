import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2448882 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 136351656640566) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117023) (lf 139103322218715)) (node (node (lf 927837191354318982) (lf 3539273) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 139653681234026) (lf 1433647) (lf 1433647)) (lf 8412670172896167501956) (lf 1053967672365564066)) (node (node (lf 84628054252200188107194376) (lf 14630821978) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 100617327796375) (lf 6376005711) (lf 68726792429613)) (node (node (lf 14966579351) (lf 15033573472) (lf 14966579351) (lf 14966579351)) (lf 7010609527555859234970) (lf 122060287819926) (lf 136904768684216))) (node (node (node (lf 1122437) (lf 3277079) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678565896) (lf 119859653066816) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96718788228421268288241696) (lf 9298167940976811344028)) (node (node (lf 12013707411) (lf 3375457) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 128106595147973) (lf 1044961022799544484)) (node (node (lf 50031738740763) (lf 10200743943) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136281) (lf 53331750395977) (lf 9298226494919463764140)) (node (node (lf 123705863938201) (lf 102264782405656) (lf 123705863938201) (lf 123705863938201)) (lf 35738221977645) (lf 14564368537) (lf 1711438235534458972))) (node (node (node (lf 110512261243017) (lf 3506473) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831861283) (lf 139651399532616) (lf 58827831861283) (lf 58827831861283)) (lf 5033730115) (lf 17114587355)) (node (node (lf 83418980840616371454885892) (lf 3482023) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12148170915) (lf 50033081294923) (lf 66527500509225)) (node (node (lf 4093911069) (lf 14630838362) (lf 4093911069) (lf 4093911069)) (lf 106115288719513) (lf 1728707) (lf 16040730801)) (node (node (lf 15235113123) (lf 109962437656616) (lf 15235113123) (lf 15235113123)) (lf 106115557138605) (lf 136903761928345) (lf 140204578824383))) (node (node (node (lf 1679533) (lf 3391803) (lf 1679533) (lf 1679533)) (node (lf 3020251173) (lf 125359358771296) (lf 3020251173) (lf 3020251173)) (lf 46734412161093) (lf 123710025212113)) (node (node (lf 30238247673875) (lf 3383707) (lf 30238247673875) (lf 30238247673875)) (lf 103915996995749) (lf 6241787981) (lf 1630362445917274154)) (node (node (lf 2214846491) (lf 11275477032) (lf 2214846491) (lf 2214846491)) (lf 9150449853405433495704) (lf 990910679573217476) (lf 137454121795762)) (node (node (lf 125906229436579) (lf 123157382692916) (lf 125906229436579) (lf 125906229436579)) (lf 35738356211759) (lf 9224362949183415074970) (lf 70926889394241)))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 819750800968704134) (lf 109963645616186) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551866543) (lf 121510733455517)) (node (node (lf 401425) (lf 3342673) (lf 401425) (lf 401425)) (lf 4228243495) (lf 13490512067) (lf 1603340847951945796)) (node (node (lf 119309428007063) (lf 15301910628) (lf 119309428007063) (lf 119309428007063)) (lf 828762948696850582) (lf 14966989007) (lf 15906726093)) (node (node (lf 35736342749209) (lf 1187942) (lf 35736342749209) (lf 35736342749209)) (lf 9224218816401005428890) (lf 66526963769429) (lf 16980598971))) (node (node (node (lf 73735) (lf 3490073) (lf 73735) (lf 73735)) (node (lf 128104984289447) (lf 128655746220096) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421881) (lf 1826911)) (node (node (lf 12013756563) (lf 3514795) (lf 12013756563) (lf 12013756563)) (lf 106114751783085) (lf 128107668906183) (lf 7449927751)) (node (node (lf 120407194837147) (lf 12080021511) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 123709085573321) (lf 17114718443)) (node (node (lf 8265006124671624773776) (lf 119856968712216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311901) (lf 16711885001) (lf 1711436585126035516))) (node (node (node (lf 237585) (lf 3457325) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 14227914836) (lf 129204361732267) (lf 129204361732267)) (lf 15235326147) (lf 17114587343)) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (lf 12282388627) (lf 58829979639883) (lf 136904835899593)) (node (node (lf 10805813403) (lf 15301927012) (lf 10805813403) (lf 10805813403)) (lf 136901614297241) (lf 1744981) (lf 130857723298000)) (node (node (lf 55528088969251) (lf 125355600674856) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472861) (lf 1558297154291458074) (lf 140204511707326))) (node (node (node (lf 647185) (lf 3350935) (lf 647185) (lf 647185)) (node (lf 7315234853) (lf 138553498501216) (lf 7315234853) (lf 7315234853)) (lf 97926090784102505085681668) (lf 123709890961569)) (node (node (lf 100615985504407) (lf 10201636888) (lf 100615985504407) (lf 100615985504407)) (lf 6936804533563976614036) (lf 13758980293) (lf 9224444023324234498218)) (node (node (lf 4228112411) (lf 12215001142) (lf 4228112411) (lf 4228112411)) (lf 1414164371881812010) (lf 990910679573102740) (lf 1040487)) (node (node (lf 125906229502117) (lf 136351522422836) (lf 125906229502117) (lf 125906229502117)) (lf 34638576148511) (lf 68725987057755) (lf 3195139)))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 125356808634426) (lf 26940786647049) (lf 26940786647049)) (lf 7084410014100092207262) (lf 139103322218709)) (node (node (lf 1450129) (lf 3473749) (lf 1450129) (lf 1450129)) (lf 16040468655) (lf 1646665) (lf 13134568226422339960868)) (node (node (lf 6789122479188201341064) (lf 15704563818) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558581) (lf 16040714443) (lf 139104127639725)) (node (node (lf 53328528777241) (lf 16644186232) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026797) (lf 66526426865689) (lf 16846250203))) (node (node (node (lf 1122439) (lf 3277083) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 116561655005256) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171377) (lf 15101321435)) (node (node (lf 29138736029715) (lf 3457381) (lf 29138736029715) (lf 29138736029715)) (lf 12953460911) (lf 128107668906181) (lf 57731273498697)) (node (node (lf 120409073901723) (lf 12483354682) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023593) (lf 15101206733) (lf 17114718383)) (node (node (lf 1306066984232058915) (lf 128653061865496) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115557187757) (lf 136904298930389) (lf 139104127525053))) (node (node (node (lf 1286289) (lf 3375413) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 139652204838996) (lf 102816082649251) (lf 102816082649251)) (lf 15235375299) (lf 70925010329681)) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 129207314784459) (lf 16712016041)) (node (node (lf 10805813397) (lf 16643981319) (lf 10805813397) (lf 10805813397)) (lf 136901614280873) (lf 1531274456747122708) (lf 130857454665904)) (node (node (lf 55528357437477) (lf 138549740404776) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401632412) (lf 138003676373211) (lf 70927023841401))) (node (node (node (lf 1433745) (lf 3522881) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 136354743648356) (lf 12684992683) (lf 12684992683)) (lf 117111747322053) (lf 1013431976714698912)) (node (node (lf 12282224791) (lf 12214255621) (lf 12282224791) (lf 12282224791)) (lf 846776247694688404) (lf 14832771277) (lf 9224444022773874507946)) (node (node (lf 10805829787) (lf 12886089792) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 14967054487) (lf 8658034777)) (node (node (lf 8412526040113556504708) (lf 105565330604086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405495) (lf 68725987057749) (lf 3416479)))) (node (node (node (node (lf 73733) (lf 3277077) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582308) (lf 138550948364346) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371810785588483047582) (lf 139103053717709)) (node (node (lf 1812111379) (lf 3391835) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 57729796874249) (lf 130307766132933)) (node (node (lf 7969822190145161576584) (lf 17046683653) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558569) (lf 8781650092566125297862) (lf 16980484301)) (node (node (lf 123705863954589) (lf 17046839422) (lf 123705863954589) (lf 123705863954589)) (lf 33539064504349) (lf 66526426767385) (lf 2072701))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 13422608456) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 869299194305052832) (lf 15101321375)) (node (node (lf 46731190542357) (lf 3391851) (lf 46731190542357) (lf 46731190542357)) (lf 12953460905) (lf 8560262138234951729288) (lf 57731273269289)) (node (node (lf 981886983952629915) (lf 13422878792) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107974313) (lf 14698586323) (lf 16040960233)) (node (node (lf 15235063971) (lf 98967321215016) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 136903762026649) (lf 1139548160517701820))) (node (node (node (lf 1417349) (lf 3506485) (lf 1417349) (lf 1417349)) (node (lf 1053937981860438178) (lf 128657491050586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 106389051217826615441096736)) (node (node (lf 7822230218758660702340) (lf 3441021) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387139475112755220) (lf 981897982156300482) (lf 1925227)) (node (node (lf 14832345237) (lf 17046757502) (lf 14832345237) (lf 14832345237)) (lf 136902151184537) (lf 121510599237829) (lf 2056371)) (node (node (lf 99517145063587) (lf 105565196386356) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244535) (lf 9224371956933029675210) (lf 70927023808577))) (node (node (node (lf 1695879) (lf 3408201) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 16643981414) (lf 12684992677) (lf 12684992677)) (lf 7822338331541218279556) (lf 15369789635)) (node (node (lf 84628054144109948558278664) (lf 12885991488) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105015777091763) (lf 15906611405) (lf 59930565189677)) (node (node (lf 10671579287) (lf 14228267092) (lf 10671579287) (lf 10671579287)) (lf 105015911276715) (lf 14966907031) (lf 16712007864)) (node (node (lf 56628003282983) (lf 123157516910646) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372719) (lf 68725718556749) (lf 3547567))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 138550679928886) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 123709890977949)) (node (node (lf 1187857) (lf 3162443) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 138555109113976) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 1876069)) (node (node (lf 101715094462613) (lf 15033171973) (lf 101715094462613) (lf 101715094462613)) (lf 105015642742935) (lf 6375989319) (lf 13429720636300764741676)) (node (node (lf 14966841503) (lf 15301640209) (lf 14966841503) (lf 14966841503)) (lf 9224227824150620029098) (lf 122059885166742) (lf 17114833147))) (node (node (node (lf 1220741) (lf 3408153) (lf 1220741) (lf 1220741)) (node (lf 101716168335525) (lf 123158187999296) (lf 101716168335525) (lf 101716168335525)) (lf 96718788228421268288176160) (lf 9298167940976811278492)) (node (node (lf 14161191059) (lf 3408225) (lf 14161191059) (lf 14161191059)) (lf 35737416622121) (lf 110514274869385) (lf 1062975421309026468)) (node (node (lf 50031738707987) (lf 10201653272) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542185) (lf 12396576851988690042896) (lf 1957999)) (node (node (lf 123708011454617) (lf 105563317338136) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977629) (lf 15101272265) (lf 1711438235534458940))) (node (node (node (lf 6198790635083801870468) (lf 3522857) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994520702001000833058) (lf 119860995244116) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1450199766641705027) (lf 14967070879)) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 50032947060803) (lf 16712016101)) (node (node (lf 6241394717) (lf 15033171975) (lf 6241394717) (lf 6241394717)) (lf 136902151184567) (lf 1728659) (lf 15906709713)) (node (node (lf 8338730055520019054755) (lf 116559507521576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557138589) (lf 9150593986187708924056) (lf 140204578693311))) (node (node (node (lf 918828892453732484) (lf 3440955) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234859) (lf 15033221216) (lf 7315234859) (lf 7315234859)) (lf 55530505183301) (lf 123710025179345)) (node (node (lf 10256632915856606773254) (lf 1106053) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 103915996995733) (lf 7315529805) (lf 1630363545428901930)) (node (node (lf 2214846487) (lf 12080021521) (lf 2214846487) (lf 2214846487)) (lf 9150449853405299277976) (lf 990910679573217428) (lf 1040505)) (node (node (lf 99517413531813) (lf 125356405981236) (lf 99517413531813) (lf 99517413531813)) (lf 35738356211743) (lf 9224371956382669815962) (lf 70926620958785)))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 116560715481146) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200551866527) (lf 139103053766861)) (node (node (lf 663569) (lf 3375445) (lf 663569) (lf 663569)) (lf 11879702699) (lf 13893181639) (lf 1603340847951945764)) (node (node (lf 88520954912905) (lf 835589) (lf 88520954912905) (lf 88520954912905)) (lf 855785096552431766) (lf 16040730831) (lf 15906726061)) (node (node (lf 53328528793625) (lf 15704342545) (lf 53328528793625) (lf 53328528793625)) (lf 9224227823600260169882) (lf 53332287332377) (lf 17114816747))) (node (node (node (lf 188423) (lf 3522841) (lf 188423) (lf 188423)) (node (lf 128105521160359) (lf 136352327729216) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421873) (lf 53332690034767)) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702701) (lf 119311039013061) (lf 7449927719)) (node (node (lf 120409073885339) (lf 12080701492) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 14027448521) (lf 16040943823)) (node (node (lf 8265006124671624741008) (lf 123155503644696) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570810925) (lf 14564270233) (lf 14020102025498287898684))) (node (node (node (lf 368657) (lf 3178801) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 128657088397396) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 17114587295)) (node (node (lf 117110136283283) (lf 3506553) (lf 117110136283283) (lf 117110136283283)) (lf 12550824099) (lf 58829979607107) (lf 136904835899561)) (node (node (lf 10537361557) (lf 835591) (lf 10537361557) (lf 10537361557)) (lf 106115288703145) (lf 51133264076869) (lf 130857723297968)) (node (node (lf 29140078338083) (lf 11275124776) (lf 29140078338083) (lf 29140078338083)) (lf 139100905971885) (lf 1558296054712582170) (lf 140204511576254))) (node (node (node (lf 385055) (lf 3408193) (lf 385055) (lf 385055)) (node (lf 90673421238059478307651620) (lf 139653010145376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 117111478853827) (lf 123709622460577)) (node (node (lf 10671562903) (lf 11275378728) (lf 10671562903) (lf 10671562903)) (lf 846777897163571364) (lf 14832738507) (lf 8781713157805590528170)) (node (node (lf 4228112407) (lf 12482723857) (lf 4228112407) (lf 4228112407)) (lf 1414164371881811994) (lf 14967054547) (lf 1040439)) (node (node (lf 6641602578041397330052) (lf 138550545711156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705591) (lf 53332555816989) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 3260687) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 12483084346) (lf 57727649128485) (lf 57727649128485)) (lf 9371810785588751548590) (lf 123709890928797)) (node (node (lf 1712273) (lf 3490133) (lf 1712273) (lf 1712273)) (lf 11745452199) (lf 57729796874309) (lf 128108474425541)) (node (node (lf 7969714099905612644488) (lf 16643981317) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813353) (lf 14966972615) (lf 16980484325)) (node (node (lf 53330676293661) (lf 16912449553) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 66526963769417) (lf 16846250171))) (node (node (node (lf 1237127) (lf 3522845) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 119860189937736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7121298999747529801888) (lf 140202833862875)) (node (node (lf 46730922074131) (lf 3506533) (lf 46730922074131) (lf 46730922074131)) (lf 106114751766697) (lf 8560262142083443769540) (lf 57731273498665)) (node (node (lf 120409073868947) (lf 12885426183) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023577) (lf 15101206729) (lf 140203773485263)) (node (node (lf 11208532131) (lf 136349643374616) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 123709622493337) (lf 139105000063196))) (node (node (node (lf 1417361) (lf 3391797) (lf 1417361) (lf 1417361)) (node (lf 129205167055019) (lf 123159932829786) (lf 129205167055019) (lf 129205167055019)) (lf 8338874188302428700867) (lf 70925010329633)) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (lf 31339638464533) (lf 120410416439491) (lf 15638012073)) (node (node (lf 12684894365) (lf 16644104312) (lf 12684894365) (lf 12684894365)) (lf 136901614280857) (lf 1531272257522401300) (lf 129757943038128)) (node (node (lf 55528894308389) (lf 139649252048936) (lf 55528894308389) (lf 55528894308389)) (lf 9298010295745849426076) (lf 122610379350171) (lf 70927023841377))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 138553766936676) (lf 15906218155) (lf 15906218155)) (lf 125907840344261) (lf 1013431976446263456)) (node (node (lf 6715326495144419672198) (lf 12214902838) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846777897163456660) (lf 15906513101) (lf 1941613)) (node (node (lf 10805829783) (lf 13422362641) (lf 10805829783) (lf 10805829783)) (lf 138001528627387) (lf 14564253847) (lf 13872528070709319761976)) (node (node (lf 8412526040113757855876) (lf 109963377180726) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405487) (lf 53332555767837) (lf 3449251)))) (node (node (node (node (lf 172037) (lf 3162391) (lf 172037) (lf 172037)) (node (lf 89464347790445215167578120) (lf 139650460008506) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9371806279240076607646) (lf 139103053717661)) (node (node (lf 1812127763) (lf 3440987) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 99135754527523827993837576) (lf 128108474179749)) (node (node (lf 7969822190145161560200) (lf 17046741118) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558553) (lf 1712209) (lf 16980484269)) (node (node (lf 106113677910169) (lf 92369177608216) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860085) (lf 15101272277) (lf 70926889492573))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 128656283091016) (lf 1400875) (lf 1400875)) (lf 869299194036617376) (lf 140202833862863)) (node (node (lf 46732801155093) (lf 3457387) (lf 46732801155093) (lf 46732801155093)) (lf 7084346957107568115856) (lf 8560262142083443769480) (lf 66527500738633)) (node (node (lf 981886983952621714) (lf 14227767303) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107974297) (lf 14295916739) (lf 16040960209)) (node (node (lf 11476983971) (lf 100066832859176) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 136904298930377) (lf 139104060407996))) (node (node (node (lf 1679493) (lf 3522869) (lf 1679493) (lf 1679493)) (node (lf 1053944579064430763) (lf 136354072559706) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412128323) (lf 106390194929471084095537184)) (node (node (lf 7822230220957683957892) (lf 3473789) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387141674136010772) (lf 1053955576194228418) (lf 59930564976683)) (node (node (lf 14832607389) (lf 10200743953) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 121510599237781) (lf 1859795)) (node (node (lf 125905424130211) (lf 109963242962996) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244527) (lf 8191345281055680184474) (lf 70927023611969))) (node (node (node (lf 1433759) (lf 3424585) (lf 1433759) (lf 1433759)) (node (lf 15906218149) (lf 16912449638) (lf 15906218149) (lf 15906218149)) (lf 8412634141899923931268) (lf 15369789603)) (node (node (lf 84628054252200188107210772) (lf 13422862408) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107957911) (lf 8707854109071898132676) (lf 68726792478797)) (node (node (lf 12819095707) (lf 14630469649) (lf 12819095707) (lf 12819095707)) (lf 105015911276699) (lf 122060287918278) (lf 16711876792)) (node (node (lf 56628540153895) (lf 125356540198966) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372703) (lf 68725718556701) (lf 3383707))))) (node (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 139650191573046) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 121510733455565)) (node (node (lf 139273) (lf 3178833) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 139654620758136) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 59930430971973)) (node (node (lf 119307280507029) (lf 15033475168) (lf 119307280507029) (lf 119307280507029)) (lf 855785096552530086) (lf 14027448523) (lf 15906726117)) (node (node (lf 8191210140627843104918) (lf 15302008932) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9224227824150620029082) (lf 1777753) (lf 16980599019))) (node (node (node (lf 1351813) (lf 3424537) (lf 1351813) (lf 1351813)) (node (lf 92919941079177) (lf 125357211287616) (lf 92919941079177) (lf 92919941079177)) (lf 96718788228421268019740704) (lf 9298154428528259072156)) (node (node (lf 10403111059) (lf 3440993) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 119311039013063) (lf 1062977070777794724)) (node (node (lf 10404224882845128286226) (lf 11274616839) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953542169) (lf 12396644407632502292496) (lf 61030076833871)) (node (node (lf 7084274890716363292816) (lf 109961363914776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311925) (lf 16711950553) (lf 1711438235534327868))) (node (node (node (lf 7379382255801213173892) (lf 3162411) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 123159530176596) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 140202699612367)) (node (node (lf 99516071190675) (lf 3408249) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 58829979623499) (lf 15638241481)) (node (node (lf 6241361941) (lf 15033491552) (lf 6241361941) (lf 6241361941)) (lf 101717107875993) (lf 14698569923) (lf 15906709681)) (node (node (lf 1351717) (lf 119858042454056) (lf 1351717) (lf 1351717)) (lf 139101174472885) (lf 1794139) (lf 140203773386943))) (node (node (node (lf 253969) (lf 3522875) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 128657893703776) (lf 3288703013) (lf 3288703013)) (lf 55531042054213) (lf 123710025113761)) (node (node (lf 100615582834835) (lf 1187845) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447573) (lf 7315628109) (lf 129207851638955)) (node (node (lf 6375612447) (lf 12080783412) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 972894631594852500) (lf 991335)) (node (node (lf 125905692598437) (lf 12080431156) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956087) (lf 1810525) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 119859250413626) (lf 1384489) (lf 1384489)) (lf 140200551833775) (lf 139103053766813)) (node (node (lf 1187977) (lf 3391829) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 13893165251) (lf 1603338648727093284)) (node (node (lf 119307817394325) (lf 1089638) (lf 119307817394325) (lf 119307817394325)) (lf 855784546461073558) (lf 13893198023) (lf 139104127639781)) (node (node (lf 53330676293663) (lf 15704662122) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 66526426865737) (lf 17114816731))) (node (node (node (lf 319495) (lf 3162395) (lf 319495) (lf 319495)) (node (lf 101716705222821) (lf 138551351017536) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389089) (lf 69825498701915)) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 128107132035269) (lf 1908841)) (node (node (lf 102815008776339) (lf 12214255623) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 15101206735) (lf 16040943791)) (node (node (lf 1335331) (lf 125354526933016) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 16711884953) (lf 139105067180221))) (node (node (node (lf 630801) (lf 3211569) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 136353669906516) (lf 129204227498147) (lf 129204227498147)) (lf 15235342531) (lf 9371954918371161129118)) (node (node (lf 99516339658901) (lf 3539321) (lf 99516339658901) (lf 99516339658901)) (lf 12550824083) (lf 12175328513094859710530) (lf 128108474212521)) (node (node (lf 12684861595) (lf 1106022) (lf 12684861595) (lf 12684861595)) (lf 136902151184565) (lf 48933972254741) (lf 1071986469257216176)) (node (node (lf 55528894275619) (lf 128654135607336) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 122610379350227) (lf 140203706269886))) (node (node (node (lf 9961593105864873607174) (lf 3440961) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 15301656676) (lf 11879686315) (lf 11879686315)) (lf 125907571876035) (lf 1013431976714764496)) (node (node (lf 12282175639) (lf 12080021509) (lf 12282175639) (lf 12282175639)) (lf 846777897163571348) (lf 15906480331) (lf 9224444023324234301610)) (node (node (lf 6375596055) (lf 12483436602) (lf 6375596055) (lf 6375596055)) (lf 1414163272302936090) (lf 14564352151) (lf 843831)) (node (node (lf 8412490009117514285188) (lf 139650057355316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705567) (lf 68725718605909) (lf 3227907)))) (node (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 128655343566906) (lf 57727649128457) (lf 57727649128457)) (lf 9371810785588751548574) (lf 139103322218701)) (node (node (lf 1204243) (lf 3539285) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 44535120437257) (lf 130307497681093)) (node (node (lf 7969822190145161576596) (lf 16644087928) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813337) (lf 16040714439) (lf 15906676941)) (node (node (lf 53330676293657) (lf 16912621692) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311931) (lf 53332287234073) (lf 16846119099))) (node (node (node (lf 1368199) (lf 3359011) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 123158724870216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 869299194305118384) (lf 15101321423)) (node (node (lf 46732801122323) (lf 3539301) (lf 46732801122323) (lf 46732801122323)) (lf 11879686313) (lf 7969930299079227113608) (lf 66527500755017)) (node (node (lf 837756402579759250) (lf 12886007872) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 8265082710607389065360) (lf 140203773485231)) (node (node (lf 11476967587) (lf 138548666662936) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 136903762026697) (lf 139105000063164))) (node (node (node (lf 1679505) (lf 3424565) (lf 1679505) (lf 1679505)) (node (lf 129205167022243) (lf 125358956118106) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 53332555735073)) (node (node (lf 6641530511650192507012) (lf 3391869) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674337476644) (lf 129207314800843) (lf 136904835670185)) (node (node (lf 14832378013) (lf 16912539772) (lf 14832378013) (lf 14832378013)) (lf 106115288604825) (lf 1531274456545656852) (lf 2056419)) (node (node (lf 55528894341157) (lf 100067638165556) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808193998979228) (lf 122610245001371) (lf 70927023841345))) (node (node (node (lf 1302663) (lf 3457347) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 139653278580836) (lf 11879686309) (lf 11879686309)) (lf 125908377215173) (lf 1013430876934635680)) (node (node (lf 1253401) (lf 12483338298) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 14832738501) (lf 68726792478821)) (node (node (lf 12819112095) (lf 13422960712) (lf 12819112095) (lf 12819112095)) (lf 103916399648923) (lf 14967005335) (lf 136904835801273)) (node (node (lf 1368103) (lf 116560447045686) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 68725987057741) (lf 3482023)))) (node (node (node (node (lf 303109) (lf 3211543) (lf 303109) (lf 303109)) (node (lf 89464347826474012186542088) (lf 109964048269376) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1581121) (lf 9298167940976811344076)) (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 99135754527527676485877768) (lf 1062977070778040516)) (node (node (lf 1269787) (lf 1187847) (lf 1269787) (lf 1269787)) (lf 66524816023607) (lf 53331750412365) (lf 139104127590605)) (node (node (lf 123705863954585) (lf 98966247473176) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860077) (lf 14564368585) (lf 70926889492541))) (node (node (node (lf 79790579942186610048679940) (lf 3408169) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831877675) (lf 136352864600136) (lf 58827831877675) (lf 58827831877675)) (lf 869298094524989600) (lf 140202833862815)) (node (node (lf 46732801187861) (lf 3342701) (lf 46732801187861) (lf 46732801187861)) (lf 12282405043) (lf 8560262142083443753096) (lf 66527500738601)) (node (node (lf 2214830107) (lf 14228185172) (lf 2214830107) (lf 2214830107)) (lf 136901614297269) (lf 14295916691) (lf 16040927441)) (node (node (lf 12013854883) (lf 102265856147496) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 123709622395033) (lf 2089087))) (node (node (node (lf 1417373) (lf 3424567) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 138553095848026) (lf 1417261) (lf 1417261)) (lf 55530505150531) (lf 106390194929471083827036192)) (node (node (lf 7822230220957885309060) (lf 3506557) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464596172608667668) (lf 5167996997) (lf 1630363545496281162)) (node (node (lf 8117414157133615939732) (lf 10201735192) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084382990303170461848) (lf 119311307415701) (lf 1859763)) (node (node (lf 99517413499043) (lf 116560312827956) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244511) (lf 9224371956933029675162) (lf 70926889590881))) (node (node (node (lf 1695903) (lf 3457353) (lf 1695903) (lf 1695903)) (node (lf 15906349229) (lf 17046683750) (lf 15906349229) (lf 15906349229)) (lf 8412670170696942895236) (lf 15772442819)) (node (node (lf 84628054252196339615170568) (lf 14228168788) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015777091735) (lf 1695823) (lf 68726792478765)) (node (node (lf 14966579355) (lf 14630920282) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 122060287918230) (lf 136904768684216)) (node (node (lf 56628003266595) (lf 12214648886) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117047) (lf 123709890978005) (lf 3178761))))) (node (node (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 783718705347707014) (lf 105565599039546) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200551866551) (lf 139103053766869)) (node (node (lf 270353) (lf 3211601) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 139654889193596) (lf 4228243499) (lf 4228243499)) (lf 56630151028807) (lf 57731139018789)) (node (node (lf 101715631349911) (lf 15301640197) (lf 101715631349911) (lf 101715631349911)) (lf 855785096552530070) (lf 14027448519) (lf 16980484331)) (node (node (lf 1318945) (lf 835601) (lf 1318945) (lf 1318945)) (lf 9224227824150619963546) (lf 53332287332425) (lf 16980599003))) (node (node (node (lf 1613957) (lf 3473689) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 12885737536) (lf 128104447402149) (lf 128104447402149)) (lf 96718788228420168508112928) (lf 9298167940976408625308)) (node (node (lf 12013723795) (lf 3490145) (lf 12013723795) (lf 12013723795)) (lf 11215841098488869093392) (lf 128107132035271) (lf 7449944167)) (node (node (lf 10404368998033204142098) (lf 11275395112) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023605) (lf 14027448525) (lf 61030076833839)) (node (node (lf 8264866511433774596240) (lf 116558433779736) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311917) (lf 15101272217) (lf 14020102025498287898684))) (node (node (node (lf 7379454313395251101828) (lf 3309867) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 125358553464916) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 140202699612319)) (node (node (lf 117108257235091) (lf 3424633) (lf 117108257235091) (lf 117108257235091)) (lf 12282388643) (lf 50033081278531) (lf 15638241449)) (node (node (lf 85837127663781805736280084) (lf 15301640199) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297257) (lf 14698569875) (lf 15638077617)) (node (node (lf 29139809902627) (lf 123156577386536) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472877) (lf 1558297154291458122) (lf 140204511707358))) (node (node (node (lf 385041) (lf 3211583) (lf 385041) (lf 385041)) (node (lf 4094009381) (lf 136354475212896) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 123709890961617)) (node (node (lf 10268893331) (lf 1187973) (lf 10268893331) (lf 10268893331)) (lf 103915996881045) (lf 14027432139) (lf 9224444023324234498250)) (node (node (lf 2080595991) (lf 12214255633) (lf 2080595991) (lf 2080595991)) (lf 34638576050203) (lf 990909030104334484) (lf 991287)) (node (node (lf 125906229469349) (lf 128654940913716) (lf 125906229469349) (lf 125906229469349)) (lf 34638576148527) (lf 53332555817045) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 123157785346106) (lf 26940786663461) (lf 26940786663461)) (lf 140200551833759) (lf 123709890928845)) (node (node (lf 1319057) (lf 3424597) (lf 1319057) (lf 1319057)) (lf 12819243183) (lf 927851487757353094) (lf 1603340847750348836)) (node (node (lf 119307280490633) (lf 15704342533) (lf 119307280490633) (lf 119307280490633)) (lf 1515577) (lf 14966972619) (lf 139104127639757)) (node (node (lf 35736342732825) (lf 16643981329) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 48933972287513) (lf 17114816699))) (node (node (node (lf 581639) (lf 3244315) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 139650862661696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691323553) (lf 53332690034719)) (node (node (lf 15944596496403) (lf 3424613) (lf 15944596496403) (lf 15944596496403)) (lf 11879702697) (lf 114912455598217) (lf 66527500755045)) (node (node (lf 120407194820755) (lf 12214919222) (lf 120407194820755) (lf 120407194820755)) (lf 35737953443865) (lf 14027432137) (lf 17114718415)) (node (node (lf 2885984291) (lf 10201382936) (lf 2885984291) (lf 2885984291)) (lf 106115557187765) (lf 123709622493385) (lf 139105067049149))) (node (node (node (lf 9887797121271134814212) (lf 3309873) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 138552693194836) (lf 129205167038635) (lf 129205167038635)) (lf 14161633475) (lf 1843297)) (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (lf 6863008549520194945170) (lf 120410416455883) (lf 16712016073)) (node (node (lf 14832345243) (lf 15704342535) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 1531274456747122756) (lf 130857723101360)) (node (node (lf 29140078370853) (lf 136350717116456) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 122610379350219) (lf 1148555359906676926))) (node (node (node (lf 1302673) (lf 3506497) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 128658162139236) (lf 11611234469) (lf 11611234469)) (lf 125908377182403) (lf 1013431976714764448)) (node (node (lf 12282159251) (lf 12080685108) (lf 12282159251) (lf 12282159251)) (lf 828761849185206420) (lf 14027432133) (lf 9224435015574619766954)) (node (node (lf 6375858207) (lf 12885426193) (lf 6375858207) (lf 6375858207)) (lf 105016045559987) (lf 14967054535) (lf 2039929)) (node (node (lf 8412526037914533249156) (lf 102266795671606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 96114251527134608588390430) (lf 51133398294557) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 3227925) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89462576903014139050622984) (lf 136351925076026) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371810785588751483038) (lf 139103322218653)) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 57729259970569) (lf 125909316706469)) (node (node (lf 7969822186296669536392) (lf 16912523388) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136309) (lf 16040845519) (lf 15906676909)) (node (node (lf 106113677910173) (lf 17046683665) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504365) (lf 66526963769369) (lf 9372081034554964132026))) (node (node (node (lf 1630343) (lf 3424547) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 125357748158536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 869299194305118368) (lf 17114603743)) (node (node (lf 29139004497941) (lf 3359083) (lf 29139004497941) (lf 29139004497941)) (lf 12953460909) (lf 8560226109437932765320) (lf 66527500754985)) (node (node (lf 981871590655615122) (lf 13422362631) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719541) (lf 1745107) (lf 1144045712696787118)) (node (node (lf 12013838499) (lf 139648178307096) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 119311307448473) (lf 139104999932092))) (node (node (node (lf 1286277) (lf 3473717) (lf 1286277) (lf 1286277)) (node (lf 837765199746654370) (lf 14630568026) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734143692867) (lf 106390194929471084095537232)) (node (node (lf 7822122132367603810436) (lf 3416479) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387141674337476628) (lf 129207314768067) (lf 1117020815994978472)) (node (node (lf 12684861589) (lf 17046683655) (lf 12684861589) (lf 12684861589)) (lf 136902151184553) (lf 12544200349672429617172) (lf 2056403)) (node (node (lf 88255274378863047984037892) (lf 102266661453876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 138003676356763) (lf 70927023808609))) (node (node (node (lf 1433735) (lf 3227973) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 15704342630) (lf 12685025453) (lf 12685025453)) (lf 125908377247941) (lf 15772459235)) (node (node (lf 84626873552489231146975240) (lf 12885426181) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11437260579666835849238) (lf 15906480325) (lf 59930565189709)) (node (node (lf 14966595743) (lf 14227767313) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 14161600663) (lf 16712007896)) (node (node (lf 56627600613411) (lf 119858981978166) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117051) (lf 68725987057693) (lf 3514795)))) (node (node (node (node (lf 565253) (lf 3227927) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582280) (lf 116561118134336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96718788228421268288241712) (lf 8265136760400524181660)) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 99135754527527676485861384) (lf 1062977070778040484)) (node (node (lf 50031738724379) (lf 1187975) (lf 50031738724379) (lf 50031738724379)) (lf 31339772715033) (lf 53331750412361) (lf 139104127590573)) (node (node (lf 123708011454623) (lf 100065759117336) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860061) (lf 16711885013) (lf 68726792364093))) (node (node (node (lf 79791760605864921497911300) (lf 3424553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 138551887888456) (lf 58827831894059) (lf 58827831894059)) (lf 1597507) (lf 14967070927)) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550840499) (lf 1663051) (lf 57731139051561)) (node (node (lf 1946378261) (lf 14630469639) (lf 1946378261) (lf 1946378261)) (lf 106115288719529) (lf 1794259) (lf 16040927409)) (node (node (lf 15235080355) (lf 105564391079976) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 136904298930329) (lf 140204578824415))) (node (node (node (lf 1679517) (lf 3359035) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 139652607492186) (lf 3288703019) (lf 3288703019)) (lf 55531042021443) (lf 106390194929469984315408416)) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (lf 103916265447603) (lf 5436448837) (lf 1630363545496281130)) (node (node (lf 1302559) (lf 11274616849) (lf 1302559) (lf 1302559)) (lf 9150449853405433594024) (lf 121510330671253) (lf 1728691)) (node (node (lf 125905692565667) (lf 119858847760436) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956091) (lf 9224371956933029609626) (lf 70926889590849))) (node (node (node (lf 1695919) (lf 3490121) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 136355146301546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172895966150788) (lf 15772442787)) (node (node (lf 84628054252200188107210760) (lf 14630469637) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015642841239) (lf 5436465223) (lf 68726792429645)) (node (node (lf 12819095703) (lf 15033171985) (lf 12819095703) (lf 12819095703)) (lf 102816351084699) (lf 118761350283414) (lf 136904768684216)) (node (node (lf 96218610196643) (lf 128655075131446) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117039) (lf 123709890977997) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p2448882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x263419a8c1d0b362604610838d078a0eec60d897112da02b40ca87e305de1dcc15e88c712d21fcc1ec886d084130861758c1f857a2fea60dc38d078a306c4b84c1d81ea1af40e98965039207440e2897918320e341e289710dee307460ac91f11ce02b460a82ef087e0b0416180168def1bdc2338688983b1af42c28c1b1302168c4ba84650aa5306e19a81950fc61dcc46388cb0fe61fdc4368829084e08440804c1980a2239c17582f30586035a60bc68712c222b4446898d0b0a303c2d4859f12ea25e435f86890de61bd44ca8c110bca153a60ac91d11ca020c05980b91549304e0df820697eb024404785f70f421ea43f08bf49823024c048807300e21ecc3a787830e6d1a1e3438988981f16a42cf897508ca25e2606c76b13312fce049809117e523460c780b701f51fa646887e89007200c036426784ce09942134c0586a208e2343c88d012602443438c050de61d4c605c6d1180d302605b82d68d0f07142c28091011a1ab435786b10d0e08e44c8897506a216d42e0896512f2257405d8552980b22b43448c0512ea11944bc859f180f1d944c84c058eca16a44c84c039002013a600c7a517ff23643f9885505ad2ff61fb843897f71d9c4b44bf9817615425fbc6bb08ca1a22554c7e715512fd61c6843d12e12fce3798752977f02445df4bf18ec626625f7c3fd08752fb63b2898897d702ec16b4be988ca2f9e3448b050a9d2f9611e82410b92171c08f8123099613145524be183a62f845f1caf50d152f8605d81d306520b62441c8cf11052f7e22384e908fd2f7629c85dc966f2f6c5868719166d2f6e3db87b50c362dca5ecc0a701e52c361e48b0c89e713cc277869c97af14fc29b862497ab0cfc1824bd38c2a1c743d94bd18f8e1f2c2008ac0979f13e403186170e412f3627a8478979716945304bc98b52169451a4bc789ea11fa5e2c08f012626042d2867297872f0c3978081124e25342d486b912712f0e4b085a912ea1ae44c44bc1806600dc2c14bbf80a6015404987210ea52ef652086bf14e92eee47d86b912192ee65dc871b0e322aac03183c90f6d2ee63d987b5078e2aaa5dbc329007604025dac59f14a12ece5d88a390d7e272a5d8c6b10d6627025d7c53f0bc617642c180a50c1a04d2252c57d094a160a555c60d15552eb61ff87310f992eae397852b0ea12ea61fe8ba78f061f2a2dec5bd0ce52e961e282ec964b16845924aa182aa13e45504ba388da1a825d0c201061121f6460887c973f122c2c04b9d921e1bd44834b9b84f2018a5ccc3530ef12e5e0fa8308972b16b43be4b938e521f1a5c8c6cf0ef92e3e45887f510ae0b625c6c3530ef51c461e683cb0e212cce1a58b329677007c00d8b3a97170afc1d782ea966b0d2c59a4b8987360daa5afc53f16bd2e1e44688d711452e16222848e97070cf43be4b818e2a018a5bfc3c50f6d210e3fc8842907f232441f4b7d868e2dee368877c96f32dc43d24b77960e2b3a5bac4750d392dce38c8aa0963b0ff458e4b71952621525b7ca93111d2d2e1f88b4a969f0b142038b4e96db2d6441e4b6b87362bb25b4c85310452c3e3e48b0f0f952d9e14c808096cb0cf43bd4b6390a621aa5b0c34d0ef5214e46b885296bf18c42be4b5d8da21de25adc87916b3235c4564b57915220a25aac6cf0eed2d4e3f988c6905b233c4164b518a7e19042ee4b4f8f1e0e125a6c7570af92d2e1628306969318ec5a3c783156d2d1623b806296870af419e830696830e543d24b3f8e3e018a59ec3570ef12cee2f8855696730cfc1854b378c321eca59ac2b908652cce15c843a96632314597c8d711a92cb62cf877c9657167c3bd44a78b4a18dc339857d0b0215042838777094e123a594c59f0eed2c9e2cf8b258a6e15fa591c5a90eed2c863c385dc963f1b4457c4b1d857a0cdc1834b1b867e0ff41854b198a6e166c31b857c962f190c2c14b15857210f2589c5390bfa1772588c7f910b52bae1ab8aea961f192c3988080961b0f1c0314b0b857a0ce41844b098fee224a583c553160b22c4460889096070b64580c89315ff22a442c4afd90f22bee46b888c95f30d443be4af78d1a2bd6558885695e716943bb4af18eba0baa577c6410b052bb62f487a495d70ae411b4ae985920b1c00b4ae786861de2572c6c30ef1217e3fd885e95c71c4c3da4ae186861dea56fc475097921fe3fb887e95bb1c343c287b495b70d343bc4ad9881e10340404ad78a6e16742bf4ad5878a10f2569c2bd067a0c22568c39b05a92b3e232868c959b16fc3bd4abd89d62af2565c5370b3e15f2564c6a10d3e13dc38b8062958f1a8434f84f708f12b0628a8ac0958b09543784ac38dea1b72560c29d01012afe1d287d50f452af627687b29577102c2048080957319ec3b04ab78e5e1f1a55ac9ab0176278254bca9700052ace09985dc95631fd44584aaf8c8e19140404aad8fe222342a84aa3800607545514aab8c16018a407c6e90de209f427680629007203c3f5c04f0fd6200a554c7e500052a9e33e867f002d2a960018aa3809e1f94467880095431c6c03147118e32018a387c7110e1e018a54fc4d50c8a176254ec2bf075e0e1254dc3a50f452a662328a34952f01b43f488d1101d2a56407806c95271fcc46c4a918892111c3734a8f8a82150c00b4a8d81da15fa545c0d10ac92a2609a800500c5) (ReplayFast.packedGroup 6 0x187c5f6859f1321314e389888c98a31b043b948a79152229a627c0130266231a626c7290f9d2fee1628bfa987f023c04683530b7230fa624c34d1891312e048808f07fa0d0c21d4c498122023c21e4c4787361e92622c98d0e521d3a621c7a503a6237c58882d498830afc1c24c3f81a2046a17cc2f9185530f60ca83a51877196c3d28c39965e228a61ac08f011a03b4619c349023130b60568c3285f3014402a86370c82188c61682f918692c960768b2485f31ebc02880550c6e19043118783185a167c3bd85370b3e1ddc39c86cf0f92262417c8c378eda25a261ac7fb0f06190429b8093012201c4037805300a222343a9874f0f8a26243b6876512d226442cf86c30ef62d941a183cf058a1d845f881370716070412c4c3388aa1592618c1d30d150be6039891f05fa0be42bf8761185f11342474c2d80aa014461586370c82187a615cc1d133130a62d68b8c984f16a43be4c258b16308e0ca865a984302ec16c4c1d8ed2262242ec8c910b9306e36189849833074c16a8af5159d305e076834102313056076811897e7014447380ed01de035a0dbc05311ce06dc0f54bf18022004c3404a9383a61a3246ac353023522de05680bb05da259240ac77b085201c403783bb16ca10423fdc09301221ca4383874e8feb11942a74737868e0c22171c0c10b0a02b4171895d0b4225e439b85c112ea11942a988910fea22c43478815159d1cde4c880c105c625742d08979015a16142d589750d7611945bb42e3815a1cdc171899517da1fec4c8481b86a21de23fdc0c1103626042c2859f181e25e434785f117ed0b8e34180f505c61fec3c1805111ce1edc2ad80dd01ae004400980a3058620a23fdc0830122024c472891d131a161406080ad0e6e26641718bf313022fc44be862d15261edc3c4896d0ff625e42cf88d48ff7179c2a8888b11221fec3fa8897116e22c45f2868b0dbe1ab43918750952701540288a9297e303041718737015a16143c387b70bca156c4bc8bf11322303c3478bf7960a155a5fac7870c021eda5f9c999015a206c46a4a938ab6187a46ac7631321231e26d85e28e6f0b8c379898d0dea26544468093012201cc03887370e9d22363c187b490e31e0c3d948158d5a2fca171c2e30f5f2fb44c842e381ea02b4060858500a2239c2cf8c0f12f2037406b82e30022004c05188150d06263437986f5132a30443d788298d021d823fcc7f910e1206e2c285bb0b6225d44bc8465102b2c1c347480196de1ea23f2c78f0f9103065f68991038a2634048808f0fca03044b8880112ca074c4b08357087626243b4876d13320ff44b44801869a16942d6859f181e260460c8979071a0f144ca86f50be21a243fbc7a90fe72a4c45747f1867a0af417540c18fca2fb44c880c10fe221e441181c50b0a16942d485ad0b3e303c4c0897512ba25e40ca87f30da21dd44b081d303a2072401d832f12ca127c3fb81008fe72fb44c885ad12ba16944c081950b3e25e42d48975181e1f9406087f110f2208c0e285850fce25a43f9896103a607440e4803b065e259424f8101067a1fde2908c148fe70244046834704711f9e3b689888fcb2fb44c885a912ea1ac44c447b98c6e1f1a37bc33708791a1e3b18767133225a41fe83370875083e107841e82d7118c34440e18fbe0512060c68712c2305c4c881d312ca0384060833b17f503060708c1713221a1c4b081d311aa22b40e2898d018225e40b589950dea2fdc4ba85a3130217c43ee87a082d70714456868712c2074c0e881c9182e0384060897913221af44b2888d131a161402888e702d602b417280d7012a1bdc4c085a312ea2fdc23286f30a9e17943dd46f78dee247447280830f72117c00187e50fce200402787ef8be615423dcc6890a9e1bcc2f285e70f721e1c4be416b915a305c3438961038a074c07080c112f21fbc0b589808fdf264434185a312ea2fdc36b8bf282d726344568c1713221a1c4b086bd038a074c0e880e1018225e437b895d061e25942c2891d11ca020c5fa88c711961fcc3fb886d105205ac3f7838d078a306c1dd897106c202cc05c896d032a1f8c17a804f0842109c40083dd04221f9c07f881b01c51fbe17887590f6d05ae2c2868712c2074c4b28c1713221af40708bf5038a3072060c95d12c2264435e89650b0a15242ce859b12ea26045fa88c711961fcc3fb886d114a20a40608bfa828b1bd43d140c180760c3c4b2891d11ca020c17a8337057a25c40ca87e3020203fc056809705e20e34210842702d60a8c071881b103e1f9c3f788151022030403681450a3e197a5fac30f0ee61f8c3b38bf4983b17944ae830f1322231c3f9886d114a307c178838d078a0eec3d7897112da06543f184210cb60f5c1ef86290f9626625fac971066e25a2070c68712c2305c4c886bd03a625940e481d111aa22b40e2898d0b0a24744728083183a265437a868908aa30844ae8335184616742cd853712ea260401d846308b21f745fa87730f421e8c02788cb0bca0e3440087f70ace0bac3f38829015a0af43f280fd12d203840014c23984225e460c8bf7071a25d43d485a30be22602610c5ab0b4225d45fb8978983b305c4c8888d0b0a30744ae85ab0b4225d44bc8465184202b42a94c21811e023408880ed17f530763438961182e264435e81d312ca22b444681c50b0a)) (q (ReplayFast.packedGroup 6 0x10a4200877b0ef202045e1859f0d8624e44978927127a25241898c1890b71e0c2b588150e5e1cc43b7887104fa1c4c38c873919261de43bb830f0b0a16b42d2885b16a232945e4894919392d46320853f0f9617740bd814d151122b63c1856b102a1cbc16886d10ef21ddc1878357068e0d6c2d485a50e7622b413e87b10e260f3c0a68b51194b1dbc649858510b632945e48ca78eda29b25e4c38d08ca2f2452b8a63135e179c05d8c5d0a9d32963b78c9313f62f244fe48ad8f661d4c0ad8277079d1cee39d88ac902b0e342b587830f8e1f2431b86490c96205465287790eee16142cf85ad0b52329c1a38411051e32a63a587510e3214d2653c30f05a20d742068081126a24e44a28927127a248c01d8195017604045b482d6994b15ac3c187c90f8e192432588150c6e0e3435686c30d9e1b4456a8ca5081a02040198037126a24e44a48b27924e0c8c60c8b27127932961c68411051e1d3c3798ca398de3286536876d13f531be6098c8106460c4c4f84c1393761db44e54c0f8a6e167c2b14ad58e8622b629a84f10f6520563c183ff078e0f24215808111c62dcc03187b309e21d3a2b5c78300a2014c0488093154e31943fd88710f6e2614379838d194222b43e387c90ea21ab436889610ad625941e78c4b19020c4c4b4456b954e1edc038806f123e2b5440a84110eea15c42b582bd0612304c3b048ad8de61ce44c487790eee0c3c2d685a9181e03044ae89750d621a3c45688b111ae230441e885705aa25941a8833d12c231bc4b44ca18f062a9c3db838d10e21bcc63289850ff60ed41dd897112ca328439c87790eee0c3c2cf85ad181e03044bc895d0d1e02ec45a8b1105ad32866328985012602443c187c90ea2101c35686d112d225841888c80993f020455d8c96993b020464dc40f192f192c3e54bc990e21ce43bc830f0eee1bcc1c6885b0d62119460c86891162230442b82d70176266c1a38aaf8eda267a42dc58510e21c641c687310e5e1ca43c188fb179224e44d28b730176053416b8aaf10b628cc43985e7112a1542649c7830e621cbc64988710e7230bc5948c969903074c6408c30992f254c04085370ac6325c2b34c9992a6020264bc0750b3a192c5c287cb192b05fc2c14c938f061cc4397893d1492020432587cb081e32463b689f498eb31d42c14aaf955e113e2ee85df089e136a643c14d0bc12db65b6821c901b233c4064c8195ea0b5263dc44709b531e652d85b5146530be011815716e51c463c188710f6e1c4429b8c2f16e631ce01180270acd30be29b8157079a158c2cf89e88e23277447e8710960b153c582868c97ef101c1864bc58dea1e825d7c2c50619223e464888e95d30b143b04adf8fe61a2a457c8c9115d2a9e4c48c5515be181c4bc8bed13222f142d6895d0f0e14fc5538761123e0be4574858300de2f6415e89650176239c63c85e517ee26140608bae97ef2b7c5f68c6513212ebe2d489750b0a303c3588bf70d192a9e17c8bed1322315429f8ae90b062f142d489750b5a25742c28adf0c0e25e43c3806f00a2239c48f807300aa17943ae8989154e321463980f301ae19e42288985185e2eba553c2f918aa14fc57485831312239c48f8aa701de30da639c53f0f0e160c4c4875d0b5225d42d6895d0b0a25e4037805111ce247c0398055190a136c07980d7175e321c4c28c2f981e1ac4060868d1162230444885570176259419e83bb05d92ba65f68991178a16a448f8073185e2b7c62a87870a7e0be43b08ae912d231cc2f18c7f06f632046064c7397da26445e285a9123e01cc225848e978b2fb44c88c7315bd2096464882495d331ec574844b0bc52b7e5f6899118aa14fc17c806f123e01cc02a8995192215f456f8bc50fa61f844cc89710f1a1f1c625877b0e520d6464280f299232fb44c8805100aa167c2d2862695bf2b7c6454c8f88221f3a645c7e712d11b9637285e295bf2fb44c882f915be193c5e24adf932a2fb44c88c550a7e0be402888e700aa1794313859f159615ec61a80ef191225c464589990f1a323c06a8565088a321c23d84a115be1df2647cbed16ca2642646c6c30ef9322e4ca87bd0b3e30d44b8853f00e201bc02888e7123e01cc56f877d0da21b3c2478b85002a11342b2820701aa0af43b083050f2a105a56fc98900a2239c48f8073067a0d1c4b280d512c231a42b288d908aa2e144648adf115e2614549c6b3152532262cf8ae090f7232443d4c8791ce247c00b8ae91571321600980a5118d31ae3c687c68d6b1abc35a898512ea16746354c838dca0e2a640c2f90f9531fe037805118fb02a409a4ae991ce247c5744c7b80de014416282c9026931e629f858301de1e1c16282c7175e135c00b4c77857a1d8262acc550f5d31d62478013002a1134638c2cf0ec131566388c5518e70be40298051183a26643c187cb0ef61ddc633873913121ed42148815079e101c61b4c7185f2024c62a808f00a20154339862296631664598877298df07ec01d821c98d71ab435a8c6a98db16643b94adf8d922b7a635cadf12e931a61d287a495bf024c0468ade98cf1e0c3e34c658e26318e04980910d861d4a630c5370af5315617c8c5518bf193c5e287ae98bb224c57fcaff05ad2b56048808f069a2b5262dc38f05ad316619e8ae4902320440364c5787fa1f3262ac05100aa) (ReplayFast.packedGroup 6 0x35e01180d681b7008c06d42bb81220aea0d2c08f034906ae04781aa808700c40214045806201120d3c08f034d2b0601b8ac081e700cc0794479804e11e206ec02301b907ce01281f28353023c0d4420b806a082a103c035040d11fe013847e88f7009c23d4481804e12020f8c02503e107b601281ec83df00940f741eb804a07aa5d7c08f175d31ee2748c7a9037224c40d4bdf804e2f7a662c6cb0ef9330e0ca8325084133060ad8627197f01841ea4cbd89aa176265dc4d50ddd32e628b85090ea132de3a5850b0ea532763c48c9c996b0d5c5c048bb918222ea42ac8c910a922e646b88b89967052421b4aa18f6a2a843db470b8e121c2c031480d901a01b2658c27304b132be31b87ca995b17dc1d687a4913f02dc1d682d69013013c44f8808995317a4521466b8cd61d4a3f4c7e9000532962f285d890ef230c43b4c9f815a0b5a64ec3b50f6906f60de81bb0705324e2f487a0992309bc1c14c758daa309a609c25507052f9e0e282d497c312242bd4bc18c821f3a5d8c53f0ec12ebe0b88149034d2e06365877896cf1b543bf4b5b8a661d4259bc71717012c3e3c886e895b314e430387b717ba2b562ec827d029a2af4031441582fe060c5654413882a01ec209414191b222942fb87a50282196a563c61b0c32018a55dc6150c2e018a557c05f00c20f3a547c2ef05d6055c06b40e987f603a418348938f1a1e5450d481b94be1e3c5064815942a0e5451447b1958e1cee01386a08ad71f846344209841225340198035102a24ac5698be0894f1b4440d4209995615ac3c18b0f04120a3c39887830ad61f1c31b8cab10b632a456a874f0de61ab4206881511261cec48689e514c628e45b983cd0f6e2f6c2f284a714911cee3c1856b10b632ac40a82090e620a3c20687c70c6e32a44498ad50e9e1bcc356876d13aa23cc4f989f916e60f343db8bdb0bca27d4253c46505bf161c5f342098ad632ac42d87830102192c200840f02ea05fc63384a70e760b7c2a0848f0b0216b410487b111271b0c65047b1902a1ec42b5877906ba2cdc3898ca08f631d6c368877906a223bc4f18a8f0e261ce60ed869e841332ac2b58081081e205410486d10ef20d44170c9e504b71db44ea4209995615ac040864b02fe216c16f8541091e16042d68585159605d4253840f08022aec658856b10b620544498cab0102192c633878317262abc1708bb304121d7c3ad873b0f621ce4446815b0c3e016c0308a8f04b62b640e147b197661de41ae87b1166f22343a983cb05751ec63d887190c3e05641788ad9838a32b45824aaf8f0621c43db87390ef20d741e68b730e2324343b688f285c31e0c3b785e510e21edc38887390ef20d741e68b73120a179c48042df8c96319c0bf8acb0f06103c2b58cab1576216c63a857d0b0616142d68483170a123c226876115b2223417082df17861de435686d119421ecc2f28b37155e2c9e3b689ba955f2abc6528b2719212cde5248a39135e272c593c4650076153c57e849a95b31bcc38987390ef20d446508bb318262c9c3b68a4914722b644d74b2793ea27cc4cf8ad988ca00ec3448b5b0935224e655856b0f06190429f87cb18ce2e4c5e08731010205ec0bf85dd0bc6160c3058b36902b32ac42d856b0f060b4440a86410a7e1f2c6338bc115761cc4040840f02fe31d240ac2d110b61e0c4498ad9001a003c47189490d861c4c3bc87770f6622342cf85a502b62f3440a83bd0c3e2f0c27881eb045a1d4a56cccab0ad61e0c58788931956216c2b58abb102a22343898a6d0eda2b644fd48ad806a2d9a449ccab10b615ac3c188930b3e1ddc6498c9d0d5a1b441c683b519462c9c64f48939956216c2b5878311261bcc446838d102a0ed46518c9f129a2ec43688779068e2f82449ccab0ad61e0c4498ca3193e22b40198035080e2eba651c73108121f22456cca3193d224e42d8783193a205445685850b5a1edc36885e50ef20c3c1ab8347112532ae3c18aff8c922ada449ccb1195e32ac23286b10a9e284c4d78a27112602ec1c78afe996332445244caf97ce32b62328cab947232963b689f2994725345f0c76d125d22c615787310ea122b664e85a50b5a167c42d8815111a1c4c37987830f6e17942b58783176622b465187cb156e2f845d98401081e22c2456c731115a1f22651c64b0c922ecc5f0c081124e24f45f08922993b216c40a888d0e261bcc3c187b70bca15ac3bb86ad0da21ce43e387c90c6e19243258c93115a020449c89271292251449e8bc983a6161c5e448ad87fe103445888ac992714dc5ed8c6f8046009c2b248b1982631bc0e9868b116223044488c93071e287c5118b511439324e5058a09141e2d462c387f4915b2844512838f1945216e2d48b54902b2054398872f0e5215ac3c1885b115a190429f860b0f962f04040817b02fe178c2c18b378896136a456c85b0f62056c45687830ad620543978731071a2cdc030805904f20f1c5a8800f129a2ec44a486c317861ddc2ac8bcc97632ec45934b518102192c3e5817502fe129c565861e964f00cc01b8935164e24e259bc85b0f62056c2f288ad102a1cc439782d10ad61e0c1e78b510c6e192c040800d11c6253449c8945124e07ac5868b370d7213d449e8587178625240e98bc988ca2c125e1c6c30d492d463c1856b0e5e1cc41c687cb1752))) (q (q (ReplayFast.packedGroup 6 0xe5c3f54d8d9b1a17626cec7050d39366e6ae845a9b33151c16487609b1f17ac6c74d9787be36561c78cc29b270b1c6c8c67f0ec1363e08f85c89b1b05f42f044e18cba138432d4d8b81be03f26c4cd1f135d361e10283049b0b052c04f80d4981320d4435439987323022131c39d0f46098c1b44d8387be35f26c0c4e70a6935fe22b854e9afb0e546bdc195084135e64b2800b001e003444c4ca98be232a21c8c585072135de1a08d149aeb00ec07f4d738d661a326b8c00d10d135be00688be9adb2374453865a9a3717d468d4d6b8fe61e8a6b4c4750d49359e07681169acb11d42b04d6385aa0e5c6b0c1c71549357e29f85ad1a3d357605a855088b7203422d8a949ab702e40804d598bca0e343db4d578f0e1edc3da871f155535560ca899c9aa7119424d445b9806116c3f4409b8136038a32ac85916ae2c2442b887d0176162c01d84650fea2edc32a849e9aa311543504d4f88f21a8a69bc38f1a6d353651783d91409317662e85509a9716b46814221810a02241104d49823a177222dc45b0a9d351e4b48c3512b9351669d89b09a871b0c4844d4186b20d0c4cf4d3f88ca155a69ec8e91a770d646974d398b5212f269bc0bb19862d8c16b4d358cfe09345874d33871e06342104d31873231ce05e82d695b3003c005803495ab00ec24f4abd8f0e1edc3d98ad50bb91c3e38787b48e1b1e1c30387b70f6609f429c8c7315b22af4386871d00c605340ab85e10ace321e2878c7a957b1e1c30387b70f6609f429c8c7315b2321c0ab8063157a178404f8cd2990f09f429c860718e61e1c2b185670b6a13dc23d8063088e321a697c5ad0ef534b658085569a571194447854e960702ec5818d269a531afc5674d278b162fe2692c9871296200a691c1d3185b2d64429868d185a0b62690c5370b42347e076857c9a3b07e40fb8a969a37148432b4d198426107a68bc6a10d3a09ec0f544f389e614d268ac0ed060d0e5e1cb8d13839e0b52688ca1d068627ca687c6c315cd34362f385509a171b0c34f478186b21e02684c75d060d0e463bd83430692268a135c1d107220a9411e826a9a0f1ab43454d058b72340e1a4877a9a03048c55241638b72058a67fc7070f6525f64be800f00160034430416386b21dea09ec163013604f4092426b8df209aa67ec3490ef133ee163820699f31bcc3d94cf788ce153a67accf506620c9c4dc4cf5937e0cac4ec4cf3871e24ba124c2490dd933c62b284450afd33be53385e914b533b6324864b001d33ae66e844d0afd33a645f87671191339e4ff86f513f533960be813699c729ac2f48a5e99c305dc0d34cdf80fe143c378891f04ad337601b80330afd336e3b5876913f933661ef83eb13e1335e6688cd595021bd453a4cd382fa04d2668c68914e90b8e1718984999f1bd43444ccd8d1221ca39dc0250e75332e53e876d14093326012802305dd320633f8c4f85821d82608c53b0cfa1d822c9cc11189e164c2cc89aa989f28d42cb89a49823299c4d9859514792ee623884b492b30bb417982c103d9011e046804692ab25544dd831b133525561978319133d254e2b281590ac12536077830692930b3c01980350615251602f81349283280445f81bb060924060da8900927b26741a489d49273074c568493593f60d244d6493185de0bb413c81ec925f0c8c495c1d305a9114e26b8452924f16d4491c6c90ef9247e37382730de1245e0ca832f084d240613781ea91e71acc64048e38f2a313a470c7871771235e5538c10802f23f400b48cf91f2233a464c8f31191230e48b88c29183241446048bf922a22fa454c91b1151227647d889c913323bc44c489791d2225a43ac90d10e921ce484887290d323ac434486591ea2192430c90110c1020647380809093239c4244031804200c2023c021008d010e0108042808b0084022403d810a00f201fc085007d00f6014803c807f00a401f408191c60202007c00f0101003600680808017002c0404017927a005a467c935002d232649780169187255400b48c1928a005a45fc953002d22a64ac8016913b24e400b48999256005a44bc923002d21d64a6801690e7252400b4869924e005a432c931002d21864a080169093247c00b407780ee005a03ac075002d00de01b8016806b00d400b40318062005a03cc079002d00ce0198016809f21a4027406d917e01b23f6c8bf0fd9000e46180029073230c41c481f9186207a40bc8c3102d1ffe46187fe908b233c42241b1919206c241bc8d7113120d646b8860900f2384403483391c2225a0a3c873028d20ae4398864902721cc415480b91522272221c8c1088509ae460826a888721d4221426b909209aa0d8c8370361201e41a81b0828f20cc0a3406d902601b2027c80b009d2016402804e8fdb201c02740038fda000a562c67f0f262b1260cc6bf18312fa63588be89543023c5504c858a8e3212627c547189d2f4601b8bd091a30c9446840e9868203a2618c6b318610a9e04482a6817f006c05f41d7803a075a071c02b01c511a600f8468953f1e4454f403d803200f2292c08b0a49148e0458522807f006401f4cc78d92309a5c5c34d171530d62d68c3497271e2c5c94b85806e2e125e6c02717992f1e0138bc697b300cc5ec448f806e123a23ec02708f9011e01880468a6b024c29a40d58046035206cc02301b1) (ReplayFast.packedGroup 6 0x332444c87111ce623f447c85571cf2230c3bd87790d5a39a444b8cf9060e0c241eb892b113a1b546a1492b800a002400380271212367c4328789032a02ec6ac8bb71255356605d8823104a2bec4368d3f1ab2330a67cc1950176009c4848e6b0012001c00280df01f6208c4128b5915f621b46cb88650b521e2447d84651a7e179467c86889cf3001c00280091992226473988fd11f239ac7348e45112d39ce7208e729cef037c1eb83069ceb16c43bd4e73801200140038e719cb222fa737c5a11c2e1c42736cd050e2139ae1878009000e001472c891519922264735889706520c944758e15119d39ae72c8915061e39a638885ad1c2d396e0038e5a9ccf11942f8854e9993155c6644e65871a17c43d24e638e2239861fe8e1e9cbf176428b86e69cbb03b42d38b5e8103103420780809ca706943394d438532081a013c0271236001400380091a85009e3888e59122a016401380251a1e1b0c3bc86a1068e1d54729840d081e0aec0408e0d19721f1a72dc29b040d39663b2890c9caf1e8c72acb2f10d5394e3aa87110aae001c3e487cb1c1a1cc40c08e51840e0c32292c38d05a913fe27f85249c9f197c28085229c9b115c5524e4b8b2223a4075820f8c6e083a724c5ed0f49344e2f6855087430e84689426587420b54132841e90bb1f842f88c468fff094c1c542f78fc6082448a420f9c1a319a01ec7ff0079067618888d911be215442e87f905aa083c17b40eb8b4e008c010819d01d6044a6b0c5e50cdd31ce0e78d6087470e8c6394e1b913a009c01086d31c35391e72080169c8b0e9405d85f10b163172721c297071539062cf8c6e9c7f1dec3bb86d106b938f60048007000a34fc71a889c9a7f163c69f46558176195271dc9051c6b1b3c71a4de58b7e379271cc3591c6f17045c84d2983a634a25ffcbff0f4538563688e14999b24240048007000a244437a8ccc9c6b009c01085330b4612f2719c5390acd370e0028009000e005c2d98dc298df14dc6374de586b23792718c009000e001400b85b11b85379601180211bc938be2df8de488530bbc21482f09c331e0c70c4e2d86b22b32715c7570f8d38a631e87ca992f100464b4e27817637c2712c557004600941e282f09c4718a43e74d3387ba34ca710c20307f20c2a70fc7631235155e0028009000e155c70ec8bf0eca21d270ac021004a385270dc5330979383e0c1817d070d38363988e0e9c1316945b045578aae23bc15e87108cab074c32a82d89527002400380050da221d454988688aaf001400380090aae230c104891b1a871da443a4bbb8b5a1cee1ad877a8aaf002400380050e76384470488fd1c3624242328d4317761cec3568009000e00143bd8e0d074a233c69e83570176163c434855703a61e7c5c786909c1b382447e8e1b12122eec706873a9c371b0c39d4d4397761cec70488fd0012001c00285850b5216b42d288fb112e241405d85f10aae350a70cc7c90c9619241ff80808aaf11942ab889516220b640e9892a97772eec187877a9c2f008c0108d6697771cec0048007000a16b444b832912571b44475473b8e760c3c3bc473b96461d7439d89091c1223f447d84651256215c42c8ab11612385c5dd88eb1c321df42c285a50aae17c44824e199c1223f43ac875f0012001c002835b068e225c2c785570bca17b42f88861120a18c42ee85a51bde15f25ddc75d0e76242470488fd11f611940e98bbb0d19385e47d875d0e76242470488fd0012001c00280bb11d216b43be835906b623e443483a5183124ae3ae873b1212382447e8009000e001470b80bb11d216b43be835906b623e443483a51255385e3ae873b121200840048007000a009416b82d9074a074c46788eb06ae385615c82389c2716ec5aa4b87832a2fe45c3865a9c231b3c44e4e0f8e5e0202706c009000e001436886cf10d2306447d4e0b8a1e1782704c75f0b3e31ba703c177035136fe2cd8dbe9c0b07543454e0386a6380606882ec9bff017c02e87209bfb1b3c25e4dfb87960f340314b9b8f6a1ecc34f815b173537e62f38d2684e30e14138838a996331041c48295196137de0f3869e9beb074c3c244dd82ee0692234c4dd08d123064c0800d00162302551c1cd15450eae1d587010f4537ce19e83049be30e6c2f68c5c9bdf05e40794ded82de2a526f5c0b105ad2d162b1856502b62d126f4c0410971379e006800f006537960d1811a9bc707145684de18a5a19b26efc57f1bbb144c5c24ddb8b622b826eccaf51ae5375e3a186749bab022c042849f12e5374e15b874e905720ac46f4dd18246047c05f4dcf834619ba5f5c32517d537360a880d49b971284222847a9b9314e42fe85629b8f00a4016894703a6087259fc71d167d371611081d313051e16457868a85f30be43c24dc38046009c47e86110ad10be6047809305f219d26e0c6111b7f14dc2b14c178346169c60b4785811e024c339470f8f0a1c3a6dec32b064628aa6ddc32f1b0536e62fb839f0f49361e1638d86828322940a08d1b180536de1978195084936d62d58d1e9b67111c6d8c4e908f535ee1ef8d7a9b5f35b462347ff8ffe20126d6c3db100536ae29b859d0ac136a62e089229b4f2dc46234da586522faa6d1c5850ef9368623a85649873311c61c86569b3f0c9469b4c3381da16b461948a1906622821cbc3290732)) (q (ReplayFast.packedGroup 6 0x8e398820680430d1c5ae400981760862003c5bb17210016012871100b2015c0048007000a0084482802311861f743f087d3122a233c48d834307fa33247348027034e383421b87e507a5008e0108905004a008c47c87db05ee246a011c0050012001c0108905004a1c4401188bf0fae246c5d4864b1c1a3862011c007000a0024712889900420ba43888e41068623f442d8ae71a7a385447d8525065221a2010c7110012001c0028021119e008c475833f1c2a39c2013c7110aae0fec0788306804700240028007041a008c45f8e1f000e00240028021119e1c4431b83fd1c8e38343e640238012001400387110042233c17485a51c6a0d0c6f2877e80431c4401280271212002400380050042230c3ef89151c82169471a88fd16ca23ec44c83a5004621a4040c3231831008e5be871080431c4401280271212002400380050042225c011891b0fb224542d28e351c622d9447d877b0eee2264232830f068e02ec549886903a62e3a011c783195e2d2404040218e22009401180210012001c00280ed0b4e03ac08b8349117e1f64107891a85d300943888009000e00142c282e911d2239c45f8e17068223e43ef87e30fb2230c482891b1c96370a473c2e911d216143888009000e00141a48e6d0efe2c1c47e42e98012001c00282e911fa163c2c8858b113a38ec48a454b87fa32ba012c7110012001c00280250b0a152c47788e7067a0cec45f88970b2231bc00b48e79ce6152e012854b11ce245418785850012001c0028e411cd223f444b8a89065222745b388ea91cf0c3c2c28711004600841968d6711d1152e4868009000e001449588e7004a16143888009000e001466689050a9623ac1a38a891c353336388858b11d20d24734454b91ce00942c28009000e00142a5877f160f3844544c5850e22163c70b88e88a97009c48481d311ce00943888009000e00141a48897017621d45c78d730a960b6442c8b091c7923d6368877691cf00140038009004a0ba400b48619b4e2b42174c58518dd08a629b8760804b0094486421988ca2c1c69440258012001c0028711045200941a3892a83a3123c2c1405b854a074410c40259cb6218401287950e22101c320805a804b21843888009000e00144348229004a396202dce471c1a1f3a012ce5111f223d4012853f0e22009c48486b3045239ac473805900ae0024003805b000a33cc730885910a62c244628773122a0d24720889711fa02ec60c889d0b521da42a8891b0bca0ba432085dd0afa05e454448618012001c00288691ca208a47358861199a23d47378e64804b0e3c01288ee9cdf1bcc47a871100b2015c0048007000a1d943b4891512360cf41a48e4105d222641e7889711fa389c3da88c2890b00ec2424e65804e242472888f9045239ac3888009000e00147308e58804b155c0118025071a0bc2731c18f0172051a730c38f11e533363888ccd080e396e3b4891a999b0014004800704521c4402b8e47026e396c6668e599cb223ba666c009000e001443480271212333457a8c309cb7001402b8e47026e00240038861004e242443486b3045239ac38886f31cb62264666885910a62c244628773122a0d24720889711fa02ec6898551118617943c487b29cb70014004800704521c4472cc33d125533360048007000a21a472888f9045239ac01389090e22155c0e98ccd0692390444b88fd01760b741c683a5070a1e244614e5184521c440048007000a0d0c4954e478e22155c003807b01e23942666c009000e0014495c765117d2446078830c85d3009c4848009000e00143c5878312221bd446142298012001c00282291ab239c2114c8fb1cc223f47358e590d5a002400380051c8e22fc3b988c512561c447318e171c3e00240028007112e009c484846516b21ab4388855700ae0ff4183830501e2333448281a705d2230c3c187c9087608a472d42e9965e2bec01389090aae008c0048007000a00942f88e651a7e0ba405d8898999b1c441fe80270012001c00286371999398e013890911f6398447e84651cd639643568009000e001472388bf0ee623145ac892b0e22155c731830701da15c42e18763123633366578ba90f1633344614e638012001c00288bf1cc624aa730ce6b1cb21ab40048007000a391c45f8773118a214c49587111cc231bc2cd8009000a001c7378cc9117e1c442ab8057060e03c42b881a71c3e1c442ab8305000e00140048899004e242402c80571cf62ea473c88f49cf71e3c3e54e7991860f4c49c8433045223aa723ce5911f624ac7358009000e00146f28e470a4b24140138909000e00140048cc91132119470a886903a639e445988b516122c442a785e50bce17c443088c30f0e14943db4de5804e242400380050012332444c88fb0e22379444b8ddb11fa119405d8b07001200140038cc911321c446ed88fd1cf3009c48484651525396672c8779122939ce66488ee810302043884b9781be2e5a67cc19501f524ae0028007001224ac7384485890a126a495c027121239cc47e8009000e00146648899125624143bd87790b7e16ec44b88fb017611942a9889115622a4a495c92b1cd223a2495c92b1236001c0028009199222643888e7311fa23e4735855719f20c1c72288c30f061dec2b887ca9ab316a43bd4cf98e220f5c2038d9f11e924ae00380050012) (ReplayFast.packedGroup 6 0x6d40f6498d8a7e2bba46bc3a51bea23643d147d18122023c02980511aae10f2171c201060903063e88d3d132a17d462589811312030455887651322236c60e899900e201bc03988d7071a1e842f482e312fa26346bc83a5073639e44b8498d8f1a0be43b08e7d189225c246bcd3d132a17d46b580c08beb3074622899885c7312c4c0807100de01cc2f885e91c8e25e2060c0c105c6265460e8999188a341c5df42e381822624038806f00e62efc1718d7903a6302c4b042e3983a26642fa897113120b8c3c58a93180d17d660e899918ca03044ca82e30a6e312c4c087e1032a1ca43c582f9010601c403788e500e626343b08e7d1af2074c0ea81cd064a0e9462a8e230bca17d42fb87eb109a0a9c436886b10aa2cbc739843f18fe235c2ee4e23874a312c4c087e10e521e2c01388df0ff210841eb8bc098ab0e9462589810fc201c4037807312fa31542f48a9b17fe237446f80ad114e1fe42b184210b0a0f5c711865a9cfb312c4c087e1032a0afc15e896d12d20e5418d83d91bce1e8a4c6cc1d133203046228994854f10842138285054d1fee21084270fd60a1442682a68d6b0fdc3e442e3954e03044ca898d0dea319417189751cfa2efa171c0c1132a263437a868318ca0b8c4c440c198ca262460e89990d062a9c3c187fb0f661bcc060897505c71ac434484550a6e0b8a060cc1d13321e0c55387b30de61fec4c486b5018216d44c886af0d151ad673f8c1d13321e0c55387b30de62624049808d0eee12f44c884550d6a1a2273fcaa7183a26643c187b30de639f6356868908aa36aa632cd3d12f230744cc89950f5e31145df86ad0d9e31943444bbf983a2664341809301221d443948bbe9cf32ff44b64e739896260448e808311ca0c941d28deb195a2a92549c1c513120be41a68a9316c139c60088e7096ff1e0c5bf4e71836623a2737c5430a822122171c56105c6159a736c871132939ae1fe8bd49cd315a42b1853b08f5399600980d49cb72b8469d80f29cb325e42f887a09ca31394271865e985b14dc2cf8c2c9c970c947224e478a7225f26f9c2bd1be539063c48ae89c7b14fc5744e3b836607b271ac239046e06cc0f84e318896123a230c5f908c2153a712c08f011a014408d8119013a036a67dc30719f60c2a70fc3fd0f95386e2a287609c3302ec16e4ceb8a8e04cc3ca85dc9897312c675899096df2dbc6894e17838a087263fc0a918fe0b2c4244e15872a1e8a708c3a7083d383626b85d898971d8c62589989c170bbc04e88e89bf711342474ded861a08ac1834dc382660e226bac6f50d153196232897485f30be43d74523910e148a46bc07100de01cc320863712fa17a44c042f985f237b417c88d71c1530de2f687a091af235c4c286c31b861bcc63289950cf201cc248848f05f216143e8875b0b3e16b44bc895d0be21e8446c88dd104a229c60e8999186e1de44b8830f032a391432d89650c52129c2c1896101be35d26e1c09301221d4a46bc8d70b3e0be246bc2f912f237b44c482f91bf626342d289811b86235c4ca86f51b61370e4c4868300a6015439082091b8537ee17c8989012602446fd874f0de61c1c4ca8db11c1716944c04dfb93121ca46e14ded8b5225d26f3ce5508413796224847e9b871da44cc4c2b8266178217ccc2b05f226043bb8aa70eb6015436186cf131226144ba8da70ac225e46e182091329370e6228db18be2161c5f44c458126024437986f51889369e224847a97fb02440478bfc9acf0c4c47947d18fa2265469ecbed13223074104899898bf112429247d193121f446034c4b8c6e317a3e8c7d1133230dc4b887e11a7930de4c48c4b186d355e21d83f707a51f463e887d3132234f64c08ceb8b4a0be2672c1cd154933760688562999b0e544f74cc985721d2a5f1c6bf03a62f8c6794c6f952236c25edc76914352f3e1848d43060d2e6e3c982550ddd2d9e17782eb02ae2d9a5c7c2bf05d60ee61db83b900c52dce160867b05de0bac34f86a102ae13dc5b3c27d00c5232616582cd11912d163ae875507060e2c0a68ce4966f14dc59b4b3f8cf61a8a59bc59f0ac12c3627c815b00c5185e1df87890c2e23ac43483bd0f690efe3c487b70f660efc4344b07915e1a32371c23f0dc52b6629985af0cd905ae37f816a832f2b2421b819700c52b2615b8434958f10043e54abd92d20034005800f11912aee2fe8dbe917b1a4451687d9150d1a463e887df145d007e00f801d0d211c0e02788bd0e052aae29c8e0b17b9225e4ae800d001e002c44b40d981460362551c15701a92a862588bcc95271db44b48d4b057a167c3b082ef014623a2002c0051bf52a3e0028de69513001459f470f800a1c3a4a4c005173524ae0028b449237001455e4915800a355a486c00515b101de002807680eb001403a4033800a00ca484c005129101e60028078806b001401a4905800a337201bc005006d23f60028cea91f7001455048f9800a2b1a477c005166d23ae0028aba8e17001438548e9800a2a3a473c00517b523860028bce90d300145b9480f800a2c323d5c00511c11dfe0028aaa8e2300145644063800a018a2abc005101d149627b847a88cf16dc089445f89d2136217bc14d02690ba63ac82ec841f05540d340eb829e04da02cc5011bd9015e17682f106a207b2013c3a50f550096233845f1545)))) (q (q (q (ReplayFast.packedGroup 6 0x27544ce89d7177f0c6c1ec890c9737009c0058a8e92cb29244f2896514c52e666548a450bda294a5cbcbdf0bc617640a784f50c4d2e1e2c58b869333080c182499581760c9467c41ab835206ac0a88041022d26460ab83d483770d1c1c581bb040d26262068734930b19244c0c7330f8d1cd639a87c892f3009c006800f0016230a4bac4b9097613bc23f497182fe2b0214dc29b05f125b6078857c92d327c4725899e85f3009c17c4965935e392c51346558652195237cc6f91c092536164894c8c43009c0a580628c3b187402f86208cab1afc32a4025803a0092016c02d1a3925863ed8dba92bb1f6c6bd491d8fc2360a486c7e11af923f629d8cf091cb242c69248b7864639821d0c323074122b63ed8d969093145c66f47e78eb623f202cc08b00b11f463ea8c688f5f1e3c65146958cfe2e6a343c33f1c4111a62cd8dc082cf1104234409b82ce026a28ec50d1c610f8e34a8c5e87c302946f74373804e0034005800f10e90c5e013800d0016003c4674301804e22b217cc00d121906de4098894833b0d246d440c1866e0ff418240a3871a02b417640a1802207844744091904a20fc07f8b970439023e3638df6811b0b2c3b04027804e1ebc0608c63130901ce1628407060901c615e80ed06760c22037c0ed068233ea029c01101a9009e06089850de61c4c0134051857a23a47058011179d009e4ca8051004e03044c28053132201563618ada80a701440138091011e1a1a028c7af00e2237c3fc88dd114e2364412888f00de312c4c089710fc2009c02a898912f217c43cc80c1130a01cc0f0808d12d20cf45df896112e203044c28c4b13020be402980511cde331c6a3876112ea162c0ca803b020203fc45b80df07a20dcc5a1408d8182261401387991312312c4c089790be201544b887e100de01c446c888f11ba229c46f87f900e6078417c8e6f0ec2303462589810fc203044c2878f12da0f646be895d01071b0c2d6877680e72efc4b0897112f2312c4c082f9123a020c029805111ca01cc1c683d1011a1d8405082ef06a625742c58195122e15442a7865f0cb6108415182a50172137c3f58058814325e406089851896260402880ad05ca028c2a880d70b0e36a44ba408d86e61e3c4cc876b12d20cf45a18bf305dd01ce4bc8c4b13020bac1788353015a25742c5855080e3312c4c089710fc2262472c406f804e1ebc4b88bbf12c20cbc18c8d46804f009c3d7807300e201bc6bc8989011a2574192831512e202844b4408d861e301a013c07300e201bc6bc898912f2312c4c085f117da2644046896d004e349c4ae85ad1c4a0d24645402780e601c40378d79131225e462589810be21e6444a888f16222364013819d12e22664605896117fa1f441c683591b4a25720cec7d30f4102860608d0f130902365f6899100e601c40378d79131225e462589810be20e6c3d488d910aa0e6c16b80bb0fce351a02ac05513220284039807100de01544c88c1f1af206744ae898912f2312c4c085890fba17c43cc80c1130a0be4029805106ca0e6c57783d311b2223c42a8b53011a0b543b981c50d5a35442a7408d80e601c40378d790122023c0468051061e0c5c193896912e20b2421980db05fe04420cec19d183e25920cec98912f2312c4c087dd065a02ec04980a197f625b2049c39b17fd01564c48979189626042f8807100de01cc02a80110026028416680a705860b244b68d7912d20e6c3d488d910aa024c4ae810981760c5416b40938182261417c808f011a014c088811306b61dd42e081eb0f61015606089850d86015456d89711cfa2e644ae40558602312c4c0898912f217c4060898505f201c403780731af206dc02a895d0b1602ec04986a108aa34b4180896100aa25744c4897900e601c40378d791b4a0e6c4b682c51915024e0608c1a80ab01cc038806f1af226244bc8c4b130217c40498971004e236442a805481270d6460340278fc2009a02ac98900a2036c180807300e201bc6bc896112f2312c4c085f100aa1e64313808f011a30d44b48313180e0d644b887e1074a009c1d083a305aa0b5c0e380b5012616b4089409391ba229c4b480c1130a312c4c0891d0126023404188e501be04240ce83e107c60f644b682cb109210fc3f48aa9152a300c28e8c1d0cae161c4ba846d091212d260ec7590ebe312c4c0807100de01cc314862b0af625f422585d88603262402880c1130a2efc06d8301196a25c2180c07300e201bc5df8d7901822614365898912f2312c4c087e1074a2a6c46c885506020c3c1ad8e4512b90c06048808f011a08e411b81c505b60b5405d831112ba25a4180811098172efc1ab87d0980f16b47124bbf818226143658091011a2efa602c0d1069e0bba5dfc1e718092bbe1cd87a2954f0d6c3be49898f5e167c06082d9130917d60568c0e85b31b0c3bb40c18bea1ebc060895d18962604038806f00e634f44ca8aef1af22efc36886cf131225844ba8c3111662c2416c85850b72399c4bc42d98f5e262469e8bbf0d9e25d44ca85f51896260416c8db112f10b662fa807300e201bc5778d791a7a2efc3d786d112c2262461888b51622074c3678aa70d060154734877b015a0c3c16c4aef9a7a26542fa87af018225746258981187e2e344bc85850b8217c44ba8be9131117d65538c1d13321bcc2fa8e6c9527) (ReplayFast.packedGroup 6 0x1e3452b878f042b17a42cb8195130e252c50983951c8e2bb41ee83db11b2237446f882516a6229c3fc87730cb6109c3158215102203fc080881f153b025c0714a8f8f9e0896397829a837b043c3b280ef135e3a4453185971a921ff411281bd144e0654219878f0c5215c42ba864114ae2a3c620811d026e052c0a788a10bce158c52448a18cb622842e44a8f871a0eec6b68a7a88673a3c74241bd8f1e03bc15e8337153a0ebc1828baf070606f4219829304da00cc547825919da3a2a3feca630fba1f8c53d8a27066e1ff2112c7651a92043c4d780ef044a0cd44e58e87151e192474ace8f0f9908966a48e9101de043c15e8765044a289c19b83051d1e1f343248b9b051a10d421d8b7f8786069a3fec3c516fe083c21b42258eca284c6a4810f135e3a4453180ef044a0f741ed803f832a1d945098597130e252c06f8e8f1782295c3e4878314f60e5457685e911b2237446f882516a6229c3fc80ff0ee6196c32f84270c56126410a880d0ffa00fa6b6caed0bd235b2112c765142635247488a63021e26bc0778e8f1782295c723822514f52f063c68bc09a931d947488a63021e26bc07783d7080e10341fe8a13151e289c32483330fc637f45a38a7b072a2434723886b14ae2cbc41a853f16820dac2f28d489bfb1d941fe8a270fc60ccc2038a1307ae1e0c3c68e951bf9391e1ca8e4712193a561ca890d14ae391e723886a9d2303bc08782bd0c6e3a3c74287cd081a0ff417e8a8f0a5a3a446338e9305da09e41e8815302b619c2749cc4b0ce619c42cd815901ad3a4670582ef0b36034c7294e8f8e621cbc54744ff893613fc24f4e8d8d5a1dca5f0cb9b081a03bc14d82050f9e00cc3ab8be09d171e2c39987ce9d0f0af419c899898a319243e64b9f91d2035c02e81ec844b1e0c3e4413983c20bba088cced0a82160a087c1391d120cec15e87651a2a01c4076840d07fa103c1b986491a4229240888541006a08040d989cb05de02b40668225008e043c5cf42258eca14fc52b8649044a169c2c085151c5508963b28a270662298c0d487e30b12179c08c85510b562bec51c88c518a104463b28e8906760af468a840f081a0dcc3248d2114920ff451380ed00e204e47438d1f0b0616142d585a7091a147451c8a63006a1f8c10081b31396011c19886c10ee6231457d8111015a03342a881350bca179c2ed8a5682230bcc0888153035104e67448e8706760af400880e5018a0c24183840f06022f3c2a186490156160c28a8139044a0bba09cc111029231ac09c4e898eca1d8c53e4e878eca1d8c53e833b057a101c68a4e85880e1e3c3e74e8386822d2a740c7af0f921cbc5cd4e7f87860f040314e7d8a722f742ec812b09a2018a6b0c1871ac139e62c48537149139ce1a48347008539be2cf8c609cdb1e0c6574e61868e1df2190c7650ece27f218ec32113460c744cf432186660c844f844dd8cea13743364e3191ce38c47304b558b6a2d525b5c7e116d5399e1c6838f169e284a730c7b50f6618640024e5983b61a82723cb2f15d939163db87b31c631c640024e258eae3894398872f001a38a62008e289c4b1d5c71587c9030618ec1ff800c9c471d7c0ee83cb05e10ec61d983b100c51af626288028d6f0efc47383bd11f11abe1258382832f065c4e486b714d9065e35786bd1395009e0138196961b009c5864b8f804e2e3a30bc0270c2d0efe01383be96e7009c5b94005804e0012547c027151d2a260138a888e1f009c3874949804e2522495c0271255246e013891a922b009c48a470d804e1c32006c0270019002e013800a801f009c0074ced804e33b247cc02711f123be01388ee91d7009c475470b804e1c2a617c027185d239e01388e691c3009c4704869804e21a25e8c02717a1203e013880e8f57009c3d5477f804e1dfa388c0270e21010e0138042808b009c0224ac1804e2b02031c02700c5155e013855681d70e241c1817b01d530561a28c149c43009c304860500c5381629b85a10ac93806068815302aa38043af85629bfb1d9453d4def84f207c26e0c14d026d36ee1a28d149b530c946f54d97804e00143da8d8384f60bc26b7c027001e35ba6bec7910dcd326601386450c8e32626b5c0271ad6192c324800a9af718a43e54d718dea2fa26b5c0270c9619240068ced117d2d9e3e4829b061913de01381e71bee1a8427b8b669aaf009c31b878f195e1f1c2058ac10af616042a180f28773009c1dc4d5184f2056c1e84d4784fa09ec1794d3d923a395470a4d2d8be22f12692c027001e35c268ec53f0bc626342ec8d07829e2fca67dccf90afa14dc2a180d699f302740794b6d96da35ca243c4870a3e1272678c0270c1e184c0314cdf85920044569833d013a24c2651c6050bc1095e37786e7052e095a645c027001a002c007886498ff1b9c376867f18cb0a5412b48bd917a2a0a631c02708ea359434e86a112a613e413d806298bf0d5c5bd4c5581de0c325f9c17917e5312e0a881a49643060c0bd8b209893122c2bd4c458c762ada61fc6d30ea530d615b843c983f14146c04bd584062f5260ec5a90a39306e2d2857a981b1da44f245bb804e1b3c29985bb172219b41ac8357008637f425d8445178d302e27584da980f05fc2084bfd8bc617640a7813497f701743134bf3814a04d24b8c0270f9625c43e34bed93b2)) (q (ReplayFast.packedGroup 6 0xb540568aa90ace073458dc46f14d91fee0ca87e30b2e0cb446c88dd11be215445387f905ae0b542708267016e1fea4cac7651d12097c524850b135e088c0098537021e279453d844d074a15cc31486370c82298c52b8597032a35b22b9c5830f9e03c4747456f84060c32226c7dd195e298a115c39b0d760cb463688c516b22cbc429816b07560e645688deb19c9088e087876513ca3a2412f8a49091a1a1428589af065a122451c844d088a004c29b856f0b1a09943b085730b3629ec3c7878d060e0c3453187dd1426295c111822b07361a845768a6d11b21aec5a98c6c8d0b1034207800e8adf1d9412f8a490a6e043c744875900261114285858d0ade1f2a2c6c56512a60352285c0ed1a420d14676849784060c2a141c63b18cd09963c1876084bf043c3b289e504be0cb4193830f1d12043c3b28a27135e0ff40768e83129a36ec3438759058e24240888ced17a1097e744876504be037c07680f101de26bc2c8828304ca29ec24b8a631c96289c1fe8e94892f1d94744825f01da26bc2c880df01e20a0c1328a7b083e02ec077854b144e1f7c1d282d717fe216442986f316122d5c46285510aa6344c07e87730bca11543428a570d5a125c536853f0bb228e435285a303b615ec2258032883f1e3c3c68d0d14250a0e05d86370c921904531837314ae080c2f38551160622540e28813132a03f45138039067e0ab411742658eca03b44d780bb0b2203c406f8e891752289c1328a13071e0b5c42c8b0916ae15444ca80fb0bca298c0c38e6d18ce1034338850b173509967448407174d097e3b28e8904be2c6c0098c550506123c1328649168e29ea141c3330c96388a132c7651d12097c51c858d16363a4c53185f10fba150c16480130a921dbc24784fd0c9214542be8e850b86284c6dd839b188e0f5c1fe88d911a6237c513888f10aa217c3fc84611a6209941b48d33083e0a0c4724e938a86004c31b83330afa123c2d38515135e319c7428a7b1426389c6358a5696371d9412f8a390b1a1524744876f163601ec207864b195621d45478541088a15f474c8e93060e36ec111833f045626bc2e18a27017639b453d87df074a2ffc16b86f310a61a944628a6d0d761dca749ce890c96103c7494e998c96103c4668e938eb21f2a686ce2714ad32ae163820111992c6e3b2825f147216347448d0d0c6e3a4c43a82c704022c6c1868309144e0f5c203840d068a284c00689af071e32ac05d82d70b06214442c875b10be2c241b48553047611940e18e9783b629b2749ce891d221034101830d0eb232ba686c7650a923a243b78a631a1a21d42a08e91081a080c343830b144e0d143f189af0b8615f43148641170e179c52b4e91801e12340884d0d858e080458d830d0612289c1eb8407068a1f8c5098d9f135d097e3b28e891d22097c43a82c704022c6c466830d0612289c203840d068a284c00689af071e1924245859101760b5c2c0898d10b2168c52b8b091a1a298a12fc7651d12150c62a8e930c9615f42d18a63081e1d94744864b059236ec4a689af067e289c725825e9d27002c2458e2298ab0b24206820318a93a463b28e890a8212242bf8583022226342d585a30c521a1c52b89af14c6289c2f387e3170d39ee05d8a071be228b2711c3330c92002a6fec5910b1a2692466c40f12211d9e3b388cc9ab70fc41c24cd18de61c4c6684ca583b61ec2598c28f0e9d043e3b28763021e29f2466c1830a2e0a743fec00b001e22a23b3c51703060a740064421831e356a199c0ef0a86160a10ac3fb06020af419b83f9037b2e6c184410f8eca06f40788b1d144e06f4325840f0eca2e9c74581bd081e0af4078830706721d944e582bd037a103c0788307061e192c0878215174e1d9465789af166229ea10ac765066608545314333837a103c3258e7a842b043c3b289af0eca06f403d840f057a03c4186830706720ccc10a8a5686671e3429f8207037e31da10ac1bd081e192c5d382bd01e20c1c187876514f61d943b3821484bf2e9c53d418989ae095a0a1c395118a233459788350ff22d0470a826306d2107c210814309ca0a0c0c48802837b32943fe840d080e06f458e810f163218dc1eb8765135e242c4a58987144e284c1b98a4906661644655898d0b02160c5478a570b461d5c2a181ad1472097c53d8c670a163a4c71188eb0ce21edc0a981a484bf164419987df072a17b472488d911a6237c447885f0ff21184689854f06d2107c05c80b308ae097c5524cab8c6e0f5c56085070a1a38ac3b2863718ce29ec3ef8b19149218dc3b28395195621ac462841f0ee60a84356875099570e545978835168239241b585e514ae04742ed4ca58ffa103420383d7037a2c740878765135e289c5318a1306e60ccc3f186491bfa32ac53d890d1c8e21ac52b8b2f0a7e26345a0850d19492a3e08885830a8621d23fec1bd163a043c3b28a8f0ffa289c7368e8b8fbe29ea547c2bd037a0c1c19c830f163a043c5478765135e289c4e58e6d14f632bc598c7651632292431b878f0f1a2d345098a570b460e542f68a390f4a1b045984a8f857a06f41838339061e0c3458e810f0eca1d9c54789af144e272c53186490c820a6c52b87c90f061e3c10a8a7a9a93192417c4a8f857a06f41838339061e0c3458e810f0eca1d9c4d78a271396298c5d38a7b151e) (ReplayFast.packedGroup 6 0x289c1fe8bad00de26bc11188c50ee61ab43608197046a28e2111c7651d1201cc0a180e10c5e18ac0b081af144e043c4f28b2f188e284c3c78e1e835f1d947448073028605bc08789e50072272c19589871296242c1d28c6911b2237c447885516a61fe41d082d50ee6071c1098427122e064c4d78d21035e29241408d9a82c31d94744807314f605842068ba682c31d940398e89045629ea0a1c7dd0fc629ec5d48a2681c31d94039816f021e279401c89cb06563a240708161135e088c3b986ad0d82065c51c822b14f6050c451865b032a289c1fe82358f961d543ab841f149208ce2ce8c6284572e9c5a3840f06e5088e46288cb0286229c53d865b17520654513416181c21d94039816f021e279401c89cb0656261c4a5890b1d12348452481af0ee623144658afb10a620dc0a188a70aa235742a785c90b8e29ec32d8657027e137c08e816108822ea45138e670742358c601882d024906be07689cb0d8228e42d58b4d0b02122c1b9840f0f9505be2c285971cf23622070c073021e1d944f2803913960cac744840d01c2226c41b888f16a6228c0b789af01da348452485890a9e1dcc32b8493147216ac3988b4d0f9d038620682810b92171c08e80e11426363c09081af041f1cc43e741af8f061e2c53d8a7710c2132426281cf11c9038620682c50f1e390c7424073821e1d944f2803913960cac74486290c6e192c324864114c60dcc52b8281081a01cc53d87dd0bd2050c43588a3118a05bc4d780ed035e289c1d28c6911b2234c42a883307420b5c16a85c90b8e026409f81c7023a083c50982c50f1e03841c5420f930e252c4858d33041e131c2608d62841f261c4a5890b102223942618002835f03b42f48281130e252c48589e51d060d045098d15129a361c1cd8c4710c2242446c88d3038e10fc42a883305ae17242e38d8f013204846b18003098220420b7c5970cb6195c3b981950a361ab4513873105621d420a1cb2f106e1e9462385c9071a284c08e8b4e80e73a243b286490c960dcc206807282772ac434640e185260c32039c783007f1cc43e440399d12043c3b2820d04be27944858987149214dc01c80730c5218dc32586490c82298c1b98a57050210341018c5510ea0b1c6dd8e6b060a0c344d78a27061e037c2b88597032a038453d826503822d14509838f007e17942b180ad05ae2da407d403f8eca284c0ca87e30b2e2284090803e81c31f8c1d285e90ff61e92039c0390eca097c5248537021e27947448d2100e604ec51c859d022215ec2be80f101de0dcc5f08875058e39ac513814314f60e9439887cf0f16163453b8455094611d42508a6d0dea038446c88af0d1e0714157823282871e0c13287cf0b1a06e414884a3094208ca09dc0390eca3a24248813b00fa01ec0788cab091e2a3a09dc76504be29246908491135e166403980391d1204ec247837306660a041018875058e39ac5d3876504be292469089af18c2166c5318a27032a1f8c29b8583066601cc08789e5065a3a2453d85730f1e1e345098a570bd2391c01f816f1b5d04ee74480730e5e1f32039c10f0eca279412f8a491a4226bc1968537041a3a241eb8407081a0ff42078a1306e6289c1c781111472166409d859b14c61f8c0ca8d9510da21ac437885516a62cbc41a88a705aa0e643b98369035e01ca09dc76504be292469089af0a6e3a24207840d06e6044451c8599008a13f41fe8a27080e284c1eb810f13ca0cb401c89871296242c106857b0afa2b0406f80ef05fa0c0c43a81ad0276298c1418a7b0fbe050c3b986ad0d763a5c11a413b8b320e3c19687e3032a3654436886b10de209442a8b53165e20d445388d105aa1dcc1b4807384c201ca088c59d189101ce3f18765130e242c35d81d7168e20ec53d88091ca22a6a01cc76504be292408789e51d12088c01c83d7080e10341fe8a1319da0444513838f1a42318417e8303064e26bc2c2859b0b3a298c02287e31b2a21b442a8b5305aa1dcc0e286ad046900e6111843f0eca097c52489871296242c08789e51d12142c4d7832d00721d543c1878f0f1a29ec5098a57073601cc63085850b3616745318a390fba17a41158aed10c229b446c81c508de2d4c74686a080e71d9474480390f0629ec08789e50f1e284c1cd878d14ae1d6412f8a490a1626bc4c3890b041a18a431b8ced14c6080c3ee8e6b15da1fec51340399d121d9412f8a490a1600e4513833f0a9601cc53d8ba90276192c67683c9055a069c21d40738eca3a2401c8a270a96298c19f810f13ca097c524850b135e0cb40098537089a083c3208ced14ae080c34382ad0bd201cc2b88a130b1a218423581c5008a08ba107c7651d12097c5248223002614dc2b9413b8a962ea43db84370c96083a01cc7651d12097c524850b132a39b45318ba70eca097c5248223002614dc08789e51d12192c3208ced040600e47338d85027604dc720861b0892159a01cc765135e06543f18597065a213c45288ab104a21545a987f905aa1dcc21381c50d5a0a841198039008a03fc06f8ad6909f1d943208a5719da18a40ca87e30b2e0cb429b820d09c2196c32e85e50bd6146c4278bd110a60b5c16a80ad03aa2c6c2b34bd1918a1dcc35688b0909f0cb43b289871216300c404884f17a2214c43582a697a30cb421f85370eca252c48582d71bd6))) (q (q (ReplayFast.packedGroup 6 0x226e2eb85390f1a08ac0bd8751168a19143e28633095a2cc4007800b026a017c44d4be1869e0bb2256c4ad09de14d25a2c5d70f1a08ac0bd87510a72176427484471137133c23d469180662f3a2ebc5d7168a226c3ca8bdf10c61b3c23e85450d22003a44dcbdf10c6226c31f8bd180162d4e01c8d6e91371e545ef889a968b261c2ebc119168a175c5a94b75857a2e925a9cbdf10c62d4c4a28b690d212d4e5ef8b5296d315142a3807896a714fc2f045d790762d4c0bd8a8f0962175c5b44945801e002c4a2847e96d31d5c2bd4b53968a2f7c2ed811903061d5c31f800f001611f425889048ea3027c3a84b4f8f0e1e344498abb950e28bc66a8abb0fe638525a2c29d051e26543a74b218ed229244e58a6d147227945318655135d2c6e53a8a5114822a1c53e8cd51b6229aa560c78d0d752aee66b8a86956728644f58a2d19e62742547c47d0902004c4a24995895a13bc240484f80be01841e8483b8942111423e4119909e046441d88d1001a261e20484031155242e53a89ed140a274c53e8a2f19aa0c4c1d288f29157336c665484f823220ec468800d052a0a741808539115619ec34d847508ee2c3c4278c7b0bb21b0c180800d052a19ec0e182c711960a3c14e86330a6a1d3a468c18302f62f742ed879118f522ae46886cf11561aea427c755109d24263b48a7a91a3005423d84ef10dd232e34380390ed62802455c78d115619fc45048ab8f1a0a3c14e807b10760054008822b026a017c23d84ad0e9d20ee08c8015107622ac33d869b1196003409881830bb631ec268879e91970b2c14c88c584a2070a45ec40908160032455c83b023200545ef847d11561b3c0c1800d08121aea455c795113714fc2ec483b823220ec362889a91430a7414a86e89137046441d84ad17be218c006886f851e0a743a7483b802a11f423c867b0d36017c274883b10c7060c0bd85db8bb61d5c2ef483b801a0c0441d8295109f1d640e1483b802200341808135052a17843af81c289bf103c206800c8233046426f84b1094218fc6304751829604d226fc7510ee6137a3fec5110e9d1dce36186bb807229e43b48a8489bf01f426f81190a720054008847b00be13a409a86ba8ea3046429c878d0c8a17642888c6a899f12c42b14119802a1dcc3a884cf0f3d036e08b811902a2036a3fdc53f0af51dc673f833705d51d4603e84df0ee6005400886c508f2017c09a877100fa004402f81350ea11e7e3628478898f131c523477389be01f4008801508fe017c09a8bdf0ea21dc631f85de8ea31d5c35dc63f0bb5124e3c6849289bf1e5416584df0a722ae435d46ed8ed229b2375c68d199e1b064f381d313991aee31f84df0f2a14e42ec84cf002a044423d46a1842622f226fc4df17be14fc35044938c8a1cbc24946a18f2a1a4631f85d88d0f00e454245bd86a20baa2b9ca7b0a171db450144df8cf60b2c3ca8bb0898f17c453044c395361e8450f84c18be2288a249c5d90a7211fc23e84ef09421462226c4ab09de11e221fca7b0bda295a20fc6ed0eaa1baa1f4c05f00c20f4a1f3c6c516e90cb63c885451c190c862a38ab2855b0f9c1f48a948543079c1a582f285171d6c2bf857d0a2637ea0c5c18b0cb605b407f42838c7218d4132c00d0ff909861fc843a84bf10d421c8341034d08d61e5871b0f6908ae29c8aab18f61782111c74f0e920a2c13686c70575084e3488a2b0faa2a120d7c5330b79064e3ae82ee8287168466e410f8b420384068856309ea23e400281e305e500f60c98195007903860688e0480e7047c680403980720c82037c64b1a9100e6744810f0eca01cc03780e114f606bc01c87df028506be2f2878d14ae17a42f68a631492348458c859b1b7e03bc6e6866e807301cc74487cb00e601bc2f287651d12038453d821314ae14fc2ee811d021e27940d7879f0bb200e44e5832b07ae101c20683fd081e284c513837306d6143443188350af621545a9886b0b0a0b5468c8772842717a42f68a63149232bc58c87c7081e03bc74741af8a7e177408e87cb07ae101c509839b15de065e415836a82df0b1c03a40e180e61d940708e8880df01cc744876500de29ec070c197174d01be3b28e8900e601bc52b878d01c2050e70f8a2681c31d94744807301c2298c0a1816f00de295c29f810f13ca00e44e5832b074a31a446c88df10aa2d4c3fc82d50ee61b041098a39122e36d44d740e19d121d940378a570f1a01cc08789e50072272c1958e5d0a9626bc51380e1035e29ec1d28c6911b2215416b8da5015a2aec52441af8a7e1e34736860118ce2c8420685d90a220dca070c1af1d1501be039810f0eca279401c89cb06563a240708a6300de1dc40b089af035e29ec3ef8a2707fa152c5d687cd083e1cbc524837301e22c62037c76501c2298c0398e8900de29ec0d7ce6d032f1034115406f8eca0384531810f13ca3a2403788c5165e311c6348a13144e1e3c2a5406f8eca03845318073021e1d944f2803913960cac744806f144e0e9463488d910aa24bc5368161135e369452485371632166c077858d08ea28e43608c6c82c303b42d38b4d0b0232bc3e3840f158101be4e583fd0a962eb43e6878f00de1cbc50989af06e6311c1cd80f111b22c6442a8da514910386039810f0eca279401c89cb06563a240b7814301c218bc3158161035e) (ReplayFast.packedGroup 6 0x2286158874e902b002c09a47fb802207b2250c5d915ae01f463d437d86fa104e25884a10bad0df63c68db308f613d4680432188261e945e2881484532fb44f040a784521b0c05340a9869a0bb2053c0a911423884053879504521fec2a2844906fa0dc422283210ab21e7a190c6d1051e1d840f78320914308a405484f5111b1b3c24047fb845202a427a85188f3f14e473787fb0afd07be15f81ee8a331b0c3cf4229814e02a4114877f077a223435d4229932a02a427a80a70452111c22287950a8a0df41b8846f0d7615143ca84090a32003c284852d0bc6053c313437d8892111c2a287950dde2284548837d0bc6060c4684995815226540538229088a15643ca85450bae112457488ca97b3093c3774995814e08a42238445132a1aec28cc4090816003c322872f0a311fee31f8b9a86e3060c1b8422984521aea0f7c2cb03dd08a65ef86c704510de63fd8a6915061f8c5164229814e101c3ca80a908fe0de42058bdf0d2611d402385fd07ee18240d4855f09ea1a6c267835f023614e4320822917b215f25efc0a908fe13d4550cdcb0bad1fee3fd8a2b0fc2299a3fdc7dd0fbe288a2ebc6410ff5133e15f85d686f302a45988bc686df05fc5cd432186f20dbc13f40a786421b0c053447f8ab22a82053c6bb17be0c8434980a9014e173c3e28d7c849b285c62389e8814f2f7c3c883210d262284054853f0ec211fc26785591c4215f40bf80a7049a00ca23fc7910026135c23f44cf979a2a842674cbd94d629444f68a2f170e26da637c60300c52f7e19086c30d7619045ef8545088e02a400981190bc61e346374cbb82b2056c1784cab8672226a5efcbdf18df1dcc1904bdf81520c843498bdf0a721e341b885590c1211d43fd878d0a7214741148c7d0bc52f7e19080a916631b145e6442d885a19ca3b8c2bd0ee1261e19d889a91a3145c007424d8f220934006867f197522fe15e8caa8ecf0e6c1ca89d88ecb33d44aa8a2a8ec729ec3b28a82882728445a08a2486431d9c31f8183015213d46e583210a72156445f857f17360a742fe84ad0ba21d8c71086cf1ba6369c68c82ff082522fe3b186ba9127224c53487db1459224e3ea87d31445212653a8893150d1d9e05484f51b960c8429c85590af51d8e05483210bfa13d43b181830f8a191425687671662003c3cfc6cf08f51d9e3e28b31007232623b1c78d064214e405487630026111c23f4763864202a42ac84f508f6133e25087fa88ff04642f1437180fa05ec63d85e2864302a427a8481178e26545ef83210d9e1aea190c013023215143c685e303061f143228b31001d04660a7817b026902a608c80a90f2211fc19086930d362284267846f11a20dc46dd8079117d0dc63c88e7d17ba093c1b88b0f0e7e09fa267c3210d8a133c0c1847f01521e4419086931142366c3b18517117d133e23f80a906421e7c26745d787720bc2190c9870bae234423f8321109214e405481190ece12c42358dbb12091d9e4688db30ec6145c3b38c658ed20dca4c3c641064121264c3847e8643175c29c847f01521e4408c832d0642176401980371b6612c42c047638f2235f420f875b06fa1782267c7910bb2176c3ad837d0ddd11fe23f84cf08de046446880a90f221a4c4508763109222fe3618bd08ec71e444508bdd128a04d402e8c65161e1ca445487630d8622fa267c0a90f2211fc34988a1023231bc0c18849001e133a63fc53f19c931be054879108fe1a4c08c832d099f1b1426749458f22151c65e800a90c705ec03a85470bb9133e6cd8deb08f111fe4318119015211fc46885390f222b5c637801300162aac28b8751099e2512637c863023202a423f88d10a7231bc2588ce498df1e446d985e1026a017c02e8da704ad2da65cd803713192516637894508f52b5e29c85d90bba36cc3a884ce90c70464054847f0a721e4414e8dcd152231bc03b84b10942158c04e8ad688ff1e445ef88631b9a11fc5b485d91092145c6f2894580c231fa23fcbdf0f22251400785e108fe1d6c6f5c06104ad373614e824918fd31563ca832118aa17626ddc00b0a1e30ae3ca8547185536d63ca8e3c9b4b303c2cf809d0afd2f6e2c1857b0b5a0f821bdcbdb142502a61bd86c30151366e274844708f102a605486ba9b132fcc2ed40a986f60464349853f01511e7e27484470f3d02a63c68641015135b61b58a169a930af470583089a1b0e3c1b5411382260bf408d4c6d8ed2289a20dc07f082102a63b085dd0bb202a462a437b8232175c29c88d108361e54115813318aa17641bd83f307e20fdc31f82650ed62af21bdc5d70a72106c3ca8119045604cc62a85d906f623446368d0d083201dc2248d198a721d82686c5390f2a340632085d898db1e54201853918da1d84224859f120931b631f8b5298ab31ec2238078968b1e1c3d9489b857a0bba20dc89b0bae23445a28c6d083618c462a4cab866e24c25a2c89b0bae2344636841b00fe0a741478b4498db31b444d8cab0bad339631f800f00162412655c6bb15c215746074c6d8bae234444d841718aa0a3c14e807f0c622d12449c893145e27b45208cd517c6274a631c57f01da3184484c909150d31865a787691396284c53b8a6d144e298c4d7832f0dea34f2468c07d11a1315603f8c7b0bb6175c29c807b0ea2158c147829d00fe166c5a2c4ad0e9d)) (q (ReplayFast.packedGroup 6 0x18a1bacb4506ea18c435786d10d9e1b0c046844708920ddc00a8013014e128428488a90902017c03081ed16621f8c21b834d11d216b45b0443780be1f8c1f48da50eea10dc2d68ce0915314243f184490a8a22a43c68e830c8e390a454cc89115521d63ac830689430234223844906ee0dd431886af0d9e1b4402386c30a8a004c05384550d5a21d4250848100be334c7038e830bc224244558c3318c11286357859f094114263c686450c8e1f24398800e89431abc053808d00261514223844906ee18c41ba88750da21b0c22284550d5a37ac2508c6319b6142243ac6cf0d8621d4240805f1662334c7418da50eea22ac2b8830690eb167c6f58da486ef1e441bb47e391262a1c53587e1145d0dd604684470a8a1e542248ae91b1a22ac32287af001d09fe1ba81ef04fd1f6651b8a470b1e26b214bc791052d1abe0468eb5088e151435747d79d162c5a357cac10bb117563ac8bd48a132aec50d447d88fa2a1451587db14cd11f623e87d90fae288a23eca6b0fc628ba209c9dd03a6270a154c24705510f564f189eb028a279a1bec5090a2e1d3a1bbc5451b1a397c14b800e81ab1da4531408d811a14fc1be879508260df43ca87b306ee0df4462853f011a17543ca8c870bc204ac61586c30d9e146423e806107aa058c06a8c0e8bab0ddc29f837d0f2a029c2ea8c5519220b2c35745d58c821e54643887505960e0c274c1c10ec10dde046853f06fa1e541bb84138bb213a428c4377814e0df42ea8413011a14fc1be87950d861b3c6d985e106ee107c39488a886ff1bbc1bf87608827029c1be8795082622a439487e491530234361837d0d9e36cc43acc2b10ea1da445445d58f2a1a542ea829e89271d743ca85d51905104e1658c12811b3ad4046429f85962ec2046c08d06fa1e540538c4d0d7507fe15d874e811b1aec5e3808d0a7e0df40538e830262104c3698db309260034398825103fe0abc14f4413811a104c36b48a18e622282349ca7f15060514538408d8a7e0df43ca8693011a2f1a648c7950bb21774274812b00c52f1e29f837d18aa321c6158e1c932b26544e84bb184aa0e2a462c37d0f2a029c15f88c5176213d42af8e21077232442674bb1918a14e41be82bf0f2a33d45d88bc7096215743ba847b05de1d8403081b90da207b25e3c8c50a72158c0658cdd06fa1e5467a8bb1057e029c3678db308f62f1c651863f091e34641f0857e97630afc5d84cf586fa1e54462853919ea12c42ae8eb1178e3ad632086ba9d67289437a8a289d631a6c757c477099d3a9e15f876099eb231429c8563019638741be8795118a14e40538cdd0ac6034c0658cf51d5e13a42ec8471008a1b5c6c6863f1d4d3abe15f83b900c60e0c1258e1c9d4f0afc0ec800d04a207fc157838305ca08ba67ac539057e1e545d8c6930ec123161be8795057e2314258847d0d262ec2462ccf508fa1b3c4624ea38be2292a462cea30d75051666787f302890816006820511893a8e67a883b0bad36263b589f499eb1b0c67a4d1996860cf47458d18918b23140064cf58d761b140538e9e91a318cc336437d9d420df43c388d10f650df61be8ea31d423a9c05386cf0a3236cc02f84f519ea167c6c44da595c222aa6c4c5390ac6362431f848f0afe369406a80ed115533d636785190da233d4701c34d165533d627a806100be36cc4278cf50aba1dd44ac4cf59662380c29c856301963624321863f091e15fc079833d19e92cc63ac8b30969f1e445a74ead8a7236ec1158c7b00fa1d426c4cd890af93a9e053837d1d463a847534eab94da272c5138cf313c937660e98dd919e53aa63f986889d4f14e43c686cf0a321f2c6d9805f19461f2432386450e62205244dc2bd067a226c3b081b912613a9651383d913f93a8e1be8ea10d9e11f2750c6c306f9388e5248e2314f5340617882eb06a6035a598c75f0bc2363463e437d86fa1aea23fc48f0b010df6680847f06fa029c59884751d3d1d9e3d28767141e275c2b58a069d3f175c5e08515091d39ae3b38e6b13ad3a7615e8d1500a13a6e50483df14393a6617c8b9b06153a5e289848e9d2b02940194d4d9a9a286a58bc53f162d3a4e50c8a0f0be2282a746ca1307be289a745c18102f2176a680cd010d75397e3c884d51cbd0aa6154827e967300cc01a8b389d130af419c82ea9d071e342ee85e10c8a31ea73cc75f061a0be472e80349a0339e4680428786da0dac14382449cf3191c3c680a70f9539ae1d28a069ccf1ca43e64d019a021ca40538bc0996705346594e438ec21f2463e873f029a052421c4d019c86029c32085390f1a3402721c53f1c8539763af8205061939463ee89789c871e341be86930d8a366c23c85e100be31f43b04e3d9c7a27d2720c09d006538f61ec8a1e9c4717c453142978dce0a5c377411788ce045c1aa81a882df0b240b74d018f9e38342ec44a1894208ac68085629c1b144463d4deb8f1a128411585630c8e1d426f2ca0707ca27ba6bec129025e35f40314dd38afe1d84077867f006536ee2ec8d010bc135f669a80749a330c1c1828033040a2e6a680c17d0ea133d631f86430afe25345cd8d8712090df61be86ba99cb299c4d9858b14992fb63ac8dec97bf28441ef8a24978f36cc23d84f50bb12b5e50c83df14592a461b082ec86fb14fc1be499583a627aa468c607178d) (q (ReplayFast.packedGroup 6 0x21245c98a7d0f221b44367818916be2f6c2d68b20831305c436788490f222d7c424879102e21b4436186cf0312095a3bac8490f2205c43678af102e22124367879116be05c4361884917261da453a86cf148229445438a1b0da2274c535877513da0e6c32a8c19136e0c4c6af8a048eeb05c44248b930ed229445438a6b0be21b0c50d86cf14821dd45178b770fc623645a04b7794a229ac2f885871a5629d23bac17110921b3c36186d10311095e5ed877504ad2bc62cf8bda8d5f16fc681445388ca0bb417580ad038a2dda12bc53f0f22320456f84530a3a178c2ec814f0d5e1c2c1e881ed15e2095a5edc53f1bfa15f256fc33d15bd062629f8791069a320456f84530a3a178c2ec814f0d5e1c2c0f6818904ae00dc04f819288a714fc3c88c81172e160c5ed84531a0e177472084d10d5e189c0ad895895bf320415e889b0ec22f3c33e8e40909305b40b886c30da21ab47218e811092284c4e58a6d14c629f453b8a7b0dea1f4c2cf877b1a7a27940e98adf15dd34f618787d3069a2e345138d3d135d21260b689091d0205b40b886c30da21b3c73e8769143614e42cf8acb1cde147468388491a8f2d94455484999aa274c42489ed15c2351c5024e819c8605b40b886c30d9e1ab47408a6d14c629f453b8a49147229ec3e986f508ca3a0e7548d2c9d0305c43618e4302da1b3c58dc769163539f63b48a749cbf1da45204e5b8ed22942721c1711c8614e42fe85b10cda15843a1808c9c87396c0b681710d861b3c3568e43142629b453e8a77149228e453d8a2708ca1f541ca81449c8705c43618e5b02da1b443678e430b4a2d7c5b287691091396e0b88e1d1c8705b44554e1d8b4a2b82708c48f02fe381e00980f296bf169429f8b5f1bfb15ec28e8d069bd714e4303891a8e3b1c7430587b29a0f176468385e29b870f646cf4025817a00926c0c3ff080223120cbc3951c2a0f640cb4d6f8e3e077c3514d6783ce32aa20dc07d0835356e03e801309a604d42f14c8593f227d44ea8d27133d13ae0528c850bc613ac2ee497992f21f2a0b8c16d0d7505260b8814910292f7627585e296cf2d9c5ee491f89aa247a6a3c39b1acd2d9e3a88e3290e70b142038e8116cd1e7e006800f10e5131e20387ca82db19040b684c68ba7174c3cf436f99e6270a0b6c78d0a7e165c0b68a8f0f961cc41b74d2580fa01fc39784110f99231e40a800f118d131e3c6853f0c82165c54787cb0e62131c0e84d19881a1f224bcc731081e25e2263c6410f1a05fc0bd8d190bc50ec61908e93098e0ec437a8e15143e34b45114d1982da1f5a67ac3550875232656882288dcb1d6c09986e51191165e3c686410f8d114e2a2845281cf039c0194025816a00922c8c5970b22291266cc77f056610d2669c13300f1328e2db8560992309e413b822e990f289c19389e497ab14fc15e8d1f00e2345431f86430601247e48f8bd49907351c7104c6f82a2054c1764c638e9e360420f4c2f852a0e12473c7870c0e239c67f87b310d230bc0a6822b1c65318638d83c70f75230600788c098ab004406b4c4d97e20b343b04c41867e0b8c4a68b388fe7022c043865e85c70b1c17146f98df21fcc1d54c2b93ce0e6c50a41898f22005433e8188982719f426b891e97f7284c5a08a2697ab1e447108e7c978f1c24268852f08e2181427d4425810e02242124bb1801634925a9c0df01f5114e33e8452968b0a947084a9384de2a4a0d7c1a3035d2cc60b8814903492c5e2fe8ad8961f074c6ba4b0781de122401b45999bfa269c2cc8a30951716dc25440e581ca00ca254c539151505b62c184a90af905960b6816495830e6c1b4416582ca03fa0c7c18f10051a6634c808c95770b146ad4ab79c422f72550c40b0812002c204840b16a52a3e3228ab695031cbc3a748fd8a4e1d3a1dec3bd0efd23562028403001923261668dc2918b002c6b748a9858a2322446c72d04a62c3a403c5ff18dd1f5e28e858283a3003c5cd81d08f3f09c471041f7838e07dc40346c189a6003a357c06117f512c617d858286eb31041c4829504b1092e37e8802848f14fc2f181330496091c01b848d014d0bee33c867b00650aa61a68930814f151400781310bc5023615482fb014e023427a84810962372c1ba45db94560e944f440a7814e0aa604684f505f60aa22ebccd91a9907be0748e98814f2b040538ea1088e07bc2228d1d0d75173e01c85cd94f214263b68a00814f1e540f780a70d861f2c35d43d59502279c3e88a2885f70bec0f7808d09ea1b0c6e58e6e85f71aec046855909ea2a84046846f08ea029c35d85591d3d0b3e01b80330b0107be04684f51d6a07bc154c6c3111907be0f78eb5011a13d42ac855f0c0e17f432086430fc614640098e5b11f90a5e53786c1160907be75a808d0ba6173c2e885cd09ea179405384550d5a1b0c36786d10a32372c6d38481008e004c00a85590c12157c71086070bfa1424321879f11fa1d8414b81ef0552226c5b080f31c0e2352154c2cf05f61dea0f7cae9048e0afc0f78573070e0aa4485838d0dda1e940a283d511b227340e98b0686eb175c35d408d811a111c22486af06ee0dd42238545002a31542ed84450d861b3c45487d7151d10de21b89ea9153111473744a18c7e190c0074437947e293c4e88a7314d219544da43b19d462992154c3b10552) (ReplayFast.packedGroup 6 0x18345138a23145a2874514888d0be235c451286790cf6233c76c891a8c1b34b43ca853f121218344f289e113b6279c44685f11ae2278c33c867b11323b5c48dc13301de246c2f1460d81aa392c3b489ae877b0ef41df860d10d10dfe696837f1daa2c82774ca1d134626fc512865513b13b66321863f058a0c5c06e88ce9daf190c31f82c51af2037444c4ed59a5a357c4554d9d8dea279a696c02111550f561ea8d2d1b3a28925fdcbfb144936461658d908e6f0d1c4cc834f068e266439b4d9d8f421f441ea86f513c5366e29f857b0afa3b5c2458ed8911b2234518858b134922362c38595134d128629f857b0afa147476a437f8f2a14fc33b8d9d0e0a366c446837f0bc617842508bcc9dcf23bc34e4ee586b62e52771ca0f148a288c4d589e1071e2faa4aec95d13393b8650f89a7063627d2557caaf14113b7676e8ad29dbf2f54076834906ea036a585cb0b1dbb0c045a1460b94a2182c5354edb868e2e0276cc3e11817178c60585dc8e6f18fc321857105f21cda3f3c7e712eb06fc1864449897211244ba434f8c7e190c006834e93330b14201899881bb04cc3ca853f1abe03bc20180ab070a055c06e4ed78a7e15ec2be844b1dab0f842f14ed38a7e15ec28e85d8974303b45d04d5f858a357c07683491a2a18fc46a8bce9da30c041844035806600d41844ecf8b5a14fc6af80ed1b6a18fc6fd857e9d9b10ec21a8153034d37de35884528b7b079c2de4d9985ce0e22372c1330eb61e5437285e309a20ee26c4c05d03d21c425fbcd8914a11a4633b833d1b32386c361870516e637dc34848a985f2003c5cd8abd11522fda12cc27104b13b2e38e87e29a7b34f45434ec9858a0c126cec6c31b393b1e20587ca9d8b064432d4737858a1cda5f8cbf11b310ef63ca87b3077a1ed2553c6d5154d029e26b80a683770b1418381bb0619386e33e8e1a9d871e347618a8f1932360401f4ec38f1a1f2c5478d809b3b19dc6ce4ec18de61d2a260ce1509821e8224bc345092d19ae1ab866b18bd3afe5178beb136d3ac65128beb13591cd61ff87349d5b0ffc01f4e81881a00fa44ec00b001e003444e4e5d86b62e02723c9ab0fb626da721c38f17d633cc4cd471d8d861c743bb4d1d801a0b1c26f8e5d0ec134364d587e1134520e650f87e11489075e6018805155220e405a82d705b60c8c0eb4c7f87ba34323f7c0bd0fdd180605e8550822f010408b42b38c020aca1bac01106e90d3e3218c7e8033021c00c410f869e043a5e9c78d1a390dde26b837693131e2c4c44235846a23ac7224ae395c62f4c40741178b6e045a6cbc7e11c8d0dfe3c9837e96db1acc5b643758592390a01ec2bf06e9006600c803c996301846cb44858d721212439c2bf1961174e3c788728ba317442e940a78f2a029a6fec55f1d59218e0c18862840b0b1c10240098b1e0022087c537021d34763208d1c97ab0cec5ea44c78f1e131a1bbc67d06ed2f663c98bd8951f1e3454744b18eb612c26b7c5370221058631b8160930b1e2c4c245d786ca175a67fc41d1d612dd633d8d6e8bab0fe42ea429f8f260a7a22fc33716e90a0e31b828282730b0409c4447888e117a586c27d161930760438089084d2fd60c6865a960f02641434aaf9d3628d450e89db1b3e269248dc57d183a160a48ac5a90afa2c1c2bd460b9bfa29d2227ce810f0e06242278cff0c02216c30547ab8fb62e1a227ce810f5634ac3c389150c022fd43d98aaf089e21a248ace81031214fc42d860b12351c763c389150e261c743d986790efe09e413b8bc3089a1d4a305c7870c1618343bf88690f6a09dc75ec753196e14d275dc9e113b21f6c4f64eb9942625263b689ee8e3b1e1c38e8713129134de4fa89d513f234dc4cf4e8183122bcc75c8e81068622ac0c487d78fae1dda48ecb411caa2472740c1891d023ae419e87770fae22aa740c1890eee16b43eb87e315af3a044b28a1915ae293a4b2c9651d011f5e3c687c70f962a3c39887d69d033a045284eb983121de24b2c76912c93a0651789ed1d022a1a5b9c1e116e53ade2df8aa69d6b1c5c34e4eb19d420c6c4ce4ea983c21ec2751c41b0f9d37be19e87788cd70ae411b8239036637bc0f8843d04f619aa750c311062a268a5dfc8df0ff22efa74fce4b13411f5e3c6853f0b5207440bd817f0fae178a749ca2f1a7a27b2746c09f0296035a745c6b31ae93a065358d3d9c9626da5fdca1d134602ec69f470d8fc6284c53d8a7d14c6289c74689af17f6395448645df89f213c43a945058d7227220c4c17103121c340c48171041234f2227c14d02a6113c2ef85050ce134f60b886c31a79390e0778bce9bfb27b452089d30caa26da69ecd3d115533665128a1113c629d45238a61135a0f7c6cf42b38efe18343058347101e0acc66c843d07f6069a69ec1710da234f40b881891bfa284c5248a6d1396279436787ab1472289c040c38f010137f60b886cf02e2357c29f8d3d03121e1c3d5891b0c1a21a43da838d1cfa2ddc3b48a4113a6294451789b7065e306269ec1891a571e1c11a877f1c89313e1898329133d2dde3b489ec84170a641054ad794d226d451689eb15ae367a5afc67b189d2bc603a807900ee231a424c5390bfa16c42b040a1858202823cfc46514811dd613a827705e1095e005879e831305c436788490f222bc43ba81710d86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65c47786a5038a07943b287630ece08a446c416d814a1e342ce8d9a822f06a42db811681e710240e886050c1201ec03f864115ae05c429c878d17fa136c228816d15ae02940b8873103a201ec320878d0a7210245fe8609026a14345668bad11ce253c55080f313192a862db8de88813190420441d18c8202943c681d0929f00e457c89e9142e29c45158a79116e273a1afc1e90d49065e01c8a1715062be40cb4115822a119c020835e846f0d140208236822f045c1af8114923f258c6e2895e91a329cc6b989d08d272c346c145b38b6e253a2cbc6cd1cb115be206856e8a1b14342258c0a83a314e465181d08a3b078459f44338f1a102c0988270814b029417fc7290b2d0bde19685d90bba1344094870b1af909b655087ce84bb1ccc26a8ac5123d074629c85dd1b0a38ca0c4c41f04da1d32052cad70a721e3432080a51bd6165c3e5829d031207441bc41898bfa166c76940a5814a06243c685390c8217f42ec8baf18d638345b38401173d07262d98dce83131e3429c8641014a17f42ec8b13031214c429684db18d61cc4360817b0f9506263c68b130bfa234433885b31661029656b80391d862b5c01c88e71506299c51e86410f1a28ac2198bdb0312285c2c285a1072a26cc05285e51c4215642ad825d05ee173c0e481e90e2e1a920e4c2bd032a29fc5418a79131e25444898a710f4a1ac446c88dd11be1a4c4578825114e1fe422c8d750cbe196c0e2851f092a0bbc655830f139e109c0b280ff02020a8c0e48097152d0bde0ca8a17072a263c4a8891313d2093419288dd11be300445387f9016e197c6ca8d330a3e14846d640a595ae1e345ed85a1136614e42ec85dd0a3a04742c183e102f202943a88e8f05ee2f041eb82fd05fe0bb44f48d6d1812330a219cad70c8210cc71088a90b9d10ce29c878d0bb217746758ed30a3a04c42d0858308660f820e8ca8f08020742454c40711510ad615a81e304712ebe1fb8b9e91531e3417a82c51d0a09c4398872f026222a25cfc78d0f95077e33d81df0d3d2e5e0068ce888131cc43c684090f9d2d7664c8b399ca2230258dc76d14ed0946165800d04a222f41c14b0b881a125a097c12f1815065e515819714012ace4298b2f06422acc5394af994fe29c437a8a82919300e4533422991be215411487f91192281a56bc78d0c822b2c4b8c9711cdd0ede68384db1816017c5f9426f857e133c1db826f07112b3620687ce95730c8c4cd49e7858e2ae248fc5390f1a191439984d5123e178c33e8cd29333002c007803092cb06a40a881550ac5233e29c88ce929f031c2b244a98b7214e466e80d106a6320c2dc8353095202343be48cf9b76158a114c8d911be21543fc88cf04510f8e6d9841f1b660f8c37847c58b721cea208c78d08221f140bd85e31816004c00a845118e1246e3f08a61138e283c5f189e0921f298c3f08a2691c73aac50948cf874a0b5223cc7b11a2e07ac030847891372e7c498480798de06a212cc07b00ea0b3412c838a8e871e54099874319d51d1e02f8cbe8e872f74471463194a229044f689d3136e002453a44b39dd2288a227c353159909fe3688eb6848f14342594107825618c42d2844f0f2a041c69d8ae110b61282083c12b0c62113c3ca86310a7e16942be8c1b10b61ddc3bd8ed30a3a1b0c36888070bc6091c44d84a1020e19cc29687430e8e37ec13f876091371e54318853f1836216c28e85e30b4a36d47678dfb16621f9e29686728a0b2ecc2828a368cd71b443358eb7008914162828a6c8faf1db44f8473784f607c238ec15108791c36022823882db3ad434e84ed00c5029e03d807d014d04ae095864102da1f5a224c3f70f9506f61a184490d220be40de412b825622aa372c3bd14c504ae06e8d3b0256113c321863f06861a44132cc6504c90dce3b683728d230ac41fc8ecc8c4f243c4a7898b1005134e48389471306200a095c12b11550ace01b80330b0506fe1ab8b5c825703741f8812b058a0d0c68a8ec90f2a14fc57481bf040e0a34149838b175e10ea095c0dd06862d2c07883f1129a3b241628d150f2a14fc39b899905c60be459c84d30bc6176409582b30c4e13c427c82b90da21d4a224c0ed06923b4468a42af882e3a6211bc2af040608da06ec0dd11550ef63b689f881bb0ef469580dd089e190c31f833d08921a44372871d1dba15c43be86cf1636289c4e589af1c460cbc386471d8b5a2f52372c2bd067a1b0c5b9877d0ae22f3a348c0dd089e18fc3218449057a14fc3c8869115bd11263688af90ae22c2a1dec8ab077a008442d8d4b07ab2c8430543bd81ba3b2c361871d077a24241ea819d12c90f56484804712ca16b476f43bd9dca2b5a06ec0dd11550dfe29f8795057e1d846c8803702661b943218579001602ac17281c0869f17c41ea41c1985e0e2206ec37f0b521b3c3be83bd1a5a1e5429f82c51b6a0cf4739834f01ba1124626848b091200dc46a81c107061f9c66085790bb22e5c26d84e71a71037616285a90a7e19e433d80dc869f0b142d487950a7e364470d80dd922a241406e834e8c1b1d4c3a4829105750dfe696837f115614fc3ca82bf0ec2357c19e837500a206e401a867911362a4c7468d9886ff0ef4696837f14a228bc53589ed1156357c69e437f91563b541bf83bd1b6a183444cc7691491183669687950a7e) (ReplayFast.packedGroup 6 0x158c2f287670946237a233c46710da1dac42a89d513e2316c4f744a38ff2119e3b58466893f0edc67c446793f227544cf89f1115a27ba219c5e5166d10462cf85371bbe2b2a1dbc07d03022e1473743718da22ca21afc5370aca163404e801315963a5c2bf42ff8d0e124408a8a5114ea223c17f837103a60d7a1b8c88f14ea2944248811505fe22bc5678bbd06bf274c18dc55301762eec4db42ff94a2161c5358491022a29d453e8a51111e22bc3588acf03a6274c13f89b705ef02ec2c78552856703b406d42ab8b621dda148c5370ac909be5db82a5016e1faa136c5eb1d8909765cc8a5d14d2179c5274247911a28d42c789aa8487278c52a8a610453179c5c3420f85460f6c6db41e38a922ed208dc0d306a616e4700811a83a3077c34e807f052207443a441df8d3a32dc3a981d1895613ca00cc89115f621f4451849f0032197a0d4c2bf05da2e3c069827b00c5024e50b809313d1066e12186e0822b29443cf8a748223045452640318062041c0884197863626ca088c2ff151e0442079c0f3195d06260cd8cf482e3283c74f89d682df32ec680413581763002088c039022219044628135173d05b60988c0a829316444d38589135504d629f878d02fe05ec204898c825f07ec10f4119818a359a08bc40f0d0a002c01a4115947a11945384113948a2a6453041118f1a190410780f3853a1f1a052c71103ca018a019c039145500c605280310c662c5a018c78d00621ca4079811100661f1a079c0310e522b5c0b881130c12388438580f30226388401887290c121c2c69a878d182619040528bc70a72045408c80751afa0b0c06580ab02fe1f3a08ac1131c4200c439486090e1634d43c68c130bca04443208ad7014a239c08b811900ea00e43e783d702ea103c60384110b6e031c08a411980622b5c05281710c82044408987291c42182438581191a6a1e34609853900160aca08cc52b09aa062208bc72915ae1e3412e826c822714e40188a9f02221e34320872905ee2514196800d16d10446018878d0c821ca456681d081e70adc3a540338c8e19144738ad716b900c656b88e700620de43c680331c3e173a019c8e715ae00c41bc86450c8e3b0c0198731167100ce323864511ce2b5c1bc878d1d861f241ff8b388063239c0528ad70a721e340b8864101e600c45d6811308ea11ac2388baf1cfe045c2ec85e30c12388415b8bab025e052408c8438806303cc3208ad7014a05c429c878d022218247108605022611d4235855f006200cc15e8c770d261dd409a8e0d0e5e1a0468384df12e904d605285390f1a2b343e7874d06e214ac46340338c8205b432080f3022218247108605014a044c235855f006214e43c680331c1a1cc439785e31a0e052423384a317a500ce32080f3022218247108605014a044c235855f00621e34751864101e604443048e210c0a0294089846b0abe00c456b81710a721e3401983710f9d00ce29c846b076e302c2af86051c4218240d48c7d118e119c34982ab095e1d32018c0a515ae1e3415f83b91152133c137843305da078c0ee813303520d84018803308cd044e0888e210c1203cc56b8171022623bc1af41138226029407981110c0a18243208ad702e214e43c6816f026a1cc42d941358c0a182405285390f1a2b343e7840f118e2fc430485391ab614ac54586051c422ff409a8af10a1a065c0ee84b70ab632ac021416f814a03cc5458246822702940798a8b0222388432088a902d9044629c80a50c821e342ec81111b560292079c64115ae02940b888e70a721e34079847508e2044c5d68baf022e17642f186091c420adc5d5881506e21f2a08bce0d18f614ac5d58749056e1c82089c0a501e611c423584750c82239c56b85390f1a077c6fe81131c1a1cc439785d90bc6341c0a48609102a253c097837115e2045c123816f04020c3208bc04108cd044e0ef8ad711ce19043c682290bca044c26d87ce822703cc11485590c121e340ef8dfd014a11ac23a864115ae239c29c87cf06e206a408b81130082253a08bc53908360edc08b422981e61e3405286410a721764088c11118f5077e05280f308d6190456b85390f1a077c70687310e5e17642f187431c4204c44548b9683bf190474281d195ae173a079c6410a721e34079822903a231ac39781df0c12181456388c683bf14e43c685dd173e05ec5b3412f825e231a0e8c1df03a21814304822901e6190405285390f1a091c27587cf0b671cbc463859d12d913ae11481d10bca077c56b88e709b70f5c01c841194ce27a450b8a83145626cc1268e551b29091e320816c83bf07443028e210c1208a43208ad7014a05c429c878d048e23bc0ef8eb50b6619e457842478c82348411480f30c8214e43c682470e5e10443e54247814a08a4079864115ae05c447385390f1a091c4a78aa1178205ec204c50d0bc5091e3c68c8e845319041148e211152091c0b64229814a1e3456b81710c8203cc2ce8228848f190456b80a502e214e43c685b708123b1c12344098e8604cc0cb85e2848f19043c680a515ae05c407985b70452388445485390222003c5cb42298a7217642ee8ceb02621b040cb800d09b600dc4cc852f1771065e295824681e72b5c4738641014a05c429c878d00fe01ec3988bad03a217943048e2108122b34079801309d6302c08e8751022e)) (q (ReplayFast.packedGroup 6 0x982075c0eb134d13ce4c2898909db326c00b445d802a19ec75442e785ce13ca18bc3c510d21c6c3a2871d12b107460e882750575001618b871300aa1b0c3bb8d89000a077c0e882ba85870b04161807488331cbc00b43cd88320f2c1e68a8908b910663c18418894312c40a4400591d618343dd853100091176475887088331ed43db871f11d50ebe31d83ae87eb1e0c57143f38e8a10f21f0c6770e0a342a1d7c63d002d0b36166807486ff1b441a38b2c84a71cf433a81770cd90926395872d002d07063f4845d0fd505be1cd88f2813f1d5c3ad86e90a221bba03cc0790f260afc03f825303820e0c201829d07c2027c17882ed06fe36443b0816f03da201c33e859f00c2092408384d886ff1d6c2a0853f02f71ba437884ed09b105be03f8793057e36443b0857f03da201c33e837f00c21364124409f857e1e4c0e0809f1d1a14dc2cf8c111b22241203cc793057e01e417582ed15260e0c1c4817b07e6005a03cc3af0f260afc19e83f51526095417887ff0ec219f403a8e41013e0e1420c8017030605bc03c441980fa261420c43f58f260e0c1c485d902f6261400b43f3813e052c74681370a6e167c31f8adf19f50ebe3c982bf17160ebc1a68a9305da0e0c1fa838907e20fcc00b809f02963a341f081370a6e167c250857e8fff150c2a080748f57216c12346d5874a3862172c75b07720b942b184f50ac919663c984030ffd17ae2f38a5e81472294451888f165e154c0518e488bb30e241c1817b08310ed61da81070c3a00f43c485e50daa13e6010820917ee1b443bb85850ef20c3c1048bbb09f200842f585d90f56230475d8e470fb602ec0ca8a5f148237e4448889515f62ac44098b11114604040848659092a12641c68cd10f6923063b58cbc8f5727544cf87ab1409090e4d68243144922764ef8a2114a62e1c4d446d5820e187436a8a45148618b41048a508dab18a4083861d0f121b5463387cb053a102c5a380168dab041c30e803d0f12227436a8a5f14d627b45dd89b71bf222a644a8b110bca26dc0108a0502120e343da86f309f229043898a7517d229f236ac1070da9227627c85850e76091a36ac021094513e636a8b22876b041c30e8357076a327427c861f02aa2c52304c609020d03260648074865b0cb4675807482ff0af419e8bcf00f605fc1038df2912f31bc0d348898b1e344c2a78461017202cc7264873815a0b946d1855090cb10041ff8016902b1d5c62245978a7a14ec03a875b08ea165a0a4c14919c9201e13d81ec8b3316644d98a4d0b1e28f2400c62d14891f3e53a8a610c5a29522a3cd130bda20021fac3f5070515162a3854500e901e60c18c9480ef1e446dd407580ea01e403b801682531e4409485e08e4b074c1898c2115ea34a2387c3590ef1181e52685ed14b5155e2cd857a89630cec68a447986f21e0c23e4413896e2c6431b861301e2394a1ddc6370f990dce299863706e612dc339807b0e490dce299878f0eae168c31b8d250afa19cc0b98016862f1c4c04741ab8082347c0768c1502ee06aa185c64b0c92005a17cc735002e18ec4c042cf939a0d1c4ff42af97d604244f84283881e005a132c2d1071e0b541328e43082509ce51089c519e62952132ceb1148d095e20f85570e9e114429684d884331f2428b87ca82df15f42d48dfa81d711944d24057867a0bb201ec3bb0f121edc01e80eb0c0e041a01ec3bb0f121ed43db84f9007a0afc00880570e1e018c439809f1961015e02e815900ad03ae1dd87890f6a1edc27c803d057e03ac13988f900c605bc0ac81b500ad00f615f83bb0f121ed43db8add15121c7c0a78cbb03c200f2079c1950b2a197a01bc63701e500d62f38b02802f002c5e8400f85721b4c5ad400b80160dcc55e400d8da22baa005cb9b05f2002c1a1830b07fa0992005c00b001a003c00b859f0f9d005e006800f0016005c1578035068e2e6c17c8ad31af2352c44b80bb020e216c006800f0016005c5d88b9b05f22b4c6bc8283006e227410c82570d862bcc23c864d09610abe5cd82f915a635e418b8d4b112e0c94141800f001a002c01885d312fa2194713820911850a0e005800d001e16143e78282806b003c006800b006a0b141574283801a003c0058017001e1614005800d059e201c6328282900f2f44460858710b622723e7c5371209144e389887089731b1425c44a18a26122c250479f82b618921c3c4ef09ea19c21c0c3870eb20e023c6ca510be22a1a27bc2bd09ed1dd652089db143a15244d281071466179c3168b868ecb02e42a8475186a60af46198d1502ea201a3a6c04309791d0e33686730e4b05540d246c18c2211a455187ba8d270d1c662468789921c9436e45678a7611bc2b38b0d0d4512a64bd8031132d11263c78448823714dc2dc811b0952038466e84f50c451a162d88dc88d031e4c7534647950e18b452e464599c62a1a04ec931013a226a320ce450eb21d5c3dd871b10d21c64069856700ae005423d4633911213fa302ca450226091c2a745eb94d617763b589f88bb327c43b58a2e8baf27c46668a028b6735342eb8de48b23339c501458d99aa2a1a2c4ca5514ba1bd452c45539a26154c286ca3f08ca29ca279c0d702b21eea275c3950f4d136e0db8100896f18dc33644af84e226441c244a38ed627e431689f688cf167c29b8467015a) (ReplayFast.packedGroup 6 0x1b0c18d843701020f1c41c8d0d096605c44aa87e10793389c4f040819492020451c4219943e288c69389a2807f1d5c10c803e878f09741e2876711b2223c3b68c84807f1d5c01f87ca878b28b44da8a0313d629a45278dc314310efe50f89a313b239ec510403f8eae192c01f801685cf1d5c17383178c961924756801685cf1d5c71587cb0e5e2192121c5eb14a108b6584884084131dd451841df87ae35ea086c67b1949037667f8ea113b100f626486bc800b08b41048ae10b3e08b46a5803d000a03743688a490d9e08b41048ae10ed2077a002c22d04120d0c57083bf01ba1b44002845f021a0f1418b87bb0fe20f1c1ef8e3b15a6337c08282e6841308b401e820904862d942cf88991769090e1168d4b041200f406e86cf0da2001412183c9149226bc5138a131d56279453e859f10a60d7c4358411115a03bc07883cf14c50f26121822d1a96082401e80dd0d9e1b4435680051cb6167c1af84551cfa0f2420b443d9342165450744178ed2274a1e4c3c903a62dda1e4c769145e27b450d8af719e50bde41280fe848708b46a58209007a037436786d1000a185c1218b2114a105663b48a04821b38c43ac80dd0d9e00141a683c5174a0f245b0403d841200f445540d79336119417b403d807a15241df80dd0da200145708343082e1d6421e83df02b211341e2845f05d631bc08687fb01ad113621e80dd000a082436786d11a9611320acc03d1a76152401e843d01ba1b440028159078a082436783d487e729b42348a3882b3037401e8343082e0fcc2a486d10f76128c0ac84f906ea035a27ccd3b0079128e01e80dd087a082436786d1000a117c69d844d8a920f521f9c7ad07e510f670e803c878f19a41e34417807a0d0c06e84170f6a1ecc21e8615101d10f600280dd0d9e352c10486d10a9200f41a1837505ce0f5220bc7190e8a203c47d843c807b082401e411789be045a040c9e514da289c4e58081142500f606e86cf007a397c51c403d877e00f452b876914bd00f62a4844d0946119401e80dd0da21ab400284f911560cf45b282bd00a20dd42c285a5038a226c0dc81b315a637cc078856d082e1d842298b050d1a1eb42f388b310de26ac4e3887f0a362b5227ccc290899128e00286ed14e911362a480dd0d9e1b4400288ab1a9618c437688ab1a960374368844d08d327944e58009135d113600280dd0d9e1b442a488ab1a961da431844319002290a1efc06100ba187c63042e788be0af418b82e711d10f3e30884690d82312c6eb43c98ab619021dfc8e7020d0c6e18d89f684871e2435b40dd8eee167c3bb85ad01ba1de43c18243067a22aa1dac9f704eb1db452b424381ba1ddc2d28b230b0a1de43c487870f06001413a81df04860d0c1da431b94aa28cc4e289df13521c94521424384860efc18d8a53146627144ef865513510efe4ee8a1f148a270c50589a719e62d8c456431b8636271c51a89ab0012278218dc35d05ea10c41ef862d0bce1afc232854f160a2bec0e988a30e3a267213ac7770b0a1de41878b3d004216cc25189ed143628bc1c7831a81bb1ddc2d48b290eee13e413a8e4501ba16b40ef4229969239b4740828283bf00142d282090c1503765948779061e1ddc27c81df10d209d43db83c9071a39141df86f3000a1ef406e85a5079e16b41ae82f507be113421882291346276432a8a1e845310c435f870704522772383c7db08ca1a2445a8b110ff21c1c6618e4313410f7e5188d110fb62aba114cbe3141503763de8b290eee13e40ef886904ea1edc1e48e45077e1bcc00285b319fa16945ef8e9b0f7a0f3c218822901ba1c4a114c229134627640048a1e845318b41ef87db13ae282c11489a08e2728841ef8a0c8e0f27844eb895d13b102ae055807489f31ddc2d287770b52077c43482750f6e0f241df8021041216cc3bb85850ef20c3c5dd8e45071a00141b8831b09471dac4f889f913de1f6c69b431b93da294408a8ebf16020c6a13ac1df0e3623e43bf80050e0e23842f287790eee161413a871317760d1c0df82090b5213e425189ed14a20454454831a8e571f240c18c668e2708243894439880210e2389c8ab03be1c1c00282750eee1c6c47c88e119fa16a41ea45df970e26ba255c9a3137e002450e424394c21f3c5238a250fb6090a226ca250fb63362218c9bf137226f44cd89c307be1f6c6cf43cf8b5227844e38a351796288c5f18a0e876b0ed43b58630876b27544fd89bb13f235044f9865513e909d63bc833d045b082445541df8f661ed40ad877703be018c13b87530cce16a475e41df8ef2056c03085df0c2a186427884310c1a0ed425383ce800b1b0c38981df000a1d543bc87b30f6a056c13b843100c613d42788bc3045a1832002c6c30eee11340ef86c30e261a7c13a869d000a1de411681eb03a2005421887bb0ab216a45e6444d83be1b0c389869f04ea1a742d888eb0f7600143bc822d086207ac30680150899077e38986c309561ddc57981de89571c4c36187530eaa1ddc3d987b50cce177c0ad8ebd00c612ac13c8bc283a3077c0e8869e8e3b27844ec8ebb18451ad63c786b48d2301ec3484675857a0ff41828675075e1f34397829b040e067c0d9843b0ee201443a0860f0ce119d631b8bac8c7b0ac41ff843a846b1e0c11a45d9939a1bd44e443c791d60f1c61a42618562))) (q (q (ReplayFast.packedGroup 6 0x119e3b68a1281bb167c5dd8b1f037e1b4406e8af308cd12ee3148aca89430dec42d84a089730cf44a444a19412282c50884b9094216142c789a1000a28643bb877b0da20c3c1a989bd13ae39ac60c44a1820e28345058005143217b4504846514262fa42a786f30dea222c50a883317261e2c39486290f92171c25f8dcd094112e60838a0d1416001450c85ed142228245098d3b1342163c5f486f5089a2852259c005143112c62dc877c89470ae41fe8b1d08da2ccc0b98b7e894319243258c8a88db0ff419f843484531e0c11441ab868a16ac0d54469875e1f2a1e6caf3141d07063458689039a07021e2c82b15810ec63ab875504650e3e2d38d1e866702843b0430389b61542180c03b0b2a236446e888f104a20fc4538d130a9e062c05680b308ae0bbc0168e16827f006c09f420581720812132c41d04c90bee3cc83b085931f4c48e42c7812a374a146c5490f5509662a0846883b70c9436a4137858e2e8208cc11904b104ce3ff8914825b0b1432c40cb857a12c2050c53b01410256163809480eb032c03a4119825a01d2077c0ef00e9030e0618074818f031c03a40c5818a01d208bc13300e9028629e8074812b0b2403a4091812a01d2009c013026d0046008813680df033405082bd01f600c408c86370c96192403788970602045c1468e9d060e253402181c50ae215e403a82fb18ee1e0c3c78b6508761284048846d097102461bc825d057a024208cc2bd0232076c18380f105361f32048c039145629e44e78a17136628f45418a671682065419786b90076024446c41db881e0c0208bc2bd03ce080c7058117060d046606680a1057a01fc08c848b0666076c474411980fe033405082bd0232382c0edc1e7040d04e64d389a91c9226d208cc0cd00fa028415e80fb060e2c742be8583080e141c5e78d671896129c15e81e705d600c42e183cd109e1e7c33840cd857a03ec25880ed00e20ff4207840d080e3a44180806f03860334103811900e9033615e867b16be078409c878305d60334477884f1a9d070e24585ab0b0103ee3af80fb060e1ffc26f875715fd03ee01c856d0ffe14dc07680a1094615dc2ba80f101be15042a1875f0eae1d6c4d98a4d13d20f1405d8a1701f616640a4854b14560c941c782d710a2217c65783d70606137c1b485290476070c0ed804309761a6c25a40fb817600c452d80fb14562ea41fe8a8305c637c419489ce878b00c417a840712820f1207dc325017600c452d838f05ae21645848b571bf2154407d8d6114cd128e491803e88ff179c5fa40cf819e184c23a8568848f22341238a4488d333b42bd445f86163b1c005444d8f161cd422689850c96002a226c78b0e6a1f1c3e587330802002a21fca69145a06544da443d87b2365a218c955134626fc18f89f08837293c5218a0b134e287c6cb8a44881710fc52443df8f1a29aa1bac5f11a4d0b3621e8a0885970b2c16640db81da0d2402383750ea2036a1eac0d1130d0f263c98ae8874f0c4c3598d22869f048440142b386320aca09fc5c90b8e04fc2208aa485bf16e43bd42b3874a310a115cb7905a908662f48209874a15ac5b8892e83e31e2c279418d8bce119435f82de830f14e471085610ac608ac238862082db16d45c8415d93560c544fc41558e6e07c40308ebc81bb03744cf89d5064a27c2092c79502d904362058016807f00fc3ff875f069204345d08046821b16b429b854306920aca06ccb9916de31a201fc155007e14dc06c87ff035a14fc2a0875f0eae1d6c002825d07921f8c1d3810d144626ac5228a5314d231a405d824716dd04360d68005074e1f8c12e888d021a287c4d38a51086230f4527410d835a00141d387e304ba04940868a2d136a191c5c341259a7a28ba086c1ad000a0e9c086862d1442392c4d4410d800a1f8c104888d035a0e9c12e889d02ba08640758df91aba153c3f78b3b18d21b0c08687b11242115c46988dd03e607140018833114e218441785c90cb60634092415d800a1f8c30e825d11162bec4478833114623642e385c90cb61d9c26187a5097e04740c386f3071a1a540ae8389069e06d43618710874f1f8c12e8963125223b44ec899d13be27844ee89db13da27ac2c5862d0e3a2294451888f165e22241d387a4879300fc1e48d0f11550f260df8155007e14dc1ea43c7938e002453040eb911a349c2a780eb1359055601f85a51b4a05521e2c38b1b820e0a0aacaf30da2055431a86390aea169401f85370a8615043ff86c30c6238fc73c88d5078905562d2815506370c6c1ae877a86371b445794205884217bc556882283e707cc4d18ab9133907ce0f98329064a26fa0f9c9d9065e26e20aac005007e14dc2d2877b068e1ddc2a081710b0203c40aa86c30c6214fc3ff875b063601740f98205078b1da4040431b834a19bc33985310c4905562d28de10b4a05540d287e682ab05543f342e7943e268c50e858f077d05c6247850700fa1d0a01fc5410ffe1d5c173803f02e2169431b80370f8e0f1426f851506350f1631b8d57180e106c23f4171800a05c218dc58105fa1dea0b8c7570ffe14fc29b82e7007e2bfc26f88bd1c7e161418d86d10ef20c3c0b883c5078e26bc52b8a4913ca389c5094171877e0f3c0b883c914f50f3e41c8a4e8793142c0b8cd0d0fc205c41e48a52863738fc2c2835d0ef2) (ReplayFast.packedGroup 6 0xfde6ed85910ab61bd458d4297800e32241e08007052e0aa67018428852f1e643e9858d026a3ae40c8c78f0279001e3cd8335000e38e42a183310dea119453b86b1023a0f042c38c29052e1b44387411d94ee1ac42328e3906b209fc0238e2f015a15544488ab118521baa003c53d000e10a4704853d000e10a408e86d10bb21b3c19883350f361e641e087d30b1a04f43ac82a903222252154c00708520cd408e86cf0662163c3688799020e16243cd8b9d0aa22d440568a6f128e260c15486fd035a22220c8c813027a1d5c01d858f0da207b4356888b112220cc43e81910c521944329849d01fe120c06f8582832304f43ac81070c3a0d3435685890de6171c25f819107fa0ffc20087c10b22002c215876d08a629b20c8c13d0eb20d340c888970c7a10ec005873f18a1064609e8757069a192c3e6873d0e7e10d421d8e7f02e613ec41d8582827b3ab457f8c970015001e08e86cf06621b442ec803b066a163c3cc81ed020e16243cd8b9d0c2a02ec00380091c4e344c18183c114de260c44588950ca6064437e88331026172460180fd105a04f208ec3350f32041c2c4879d0f36187c1e087d30b1a2b6c21483971a4e0b3444588950d6a1e3c3d783f7089220cc58885171af617240848017023a16440c081ba8c3f001c56d8428800f156c37a8a77066a1e64168876d0b220d0c00383310cd600242ec46178f1e1ebc1d787c68c2b1bfc37d8a6e8c1718d431c80168af304d41e045698eb22442251c3fd0196128a28dc6430c7e005a1cbc79902f204d63cc8135066a041c2b48588826b0e5c75981351a7614f209ac0f50f32146c0f681350d9e176435683971d660b442cf835f15c211542c88ca712722bd43754569826a1b3c19887990a3607b42ec839b0b0e306471385430a7904d61cb8eb30f32146c0f6870f0a7a04d401885890ad215e419841358a360e5c759870f0a7a1e640f6839b0b1a1f4c59483350be204d21cbc51b0f3217ac2c485d9073607b43f085e90456074c57688d910aa0e5c3cc81ed0a862ca413243978a3617641cd83650f3207b43f085eb0b1217a411581d314de1bec4c1894715da236442a841d05a22acc451886b003a1b3c19885430a7a06546ca80f30b2a083c1cb80591b5d17ae3cc80310b8716342d9c7690aef29b437a8a768a371e641b286d10b6616343e9851b1d6615dc2c4810701bb167c73080dc8a371e642d9858d0fa61b4437982b918be1d4c59485850a360cd408385f10b1218b461c45b38b6606fc75945b38f3200c42c48577977615dc192853c8aef1b442bb8331177614f42bcc5951c4e2ca419a45778bd20e6c2d485691d661f846008b55066a02ec553853c8ad338e45aa853d066a162c713455b8f3229b42ad855d8eda16422adc55b0f32376c65385908ab70cd43cc81070b1217b42a1853d0c9e0d0c00383310fb22f2c7048c5f085207b42ec80bb1c4e00ec2a882cd112a2d2c4098d8a8a8729b407a876d126a34ba2a0c34316950f061e08a608a7f149c53787010c4d149e37e86f509a510ae73f842b11f90f0637a8a6483db05e4013c1ed1a76009a19aca4b0dea291a198ca3b0dea28da10ac3f907f6005a0f6c02703da2744516833106462be461489ea83db009c2ec821503da289210ac5d9004e1bd451481ed86620c8c57c8c290851009e10a85d90a7a0cbc759853f0b22085429e85d9065210a419a8af9061e1bcc0f6852700c20f0401385428a4f08542ec853d066a2be4194853f0b220c3c21486f303da37cc5708e3b0b3e0142214cd9d13c507b61fc83fb002e0fc41fe8ae1057a07b210ac53f0b220c3c37989d1136a0ca4197833513d628b457c82bd16ca15041fe821507f60fc40f6c54303da1fc4214877100a210ac293855b0aba1ff427d41ed857a07b471d81b915a6167c2b681070f2e1d822a1c2bd00c20f0415b87710dee077444b8bcf1bb602722a0c9b513a20cbc516832913d60c3c2a083c11591150629f859113a226d419a8af9065227ac5a18df316ca0c3c15e8e3b0b3e382a29fc53f13a20c7c4da453f8bb20c7c29ec9b10dea26b229dc3af0f9905e601c8af8802314ec0bc80108a773a540bc80128a53067c21c45158b4e2a3227cc3a51c9112e605d80d88967320403a43cd8d922c8a166c85b059a13e450383cd0966141c50740db8b5a036a1e6c2cd0d860f3416686c31d7237bc50484b91416161c3278107141a001450c82cd0d863ae427c8a0713ae036405d8cfd1341141e2d282d889f30b345098d0f1291136e2d882d88973167c16c82cc894303bc208428b81de0a2a233c5b90f010dee27b8d6716e60c8633c8074859b0b341b884a0859b128450982cd141e0c845038ddb12910c8650884a106f60b345078005143239d42338a13137a1acc190878b142a1bd446b84b913ad0c861bd82cd141e128431b897116310b3623389bd06f600c450684a11422136c5038005143217a416685b91a0a2e344f782b313ad0b361bd8031141a001450c85e909422d5450484db140e193c23389bd13420b341978195007614dc2cf83210c52196c452882501fe040406f80ad08221592190cb9315960c8406f82f711b1136e50984a10b3e2b844a444678942167c23389ef15c2281c2598a0f16ca1284682837b15c22d5429b863706be104c2bd84c38a5a2e12259c7e10965)) (q (ReplayFast.packedGroup 6 0x167c60781350ac90f061c685bc87331e3c753432d8f220b1470d85390f220f246c9832d022e04b42f08aab002e218c2494109873604221cbc0ad071a015a19acd85095d0c862cf86c906bd0bce3b68a26817f02fc0f4892b0aca0bb423782c2817f0bbc19082f2800302fc0008b0680af0af402b43218eba159c16142f191f20f2c178431f8cf60c82178c61b11f22a240f4831f05e21d74161833188de1a8a18fc8f903d2186c544855f0d462dd419043018f2a0e2a142c3af021909b667c8e0708f61592129c5a505b216941298af304b718dc398872f0e7a005c339817502e62d3465742538b4a185c1298b61089e2d9470986370f9a1f1c7158c1b1a4a38445a642538c2e0b3412985a50eee384c12d89e5147209b4513863718ce1f1c53d878b0aee1b445f189ca84b7096c136c2850775096e136825b0b4a1ddc368825304da185c16680050c6e2e4c3eb850b02f222dc59342fb8eda27da136c5a515c21abc136840d077509b61d7853b081e09b400b42a78f8e34641d7425384a616945708ca08547067c00b428587fe100400b83af0b4a14b4216877a84a716946508253081a103c1d780170d5e09b6296874284d71034207841884a7094c03f872f0a75094e1dd8253194216943ab87310282005a129cca10f963a041d74251989e267418f89d4845b26e44e289c31c4e266a0fcca3313b628c471389a4833717b44444171935202ec521416f878a311a0afcc8902b305e44fd815f02b20dc44dd415993fa05642cf803f1c061dec16689d5061e05ba0afc9fb13fe06444cf817913e208b4595830f033626ec0af89f90fc206544fe817116aa27ca0b8c9f9007616541288823114603fc06f8769140a00c44fb85e90976196a0afc9bb13e2057c3ea81711409063e397810d821a1f2a0b8c5b10eee2d5401f8b190c6e3494737848f1c0e10540b983bb0e7a19ca0afc9fd0b620c3c4f8899f125a23c44b3879905561b3c4f9803b0a6e07e412888230ed22814018803f163218dc4fb82cd1a4a175c06f8e6f02e2385424781450aca236c7038463015a22ec135815f01ee1a1c0c7425196b22cbc34487a108aa10ca0fcc9f103f20a8c10f883d02b21e645ac8b2f0d121e843d184550bca0e342eb85610f1e185c050881504a609420cdcb2b061e08b44f88191133e24b4478896713fe27ec0bc820d0da20d444ea819b055627e20cdc3a50fc2065437c8a9b11b2236c46f88af10aa1e1445d87f90d1236a40e68cc3054e109c425884d050a211455481c108820e640cd422d93f62d544f986b113f906465aa8d0513f616e407a817913e60b7c1ac835b06a627c44dd893d0d7e2f8c6fa83a511ae0b3446c87e10faa1ea44fc890b0eee179430b87af04a610620bcc79900722be4003885b0661050631c896c800f1e640038178826b13d46d3411d9bce1e9201fc7af0f1e2bfc22f40078aee1e642ae849103222d940a0803f000e347c6ee8a8c800f001c0c88491028215dc3cc853d026a0f040f6848102e218dc08e41ed80be14c427a84dc82e339bc2228170826b06445b284290f3217ac2c480071d661f842f481950b2a04d42b582cd11ba229c32d86290c5a131c2c641918f3217ac2c48491000e3acc2bb8b9d0b0a167c2d685a5066a14f41e08b990fc2065425c8429057a0cf4051865b0fe618a4316862b0b1a129c2ec81ed0a0a131c18082fa8283340c5b284290f3217ac2c48491000e3acc29e835f064a0cd405d85ed0b1e344c6f8888f059a23642b587d10782163431b84c6823b1da42c640278b3e0d2419e835e800f1e6401c8af9000e167c3cc803915f215dc570855c800f08b43cc803915f2001c2bb8615066a041c2c485ed004e0d3408e83c103220cc42c381410a8614f456d84a70d5a17640f6803b072e208c41e88791146062c243826d0a7e07e43b6821d0b2210ae0e28050872f1e6401c8af9004e129c0c883310282150c29e8a6f0dfa260c4a3811d07820cd42c381070b1217b42bb8b9d15f6344c444876d015a06b445f859083231e6401c8af9004e1b3c56d41418dea262c380811d07821e6401c8af9004e0cd408385890bda08b40038577173a18542c3846516a23514445889115f6223c419887d1146050425385c70cae220c2ec851f090a133208ec79900722be47048027866a1e6401c8af9020e16242f680070aee10a42d9858d03220f042ad811d0dea14f405d839718561db460085910042009a1cbc7af075e11220c8c79900722be42d9858d08520e5c0c882cc823b1e6401c8af90ab61bd419a81070b1217b471c811d066108b63cc822d0b850aa65b0835e845b18a43cc803915f21124166822d08560f0409a82a888571e6401c842b15f108b63cc803915f218a422482cd093a14f40188589000e0cd42f6822d0782156c2dd86f50662163c232854f111e23647248e09185508b63cc80310b120cd42f6803915f218a422482cd093a14f40038577173a1854315862f026a162c214885b027a0d3425383310eb2028c2ec81ed0a0a1fcc01d830115da36e41c6853f05d60ba40fc81c5015a08741168552893b1e64018858900722be40b18e390a860cd419886f50bda30a408e85790851114e15c8533187d0fde2968a80852f0d2c15c83fd0a96175415e8bef0a760c140cf8224800f1e640bc8799000e0fdc14b442b8f32) (ReplayFast.packedGroup 6 0x1ba420f867d0a1e002c26c84e710dd04560ae80dd00022cbc57d839b0f320454129825d0f52311c0bc8171089a20e20b8cafb000203740ae8115165e0e6c3cc825304ba1ea40bc878b188e214c22685ad09e60abc68641158b0a297c52885a50bda29ac693854f136e170408a415d800210a209cc00103c50376000842901b9049e23b8ebc81bb0e6c00082d9024e094c3cc80dd0b3e097206ec85307362cbc3d486f301ba1b0c3bc869f061e378a06ec1390736000416c812701ba0b443aa85ad027a0d745724139965e311c1cd800105b2049c12980dd10a632d472e8d0d055e167c41c4127965e1e6403685a502b606fc3f140dd8002109c687825305b2214c16883650d861de467e830f0122167c771409185b216143cc82d106ca02442cf83be8123214c1cd82d705b22cbc5b5859f02e1000606e8c6d000204e46ed8cda811b0b4412889bb062a266a000c13901ba214c1cd800114460234530809105aa049c4e386d10042119c0ae412786520c4c4d58d0513f102460e281d308c6271a046c46b0271000606e80010d060c42035ca211a1e27da000cb2f07361f4c3d285e515de13943798cad15da04e406e8359106a214c0bc86d90002289452a89070e0609a413182db07d602b44fd8e33011a2b9a000cb2f0fa62bbc0bc86d907361e942728cad15da04e406e8359075601ac47f8a2110121fb44238819000207140e98463138900062a4883510a60e6c16a82db00020c5419489f700422712035cb2f0fa62bbc0bc839b0f4a179409c885300d617d416d406b8f222cbc3e98aef0de60e6c3d285e506ee04e429c83ab0db213946568aed01ba0d6441a81c5003a074c0e688090fda211c41882870ed6102c6c98091024e01ac1f682451581102e4f88463137504e6083813886231ef43b488ab14da343c513413981ba1ef4597839b0ed2292452b8a271c921f4c5318e1d115503763ea83110d0604e406e889884e70c3c64f40dd8622107406e868310a60b441b2876911c503763ea83650da2037209cc41d10a62cbc1cd854910ba2fac724810710a62cbc1cd879904e6294c13f813886232cbc3e8879906221524083876908150c4659787d110a60c441cd82d7015a17943b48c0f14910c4659787d1083a0b44187832308920c444e181f3139216e46464311965e1f44224832506220c3c3688b95133e269c4d6859f0d2511261928311083a214c597839b0f32152442e8449089e267c76d8eb0889f09fc083825c88930c8c20e82d103e627244e385bf05b10d665978039131e0d644b78449132e12a41298b6b12fd1126034806700ca0134024804b08910d661ac89770072263c429844f15a20714231895f03a6260c235c6c31651118e62f86d106ae0ae42dc85b50e19117e4cb825312fd11763b48996889f058c0df895b0652257a17cce2905f10d661ac84458072263a1accb2f088a311c57d844f12fe0dd43f0895b12de0d6471c897316a22b944c1444f80d2019c032804d0092012c129899708931da447244458a9217b44bd8039020e263a220c24103ed10ce15e80711a863452214c031085222aa216c46b1cca1592214c03100da0dfc08344279db601b2210c2ad06d10b76050859d01c236ac2b28953008601d4031848905b90b96317847e82b719143d28a86825315140ad81570252135c05540c7818e1592036c85b00d90a463c982c5052212f46c2852b095e04b420280168513074c191828880f314dc03c82e50d010e5e19e8d5885bb13c425a42ab9ce20272071c0050fc501b603680e314a23414665410382061042071c06d0556152407180db11550a261d2822a81c734ec036c00511560b7403680e31a1e0452071c06d06860b7415583df14a229ac52089b70b2a274c6878a75177a195452889ed012f109c028406d85ba29441558a6b148226dc2ca89d3132e24644ab8a2f000a2a1c3f183df11560bd40368a75177a04541cb805a80db0aac4e9832f14d606545288a41007616543618397104603fc08080df017627b419e82bd08ba2f3a02dc32f032a00ec2ca8823107a21ac43c88a3084203fc080818b09362b5432d809701c6140c290881d10421fac036805b05122d121cbc005150e294457d8b2f1c9627b40838a5f1c920e5c68942dd93a629044db803b055629ac2ca89971232255c2cf8537199610a42bf8e6f01be18a46448a2f032a0cbc07f8823104e20945ac885310fa22940028a870fc6346c32d8a7d0bca19142fb86b9166e303c22a80ad090a10b43618b8313da0e9416e8da918e510b622a8a87169e36cc66b832d119d10a6665859f13a629044db803b055629ac2ca84830852115453e84110d72037c24d8881102603fc5708a2e81ff065419780fe8853167c66580270ef50aa62cf82a884db14dc2cf8e6f0afe060413642ab885a16c421489d313da10b415586c314ea074c0028a8714fa16c442d8a410a6e1dec1878433136e0d7c01d845516da35cc0fd88b51562281458888db1bb624e451781ed059a0e946d383c905ba05e405687a90bca39a2219c6af199510b621685a510b60b6431886af115510b62d2842996ca332a213c1c5160910663c983c9058a30440508255084e027c20c44278dd21bbc28884d888331d1c1c1c383080a100c00b440184a622aa1ffc78f05990f2e0028a86878b0d2425841358a6e)))) (q (q (q (ReplayFast.packedGroup 6 0xf5c4b5801312ce0f9401f899680270afc3f880571be62d0c0d9820702fe390403f829307060e043ca814b002507be0b8806500ce012c0348049009a239443682170d7207ba10bc83f104a258c0328067009601a4024804d11ca022404280870442087c0e281f503f6259c15e833d15a60bbc06f80ad01ee01c44ad417183920194033804b00d2012402688e5041a0b4419183a5183a21b441f817109a61acc48f417182e2262c1d2832303923074436885517ce0f820b8c3a50646072460e886d10f620fc0328067009601a4024804d11ca022404281710de6149c361885b12e61ae4110821f038a07ec34f8bc312ce19e433d84551baa161414541ef90b625ca0f1c005132505c61d2832302e207263f087d508bd05c672b8c1c82b732cc008415583a60224042821704360c8c19583290d7e25bc4c7895b1c7225ca08ace4f0cb501b603685a502e101b60b881e30b5216b4022806d022a32d4036800d86ae0ae4368800d094e08e40d98154822b056c0718a2f022a23640028a8707be31a208aca4100da0bfc08a83ca82b729042c288ab13da038c5288a6b00da0af453e81070486001436881c9071a056c46c888f16a221cc6b38a74839301b44f683511bee16f453a411594a229ac16886cb1dca06fc74940b7947a29c45268111159e1a3c3568ec08003028400086ba814300e4597811515de1bcc0f7839b0f4a179405b80310002214c3038273061e028450083151366068c0e481eb8c7a0eba050c3fd0a961d6418280a110a607ac2cd8141044907be05b800103de00e4122824b165e0e6c08a87a50062000401c86070bca02dc429827385ae02b46df424b864a05844d941ef800200ca050ce250141057631b859b0a6e2b6425b857b0986158208ac0b70062000457d81150e5e1cc41d780170072173c207816101e232bc4d98b19169a181c526858517f1037639883af01d21cbc00b869f01ba1a8a08ac115016e07bc12283bb016e00c4000883515f60f5c1fe840d081e1f0c5608017047a13f4296824b02c21d0c2c2859b0b4600cc3ef8a3d02ba1184526426992a2244c54b424b94b61f7c51042458002173a0f5c1eb075e228433086630cca158c139863c83df1ee405b41eb8f9a21941fb852d056e10bc6788670822b02dc000811503d61e2c39487b883d729fc3ef8a28822b000408a80b70f160be208ac03914fd03a63aa87ca81bb067c1c380310e7e1cf429486710ce615643cf40b780022324000803101ba09143cc8379022a2cbc1cd82d10fba17a453887a90de603a405b8a7f0f1619dc39486e912021b1c66440b781d202dc1878b2f0736000401880dd048a17a43d487dd0f320de416883650df61bf41258d8103de1d640f5843b086a054c13c83d283d70c3c16882b9056e273c0f5831303660c14500424b800200c406e824509fa1cbc0ae83d718a10576000891312a20d6441a8ac1171208fc08f834e81d302dc597839b000200c406e82450bd21ea437981150fba29c448989510f320de41ac883502ba29fc37d80e909fa098c1eb8ac1171208fc08f81210495098e3978c5081d336040f7875501d21a8a0f7c1ef0f9503a63aa87590d3e1b1c25689cf11420c4c1948017140203a44d941ef8f921cc46b5415d965e0e6c000803101ba09142f487a90de604543ee8a710f3205741bc40b7965e0e6c000803101ba09142f487a90de604543ee8a710f320de44298ad1038a02dc53f815d8f1619dc0ae87291cce1b9c28784470d45062636382b90d4a32dc3a9847708ea14d205bcb2f0736000401880dd048a17a43d486fb10a62b4413487dd122625441ac8837106a02dc5268d310fd6062450081ef0c5e18ac54a82ad047e2b020f7c5c717ca13242104189965e0e6c000803101ba09142f487a90df6214c56882690fba244c1ac80b7149a34c43f5886705ae02ec4d98c03016a0714379811514e225443cc8379083a1ef441b883505ea0ff40b486290b8e2f942e484cb06d204845548d6307de06b44e782810d8e0ae41288cb7031226620b4c34107fa2eb470f87cd0eb21cbc0f740b790a60e6c16b80010062037412287dd106e173c0b48d8f016e18a469089b282d31e6400080dd06f2214c56881c5165e0e6c01882450bd21ea408a87dd14e229e42e783fd0eda152437d826905ae244c4a8841d0f7a0d6445c8837106a1fac4028867102e098c36d84cb06d20db4039816907de37440e3828101ea273c6b586c704a2387c1d8804484c7172c2e381210c5218ac3e68a950e461b8a128c6c705720cfc11c424594b61f7452941158062000408a823b8072296a08ac68300022cbc1cd879901ba0de408a87dd0bd21ea40bc878b0e521f240aec78b00022bfc6c041158002232206ec03100022cbc1cd87a5007233ba000cb2f07360374000815d0f5205e411d856b022a1134512411582ba2cbc11d856b000203741cd87a902f21e2c08a844d0b3e2ca4279853713e2289c36883a7137d08ee00080dd165e0e6c0ae87a902f21e2c129811514c2167c59484f30a6e298c36889f9074e271a0aec39b10a604542f2859f181e09cc3bd41398f162d5439487c907ae2b0411d83e3166d000608a8001027205c208ac001022a05740b8c8f500d905760ae80dd106a2cbc1cd879904a609743d486f302f21e2c5c987290f920f5c0c18ac10476) (ReplayFast.packedGroup 6 0x49429c8795014e135c33e8d8d1c42093c5ec827d1c1d04a60bc87a0824b04c40928795156e00c41658271080a232c09881250f2a2adc165841504e1049609282cb0a721e540c181810ba204a46c64125859604c403e85390f2a04940c1830109d20462094c79502620e1413884d1053e04a403141d981da2c2c6b541d78eae1d54362823282f7186447c880f0e3e1ed202bc17b00ad016e09b80568027004c1344029802600a402d403d802600a401e41c1802600a40e0413f8052004c09f41b9802600a463941b5802609ba0d0c0290026075a012c01300520092039c029002601ca02cc02900b1066e014801308b5000e014800282f700a4554415d8052004c54a41518052004c4084137802600a4406404f8026013a05bc0130fd5015e0098c02805b004c01640378052004c5f24033837207740d981e1036a0764160801500ae04dc0f186a102a200dc470815d042e00cc39880b70c1a07bc12d40b782aa18dc3338533091e15ec2c08757180e32ba019c2c10366015c09b81e30d4207640ee8015036a06e40a881e1006e23840ae821702aa33c42f28637038a0eec3dc803303da199c2998b4d180e0a3c01c8a83142e2be405b83950fed057603f872f0a5a07fa0a8c0310e521e2c4c2817a806f015c09b81e30d4218dc0ee81b303c207640e282c102ba082c298852d00c6085c0cd866f0342054c0cc815106c2005c174803683371a840aa80310b3600e40cd4217919a137c00b820d8e620eea105c4b70c1a07be2d186d683db1d3c43782ba82bb04dc0f186a100ae055431b81dd036607840ec82c102ba1c846ff8531109e12dc33885a7034a31544668a9083c7015c11a81370d75066e541860714562a0c50b8395139e29c45418a7f15f229e43fb8e8a820b04142b0413780ae094c2d28d46825f29cc51f89b5149e14342c78b04820b07b423d405780ae04144878a7a820b001409b4057826e078c0098029026e038c0f787830f1e0b343c58031036607840ec81c5058206b4569833d1bde2d9436781050b3e09741e7812f1a1a015c10588b3072a0e7458488f71442066c50e412f825e0f3a082c0e3006216e4082825d079e0bb41c6820b025f04bc28688d0841705e43fb805683df0b0409b81b90ec206cc0f18ad30ada2d920f1c76d039327e44f887e1035f0014501419393ee27ec4fc89bb031a27ca09bc1b3058211f409b872f0e62005c46685ce826f0b040dc837908f211f43b087c70e5615d457f8d1d0b9d04be071803111662c2412e83cf14d229cc2858b511bde1b3c51f4057806a1f844e38a6114ca3a2c5314035944e28944df8e8b145100ae57f802a805f068c0f581ae80572eb400b40299296015c01a8ae500ae00d41e689370eda24b476d89250d721da44ab82531286352c4908595006224fc014802b005e0cf41a18929126603fc411882715f621f46fc849b127611541908b28806b015c3b489570eda24b46a5892104a6250c018893f128e04dc49286b3025e0c3c19e892903a6371c01a883d185a24ea097c137124a1acc02b876912ae094c4a18031127e2cac3bd893b0b52179c49b8b5115fa04ba09bc0570eda0084496412f80ae00a40178b2b0ef624ec2c28d5280a330a419e8b2b00a1042e1a0816907fa0c2c68a87591d0101a63c58729130a21943e44067868a04da032c1e706960ae43638b73047208c403282a11d1204bc105804502162cd2032c34b0d8e079c15c823916e639fc1e187150e221a9433c819308e60314022405780722542026c06f1a91012e33d8679018d01260028a5a803317e467b40138072263c0f1801312be00e44c7801906a2258c1ad895b061e07bc4b781c9074a015c436886b10aa2cbc16b8beb015a25dc60785e50f4900660f7896f0072263c0328067009601a4024804d0026257c63a8b81165625cc2698977020e25ec00c897f011716945bd401988ca0194033804b00d2012402688e50d620724009808b0bce161c00c8b5083df00e44c7801312be0834009895f0072263c3688c5f0e1e16a465a80450019072601c898f03c600e44c7801312be07240f7420d8b4a317a0fac2f7114907be0df896e836f14b465c866c82ff14b400b41718da614cc45883af001e114c15c872f002e067c2948b0d0ce105563c786170f5e1cbc142414b8b2e3592097c6cd03ce0bac3ae8ba305850306363837a81130cdc33a8169075e068c1304087857a0302009c4450026078a042c5370b723484619817712c9015e1d28c1c8027004c4b7806500ce012c0348049009a2394043805712c6052c42d89730d7202146ea84551a760aa44ad8977020e02ec4bd8bb7036e344a042c06500ce012c0348049009a2394009896f00ae258c42d89730d7221e44408001108625ac04289670686343c1f88ec909a607d40aa408580ca019c0258069009201344728089010a0c4c097414b80ca019c025806900920134472858515c2052a02bc06500ce012c0348049009a239402b814b8eda259a02bc01312de0194033804b00d2012402688e500ae0ff422e40579a1e0af41a6820d1be62d0c0658e030555004e0448087039205c44b18013065e0c644ad89671a0a25dc083897b00ae392446f87f908460f5c06540578632259c197895b061e08341c687f1086606cc038401382e2258c0e4820d03de3074212838d072a)) (q (ReplayFast.packedGroup 6 0xb94315845700d626744308d5d0fde06e204bc5f1012e355461d40d98f1e090c26340978be2152427c83a5170e036446c88d30456266c4d280b5111e20cc0e781c708c204fc2a74085800e17c42a4806d0fa604243b48113012e04f40838a2714ae27944e5862d170e08244d7808514d904f604b80070be201b408481130fa61b443b48549020e289c52b89e51dca18b42ef4097800e17c4036810902261da43e987990a920af419e8107144e295c31680970da22c7c63a8ee50b0a26bc612819501460f0461d4097800e01b43b485490212041c52b862d0be2044c513833d057a1f4c4e580970d8602146638b73111a26bc51c8bcf184a0654197803b01be07d204bc00700da1da42a48109020e295c31685f10226289c19e82bd0fa61e64536809717062e546138585135e028c6124097867a152435686cf1472036c2c38465012d044e3b4854915c22b9c1a18d0f037e161435686cf14da272c51c84650226352c582842b13c9044e35f8bc88213336c036404f93e62d444fd400d93aa15ac4f8400790b6013c69d804f001a27842a48247146a01540df8a61022614140838a6317322c145f481c5000e014403488aa801b0424036804f001a343c2ee4109809e26ac05d8549048e00c40148d13001a22546878b1113f204f408483fe801b01144d58a35001a0f1a027c5490f32288c02789e104b626ac1238ab504d21f8c083854901b200a2134c325074a15240188b9918b9096e2a485ad0e76036c372404f809e298c62c83bc840b063c531404f944615240838a6300522e6451a8a610d6215240898903094e271c61489ab048e181401d832f17d2224410286ff0e0221f402786328497001409740d781ae270211dc70b049e045c20f812d09aa005a097c12f121108d66b38bce825f04bc2d487770d9e04ba0d9c1b3040d03fe01d80fe825f04bc3978731061608d44bc8572846b04bc398830b0e5e005c12987c1046a1b4436185731a9603c45658b43086d08d611a8a7b147e00c4129823a825f08d453d8a3f0062094c097823b96521ddc3bc825d149e16142d689b5087e08ec4e880210a1508ee187803b060602ec4f5833d0a1504be11a824b0f1e094c01886ad0da21b0c12d87c3047634946a5826904ba10dc09781c500a109a659582fd1595096e36886c30d5a08d4125878f059a1d6451682530f9a0c2c2b98a7313a2352c12a89eb086e26546798b2b004e215c09dc455027509566a5833d16862cac6c3809c847708ec53d424b94f62bfc3e4823b83c6142a11aca7b1a7608d42cf8b2905520b645708221036908d611a8d0f0a1508d6018825304ba28fc0df89d10d7234ec0978437038a0144285414d829a0042035c03b041e01ac08041398c3621a2054c47507ce012e3ad804a81431d6c2b1406b903e0542024c23b0053092c035825314a608d44e2804914aa001452e802913be02a451087e10142162446b40a1846a271401489df0152288419180a1009229540028a5d00d6094c52987290f9204e41668407076904e619187e103a624e443088510bca32a442f8138814300a44ef800514ba092c03587bd046a27140248a550f160282054c02913be08d44e28d3b13520ca40028a5d00d6092c3de804914aa04f422680a19036296449c8af5161d00a60148c29135100a6035802915b61b3c519804914aa001452e824b04a6380c09e8069148609743ac858908ca1a244598ab11612236c69f87a9015a0e340544029809229540028a5d00d6092c1298a53046a271447f8a210fc209543678a3301420b3413a89f716ca30a44d4859f148609742328b41165e00a202dc2a500b5028603583650f5e0c2c050425594ae37bc17d424b846a27140248a550d66295a0ddc76b00d9056e1a18b4b07e2056c55d41338b6a1e4c1628c110a6e0b1c6c9848b026603bc326807b080a06ea035c06b00d90916129818e846b00841da41b5966e08d4607419d8a6e167c59b89530c45063e3b4806c810b06742d68693008e021406d4059816e0162048c195187501ae3b48a5680930244036876b0ede01244fb86c319fa37bc4d489df00d62bcc529406b8d8601ac5108e4b1652290a048c06b1442094c5298091000a1b0c52e87790fc20c3c04189a9032a02841ca8b291486097408e83d913ee392c62c89de81431ef4166881b0f5e063c3e340918c52094c52987bd00d628843b788ff14ae02843c1881b14ba0e543f082fb1db62714361877718b233f42c289df03e626a404881b48143295c17d862901420b34121c4070fca145c74085d3030206ee0be81ba81433b6c4e2825314a601ac510876f11fe0014361877718b2297467e858513be07cc3f08395014226a40dace4b104621ac4518195148634cc107891709c2197463c81b50a3e0572035c41d04ea01aa024c04914b904060ca832f01fe2a74080423d847e08f401e4235893e1042119c5b116c908961db8410844313d46e5826c8437303c59b80ad16a6104210bc46f0a31082e15f8255066507fe0ff846f004d07fe29b802713ce12820f7c6491add049623b8124817f14dc068833b0b4202fa0f1c40d050507762cd841281830ce406041318d8a35a2062c6790cf60312092c7150d49029e3ca807b0262029c09281838a72146c2048e6e824b0494098807b0a721e5428d85e308a22ba401888ca814f) (ReplayFast.packedGroup 6 0x6ae0c68ddb005201b41198c0c8327001c5b2802913b90636002812f000e03640bdc18f1491056e003824a82b30b3450b414d80da2a120a5c4cb098a015a09ec2bd061239c45e7413b816e148a09cc7050cee1ba41f386e7183e088a096c31f0d2e3aba072c59d1b41031633d80c501ca0cec11a41138196078c0768649038503460688be0821b19e419841098f0605ec28941058f1e00ae18b8ac7005503f6348830a80a301441c740eb8a66168c3a140d7858a0e0c0a6838a81532e9c5a381e280f300c4024406994fa00c452b400981ae167c0028a03020a336c50280d7001201a40ac400999b6281401889f704a627e40028a030bd2041407e80d70012267c4f880eb015206544f9859502b238fc3bd8b9300f218a42eb8c3a820b11ac06b40fd86e2035a004c1af01ae16e43bb86c3001227e406b85b9171a27543e289bb02c627c44fd8cdb140a00c410c89f68013035c2dc8b8d13aa058c00489f081d727c40e4824b04a61f5450240d793ea001c0d740998b92171c04c84cb098a06e2054c00716aa27d2053c5b70151028e53c808d07fa142204ec09d0b9a3a046b58ba6813b23e413b81390b9e078c1be8b46811b173c23c811308f9022e3d187a9042600c430340098012092a044ca6d000e292416f87c503220d4c4e582b313c9021614b808880871b1423a85af0a66020c25e81e50085020e36284750b5e14cc678814b0e9902060d5805180ce1ffa027c769139500d60038a1f0b3e23d44df804f05b21dec512830f03a6020401a88b5162224e40284081944e1e2c27987d680ef0b1405387950a723644124832d1822182411d8e20809f063c513402984a601b4636800984a601b466d885b048a00a453680090b620b440278af300421ab43bd88e31396009c42b81d30275013e00485b111ea0024014804f00ee0914536825300da1f5416887991396141446b86f301021d6c20c40818f260b1460880770d5e16c41e481050c1e184c6788da70e16093c2b28d8507160e2420282770492095a03bc5fd10921a1429c832d1b6601da027c24504a601b40148179157e2364536804f139637d442d8504809f00242d882d104fe008418d402989b60026129806d1132001e003800900521a0c129806d0faa0c42014c029000e094c03680090faa013c7168c6c809f001c129806d10b6013c3b483f280231e4c008404f800e094c02783471155013e04580068067005c31a874280130024014c0070b4a2d94027400990b6001c129806d0a921e64019804f0102008404180290bda02140048a37135a1f644e4803b01760ca46f88553059a2254447881311b203f43e880df0a822892004c085010600a42f6804f000e0084040803310b6023446c888f10aa035c0e98009134a076c70e8bfa801300243fa82890721023601485ed10b6001c129806d0252311c3e88e49059a0e343c9815b0955021604180290bda013c0038021010200cc42d864f11da278c4ed899d1372119435f858f0076153c448888f10fa236456a8129186e39242718701071a13fc44380b7073e0ea416689d90f26056a041c549020d020602786af000d013e20080068067141c003401186860fc40ad8307060a0ecc008829f025a081a003c85b000d00363f08b40800f021400684a7006600c40148007007e30a4166828d01021e2c2268b930e522614218830b0f920f5c147829518c61bcc027876d010626ba040c00d010a129c01980310052001c040817903261db453689cb031a28e2040c085007e0b340068c29094e00cc0188029000e01542188081135e3a94041cd97144d0206042800d094e30a4019805508620a3401f82cd006200a400385f10f3202043aa876d039227c44cf85d7032a365c0ef8c3a81031b0c0068055010a0b64614828d007e129c0e886f30eda013e0198431059a02140188029000e17c43cc81c913e226ec4cf89f30bae13040ca8d971876236446f83dd0c5620943fc806a801b00cc170800d000e013c0408a271c96020c4d74081801a00cc04280310052001c2a48d3b196a0f3444689af011a0202027c00d006602140188029000e15243b6804f1a7632d41e6888d011a267c040ce2700a300fc166404f80660034003808312d1003601980850062216c0068d3b089a06fc0bc83f30eda064a006c085007e014400385f10066216c027888f11b215ac179800c809f152402780eb0eda2eec04040978f1e1ebc57f830b02190146170803385ea02140188029000e352c0198ae100421ddc06c86cf051a2d9404b82cc8067021409e878f059a1d642d485851a960bd40188029000e008401986490c9615c43e181bd1686025a019c085004204f43c782cd0eb216a42c28d4b02120bd40188029000e00cc5d6840d04aa025a019c1090b5202140108505027a1e2c0bc878f059a1d642c28d4b05ea00c401480070be215243cc81c709fa1cbc62b8097067a01440e281b315a6027401981290146236446f88af104a1fe401a868b05ca26b451b806b1391025e2a4879903e6025a0e3c75703c6005c2b4813f81e2081c2c18015091d04f604281139d022bfc276410985ea02140188029000e15243cc802105b231643618d0f10b61de46a58585061e0364166809785ce1f842a4822d03f21e641738e6b0be21d9c46c88dd11be223c41288a70ff2025c59d854f08c2))) (q (q (ReplayFast.packedGroup 6 0xc9c516408b81da0d14184402981ce00a2002c0050115028e00280a2811b0014046409d800a02720adc00503b1004e0028012829300142cc4145800a0522049c005012504460028110827b001457c4139800a176a09ac0050d7504ce002824c825f00141bc412b800a1a82091c0051b79046e0028592822f00141b0410f800a0d8a083c005139d040e0028a6681c7001448940db800a28aa06cc00514fd035e0028a0081ab001454140d1800a28f2063c0051499030e00289e8814300144d9409f800a29e2048c00514e1022600280690d7501de00289cf13660cbc036c00514ce2a0c50b8d97136501a6002878b09e6173a02ac0050b9d014e70a8c93141d013e002831d1402065c515403f8f5e0c2c2634035800a2a0c53f8a710bb60512014c0c30155009e002876280430eec1318731002d004631b833f05720ff45f78bad04c60a8a005c0051226285c53f8123023e052a004c0e109ea0344602810f07723542003c00514ce28ac4d989e915060c946cb4005800e001470180051852056c524818f1492014c003800500561d642538055069a2c741558086800b0014083800702c6002c248859f05522cac5948ae10d320884027400582b60024327802113ba29240038011059a009c5238005025e09741cd8029089a05e43d488d9115e30c40df89c28053056c010817a804f056c0108a49000e343c02940218b3e002c248800702c62b84594835f036a0b64110400982b6001c0108a4514c6167c3b68ae1001100860ad824514921694003800b09222cac0b18b291bb6013c1af860f042e0882005c00b10b6056c518400b96aa001c2cf8ae100121db451c4007800e167c0038b550eee1b440054007800a04bc00380270052004416689dd020e097441c8a1f1682236442a803f006a269c192802105b22df41324021800a04bc0038a1f0052009c4ee8839020e097400882cd1682236442a803f006a16a4010800a807f16b4002812f000e004416682d90e760dbc5234027804e0d4c71b8bbb0015009e253800b007e009c024403f80522d540954027872e009c1a88c74804f10c42e2800516aa009a01ac12f004e001c77040318dbe08f436e4027825e001c0148011059a38f420d400b800a04bc003800b004e11ac5244027800a04bc013846b0015009e003802900220b3450f8a451072270c0838a3119521ae45a088d911ba237c412887b114e1fe43b6800901b6269c123832f0076121c0c5806a801700140978007008e00a400882cd0016287c52288391386041c5248a31148e32a45a088d9104a2154679876d13ba00243a8833d027a269c06f80fe80170014097804700520044166859f0016046c0138a2714c6272c4d78a39065e16540188069087a2d940044031832a0cbc00882cd12c20b2443685e5104a086a013cb2b00da002e0058005025e00a40088e6b006a27844f28b77006201243b68aed00122cac46c8349004e209420880df035d00d65958005025e00d4005876f00ee00241ae804f0ed617940a6876d007e022203bc011059a00140978001104600d4005850500520d2401384550822037c03b809f0122272c4d780ff1471027e4e489ad01fe28da048c2f5000a04bc0088e6b059a05146ec841703e20b3a03bca63138e3764530400b800a04bc014801101c6243c595876d00120cf40138411044a0bf4131800b131205e403b80350fc2246c51a407793b21f844f0406d867a014e3b68008805300a412585a504a6064c455402984a600a411988aa8053092c0148253181a01b201fc44d007d013e2cf85370ac62cdc08181b4807f1e2c1298b930e52261409c87c90a6e167c1858295051e0f8c63189530e1500460088009007e06ea008c18d002201dc0088005058a1e540c685390ec2013c029809f06860d2419e8091066a04d2048c09f067a0044029804f06920b143ca818d0a721d8420181831b0a04d2029c011031a1e5402781ff013d013e04f834906860cf40088005058a1e540c685390ec216d40c3805d085a013c33d8da1022e0cd42018182809f0044002812f0062027c1a1818d067a0d243ca85b5030e017406380530d0a0b1429c876101421794048806d01aa013c3b48a2714da08244f240c7813e0cf41a4818d0b6a004429c8795030e017421682c51051027e595818c81230dfc0c6401181b2092c048834315ca02440c682c505ea06fc008815e812302440d5806d0092063417a809f0322167c06a862d00da1da45368a77009217a43cc8b7d00da224c5e288dd114e013c3b48a27135e065432d8595147205b419e821913c9027e3cc818d058a1e4c608809f01ae106433f8133018e11c425040c7831a027c3cc80d7083219fc3ad8793058a30440ce81a9018e0d7a0d4c59f031904ce0c6809f0f32035c20c867f026506760c6816d0b6a1b3c1a48e73052104ce0c68793058a30440d58799026612840ce40d7812206343c982c518221e640d58709026614940ce409f8122063419e816d01ae027c38483b90351035e0c68793058a30443ad84b30269027e3c9818d058a0ccc3b0820b013e235406b8b4281231e640d5818d037a024410241bd8d8611d44938e731a7214bc0ce409180da012431685e9031a1b0c1e286830f3206ac449859f17061da418889af147227941d28595012106be4ec89b9133a276c07fc59501fd) (ReplayFast.packedGroup 6 0x1cbc338874f0e920694363805d057500560f18b85091e023c18686a30d3a0054113820680c7050425b80210a5a078a030c7cb04d60a9a02fc00b00aa04d4021c757102a3a040f18468802f04d400580170a5a01fc01180550de601e4114872f027a14ec3a486c703da063c02140178016005c024c6370269010e030805d0315005e02a800b00ca005c02a805f0015005e02a800b0086005c04781348087002c37980550086018c024807b01e201dc0c584f5026a078c07487cb0d461a742b48bed036501de0cc814f030a103c09a406380c201740c580628087015400586f30c22184c3078cf1027a010c6908bd70b3601dc2478b85021a15940f48e64811f078c10640778c1e184c3088bd70aad018e03c813480930264024806280471bcc005805500d6008c09a854b07fa1f340108bad002203740d9856880d70154032800a8047002c02a802300cb04f402fc2290269008e005805500be01ec1fc80210ee6008a02fc60b0015008e379800b004618e400b82b10e961cc409a40238a5a145c3a4401d8d8e023a006c15b1a41002e0dd814d001a002c3c1802a801706ec0a6800b001a033c04886f300461b1400e82b9199206e43a98cb70e62005c02a87ff061603c4252401d81220354379801d009b042c02a401d820e1b1406380a1028a0134061802b0eaa1a7c0f0801d00a9013603c83291c4e04140ac40238376053400580c7001a033c04886f301aa00ac3aa80230d8e0ae434e875309de3af2011c10502b200ac3ac8757020603442c3807900aa0ff46bb803701420c2c3df8691010a0c3c71380c28017003406780910376053408486f30016028c02686c7057201946648189004604b40dc8cb70e6207943aa875b0eba03a400b818102ee05f408c8439015603241e9404d8376053400580a3001a033c04881090de6015401f804d07ce00ac29b8263006e0c2c32587bf11420ac4042853500be0fa407e404d8eaa00aa005c1bb029a003406780910de6002c314802b0a6e1d540eb802300aa00de0158759175a065c00b813f1199008e1f386c70572049c34e401d810a008c043400b8376053403c8103001a033c048810901aa17a4379802b020a1d543ac83e70016202c46e80550f4a04cc04284a3066e021c1c6873103660baa005c00d03760534082815900561d6403c81030bd2036437e809f019e024407185c70b9200dc6c7800b024206b401e828103fa0074061813302de236446983d7036201540fb8d77038a041c0228250803b027c0328207010e03d2006c1bb029a033c048801d009a035406c86fb0dfa1bcc006402981c211bc16185370b42038466e84f5031a32ec0a781e10051003602a853700f2040c048804d01aa17a404680db01c600fc0ac800d11b2237442a88a700d61b1c060812d0372030c04a80ef0ade0c2c690857d0142001c2c28195064a227c1ed8daf00b2197a035c10301aa17a406d8159001a23644128395011a027c083806b0186048c11581c502620434068809500ee0284003810f1cee03fa03bcb251d2e3482035c107020603542f48159001a237c3fc88d910f6209417a80bf036a028403b811b01a200ec1ee86b9090e01aa026c7830a260274629401d813e06ec0a6801d01aa029c07a401d8de6033c0dd814d01b21bf437d801d018602440d080c301b21bec37e81030376053403c80c70bce023406d80cf0122038c3798055007e056400688d911ba223c453804d01da03140508145032a30942a8865f0c5602a2062c33b16e6060a026c0c3012205ec062804c8343040c04680db0d8e1b14068805501db031c2c3810700f2179c17a803f02b2003446c88dd11be223c41288a70ff2153c17284550a3a060c050806b01e61404612401d820601e406385e701b6036404880e305a215ac469883300aa00fc0ac81a101da1b1c3628107003a03420d0c0790bce18a418585c90b8e363c1408121007903b608180c701b6392c05080ed074a0b4404680910342041c091801d045603440e285ab0d3e1d6c2be41a18206031c06d8e4b014203b42b588d910aa223c1d2808d0122038c0dc834501021ffc06881af0a9e1fbc22a845703421a741208d0907ae05ba00ec1030b0e036c0468139024615ac62e822b11b202f405a888f1afe00720ddc7bd026906e633d8738825b19e4237869c81eb1db406b404f81ea036c027832f0182041a047c1e7011e04b4352404d8122030c0f38339009906d629b859d08ea36ac28e895305e20b74030818c835f161468f40cf819e04d20d5c241002506a619480a0827717cc3b240fd842a097a067c683027a02e60538054815302e409d40858216315c19b808501f9029e3c180a91d020c2a041c3dd02420daa021c043019e23bc05340438086020c38b8130833b00e406141978e5e315a0c9c30b01e203bc2bd848d002d032e03882990195014630580508323168c1b9418f82c20772062c679018906362e286228317171431240498c06012204cc5ff0091006e00d809881bb0fd406e401f803e07020c3c6f51d0500a63ff8028814b1b1c0524183867610ca00ec01d0371031616180c4819f16dc067417b867213da0bcc5e716a105b6369823681cb14dc0724163990e027a0afc039020d022e07680670ffe0e3c28a860b0406125c0458295053a1d743ac809508961bc2073c9eb01aa)) (q (ReplayFast.packedGroup 6 0x4631b8032801f03ac2d18140801b00041fe8087163a021407882630535001e000807107a9000e64987a10bda2912000c00100aa04d40ce8003000e00e406d83250139001e0018135033a000402a80110056057c00a81a88007000402a813500d200fc0ce8079061e000c003803900a2058c09180db02720234071810301b2002c0ac8107064a2bb42f480a111b2236c469888f1176217c343805d010203440ad800d01f606bc0638d5d0a8e01942a782d30062115c3558727002609040d840078006000402a8135033a001c0af80150652005a003c00100aa0c3c1fe803f057211b421d804702a602940858ce101d1000e09a819d0002015400780030072048c06d8107064a003405040038002015409a8069007e067403c830f07fa00e401a809f0206002c0ac80910bd20e6c3d488d9115e30c408382b908da10ec0a9810b19c2069c70f817310e9000601c8135033a01e400f8055007e000c00086370046010c010804c800300e400f8135033a000c050803500d2015401f81590002228c435839b0016038c03c81030bd21ea446c88d3111e21544198d2705aa0b5c44f80c7015a14dc07280d1008a046c00d80db011a001c0ca80f307b630ec13380568037071403480d900f2094408380370c52006a001c05502c200e402a810b01b600d4034803f02b20004435839b013e002c06c80e300f20234081805317fe17a469988d911b6234c056822b111e215445d8687004a031c1d180b500621aa4393815d0006041c033808102b61ffc06881af0a9e118422b80b70396004a001c151016a11041d08003033600f42a68442804b38146908025164a19245c2404d8096013202bc52100b100ce299819101d600cc0ba8cae809716140a4814101d500963628475004900ae0b48341034607aa010c02b07fa1d5c00886370042012c01b404d806a056406180a11c4e031a025c19f0a6600ce31c85a30ce5009629b85a10096254c773401f801e007c09a802380aa14dc2cd8161028200841fe840d02fe00ca00fc0390186003c09a801f011a008c034800b020600d403c85e9009a025c558815911b60e6c3d44023801e00e40618135020600d403c85e9012201a406c800b00f200d40718537012e05641cd80a70f5202b446c88d3115e2154011878510661a240e684551c0a0094050859d113e02c4068814b02d6116403985ca803f00e40818035026a01e42f480c30122003c00f80690252236446d88d3115e215445d885f009a036c09c82190456041c0e680d9001601e401a809f00aa1a1c353803f001a1b7c5618159014208fc265805d1b52004a026c0690016024404f805518621ac401583fd020e03442ea8c410b3a122412c401f807200d409a80c30122003c02b80db027201a401a810300f217a411581d501b2002c01a810300f217a42b588db1176236442a88af0432041c04f80550d0e003401f80a1009a05646d4889f07b60f7400f40578072040c01a813500f217a4048800f00d204a446c88af10aa030c034800b006a036437c853701861a2c0e6868908aa00d4071810502b2024c1cd80ad004a38142ce80a101a2227c058816b08b2015a014c05f0051014602f80e6809b017c036400780be001a013c05f004d011e02f83e8806b017c06a402f80be0f42012c5610aca179405680a6804707543c2400f80be003c01c80d50122030c06381030be2008c02a8025025e036c091802f064a31a4083807901422364447817901020342012c05f00aa00e406a80c7001e040c2f880c3026a01a401f800b02b20e6c3d488d9111e0dd400b402380be00e406a80c7001e040c2f880c30122038c011812f01b604e40448c6901b2236c45d802f00f2022c600822b016a00940e681d5030e052c56186a7013d00be02f803901b6003c08180d50186031c09785f118d2236472580a1115e02240058091013e36c461888ab01a2020408340238072031c0078023028a013409a4023818604d402a805f00f2035401f81591c4e005e08580a0801f017c01c80910186027c0518095061e015400780d10222052435880170246018c083803500a204ac03f808e802f068c60b826100a2011a007c09500aa00e4061800f01b6048c192810700d60282007c095061e00e4061800f020e0ca409a802f0141003e04a8055061e028c2c286d3002e114c00782b9004601f439b827b04920b8c47081b7042902560518039013e030c04881350132041c0548095029102a602f80c300d2002c06a80c700f217b40b88139014e02ec050806b00a9026602f806900160354479839b0131029e16b8b710f51008e15c800f067e01f4011820304020a6c30587ff1891005e00b84528147017c01c80c70186035409a807900d2002c02a803f02b20e6c2a380bb013b0584050409982aa056204ac16100a9005e15c8355002d022e1d685fb017a300203ec19f07f610ea03dc83f043901c606581b300e101de31d83af03c63a1a037c33903ce01bc0388d4880d705b402840658bde1802031c0db064a048c050808b020d017e05c813480bb048463f401f803e0572024c499092a1a22020c5370285008e11782310da6011200bc0410da638d413d8238802b0cac0af400b80aa002c3798023002e017c0358049071e04d403087550eb2018c2d1805d03c6008407880150b05017603e807f0a5a) (q (ReplayFast.packedGroup 5 0x18dc04b8159072a001c00180c7000a17b446c88db11a6237c4478825107e22ec41980550086005c0b0800f0096041c05080d10a8e153c197803b0d72007c23080b308ae002409081650b9100260158687006200b4393805b043d001e0138039001a04d40008637013e01a400580790122000c06385ed00aa010c0b0800f0099000e09a80230003015401c8027026a01a40058079013e0364000800d011a000c46d88bb0d0e237c3fc88dd114e234c419885f018e001c08185e901b600fc00a801302b2041c0508011072a0cbc1078917032a0b94004811c800300e40138135000e01e408185e9001a023406d80690016027c29b80290142000400c80d700360564019801d00ba041c08b805f03f600d401b80e5038a0e3406887a70d7200ec03d88d88037009c5df84ea803300e4013800d01b6040c0ca8007000204d403c85e9011a027c03480d9001600fc0308159020e13ac1ca88db11a6237c45d885f10661fe4343890d041e245c0418009854a00ac01c8009099600f408f814706da02bc0d540098b960d9c370400780aa00e4013813500d2002c04f80910206001c0638db101a200fc0ac801b0072009c015813500d2002c04f8091020600340468007018e36c403c80d90bd21e8446d88bb0d0e237445388d9111e036c0508011032a04ec00c82e5022a00c44428727026d001e02a8039004e003406d813500d200fc0ac839505ea15240058079013e036408185e9011a1e8446d88bb0d0e237c3fc88d31066217c46c8825115e024429b8009020e001c3598e8b0142333c1978195041e245c22a808302a2084440f8877020216142ca856502ce02b42e5809b01ed002601c80270a6e003406d813500d200fc0ac8395008e002c03c81030bd202343d088dd114e236441288af0122036404f8009004a02840ca802101a2011408d86b101e630ec6ba80490c520714029803502ae02b401780f900ae324406f82011bda160c02c848d03c50086012859d0041003609a800d00a900260048040800f001c02a404d8072031c068814917d100ae01c80e2803b00ac363801d024a23bc02680508003013c000401d803a0002020c041000100a601480008013002400040618182000202fc31f000101761cc800080b301d40004057856a0002029ce89000101462678000809b034c0004047857a000201bc2ed000100d6177800080670afc000402b83ce0002012c339000100460a28011029100860008537057a07bc0f182e31d0e064c183401f823e17bc1c98e628037044c00040178d8e00040bd80770eaa0182008c6370022010c007401580020304037401380020cec03c80290199) (ReplayFast.packedGroup 0 0x1c8027026a000400680db013e01a406c800b00f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448882 : (runProg 6 (evenMask 217) (s2448882,get4 s2448882 0) p2448882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h107 h115 h120 h122 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448882 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z4074,Z926,Z926⟩,Z1570,Z2358⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3660,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1110,Z4161,Z1110,Z1110⟩,Z1745,(R Z2537 u115 115)⟩,⟨⟨Z553,Z3922,Z553,Z553⟩,Z1362,(R u7 Z1967 7),Z2771⟩,⟨⟨(R u71 Z730 71),Z4000,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1475,(R (R u107 Z2221 107) u123 123),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3427,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z977,Z4093,Z977,Z977⟩,Z1610,Z2378⟩,⟨⟨(R u65 Z402 65),Z3758,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1163,Z1828,(R Z2591 u122 122)⟩,⟨⟨Z596,Z3943,Z596,Z596⟩,Z1385,Z2022,Z2804⟩,⟨⟨Z778,Z4018,Z778,Z778⟩,Z1492,(R u107 Z2253 107),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨Z187,Z3514,Z187,Z187⟩,⟨Z1022,Z4112,Z1022,Z1022⟩,(R u1 Z1647 1),(R u107 Z2420 107)⟩,⟨⟨Z446,Z3830,Z446,Z446⟩,(R u121 Z1251 121),Z1854,Z2667⟩,⟨⟨(R u6 Z647 6),Z3962,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1407,(R u121 (R u107 Z2104 107) 121),(R u120 Z2895 120)⟩,⟨⟨(R u65 Z837 65),Z4036,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1518,Z2269,Z3252⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3591,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1063 6),Z4140,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1704,Z2463⟩,⟨⟨Z477,Z3881,Z477,Z477⟩,Z1300,(R u6 Z1920 6),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u7 Z688 7),Z3982,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1426,(R Z2164 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z880,Z4055,Z880,Z880⟩,Z1539,Z2327,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z949 u115 115),Z4078,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1575,Z2362⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3696,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1127 7),(R u107 Z1774 107),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z563,Z3926,Z563,Z563⟩,(R Z1372 u123 123),(R u71 Z1993 71),(R u120 Z2782 120)⟩,⟨⟨Z745,(R Z4004 u115 115),Z745,Z745⟩,Z1479,Z2235,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3437,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z984,Z4097,Z984,Z984⟩,Z1614,Z2382⟩,⟨⟨(R u65 Z411 65),Z3763,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1191,Z1833,(R u59 Z2611 59)⟩,⟨⟨Z610,Z3947,Z610,Z610⟩,Z1389,Z2042,(R u120 Z2834 120)⟩,⟨⟨Z789,Z4023,Z789,Z789⟩,Z1497,(R u107 Z2257 107),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3531,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,(R Z4117 u115 115),Z1034,Z1034⟩,(R u65 Z1676 65),(R u107 Z2425 107)⟩,⟨⟨Z454,Z3861,Z454,Z454⟩,(R u121 Z1258 121),Z1866,Z2687⟩,⟨⟨(R u70 Z661 70),Z3966,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1411,Z2117,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z849,Z4041,Z849,Z849⟩,Z1523,(R (R Z2299 u41 41) u61 61),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3613,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1076 6),Z4145,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1715,Z2474⟩,⟨⟨Z506,Z3904,Z506,Z506⟩,Z1316,(R u70 Z1938 70),Z2748⟩,⟨⟨(R u7 Z700 7),Z3986,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1450 u25 25) u61 61),(R Z2169 u122 122),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z889,Z4060,Z889,Z889⟩,Z1546,Z2332,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z963,Z4083,Z963,Z963⟩,Z1581,Z2367⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3712,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1146 71),Z1799,(R Z2567 u58 58)⟩,⟨⟨Z574,Z3930,Z574,Z574⟩,Z1376,(R u71 Z2000 71),Z2788⟩,⟨⟨Z752,Z4010,Z752,Z752⟩,Z1483,Z2239,(R u121 Z3148 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3446,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z4102,Z999,Z999⟩,Z1624,(R u107 Z2409 107)⟩,⟨⟨Z424,Z3780,Z424,Z424⟩,(R u120 Z1198 120),Z1839,Z2650⟩,⟨⟨Z622,Z3952,Z622,Z622⟩,Z1393,(R u120 Z2051 120),(R u120 Z2841 120)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4027,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1509,Z2261,Z3204⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3563,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z4122,Z1041,Z1041⟩,(R u65 Z1685 65),Z2443⟩,⟨⟨Z463,Z3868,Z463,Z463⟩,Z1269,Z1886,(R u120 Z2691 120)⟩,⟨⟨(R u70 Z670 70),Z3973,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1416,(R (R Z2140 u41 41) u58 58),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z858,Z4046,Z858,Z858⟩,Z1531,Z2305,Z3265⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3619,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4150,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1730,(R Z2485 u128 128)⟩,⟨⟨(R u107 Z519 107),Z3909,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1320 u122 122),(R u70 Z1946 70),Z2752⟩,⟨⟨(R u71 Z714 71),Z3990,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,(R u107 Z2203 107),(R u59 Z3058 59)⟩,⟨⟨Z896,Z4064,Z896,Z896⟩,Z1561,Z2341,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3417,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z973,Z4088,Z973,Z973⟩,Z1585,Z2372⟩,⟨⟨(R u1 Z373 1),Z3735,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),Z1818,Z2579⟩,⟨⟨Z578,Z3937,Z578,Z578⟩,Z1380,Z2005,(R u120 Z2793 120)⟩,⟨⟨Z769,Z4014,Z769,Z769⟩,Z1487,Z2243,Z3158⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨Z1003,(R Z4107 u115 115),Z1003,Z1003⟩,(R Z1637 u128 128),(R u107 Z2415 107)⟩,⟨⟨Z434,Z3803,Z434,Z434⟩,(R u120 Z1207 120),Z1849,Z2657⟩,⟨⟨(R Z630 u69 69),Z3956,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1403,(R u121 Z2096 121),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z828 65),Z4032,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,Z2265,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3569,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1053 u69 69),Z4135,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,Z2457⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,(R (R Z1293 u25 25) u58 58),(R Z1900 u69 69),Z2700⟩,⟨⟨(R u70 Z677 70),Z3978,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1420,Z2154,(R u121 Z2941 121)⟩,⟨⟨Z873,Z4050,Z873,Z873⟩,Z1535,Z2323,Z3271⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3653,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),(R Z4155 u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1741,(R u121 Z2522 121)⟩,⟨⟨Z549,Z3914,Z549,Z549⟩,Z1349,(R u70 Z1951 70),Z2760⟩,⟨⟨(R u71 Z723 71),Z3994,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1465,(R u107 Z2214 107),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z905,Z4069,Z905,Z905⟩,Z1565,Z2346,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z929,Z4075,Z929,Z929⟩,Z1571,Z2359⟩,⟨⟨Z315,Z3661,Z315,Z315⟩,⟨(R u7 Z1113 7),Z4165,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2541⟩,⟨⟨Z556,Z3923,Z556,Z556⟩,Z1365,(R u7 Z1976 7),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z732 71),Z4001,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1476,(R (R u107 Z2222 107) u123 123),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3433,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z979,Z4094,Z979,Z979⟩,Z1611,Z2379⟩,⟨⟨(R u65 Z403 65),Z3759,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1168,Z1829,(R Z2592 u122 122)⟩,⟨⟨Z599,Z3944,Z599,Z599⟩,Z1386,(R Z2034 u56 56),Z2806⟩,⟨⟨Z784,Z4019,Z784,Z784⟩,Z1493,(R u107 Z2254 107),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨Z188,Z3515,Z188,Z188⟩,⟨(R Z1025 u5 5),Z4114,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1661 u41 41) u49 49),(R u107 Z2421 107)⟩,⟨⟨Z448,Z3854,Z448,Z448⟩,(R u121 Z1252 121),Z1857,(R u120 Z2684 120)⟩,⟨⟨(R u6 Z648 6),Z3963,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1408,(R u121 (R u107 Z2106 107) 121),(R u120 Z2897 120)⟩,⟨⟨Z840,Z4037,Z840,Z840⟩,Z1519,Z2275,Z3253⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3593,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1067 6),(R Z4141 u115 115),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1705,Z2466⟩,⟨⟨(R Z500 u43 43),Z3898,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1301,(R u6 Z1921 6),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u7 Z691 7),Z3983,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1427,(R Z2166 u122 122),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z882,Z4056,Z882,Z882⟩,Z1540,Z2328,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z950 u115 115),Z4079,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1576,Z2363⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3707,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1139 71),(R u107 Z1777 107),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z564,(R Z3927 u115 115),Z564,Z564⟩,(R Z1373 u123 123),(R u71 Z1994 71),(R u120 Z2783 120)⟩,⟨⟨Z746,Z4005,Z746,Z746⟩,Z1480,Z2236,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3439,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,Z4099,Z986,Z986⟩,Z1615,Z2384⟩,⟨⟨Z417,Z3764,Z417,Z417⟩,(R u120 Z1193 120),Z1836,(R u59 Z2612 59)⟩,⟨⟨Z616,Z3948,Z616,Z616⟩,Z1390,(R u120 Z2043 120),(R u120 Z2835 120)⟩,⟨⟨Z790,Z4024,Z790,Z790⟩,Z1499,(R u107 Z2258 107),(R Z3184 u58 58)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3545,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z4118,Z1035,Z1035⟩,(R u65 Z1679 65),(R u107 Z2427 107)⟩,⟨⟨Z457,Z3863,Z457,Z457⟩,(R u121 Z1260 121),Z1869,Z2688⟩,⟨⟨(R u70 Z664 70),(R Z3967 u115 115),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1412,Z2128,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z850,(R Z4042 u115 115),Z850,Z850⟩,Z1525,(R (R Z2301 u41 41) u61 61),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3615,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1079,Z4146,Z1079,Z1079⟩,Z1721,Z2479⟩,⟨⟨(R u107 Z507 107),Z3906,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1317 u122 122),(R u70 Z1940 70),Z2749⟩,⟨⟨(R u7 Z703 7),Z3987,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1451 u25 25) u61 61),(R u107 Z2197 107),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z892,Z4061,Z892,Z892⟩,Z1547,Z2333,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z964,(R Z4084 u115 115),Z964,Z964⟩,Z1582,Z2368⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3713,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1148 71),Z1811,Z2570⟩,⟨⟨Z575,Z3933,Z575,Z575⟩,Z1377,(R u71 Z2002 71),(R u120 Z2790 120)⟩,⟨⟨Z755,Z4011,Z755,Z755⟩,Z1484,Z2240,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3458,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,Z4104,Z1000,Z1000⟩,Z1634,Z2411⟩,⟨⟨Z425,Z3782,Z425,Z425⟩,Z1200,Z1846,Z2651⟩,⟨⟨Z625,Z3953,Z625,Z625⟩,Z1394,(R u120 Z2054 120),Z2846⟩,⟨⟨(R u65 Z821 65),Z4029,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,Z2262,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3564,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1045,Z4132,Z1045,Z1045⟩,Z1687,Z2445⟩,⟨⟨Z466,Z3873,Z466,Z466⟩,Z1283,Z1889,(R u120 Z2692 120)⟩,⟨⟨(R u70 Z673 70),Z3974,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1417,(R (R Z2141 u41 41) u58 58),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z860,Z4047,Z860,Z860⟩,Z1532,Z2306,Z3267⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3620,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),Z4151,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1731,(R Z2486 u128 128)⟩,⟨⟨Z521,Z3910,Z521,Z521⟩,(R Z1321 u122 122),(R u70 Z1947 70),Z2753⟩,⟨⟨(R u71 Z717 71),Z3991,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1458,(R u107 Z2205 107),(R Z3078 u58 58)⟩,⟨⟨Z897,Z4065,Z897,Z897⟩,Z1562,Z2342,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3422,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z974,Z4089,Z974,Z974⟩,Z1586,Z2374⟩,⟨⟨(R u1 Z379 1),Z3737,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1155 71),Z1823,Z2583⟩,⟨⟨Z579,Z3938,Z579,Z579⟩,Z1381,Z2011,(R u120 Z2794 120)⟩,⟨⟨Z771,Z4015,Z771,Z771⟩,Z1488,(R u107 Z2250 107),Z3172⟩⟩,⟨⟨⟨Z161,Z3495,Z161,Z161⟩,⟨Z1004,Z4108,Z1004,Z1004⟩,(R Z1638 u128 128),Z2416⟩,⟨⟨Z437,Z3806,Z437,Z437⟩,Z1210,Z1850,Z2661⟩,⟨⟨(R Z632 u69 69),Z3957,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1404,(R u121 Z2098 121),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z830 65),Z4033,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,Z2266,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3570,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1054 u69 69),Z4137,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1698,Z2458⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,(R (R Z1294 u25 25) u58 58),(R Z1901 u69 69),Z2710⟩,⟨⟨(R u70 Z679 70),Z3979,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,Z2156,(R u121 Z2942 121)⟩,⟨⟨Z875,Z4051,Z875,Z875⟩,Z1536,Z2324,Z3274⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3654,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1102 70),(R Z4156 u115 115),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1742,(R u121 Z2523 121)⟩,⟨⟨Z550,Z3916,Z550,Z550⟩,Z1351,Z1952,Z2761⟩,⟨⟨(R u71 Z726 71),Z3997,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1466,(R (R u107 Z2217 107) u123 123),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z907,Z4070,Z907,Z907⟩,Z1566,Z2348,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z4076,Z935,Z935⟩,Z1572,Z2360⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3689,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1118 7),Z4166,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,Z2553⟩,⟨⟨Z557,Z3924,Z557,Z557⟩,(R Z1370 u123 123),(R u71 Z1988 71),(R u120 Z2780 120)⟩,⟨⟨Z735,Z4002,Z735,Z735⟩,Z1477,Z2223,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3434,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z980,Z4095,Z980,Z980⟩,Z1612,Z2380⟩,⟨⟨(R u65 Z405 65),Z3760,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1174,Z1830,(R Z2593 u122 122)⟩,⟨⟨(R Z601 u5 5),Z3945,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1387,(R Z2035 u56 56),Z2818⟩,⟨⟨Z786,Z4020,Z786,Z786⟩,Z1494,(R u107 Z2255 107),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨Z189,Z3517,Z189,Z189⟩,⟨(R Z1027 u5 5),Z4115,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),Z2422⟩,⟨⟨Z450,Z3859,Z450,Z450⟩,(R u121 Z1255 121),Z1860,(R u120 Z2685 120)⟩,⟨⟨(R u6 Z651 6),Z3964,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,(R u121 Z2107 121),(R u120 Z2898 120)⟩,⟨⟨Z845,Z4039,Z845,Z845⟩,Z1520,Z2276,Z3257⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3596,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1069 6),Z4142,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1707,Z2470⟩,⟨⟨Z503,Z3900,Z503,Z503⟩,Z1307,(R u6 Z1925 6),Z2745⟩,⟨⟨(R u7 Z695 7),Z3984,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R Z2167 u122 122),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z884,(R Z4057 u115 115),Z884,Z884⟩,Z1541,Z2329,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z951,Z4081,Z951,Z951⟩,Z1578,Z2365⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3708,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1142 71),(R u107 Z1783 107),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z566,(R Z3928 u115 115),Z566,Z566⟩,(R Z1374 u123 123),(R u71 Z1997 71),Z2784⟩,⟨⟨Z749,Z4006,Z749,Z749⟩,Z1481,Z2237,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3441,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z988,Z4100,Z988,Z988⟩,Z1619,Z2385⟩,⟨⟨Z421,Z3776,Z421,Z421⟩,Z1194,Z1837,Z2647⟩,⟨⟨Z618,Z3949,Z618,Z618⟩,Z1391,(R u120 Z2045 120),(R u120 Z2836 120)⟩,⟨⟨Z792,Z4025,Z792,Z792⟩,Z1500,(R u107 Z2259 107),Z3193⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3546,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z4120,Z1037,Z1037⟩,(R u65 Z1682 65),Z2432⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,(R u121 Z1261 121),(R Z1875 u5 5),Z2689⟩,⟨⟨(R u70 Z667 70),(R Z3968 u115 115),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1414,Z2132,(R u120 Z2908 120)⟩,⟨⟨Z854,Z4043,Z854,Z854⟩,Z1526,Z2303,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3616,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),(R Z4147 u115 115),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1722,(R Z2482 u128 128)⟩,⟨⟨(R u107 Z510 107),Z3907,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1318 u122 122),(R u70 Z1941 70),Z2750⟩,⟨⟨(R u7 Z704 7),Z3988,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1453 u25 25) u61 61),(R u107 Z2200 107),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z894,Z4062,Z894,Z894⟩,Z1550,Z2335,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z970,Z4085,Z970,Z970⟩,Z1583,Z2369⟩,⟨⟨Z368,Z3715,Z368,Z368⟩,(R u71 Z1150 71),Z1812,Z2573⟩,⟨⟨Z576,Z3934,Z576,Z576⟩,Z1378,(R u71 Z2003 71),(R u120 Z2791 120)⟩,⟨⟨Z758,Z4012,Z758,Z758⟩,Z1485,Z2241,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3477,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z4105,Z1001,Z1001⟩,(R Z1635 u128 128),(R u107 Z2413 107)⟩,⟨⟨Z431,Z3783,Z431,Z431⟩,(R u120 Z1202 120),Z1847,Z2655⟩,⟨⟨(R Z627 u69 69),Z3954,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,Z2059,Z2847⟩,⟨⟨(R u65 Z824 65),Z4030,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,Z2263,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3566,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1048,Z4133,Z1048,Z1048⟩,Z1693,Z2450⟩,⟨⟨Z468,Z3874,Z468,Z468⟩,(R (R Z1291 u25 25) u58 58),Z1892,Z2693⟩,⟨⟨(R u70 Z674 70),Z3976,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1418,(R (R Z2142 u41 41) u58 58),(R u121 Z2939 121)⟩,⟨⟨Z863,Z4048,Z863,Z863⟩,Z1533,Z2317,Z3268⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3627,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4152,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1733,(R Z2487 u128 128)⟩,⟨⟨Z527,Z3912,Z527,Z527⟩,Z1322,(R u70 Z1949 70),Z2758⟩,⟨⟨(R u71 Z720 71),Z3992,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1460,(R u107 Z2209 107),Z3098⟩,⟨⟨Z898,Z4066,Z898,Z898⟩,Z1563,Z2343,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3424,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z975,Z4090,Z975,Z975⟩,Z1587,Z2376⟩,⟨⟨(R u65 Z396 65),Z3739,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1156 71),Z1824,(R Z2588 u122 122)⟩,⟨⟨Z580,Z3940,Z580,Z580⟩,Z1382,Z2013,Z2796⟩,⟨⟨Z772,Z4016,Z772,Z772⟩,Z1490,(R u107 Z2251 107),Z3173⟩⟩,⟨⟨⟨Z162,Z3509,Z162,Z162⟩,⟨Z1013,Z4110,Z1013,Z1013⟩,(R Z1639 u128 128),Z2418⟩,⟨⟨Z440,Z3817,Z440,Z440⟩,(R u121 Z1246 121),Z1851,Z2662⟩,⟨⟨(R u6 Z635 6),Z3958,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1405,(R u121 Z2100 121),(R u120 Z2891 120)⟩,⟨⟨(R u65 Z832 65),Z4034,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,Z2267,Z3211⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3575,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z4138,Z1057,Z1057⟩,Z1699,Z2460⟩,⟨⟨Z473,Z3878,Z473,Z473⟩,(R Z1295 u58 58),(R u6 Z1912 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z682,Z3980,Z682,Z682⟩,Z1422,Z2158,(R u121 Z2943 121)⟩,⟨⟨Z876,Z4052,Z876,Z876⟩,Z1537,Z2325,Z3276⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3656,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1103 70),(R Z4157 u115 115),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1743,(R u121 Z2531 121)⟩,⟨⟨Z551,Z3918,Z551,Z551⟩,Z1354,Z1958,Z2762⟩,⟨⟨(R u71 Z727 71),Z3998,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,(R (R u107 Z2219 107) u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z911,(R Z4071 u115 115),Z911,Z911⟩,Z1567,Z2356,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z947 u115 115),Z4077,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1573,Z2361⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3690,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1124 7),Z4167,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1752,Z2557⟩,⟨⟨Z559,Z3925,Z559,Z559⟩,(R Z1371 u123 123),(R u71 Z1991 71),(R u120 Z2781 120)⟩,⟨⟨Z739,(R Z4003 u115 115),Z739,Z739⟩,Z1478,Z2234,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3436,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,(R Z4096 u115 115),Z981,Z981⟩,Z1613,Z2381⟩,⟨⟨(R u65 Z408 65),Z3762,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1186 u56 56),Z1831,(R u59 Z2599 59)⟩,⟨⟨(R Z602 u5 5),Z3946,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1388,(R u120 Z2040 120),Z2819⟩,⟨⟨Z787,Z4021,Z787,Z787⟩,Z1496,(R u107 Z2256 107),(R Z3182 u61 61)⟩⟩,⟨⟨⟨Z190,Z3524,Z190,Z190⟩,⟨Z1032,Z4116,Z1032,Z1032⟩,(R u65 Z1673 65),Z2424⟩,⟨⟨Z451,Z3860,Z451,Z451⟩,(R u121 Z1257 121),Z1863,(R u120 Z2686 120)⟩,⟨⟨Z656,Z3965,Z656,Z656⟩,Z1410,(R u121 Z2109 121),(R u120 Z2904 120)⟩,⟨⟨Z847,Z4040,Z847,Z847⟩,Z1522,(R (R Z2297 u41 41) u61 61),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3608,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1074 6),Z4144,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,Z2472⟩,⟨⟨(R u107 Z504 107),Z3902,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1312,(R u70 Z1935 70),Z2747⟩,⟨⟨(R u7 Z697 7),Z3985,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1442,(R Z2168 u122 122),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z886,Z4058,Z886,Z886⟩,Z1545,Z2330,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z952,Z4082,Z952,Z952⟩,Z1579,Z2366⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3710,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1144 71),(R Z1795 u115 115),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z568,Z3929,Z568,Z568⟩,Z1375,(R u71 Z1999 71),Z2787⟩,⟨⟨Z751,Z4009,Z751,Z751⟩,Z1482,Z2238,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3445,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z4101,Z998,Z998⟩,Z1621,Z2386⟩,⟨⟨Z422,Z3778,Z422,Z422⟩,(R u120 Z1196 120),Z1838,Z2649⟩,⟨⟨Z619,Z3950,Z619,Z619⟩,Z1392,(R u120 Z2049 120),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z798 1),(R Z4026 u115 115),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1508,Z2260,Z3194⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3550,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,Z4121,Z1039,Z1039⟩,(R u65 Z1684 65),Z2435⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,Z1263,Z1880,(R u120 Z2690 120)⟩,⟨⟨(R u70 Z668 70),Z3969,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,(R (R Z2138 u41 41) u58 58),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z856,Z4045,Z856,Z856⟩,Z1528,Z2304,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3618,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4148,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1727,(R Z2484 u128 128)⟩,⟨⟨(R u107 Z516 107),Z3908,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1319 u122 122),(R u70 Z1944 70),Z2751⟩,⟨⟨(R u7 Z706 7),Z3989,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1455,(R u107 Z2201 107),Z3052⟩,⟨⟨Z895,Z4063,Z895,Z895⟩,Z1559,Z2336,Z3322⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3415,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z972,Z4087,Z972,Z972⟩,Z1584,Z2371⟩,⟨⟨(R u1 Z370 1),Z3733,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),Z1815,Z2577⟩,⟨⟨Z577,Z3936,Z577,Z577⟩,Z1379,(R u71 Z2004 71),(R u120 Z2792 120)⟩,⟨⟨Z768,Z4013,Z768,Z768⟩,Z1486,Z2242,Z3155⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3481,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,Z4106,Z1002,Z1002⟩,(R Z1636 u128 128),(R u107 Z2414 107)⟩,⟨⟨Z433,Z3801,Z433,Z433⟩,(R u120 Z1204 120),Z1848,Z2656⟩,⟨⟨(R Z628 u69 69),Z3955,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1402,(R u121 (R u107 Z2093 107) 121),(R Z2858 u115 115)⟩,⟨⟨(R u65 Z826 65),Z4031,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,Z2264,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3568,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1051 u69 69),(R Z4134 u115 115),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1695,Z2456⟩,⟨⟨Z469,Z3875,Z469,Z469⟩,(R (R Z1292 u25 25) u58 58),Z1895,(R Z2697 u115 115)⟩,⟨⟨(R u70 Z676 70),Z3977,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1419,(R Z2143 u58 58),(R u121 Z2940 121)⟩,⟨⟨Z868,Z4049,Z868,Z868⟩,Z1534,Z2318,Z3270⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3635,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),(R Z4153 u115 115),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1736,(R u121 Z2519 121)⟩,⟨⟨Z548,Z3913,Z548,Z548⟩,(R Z1343 u25 25),(R u70 Z1950 70),Z2759⟩,⟨⟨(R u71 Z721 71),Z3993,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,(R u107 Z2211 107),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z902,Z4068,Z902,Z902⟩,Z1564,Z2345,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3425,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z976,Z4091,Z976,Z976⟩,Z1609,Z2377⟩,⟨⟨(R u65 Z399 65),Z3756,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1158,Z1825,(R Z2589 u122 122)⟩,⟨⟨Z590,Z3942,Z590,Z590⟩,Z1383,Z2016,Z2797⟩,⟨⟨Z775,Z4017,Z775,Z775⟩,Z1491,(R u107 Z2252 107),Z3178⟩⟩,⟨⟨⟨Z164,Z3510,Z164,Z164⟩,⟨Z1019,Z4111,Z1019,Z1019⟩,Z1640,(R u107 Z2419 107)⟩,⟨⟨Z443,Z3823,Z443,Z443⟩,(R u121 Z1249 121),Z1852,Z2663⟩,⟨⟨(R u6 Z638 6),Z3961,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1406,(R u121 (R u107 Z2102 107) 121),(R u120 Z2892 120)⟩,⟨⟨(R u65 Z834 65),Z4035,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,Z2268,Z3251⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3589,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),Z4139,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1701,Z2461⟩,⟨⟨Z474,Z3879,Z474,Z474⟩,Z1296,(R u6 Z1918 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z686,Z3981,Z686,Z686⟩,Z1423,Z2161,(R u121 Z2944 121)⟩,⟨⟨Z878,Z4054,Z878,Z878⟩,Z1538,Z2326,Z3277⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3658,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1105,Z4159,Z1105,Z1105⟩,Z1744,(R u121 Z2532 121)⟩,⟨⟨Z552,Z3921,Z552,Z552⟩,Z1360,(R u7 Z1965 7),Z2770⟩,⟨⟨(R u71 Z729 71),Z3999,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1471,(R (R u107 Z2220 107) u123 123),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z925,Z4072,Z925,Z925⟩,Z1569,Z2357,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448882 ok2448882)
