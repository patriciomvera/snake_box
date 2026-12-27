import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2268193 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 125355600674856) (lf 548883) (lf 548883)) (lf 62126769446953) (lf 120960574849172) (lf 141304224653501)) (node (node (lf 84672462880915) (lf 138551887888456) (lf 84672462880915) (lf 84672462880915)) (lf 1414164371881811994) (lf 139103322218709) (lf 3162411)) (node (lf 10537361557) (lf 106115557171377) (lf 128108474179749) (lf 3187075)) (node (lf 56628003282983) (lf 1679437) (lf 140203773485231) (lf 15301927012))) (node (node (node (lf 1351813) (lf 12080431156) (lf 1351813) (lf 1351813)) (lf 103916265447573) (lf 53332287348809) (lf 141304224751841)) (node (node (lf 117110136316053) (lf 15705227350) (lf 117110136316053) (lf 117110136316053)) (lf 106115557138605) (lf 69825498701911) (lf 3506497)) (node (lf 14966579351) (lf 46734143692867) (lf 62129454243881) (lf 10201636888)) (node (lf 128104984289447) (lf 15906611405) (lf 132507057856721) (lf 12080021521))) (node (node (node (lf 237585) (lf 139650191573046) (lf 237585) (lf 237585)) (lf 31339772813337) (lf 119311441764505) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 131956428636256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 69823350956087) (lf 9371954918371161194654) (lf 3391829)) (node (lf 123708011454617) (lf 7822338331541218279556) (lf 1117024664621220008) (lf 835589)) (node (lf 7315234859) (lf 16040714439) (lf 2039929) (lf 1916945))) (node (node (node (lf 1433759) (lf 125357211287616) (lf 1433759) (lf 1433759)) (lf 106115288719513) (lf 1558297154291458122) (lf 3227927)) (node (node (lf 32437673631771) (lf 16913350780) (lf 32437673631771) (lf 32437673631771)) (lf 7084410014100092207262) (lf 141302345474257) (lf 3391845)) (node (lf 55528894341157) (lf 99135754527523827993837576) (lf 139104396091621) (lf 12214255623)) (node (lf 7449600047) (lf 8265082710607389065360) (lf 2089179) (lf 125354526933016)))) (node (node (node (node (lf 1597575) (lf 136350717116456) (lf 1597575) (lf 1597575)) (lf 132504104607913) (lf 119311441649815) (lf 1720444884026638398)) (node (node (lf 46732801122323) (lf 123159530176596) (lf 46732801122323) (lf 46732801122323)) (lf 35738222026805) (lf 139103053717709) (lf 3391797)) (node (lf 12684861589) (lf 9445602264933595545776) (lf 127558718357668) (lf 3416479)) (node (lf 100617059360931) (lf 7315529805) (lf 1144046262788145326) (lf 1917063))) (node (node (node (lf 319495) (lf 139650057355316) (lf 319495) (lf 319495)) (lf 103366241058964) (lf 53332287332425) (lf 141303956250849)) (node (node (lf 7822230220957683957892) (lf 139652339056726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139101174472861) (lf 69825364451407) (lf 3227973)) (node (lf 53328528793625) (lf 55530505183301) (lf 62129454227497) (lf 12214902838)) (node (lf 128104984289445) (lf 6376005711) (lf 9445818464107210014928) (lf 12482723857))) (node (node (node (lf 1417373) (lf 117660227125306) (lf 1417373) (lf 1417373)) (lf 35737953542185) (lf 119311441666201) (lf 3178765)) (node (node (lf 84628054252196339615170568) (lf 15301656676) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 69823216705583) (lf 1843297) (lf 3539285)) (node (lf 2885984291) (lf 1630279) (lf 68727060930661) (lf 16107217008)) (node (lf 7315365933) (lf 53331750412361) (lf 136904835801273) (lf 16912449553))) (node (node (node (lf 139273) (lf 136352327729216) (lf 139273) (lf 139273)) (lf 136901614297241) (lf 53332555817045) (lf 3473689)) (node (node (lf 50031738707987) (lf 139654083887216) (lf 50031738707987) (lf 50031738707987)) (lf 1581121) (lf 9445746397716005191840) (lf 3539301)) (node (lf 99517413499043) (lf 128107132035271) (lf 139104396091565) (lf 12886007872)) (node (lf 16040468655) (lf 1744981) (lf 1794235) (lf 136349643374616)))) (node (node (node (node (lf 873787397950718084) (lf 102266661453876) (lf 873787397950718084) (lf 873787397950718084)) (lf 8855301943827497287824) (lf 118761685827734) (lf 1153061708313116862)) (node (node (lf 83418980732527781374738436) (lf 131955623329876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 68723570860061) (lf 9298167940976811344028) (lf 3522869)) (node (lf 6375596055) (lf 1597507) (lf 13208364209916567142438) (lf 3539325)) (node (lf 1384489) (lf 13758980293) (lf 62129856946225) (lf 16644104312))) (node (node (node (lf 1368199) (lf 116560447045686) (lf 1368199) (lf 1368199)) (lf 104465954168998) (lf 48933972287513) (lf 9482770506746634698944)) (node (node (lf 100615985504407) (lf 15705260122) (lf 100615985504407) (lf 100615985504407)) (lf 9298023808194401697948) (lf 140202833862871) (lf 3457353)) (node (lf 53330676293661) (lf 97926681115943859833552900) (lf 132506789388489) (lf 13422862408)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 1040505) (lf 14362001425))) (node (node (node (lf 253969) (lf 15704997946) (lf 253969) (lf 253969)) (lf 35737953443865) (lf 119311307448473) (lf 3326221)) (node (node (lf 119307280507029) (lf 139653278580836) (lf 119307280507029) (lf 119307280507029)) (lf 106115691372703) (lf 12986944728738600452128) (lf 3318163)) (node (lf 93469629776035) (lf 56630687899719) (lf 68727060930605) (lf 17046741118)) (node (lf 12685025453) (lf 62128917192781) (lf 136904768684216) (lf 98966247473176))) (node (node (node (lf 1187977) (lf 117661166649416) (lf 1187977) (lf 1187977)) (lf 136901614280873) (lf 68725987057749) (lf 3522847)) (node (lf 981871590655615122) (lf 11806208975238511067168) (lf 1876069) (lf 3285391)) (node (lf 125905692598437) (lf 7969930299079227113608) (lf 9298240007367613317292) (lf 14228185172)) (node (lf 16040583343) (lf 1531272257522401300) (lf 208915598770236) (lf 100066832859176)))) (node (node (node (node (lf 303109) (lf 117659824472116) (lf 303109) (lf 303109)) (lf 1387141674337476628) (lf 53332287348821) (lf 141304358969537)) (node (node (lf 117108525670547) (lf 119861129461846) (lf 117108525670547) (lf 117108525670547)) (lf 68723839311901) (lf 53332690034767) (lf 3375425)) (node (lf 12819112095) (lf 13624713411) (lf 57731273498697) (lf 3539327)) (node (lf 89464347826474012186542088) (lf 14832771277) (lf 13577312605488242360368) (lf 17046757502))) (node (node (node (lf 110512261243017) (lf 12214648886) (lf 110512261243017) (lf 110512261243017)) (lf 104465886920854) (lf 66526426767385) (lf 3260675)) (node (node (lf 118209782145171) (lf 139652607492186) (lf 118209782145171) (lf 118209782145171)) (lf 35738356244527) (lf 140202699579599) (lf 3342667)) (node (lf 123708011454623) (lf 117111747322053) (lf 136905372803273) (lf 14630821978)) (node (lf 837765199746654370) (lf 16040730831) (lf 1040439) (lf 15033573472))) (node (node (node (lf 9961593105864873607174) (lf 109964048269376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101717107974313) (lf 136903761928345) (lf 3260687)) (node (node (lf 119307280490633) (lf 16912449638) (lf 119307280490633) (lf 119307280490633)) (lf 105015911309487) (lf 123710025179345) (lf 3473761)) (node (lf 55528894275619) (lf 927851487757353094) (lf 132507057873125) (lf 11274616839)) (node (lf 8707709976289488486564) (lf 132506252353743) (lf 2072811) (lf 116558433779736))) (node (node (node (lf 1543675923) (lf 13422608456) (lf 1543675923) (lf 1543675923)) (lf 136901614182553) (lf 68725718556749) (lf 3424553)) (node (lf 6241361947) (lf 141300197744829) (lf 1603338648727093284) (lf 3482023)) (node (lf 8412490009117514285188) (lf 1663051) (lf 69826572574799) (lf 14630838362)) (node (lf 62126769446959) (lf 121510330671253) (lf 1711436585126035516) (lf 116559507521576))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275124776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 91880723694654925561987088) (lf 990910679573102740) (lf 141304224522429)) (node (node (lf 1220629) (lf 139651399532616) (lf 1220629) (lf 1220629)) (lf 11584834534455803985946) (lf 123709890928797) (lf 3309867)) (node (lf 10805813397) (lf 106115557105825) (lf 130307497435301) (lf 3219847)) (node (lf 56628540153895) (lf 5436448843) (lf 1144046262788374734) (lf 835591))) (node (node (node (lf 1613957) (lf 15704948788) (lf 1613957) (lf 1613957)) (lf 103366442524836) (lf 66526963769431) (lf 141304224751809)) (node (node (lf 117110136348821) (lf 131955757547606) (lf 117110136348821) (lf 117110136348821)) (lf 106115557138589) (lf 53332690001951) (lf 3522881)) (node (lf 14966841503) (lf 55530236715075) (lf 66527500755017) (lf 11275378728)) (node (lf 128105521160359) (lf 8707854109071898132676) (lf 132507057856689) (lf 12080783412))) (node (node (node (lf 368657) (lf 105565599039546) (lf 368657) (lf 368657)) (lf 35737953558569) (lf 136904298930391) (lf 3547567)) (node (node (lf 1253401) (lf 136354475212896) (lf 1253401) (lf 1253401)) (lf 69823350956079) (lf 9371954918371161129118) (lf 3424597)) (node (lf 7084274890716363292816) (lf 8412634141899923931268) (lf 15906726091) (lf 1089638)) (node (lf 3288703013) (lf 16040845519) (lf 141303956185305) (lf 1917073))) (node (node (node (lf 1695903) (lf 12885737536) (lf 1695903) (lf 1695903)) (lf 136902151184567) (lf 1558297154291458074) (lf 3277079)) (node (node (lf 50029859676187) (lf 17047568510) (lf 50029859676187) (lf 50029859676187)) (lf 9371810785588751548590) (lf 141302345474209) (lf 3424613)) (node (lf 88255274378863047984037892) (lf 99135754527527676485877768) (lf 132507057823949) (lf 12214919222)) (node (lf 11879702699) (lf 8855378520966094717072) (lf 2089147) (lf 10201382936)))) (node (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (lf 7084346957107568115856) (lf 122609976533143) (lf 17249067231)) (node (node (lf 46731190542357) (lf 125358553464916) (lf 46731190542357) (lf 46731190542357)) (lf 68723839311931) (lf 139103053717661) (lf 3424565)) (node (lf 14832345237) (lf 9445602264933595545760) (lf 129757741613220) (lf 3441021)) (node (lf 783718705347707014) (lf 6241755205) (lf 1144045712696787118) (lf 16107044871))) (node (node (node (lf 581639) (lf 102266795671606) (lf 581639) (lf 581639)) (lf 846777897163456660) (lf 66526963769429) (lf 141303956250817)) (node (node (lf 1237015) (lf 123159932829786) (lf 1237015) (lf 1237015)) (lf 139100905971885) (lf 69825364451359) (lf 3375433)) (node (lf 53330676293663) (lf 55531042054213) (lf 57731139051561) (lf 12483338298)) (node (lf 6789194545579406164104) (lf 7449747535) (lf 9445818464107210014896) (lf 12885426193))) (node (node (node (lf 1679517) (lf 119859250413626) (lf 1679517) (lf 1679517)) (lf 35737953542169) (lf 136903762043033) (lf 3195149)) (node (node (lf 84628054252200188107210760) (lf 15705342052) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 69823216705567) (lf 53332555735073) (lf 3359067)) (node (lf 11208532131) (lf 56629748359235) (lf 62129722662989) (lf 16644087928)) (node (lf 11879686315) (lf 62127843434569) (lf 140754200363224) (lf 17046683665))) (node (node (node (lf 270353) (lf 138551351017536) (lf 270353) (lf 270353)) (lf 106115288703129) (lf 68725987057755) (lf 3490073)) (node (node (lf 10404224882845128286226) (lf 138555109113976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11806208975238779568176) (lf 9445746397716005126304) (lf 3359079)) (node (lf 125905692565667) (lf 128106595147913) (lf 139104127590605) (lf 13422362631)) (node (lf 11745452199) (lf 48933972254741) (lf 1144052859522465978) (lf 138548666662936)))) (node (node (node (node (lf 1089541) (lf 105565196386356) (lf 1089541) (lf 1089541)) (lf 8855301943827363070096) (lf 999917878962077846) (lf 141304359002361)) (node (node (lf 99516071190675) (lf 136353669906516) (lf 99516071190675) (lf 99516071190675)) (lf 35738221977629) (lf 9298167940976811278492) (lf 3359035)) (node (lf 6375858207) (lf 5033730115) (lf 1908841) (lf 3359103)) (node (lf 89462576903014139050622984) (lf 14832738507) (lf 62129856716849) (lf 16912449543))) (node (node (node (lf 1630343) (lf 117659958689846) (lf 1630343) (lf 1630343)) (lf 104465954168982) (lf 66526426865689) (lf 3162371)) (node (node (lf 118208171548823) (lf 131956025983066) (lf 118208171548823) (lf 118208171548823)) (lf 9298023808194401632412) (lf 123710025162911) (lf 3490121)) (node (lf 53330676293657) (lf 125907571876035) (lf 132506789388457) (lf 14228168788)) (node (lf 1342097980676988962) (lf 14027448523) (lf 991335) (lf 14630469649))) (node (node (node (lf 385041) (lf 131953878499386) (lf 385041) (lf 385041)) (lf 66524816023593) (lf 136903762026649) (lf 3162383)) (node (node (lf 101715631349911) (lf 1917030) (lf 101715631349911) (lf 101715631349911)) (lf 140200686117047) (lf 12986944728738332016672) (lf 3375457)) (node (lf 1351717) (lf 118210990497987) (lf 68726792429645) (lf 1105937)) (node (lf 12684992677) (lf 62128917192777) (lf 1153058409375531192) (lf 100065759117336))) (node (node (node (lf 1319057) (lf 119860189937736) (lf 1319057) (lf 1319057)) (lf 136901614280857) (lf 53332555767837) (lf 3277089)) (node (lf 1286173) (lf 11806208974138999439392) (lf 59930162274341) (lf 3408241)) (node (lf 125906229469349) (lf 8560262138234951729288) (lf 69826572574823) (lf 14362001415)) (node (lf 8781505959783715651750) (lf 1531274456545656852) (lf 208915598639164) (lf 102265856147496)))) (node (node (node (node (lf 565253) (lf 119858847760436) (lf 565253) (lf 565253)) (lf 1387139475112755220) (lf 48934106603593) (lf 141304358904033)) (node (node (lf 117110136283283) (lf 123159664394326) (lf 117110136283283) (lf 117110136283283)) (lf 106115557187765) (lf 69825498701915) (lf 3408193)) (node (lf 14966595743) (lf 13624729795) (lf 57731273498665) (lf 1105925)) (node (lf 89464347826477860678582280) (lf 15906513101) (lf 13577312604388730732592) (lf 10200743953))) (node (node (node (lf 6198790635083801870468) (lf 15704965174) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1515577) (lf 123709622509781) (lf 3416479)) (node (node (lf 118209782210711) (lf 125359358771296) (lf 118209782210711) (lf 118209782210711)) (lf 35738356244511) (lf 140202699579551) (lf 3178833)) (node (lf 106113677893785) (lf 125907840344261) (lf 136905372803241) (lf 15033475168)) (node (lf 1053937981860438178) (lf 13893198023) (lf 843863) (lf 15301640209))) (node (node (node (lf 1302663) (lf 116561118134336) (lf 1302663) (lf 1302663)) (lf 101717107974297) (lf 8265118743802991411352) (lf 3227925)) (node (node (lf 7969822186296669536392) (lf 17046683750) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 140200551866551) (lf 141302345490649) (lf 3490145)) (node (lf 29140078370853) (lf 963880284776317062) (lf 139104127639781) (lf 11275395112)) (node (lf 1433647) (lf 132505178579145) (lf 2072795) (lf 117657945423896))) (node (node (node (lf 1812111379) (lf 15705112648) (lf 1812111379) (lf 1812111379)) (lf 7084382990303170461848) (lf 139103053766869) (lf 3457321)) (node (lf 4093911069) (lf 106115691389089) (lf 13134568226422339960868) (lf 3539313)) (node (lf 8412526040113556504708) (lf 1486230763086635074) (lf 69826572574767) (lf 15033171975)) (node (lf 35737416605737) (lf 120960776315076) (lf 17249050861) (lf 117659019165736))))) (node (node (node (node (node (lf 1204359) (lf 15704850472) (lf 1204359) (lf 1204359)) (lf 132504104607919) (lf 1761367) (lf 1153060608667254972)) (node (node (lf 29138736029715) (lf 117661971955796) (lf 29138736029715) (lf 29138736029715)) (lf 855787295844155546) (lf 139103322218701) (lf 3178801)) (node (lf 12684894365) (lf 141300197728433) (lf 129757943210180) (lf 3375485)) (node (lf 100616656707747) (lf 5167996997) (lf 1144046262788374702) (lf 1106022))) (node (node (node (lf 73735) (lf 131953475846196) (lf 73735) (lf 73735)) (lf 103366442524820) (lf 53332287348761) (lf 141304224686305)) (node (node (lf 6641530511650192507012) (lf 136353804124246) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 139101174472885) (lf 69825498701855) (lf 3547567)) (node (lf 1318945) (lf 55531042021443) (lf 57731273269289) (lf 12080021509)) (node (lf 128104447402121) (lf 1695823) (lf 141303419347153) (lf 12214255633))) (node (node (node (lf 630801) (lf 109963645616186) (lf 630801) (lf 630801)) (lf 35737953558553) (lf 123709622509721) (lf 3383707)) (node (node (lf 84626873552489231146975240) (lf 138553498501216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 69823350956063) (lf 9371954918370892693662) (lf 3473749)) (node (lf 8264866511433774596240) (lf 8412670172895966150788) (lf 1071986469458493610) (lf 1916933)) (node (lf 7315267629) (lf 8781650092566125297862) (lf 141303956185273) (lf 16107044881))) (node (node (node (lf 1695919) (lf 15705047104) (lf 1695919) (lf 1695919)) (lf 101717107875993) (lf 12765570287955624935450) (lf 3408153)) (node (node (lf 50031738724379) (lf 136355548954736) (lf 50031738724379) (lf 50031738724379)) (lf 9371810785588751548574) (lf 9445746397716005191888) (lf 3457381)) (node (lf 99517145063587) (lf 99135754527527676485861384) (lf 132507057823917) (lf 12483354682)) (node (lf 11879702695) (lf 8855446076609906966672) (lf 1925339) (lf 15704719384)))) (node (node (node (node (lf 1597587) (lf 139649252048936) (lf 1597587) (lf 1597587)) (lf 8855234388183685070992) (lf 122060287959238) (lf 141304358756543)) (node (node (lf 46732801155093) (lf 14227914836) (lf 46732801155093) (lf 46732801155093)) (lf 68723570860085) (lf 9298167940976811344076) (lf 3473717)) (node (lf 14832607389) (lf 9445602264933327044768) (lf 1062977070777794724) (lf 3473789)) (node (lf 819747502366670982) (lf 7315628109) (lf 1974385) (lf 16107233392))) (node (node (node (lf 1122439) (lf 105565330604086) (lf 1122439) (lf 1122439)) (lf 1499191) (lf 53332287332377) (lf 141303956119745)) (node (node (lf 47830836387863) (lf 125358956118106) (lf 47830836387863) (lf 47830836387863)) (lf 139100905971869) (lf 123710025195735) (lf 3408201)) (node (lf 35736342732825) (lf 55531042086981) (lf 62129453998121) (lf 12885991488)) (node (lf 8560118005452542083208) (lf 5302214727) (lf 9445818464107209818288) (lf 13422362641))) (node (node (node (lf 1679533) (lf 125356808634426) (lf 1679533) (lf 1679533)) (lf 31339638497305) (lf 136904298930389) (lf 3244301)) (node (node (lf 84628054252200188107194376) (lf 131956697071716) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115691405495) (lf 12986944728738600517712) (lf 3391835)) (node (lf 11476967587) (lf 47834058006599) (lf 62129722662957) (lf 16912523388)) (node (lf 11611234469) (lf 62128917192783) (lf 140754200363192) (lf 17046839422))) (node (node (node (lf 401425) (lf 139650862661696) (lf 401425) (lf 401425)) (lf 136902151184565) (lf 53332555816989) (lf 3522841)) (node (node (lf 10404368998033204142098) (lf 139654620758136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11806208975238779568160) (lf 9445746397715736690848) (lf 3424615)) (node (lf 125906229436579) (lf 119311039013061) (lf 139104127590573) (lf 13422878792)) (node (lf 12819226791) (lf 1531274456747122756) (lf 2072701) (lf 139648178307096)))) (node (node (node (node (lf 73733) (lf 109963242962996) (lf 73733) (lf 73733)) (lf 1482805) (lf 122060220711062) (lf 141304358969585)) (node (node (lf 117108257235091) (lf 138552693194836) (lf 117108257235091) (lf 117108257235091)) (lf 68723839311925) (lf 1826911) (lf 3391803)) (node (lf 86441664369572614550798358) (lf 5033746499) (lf 62129454243941) (lf 3383707)) (node (lf 89464347826477860678582308) (lf 15906480331) (lf 13577312605488510992464) (lf 16912539772))) (node (node (node (lf 40134926082057) (lf 123157516910646) (lf 40134926082057) (lf 40134926082057)) (lf 101167352037526) (lf 53332287234073) (lf 3195139)) (node (node (lf 118209782161559) (lf 136354072559706) (lf 118209782161559) (lf 118209782161559)) (lf 1564735) (lf 140202833862863) (lf 3539273)) (node (lf 87046200935750735069642768) (lf 117111747289283) (lf 136904835899593) (lf 14362001413)) (node (lf 129204227498147) (lf 14027448519) (lf 1040487) (lf 14630920282))) (node (node (node (lf 647185) (lf 136351925076026) (lf 647185) (lf 647185)) (lf 66524279021593) (lf 136904298930377) (lf 3211535)) (node (node (lf 119307817394325) (lf 16107044966) (lf 119307817394325) (lf 119307817394325)) (lf 140200686117039) (lf 12986944727638820388896) (lf 3408225)) (node (lf 29139809902627) (lf 118211393167559) (lf 68726792429613) (lf 10200743943)) (node (lf 15906218149) (lf 101553310987325458780586000) (lf 1153058409375531192) (lf 105563317338136))) (node (node (node (lf 1450129) (lf 123158724870216) (lf 1450129) (lf 1450129)) (lf 136902151184553) (lf 68725987057741) (lf 3309861)) (node (lf 1946378261) (lf 106115691421873) (lf 1603340847951945796) (lf 3441009)) (node (lf 125906229502117) (lf 8560262142083443769480) (lf 62129856897103) (lf 14362402902)) (node (lf 1450033) (lf 12544200349672429617172) (lf 1711436585126035516) (lf 105564391079976)))) (node (node (node (node (lf 1122437) (lf 123157382692916) (lf 1122437) (lf 1122437)) (lf 1387141674136010772) (lf 66526426882133) (lf 141304358904001)) (node (node (lf 99516339658901) (lf 125358687682646) (lf 99516339658901) (lf 99516339658901)) (lf 103916399665325) (lf 53332690034719) (lf 3440961)) (node (lf 10671579287) (lf 111063963566275) (lf 66528037642343) (lf 1089553)) (node (lf 89464347826477860678565896) (lf 14832738501) (lf 132507192074449) (lf 10201735192))) (node (node (node (lf 7379382255801213173892) (lf 131953610063926) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737953558581) (lf 119311441764553) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 15033221216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 69823350956091) (lf 9371954918371161194702) (lf 3211601)) (node (lf 123705863938201) (lf 125908377215173) (lf 136904835670185) (lf 15301640197)) (node (lf 1053944578930204834) (lf 14966972619) (lf 843831) (lf 835601))) (node (node (node (lf 1433735) (lf 117660629778496) (lf 1433735) (lf 1433735)) (lf 136901614297269) (lf 1794139) (lf 3277077)) (node (node (lf 7969822190145161576584) (lf 16108044400) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 140200551833775) (lf 141302345490641) (lf 3514795)) (node (lf 55528357437477) (lf 1646665) (lf 130307900350669) (lf 12080021511)) (node (lf 7449485359) (lf 132506252353741) (lf 2072763) (lf 119856968712216))) (node (node (node (lf 10134659219) (lf 131954818023496) (lf 10134659219) (lf 10134659219)) (lf 1531963) (lf 121510733455517) (lf 3506473)) (node (lf 6241394717) (lf 141300197744825) (lf 130307766132933) (lf 3252619)) (node (lf 1368103) (lf 113813212455107) (lf 140203907735759) (lf 15033491552)) (node (lf 62125695672361) (lf 120960776315028) (lf 17249050845) (lf 119858042454056))))) (node (node (node (node (node (lf 1335431) (lf 131952670539816) (lf 1335431) (lf 1335431)) (lf 132504104607917) (lf 122610110881943) (lf 2089087)) (node (node (lf 46730922074131) (lf 119860995244116) (lf 46730922074131) (lf 46730922074131)) (lf 1548349) (lf 139103322218653) (lf 3211569)) (node (lf 14832378013) (lf 7121298999747529801888) (lf 129757943210148) (lf 3391869)) (node (lf 100617059377319) (lf 5436448837) (lf 1080995317913600174) (lf 1916935))) (node (node (node (lf 188423) (lf 138550545711156) (lf 188423) (lf 188423)) (lf 101167217803412) (lf 48934106505241) (lf 141304224686273)) (node (node (lf 7822122132367603810436) (lf 138552827412566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139101174472877) (lf 69825364451415) (lf 3178821)) (node (lf 35736342749209) (lf 46734412161093) (lf 62129454227529) (lf 12080685108)) (node (lf 101716705222821) (lf 5436465227) (lf 132506789224625) (lf 12215001142))) (node (node (node (lf 9887797121271134814212) (lf 116560715481146) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 31339772715033) (lf 136903762043081) (lf 3227913)) (node (node (lf 84628054252200188107210772) (lf 139653010145376) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 69823216705591) (lf 9371950412022486253726) (lf 3490133)) (node (lf 8265006124671624773776) (lf 8412670172896167501956) (lf 1941613) (lf 1917061)) (node (lf 4094009381) (lf 1712209) (lf 141303956054201) (lf 16643981329))) (node (node (node (lf 927837191354318982) (lf 131954281152576) (lf 927837191354318982) (lf 927837191354318982)) (lf 136901614297257) (lf 1810525) (lf 3424537)) (node (node (lf 50031738740763) (lf 138554572243056) (lf 50031738740763) (lf 50031738740763)) (lf 9371810785588751483038) (lf 8302034753247350751392) (lf 3506533)) (node (lf 125905424130211) (lf 128106595147973) (lf 139104396091597) (lf 12885426183)) (node (lf 12819243183) (lf 8855446076609906933904) (lf 1925307) (lf 131951596797976)))) (node (node (node (node (lf 1597603) (lf 100067638165556) (lf 1597603) (lf 1597603)) (lf 8855301943827497320592) (lf 122060287959190) (lf 17114587327)) (node (node (lf 46732801187861) (lf 15705210964) (lf 46732801187861) (lf 46732801187861)) (lf 68723570860077) (lf 8265136760400524181660) (lf 3506485)) (node (lf 4228128799) (lf 9445602263833815416992) (lf 61029808136231) (lf 3506557)) (node (lf 819750800901554310) (lf 14027432139) (lf 62129856946257) (lf 16643981319))) (node (node (node (lf 1237127) (lf 109963377180726) (lf 1237127) (lf 1237127)) (lf 101717107859607) (lf 66526426865737) (lf 141303419248833)) (node (node (lf 84023517546408279781031942) (lf 14630568026) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9298023808194401697964) (lf 123710025162959) (lf 3424585)) (node (lf 53328528777241) (lf 97926681079912863791333380) (lf 136905372803301) (lf 13422362629)) (node (lf 8560118009301034123400) (lf 6375989319) (lf 9445818463007429755056) (lf 14227767313))) (node (node (node (lf 918828892453732484) (lf 12483084346) (lf 918828892453732484) (lf 918828892453732484)) (lf 66524279119913) (lf 136903762026697) (lf 3293453)) (node (node (lf 101715094462613) (lf 138553766936676) (lf 101715094462613) (lf 101715094462613)) (lf 106115691372719) (lf 12986944728738600517664) (lf 3440987)) (node (lf 11476983971) (lf 56630151028807) (lf 68727060930637) (lf 17046683653)) (node (lf 11879686309) (lf 53331750395977) (lf 140754200232120) (lf 92369177608216))) (node (node (node (lf 663569) (lf 116561655005256) (lf 663569) (lf 663569)) (lf 101716973658265) (lf 68725718605909) (lf 3162395)) (node (node (lf 87421711769747) (lf 139654889193596) (lf 87421711769747) (lf 87421711769747)) (lf 11806208975238779502624) (lf 9445746396616225063072) (lf 3309933)) (node (lf 99517413531813) (lf 128106595131529) (lf 9298240007368015970476) (lf 14227767303)) (node (lf 16040452263) (lf 1531274456747122708) (lf 208915598770268) (lf 98967321215016)))) (node (node (node (node (lf 172037) (lf 116560312827956) (lf 172037) (lf 172037)) (lf 1387141674337476644) (lf 1777753) (lf 141304358969569)) (node (node (lf 99516339626131) (lf 139652204838996) (lf 99516339626131) (lf 99516339626131)) (lf 68723839311917) (lf 53332690034775) (lf 3350935)) (node (lf 10805829783) (lf 13356277955) (lf 66527500755045) (lf 3506559)) (node (lf 89464347790445215167578120) (lf 14027432133) (lf 13577312605488510992432) (lf 17046683655))) (node (node (node (lf 79790579942186610048679940) (lf 125356540198966) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 855785096552431766) (lf 66526963769369) (lf 3219847)) (node (node (lf 118208171532435) (lf 138553095848026) (lf 118208171532435) (lf 118208171532435)) (lf 35738356244535) (lf 140202833862815) (lf 3162443)) (node (lf 106113677910173) (lf 125908377182403) (lf 136904835899561) (lf 14362386518)) (node (lf 129204361715875) (lf 14966989007) (lf 1040471) (lf 15033171985))) (node (node (node (lf 385055) (lf 139650460008506) (lf 385055) (lf 385055)) (lf 106115288719541) (lf 136904298930329) (lf 3244303)) (node (node (lf 101715094446217) (lf 16643981414) (lf 101715094446217) (lf 101715094446217)) (lf 140200686117023) (lf 141302345490653) (lf 3440993)) (node (lf 55528088969251) (lf 118211393151171) (lf 13429734148748914294828) (lf 10201653272)) (node (lf 15906349229) (lf 123709085573321) (lf 2089213) (lf 109961363914776))) (node (node (node (lf 1712273) (lf 125357748158536) (lf 1712273) (lf 1712273)) (lf 136902151184537) (lf 68725987057693) (lf 3408169)) (node (lf 4093878299) (lf 106115691421857) (lf 1603340847951945764) (lf 3457393)) (node (lf 6641602578041397330052) (lf 8560262142083443753096) (lf 62129856897071) (lf 14630469639)) (node (lf 35737416622121) (lf 121510599237829) (lf 1711436585126035516) (lf 109962437656616)))) (node (node (node (node (lf 1220741) (lf 125356405981236) (lf 1220741) (lf 1220741)) (lf 11363464596172608667668) (lf 48934106603545) (lf 141304224751857)) (node (node (lf 117108525703317) (lf 14362132566) (lf 117108525703317) (lf 117108525703317)) (lf 103916399665309) (lf 53332690001999) (lf 3473729)) (node (lf 12819095703) (lf 1613893) (lf 62129454243913) (lf 10200743941)) (node (lf 128104447402149) (lf 15906480325) (lf 132507192074417) (lf 11274616849))) (node (node (node (lf 7379454313395251101828) (lf 138550679928886) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 31339772813353) (lf 136903762043093) (lf 3482023)) (node (node (lf 7895918115861830975622) (lf 15705309280) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738356211759) (lf 8265145767599913156766) (lf 3375445)) (node (lf 123708011454621) (lf 125908377247941) (lf 1080992018976014504) (lf 15301910628)) (node (lf 3020251173) (lf 14966972615) (lf 712759) (lf 1187942))) (node (node (node (lf 1695879) (lf 119859653066816) (lf 1695879) (lf 1695879)) (lf 106115288719529) (lf 52233044189211) (lf 3211543)) (node (node (lf 7969822190145161560200) (lf 16644915320) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 140200551833759) (lf 123709890961569) (lf 3539297)) (node (lf 55528894308389) (lf 99135754527527676485877828) (lf 130307900350637) (lf 12080701492)) (node (lf 4228243495) (lf 132506252353737) (lf 2089195) (lf 123155503644696))) (node (node (node (lf 10403111059) (lf 136352864600136) (lf 10403111059) (lf 10403111059)) (lf 1414164371881812010) (lf 123709890928845) (lf 3522857)) (node (lf 6241624093) (lf 141300197744801) (lf 130307766132901) (lf 3449251)) (node (lf 56627600613411) (lf 129206509461699) (lf 140203907735727) (lf 15301640199)) (node (lf 62126769446957) (lf 118761551593620) (lf 16980484285) (lf 123156577386536))))))
set_option maxRecDepth 524288 in
private def p2268193 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf92052c07707c5007e00f80a4814f007c05340a9803e02a2106c0750419082e03a820a842301d4108414380ea084a039c073028500ee016803a807b00b401e414580e6051205ec02f017902fe01780be818300bc060434180460d02107c075041d051e0398146831b00c40c6418f8062063a0c5c03103150d1601183448687008c1a1434780460d1a0bdc02102f505e6010817882ef00840bb4a4d8a6e17420e5c1cb041d292e099824b05d904fe09f830e949316ac1dc85ae948f16dc4424a458b7a223237fc275146d1a2e37f868a8a1b0cec28646538ca60162368c12509a9193e02386d10c9d290e23588869483110c2e746878896173a31bc203008e18dc34346a98dfa1aa251fc53d0b9928f60a6817a947711ac2f7456f872a15ba2e9c53d088e174a51cc153042d28de29b85cc946b16d444b4a338b6a2232518c549144928be29e89d2945b16ec4424a2b8a7a174a514c53d0ba1289e1bf831c944b165c2f88a2392821bca2b2c33b0a09158e2b28562944328842dc85bf1151288641985b71081287e46d82e58b6e227a091c11f024623f2171c2e500c20b8a07dc70b0dae11dc2f980fb099d121e2458489009d12162428487009d287613480b5143a03741b58410943b040c0a3811b081d286e09182e6943310641f64a17844e088c08480a6942b2144145886491f323e40118508938714ec4e146c18e121b041f6496180622582509c429138928462238954941f14bc2864a0d887e0ff2504c15f1412275a505c5bb11a525964b281988ca71c043294a09922a085a372c3ed0dca13e2503c51506560d7c502c91d07d9280e30a85ca940308042cd49ff8a2a13d24fec549065617bc4b483ec8d871bfc361463b8b2a18ec37949fb8a4e17bc4fcc63d09ed1b8e37f86e28ccf1bfc33349f78c32173a4fac62b12b127c638586ff13e127ce29785d08d5f1bfc35749b18a9226c24e5c6f70d3d247e21089ca8df30ad411846f78df21bda363c3ef0d8e247c10c46dd8512086232bc65700b11ade38086b706f51b6e36e86da93e31a2c10c49ef8a9213d24f6c15309ed27ae2a3850693d3119c2f949e784c60c324f2c28d0be51c1e0a989be8c7718ec38385ee93c71c44348821693c3028406f49df899e17cc4eec9410da9276e13480dc93b3020c4ec498f816a263a4ecc31f07fd275e0af84f693ab112c4c049d3888e17424e8c42d1391273e046821a939b10a44e5c3d309991efe2da87be8ddb1bfc37643eb84360fac27c498d931a1b02262c201033512fe25f85e10989272609984ce938f08042cb49c586560fb24e1c2710b991a8e099897a8c87190c35149c188e20fbc4b485f68c7b18f437149bf84ba088a4dec3d30b2926ee1e9859a9373095c18749b78106089a32ac65500b1071e0e381c305e526d614482ec8c93192402349b3811a0fba4d8c32b09e926be49284f4935b0a542f949ab811a08624d4c32b09ea1b941f649a7857a1822158c7010d6d0abe1588049055d24a60a5822f044d0aa61548928934b0e6c1cb85049347097c11849a1873a0d024cfc39d0689265e4cb899f0fee14a443b499f8a5a149c400499d910614ac4684997932e23324cdc24d006a03324ccc8a9087e225a4cbc87d0a56201a4cac99510f214ac40149958a32146c3fb499385aa15fc3084991854a08924c7c4410821263631d898b8daa133a4c4c18504691ac637c86b0930f09cc2e6498582fa08d24c1c44b0ba1260613985ce92ff08040ce453382e614cc28349478036005c4a3497d8536088a140c28d050125ee1e984d292f31b0438486d492ef0c5c1ac497584ba17422b1c563009d19fe321867e8cf31bfc33c4973824607b4173497192d617ca4b7c925120125b600d801909f1255e19e85048acf159c4ab493185a624c24b5c63d0d1525a631e86c292cf0b3411949658dc219da4b1c28d122525860f6806692bf16d43a0495d84ba173a4adc6890d35256613685ce8d131c2434444ad895a103a370c7090dc1255e2b4804e8cd71b7433549558a72172a337c7010cdd254e29e891892a3152428a84f6929f0a9412b830a929b0cfc027494b84ba08ca33dc28b0be518fe31f867a929315b4027494788e20fd24a2c2750b99250e0a681ba92831c24383493f8c761c1c2f9493d887e174249dc43f0b9d24e613182d3046524de21f85ca926b09b42e64933888e172a497c443125d24c612b8232925f12c4207492d82e6088a348c6430d2106be13a8209035d24ae221890492530a9c02746418c821b1a493c6230b9d24961f886e58dca1be4362492384362486363891f8dba1a3a48ec6ad12371c24360491984e2174248bc4f9122b18cc34647138e2a1c4a489c46b0be51a4e13185cc8c8b191434949118032005c10d490f84c6173a359c6410d65243622785ca921709b431585cc921310f4208490784ba08d2482c6290b95240e14682168dd71c543754901865613e247fc61708ae173a47ec43f081d23ee2848507073e159402748f98a12141c1cf834091ef1f7c47ac08d103918ce31f86e482c3000c0b086328cab1954325c0470c6f18dc32548f3800618ce02386330e021922478c5490e070a542f846358006016431a87030ca9229632a80588c7b18f43854423816a104220ec8a5083a22142118888883b10ac20e889a914b224c45284191185) (ReplayFast.packedGroup 6 0xac3258afe96070a3423786c6960318643434aff875e044e08988a4810b021410c4aab8c562aaa4a6c3fd07fe04344a64afd800e002401741418282037a57dc41115f30efc1f24af7889a243a57ac915155d16862d084ee95e701bc03483650f592bc603e801e95df054c4f54aed8c5a2902575c62d121d2ba6327855695cf1c1432884609357092c4d54ae5941a0ffc23f836786ce2b8e18b8342951b11545464949804a00a43bf815f033115ae2b5894895c32a5c0af87ba95bf12041fe4add8512299a56dc791115911de1288ab2852311dc14885f28d530cc4354863888eb1b5c07d84750c910e46128813305e10c6618c839106852b662f288e294db29b44f24a958a6a0cf428446478c8e18e2339c153152910f621e83fa826b19cc09a4ad788b21cca56ac3d30fed2b4e283850b0a6a0d02568c96b13c92b3e29c85d0959b105c2e84acb8a261742564c46b0f0b27944ee84cc8ddf01bc3c245578dde155a544c24b15112b1e1e985730b29276e05a844b13b51b4e32886d2958b0af452ac28914a92b0e2278aa8958315642824abf87a62ae255dc46d15752af615e8a4b8512292a07ec42107a6247c07e84d2957703942314ab98a5a29fa339c0590ce52ade0c482308f6b00ac01287b50ed50a3e33386d683830a3c2f881c104fd2ad61e4834d06c51cb62aa872c95670af43d1c28b02660bb2365c7a3000a002400386ca948711c45214ab1867a0ffa557c51b09f12ab600386808e03001c3804a6d8e1e1b6c267447588ea29b20dfc149037e06ca555c52f0d252aa619e83fa954f05544794aa5866e0fea551c08907dd022e04580cc954304cc3e8468f86560d82265c68f0cd6190434686b1011a10b401a832b138a266c2658364953f053c0dc4a9d8682142a544c28915112a6e43682b710812a662258a50952f01a4036819c952b0c7c2854a9391421a1c3f244fb865613ea548c57310c52a3e13b82630fa52a3629a85ca8d0f09dc3434a8b8a5e1732544c08d14962a1e4ad8218950b0a2409582ec9507023c10c4a81801200140184a7f806a0d921e8c54b07a2165253ec55b11c5248e046892314e929ee295890094f327343f34a7787a610d42664a75885a26ca539c7bd0f0619524ecc6e10d1213e44ec821a94e31104537c0b5081d05fe0c0817f0c6929b61e784cc94d7054c2834a698a1214140ea8176934b26941f04a6784020baa532c0b50465298e100873094c317644714a5f90b2098c4174a5d91ba0f4c43d4a5b8a5e19741e988d494b32964444841b10e9296620c842110dd1c66321871894af14bc2834a5584020924175465d8a6a21e2165c2770ba90b2616582c90ca9000e04880030cb9294e2298a5184d2173a527c0e911e529062298a408f6b0f4c1b146b780de01ac26940758f6a0024002800700e90cbe19786a78d6e1a9a520c2770b9d28f62ef88e09413291c44b49fb91a227062db889c8f330cb41f647959036125c40c479185121cea253c7910f2a22ac253889a8f2b126c25088988f23231c454849711711e3625c84bb00111e261db83bf06e91e161e883cd0ca91e06463846b11711df6019802f08211de645f846b11611dd62dc87718b6a20e2163c2bd058e20b23b6c5b910751d963b288dc8b13236c2de884089830f0c26180610b1112f62608063097901c609080be807f01c401f47698ed21fc412287ce8ed3094412187d28ecb152446547638ebe124c1fd475f87fe042c1fd475b817208ca3a4c00b0e911d5e14685490e9a1d4e4b585f08e9b057c481474b8a2a200a3a4c09b0e7f089c11281d302f11cee124815f042d1ce615b824305d51cde22787338a6a1742398c13304a20bca396c15d09ed1cae28d8a088e5310644e047278c2e2902008c74900211c8e39b87688e431ccc3b2471d8e5a1d8a38dc7290ebd1c563a6875a8e131cec3ab47018e961d4a37ec7510e351bc63a387148d9b1cc438446cb8e4e1c02352c7210df91a5e3a186f08d2b1cfc36646818e461b2a1f3c72b0d4901d639c8696805b1c7434a401d803a00b2009c0130d01008601083e680cf078c03a403f803a00fa01dc01d007500f600e803c806f01a40128036801300240334007800e019a002c00500cd00463c680108ed31dd400847658ee200423b1c76900211d7e3b180108eb71e5400847578efa00423a9c79100211c6e3cc80108e2b1e2400847098eda0042380c75f00211bf63ab80108de31e1400846cd8f020042365c75b00211a963b280108d2f1de400846958ea6004202ec05d0021016e02d8010806700cc008403180620042016c02d00211a0638d801080bf017c008402f805e0042023c697008d0166378805880071bc400146618dfa198232dc6fd0cb5191e37e86468ce31c04340466d8e121b3232cc7090d29194638a86ca822b1a9408a464d8d4a19b208ac6710229016632c8058808f194402346398c9a011a001c639000526c62a489fa935314644d449a18a3e26c24cfc51b13ad264e30e8992826b01ac09a4091802e0242101c06d0405058e00c8162815f009c057432f80360cba198c01b06610f5603783d4806f005401b49778a6a274a1f3c1cd1479072e136897c80eb01d40e543e5806625da011c02313410f8e011899e80ef01dc1f3435b80660d6a1acc03306b100fe016803e87c301dc1f0421380ee)) (q (ReplayFast.packedGroup 6 0x2532003c7bf000d00163df800480131efc004478d8f7e1e3250ec7bf1439121e3df84868ac71efc2b144858f7e12122b3c7bf0acd0aa63df82a891f71efc47d403b8f7e00ea01ec7bf0079013e3df804e9813041458d4c078bae176c45c408584960212380c7bf00121c02602c7bf02e62c3c284839f03ad300e27484ed07320292600c62914210a763df829c97ff074c08682b2955b1efc0048aac97fb177c4694bfb80fa02f24b2c965155d2fe61a783c906c52fde3df847f0906013a554c7bf067a2aa428285090ebe0e840ea804e97eb16d44144b5f84ea18ac5af4bf3801a02fa5f8c10300e52fbe1aa840c97db081c18740b7816e016a4fec41b13f92fae05284e49633110c20643e38f7e14e41ef84551676139413b827500762c641ba831707c52fa620c849709992f9e11e82490fe12f96429854910992f8e046875297c3091415b87a295fb1efc0028afc97bf057c5e643b39486222423788aa871f0ecc1c78212931b10b44c64bdd830e08c256ec79112b62b7256fc7bf000e00240028714868b0dcc1ba839706892ad60f78584950302ec20745858f7e2a022c1ca430bdd086e126821a8923160c0328584891b123402584908f87149c3e1421b8a56086a0b0c01902c105fe014817e94e71d04539472b84921caa54fc42115691cb628d872c822701bc08943bb88762b7a18dc1eb153d06e61dd831a829b05340dc46978f7e001c00280090d2d1c763df8007000a002438e49618f7e2582540c00715012f6e47785b7114d2f6632686c897af09a456b4bd588e2248a5e9c0b916e928662388a1897a3002c0b68a16930b199c33c80cb130a06625e7c295179b08f410b4bcb893611ac266419d806a09440ce4bc985b608c25e3c0b504b608d25e2c00b003d2f0e50b8b8700162dd25e0c52f12152efe361870b0bdd1d4e1468752977b02341208218977714dc5da4bb984de089a4f1c29513c52ede14685f0976b114c5d9c2790ba10b2e31582ca948318645204bb185162e2c5d7cb4d0e712eb6344821696530a545868b289757061411847cd8016052c50b47c3865611c45bf47bf8f861efc2ef87cc9753020c1438224974f003400f4ba588e217ba5d1c52b006a0944099820107a6134c36b86d90cf21abc37b819d14fe13cc4dd41c5838a07241794389871a0e2426a49d9887e2762363c24b0d8d2e860a5817886370c6c1ac4b9f88f20c9c1f64b9d84d2174258bc1f9162d2e6e2a881ff0b2d2e660a9867903392e5e046821e972b14b44bfc03504a225fa5c9c08d172326b45c7c96916912e360a9819897170a2c2f843b1852e0baa1d4c3a9076216525c4c20105e52e1e113807d142d08e609484ce834708e40d1823296ff15245bf84f4970b11bc2f74b83969a0bb25c0c51f13792dfe319870d0bdd2df618f8504928702841fe41e3859a095c0248b7d0202040c14283070bce078c4a1822296fb095c1124b7b8a762de613385cc96ef190c1754b75846a07b411941d7844e088c08481d6853b0a7414f804e96e7089c11185070a1204241cf81d783ae013a3d3c27104e600ea3cec43f07f5100630284010a0608a209bc62b0f3a0c2c09b804e8f3b18ac10383088e371e9c003800500121c6a38fc71f0f36193a352c79d000e002400286a496e3042400f4b6f8b7e2da25b6c82116d716f44074b698b7a227a58bc1ff0ca91d0e3a18b1695fb1d0c57e456b8e8615aa58fc743163d25363a1894c95031d0c540405d8e86017202dc74300b500be3a1802e80bf1d0c02f40318e8600c23bec7430ef900ce3a18032890f1d0c24345638e86158a242c7430909285e3a18a168acf1d0c2b342a98e860aa247dc74311f5013e3a1804e841f074410741b9839a06e25b3c2a505f6040c11241138752044a0b0c32d064a05825b2c53902292d8e046892496c3099c5afc53b0ba92bde3168af696bb14ec4824ad195a2240a3a3c52916191d0e3a38742924b0cac4928a7a96b7188408ac4550b95039e07382bb02292d660fd815d03291d1e2da874696ab00d45aa472b85121caa3a8c0bb04711d1e3a3875096af045c1864985815626125aac34b06c112b630c85cc84c3098405a8966888b02d422284ac83db07b40c54b5383de062a5a8c201052a28925a7c20105d617c45a6c9410d352d2e23785f2969311bc1f74b4784022d161e985988c8f11c44f2444188820ffa01bc647006d2d0e222840e96831a6c4a089ac954f056c5534a8385262a0a4dac23d056e26d259fc11701811b1e14a808d08e210b43634b3d8b9e172c29b827a8437023410d4b3b8c5614e42ea4a7b82be29ea59cc4790bdd050622b8140966f023458147478bbe1d1a542c2bb15092cd624b891e9667110c265c62d12b102ce05981468437057c265821a966309e42e74b2f84020652596c295040215cc5124b2b89d6170c27347538ea60862594c70b0be11ce61008738935f0cac4d749b381be036c08b8146931b04cc4c689b2964f0a5426a89dd0bf12c9619586e49647046c0a34b2188760ff258fc55f0aba013a58ec273163702841124b198a720dda58bc2ab055a013a58ac46914e92c4e1ef83749623107c4d94b0f82e6141a586c15f16112c2e37086f285330a6409682f296131b8c27b47b9823601ca384c7b9000e0014384416182b20582583c17d0df12c1612e823095ff) (q (ReplayFast.packedGroup 6 0x54c4b74d518b6e1fea6a7c359023e353600680bc9a97331c34b4a3183f215dc5184d459a8a21426a4c8bf02661f926a3c17319a9351615b883a9977018c65d4be582de09622c3c06300c2161a426c84d0bde17cc5f285490516219a6a1c7bd06a21eb26a0c00700121a52645c7910ff131ae46485bb11390b8603180650afa0b8430844379982332a219c437086622220e8c1d303a206aa228cc6908a231ac6454d3f82060414112445188a2250a2b4c569054e1812384c0090e1118f6037806b09a90d4603780690f620d441b144398aa610e431e8ba499c301ac03682f0955b001455643b18156031a1a9c25706aa0d4c627875b19c107ee0fd83b088730cb42a984f4885f10bc3ec843910dd309e0268c26888b11143ff4d3d8dee34ee46e88bf14ba165269cc805138e2192512c28b144934de27f855d03ad09fe146827e98432144146882284d709ac6104701800a1c0269ac26d0e7d0b1e1638a9a9a6722241e9886e9a6333144714cdd99ba208a697c033005e104a696c29510c92c36586870a9a57114c4a14c7f8bc231fa694ccbd0b6a213c14688209983330445f4d27919621ec40288a11046223c3f28b630836107c3eb4d25902e057c3fc45ad8b7622821dbc3b7078616b2691ccfd107534863098c9a9a3f16d44714d1d8b7622a25c4c8dd10ca2e244024d1b9416228268cc0b51951345e4ae8ca89a2b10fc6414d13907634462de88d29a1f232440188630f22208257ac15f15ea1e425d8c5491761343643182b7107132c62dd88a2922f245c3c84a5994b221c465888849a17177c64048438be630e440889ad108533de61c8cf71021342642888e1117e219440284770fc9341e5328bc29a0b211415e88589a070efc1ac407f80fe00ba54dca9b10ad340642782bd10c52a46548886684b309641114cff8b7e227a67ec5bf114133ee3ec87f914c6216a67cc8631712200a67bc295108528b6516888c8d6f1adc3db4cf5913611c44424cf390ce0adc41e4cef99de20c2651cca3100133c603e802e99df0adc42d4ced8a922eda675c16f044533a62da886299cf210c160882a99cb104403e877c99c7229c2dd88d899c308cc118802f03122bf259fc8c30fd210b4449474981be1d2459f80da82f3002c0bc4cdf84da089266ec9ad10c9336e30c895899b3231c44b882910da26343f64cd78bc231f266ac259044d0bf641189e510a10bee17d82fd09d9334e12d822698730a341458812909b213433d886083e307c461c4cd18b7a2362378c009000e1bc2667c623121d33363118686999728542f94cc98b7a1a5a663c5bb0e453316469857311b9330e2f98cc188e2223a65fcc530b6a1a5a63bc00518ed2da665f889690672da44194cbf9106106c4544cbd91de16d446c4cbb80ca0b8221dc43b196932e6315890e996f0024002877c996b103c2068afd01720d5c0194cb3800a0042658c429113532be2db88a08de300143784cad8b6a223440188c910f2208445e821b0fc50ace025804d056532ae4308295103d32a63ba8588994f16f441d4ca58bca3282651c20110c132862f08c9a993f1db44714c9d8eca238264dcc8511c532662dc88388c5f18bc2d64c9785be0b740034c7d8b6231f446b40a981b6037408180a8992b22f442788631042292c3f14c93990e22a263fc5e518fd324660f8c8f84ae088a646c4f91046057c4024c8399061efa645c26b163532261388222907f16f441f4c878b76236a642c5b511a5287e2da8a1e990716ec50f4c818b62237a63fc8a10b6e238a63ec5b511d931ee63d8c7d0fb210944444c7d8832107c3ef4c7b9136221421687da96df2dbc41985bb107131e61b68397068131de2d8870098eb236423788ae8253037c526803e822304a42678111019531ce25984af18a7001c6294c71872e0e742774c6f859e0c32636c5b111d930860278c1f184131ae1ce8c1e949f059c47c422b82de08aa01bc131026600da072c0e5149d31a60508440826b12ec09a4c678bbe20ea09ac4b90b09043e087813498cb11bc4d64b43816a2d0a631c63309f1318616e82df0011317e1ff875f003d31763c68187046d136e26d84d707f530ce5fb83fd1866007a62dc5df10453096004835718493166234898c816302c411b4c57811a210c581886a885f10cc21787d698ab13bc25780a49873079c2d645b18b6616c461c88da98a7001400486fc811704b40454c5181721052627c2d112c2095c1678c4d95fa08d2625c5df10c931262ef88be988f177c4584b7796ee1c42512c20114491c8e0048005000e1c8a622c079015d310e2f088ae9883175c46c4c3f85161e8c606869a987b288c2cb4c3b88ce0ff261cc5b317f930de12c8bdc986b013c19f83fa9867012c08180a509cd30c650b80a7009205e2617c941147508360e7820c985b05b41134c2b8bc22262614c31f16fd309e0ba81d70a1530963c68414984707941064c21813a089260fc2a30542013a4c0c9871302116429f4c1d85d6256c10b4c1b8c56284260cc26904ce00ea60bc43f0819305629e844f1827099c2e847b989de1ee42724c11889e14e45014c0f8bbe2282606c9411225302e1008390836f06dc00347bf913e16d44544541830a150209bc7bf026d1e9e3df87a683af1efc0eb4b738f7e2dca3a1c7bf0e8515ae3df856a963f1efc58f494d8f7e) (ReplayFast.packedGroup 6 0xce42014cd98c26320a25fc121097d1596027856b0ac930262db8c5295070fbc1d98469116d07de0fb82b907210f0e1dc83c309d926963778589014609744ba8227044a140408684028ddf0fa464389988da32eec01f85a9814609cc2298c0901bd0d961b6850500ca07a41b285a886db141452485af06cb0db44d240158d8a246c35886d506ca005426a428f8daa1b444ed41f987da225a0e3cca504e220a444b8267108209e43f6808d04ea21b411d88b9038e231c70b88ef052a11bc6fb41c78b9620a443687ed112e1e5c3a784c902661b1c2348b15085a23bc66c89230d92246c30f849d0d22190c36a88e9150607e40e386ee818f031c14784d296830a541008b4105d5356644b8d5911a138e60af88ca90a3177c4284cb382ea141a61cc00919652ce62a78b38902330e44084e37811a27c271ac86310f22d1c401443388661f6421587de9c67343464a4c618306066a049c0931a8d073616f8c61000a00ba0ddc1cd037538c609987d6975f0a2c5d74d339a6622426cacd9511792b863d08ae10f3d38be12587529c5b15244124ca3919a22ec3f0880119461cc4430438b87160e1c2664e2b82d6141a176c13105d934f669e870c9c5309243e74e27852a37da712c6e312a1388e0a38103020e0ff2710c52916fd387e04a83fe9c3b226c2df88349c37113c4a94e1996f62dba6e5c453166129a6687884e921b113c6e548f98a6a24321a0c8f914d205dc02683409c2f18842e54c3198621cfa70acd3f028d33ee4448cfb1121384e315869289bb23a446885271105136626c84dd0b9538463b68bcc9c1f23343f3880716c621f26c8c8971b2222a2706cda91115299e4368a67101927e644b8883105220343f68b6311a117e664e89f90bf123fe13988fe9c170ed427649f993f2232a704c41b0dc93676314853b1b3900e601c82790151381e29089c69c0b083c0d84d77932a21dc6bb88c89c07218c2dd885c83ab07540bd4bcd979a22a2700c52f0c52115c2e54dff844a013c081830e9bfb115c598853f0b9537e66fc8505072a013a6fdc5b50fc537e628481d50a091dc63b888409bef08f44f84df584f229326f9c62b04c637b46e48c4d8b0a3132664ccc90e3537c65fa88209bdf16e44074dc9840a0b3c6e446558e8a1e1c3e086548e7b1cf43bf87bb0ca937b605a8269006229926f5c53b1bbd37a62d785a903d2082a6f3c08d019937966f2886f085a1f5a6f2c429086a1f62109c37506e60e5c1094de384e6260a6f0c53d1bbf09e44c1424590b61f641228830908b14dc1388dac8c0318044224ddd920e25844a54ddb84ce28a2656ccad1ae7225c6b988c69bb316d445e4da39b462354401852d10f1375e1338a3697bb099c2e942d985b22f726eac23d04861fba6e9ca4d1ba3099c6544dcf85e221b24c4c0b5131137362238dcb8a7a172a018c961046900be0178031046937261868309020b04140a24dc78c5614ec4a249f193e217ca6e2c51912dd2c463618b109b8709dc56b4c8982e632226e0c615138536fe5a68730971321946a48b889b7b28d444648fb809205d447d4dbb8a6e366a5a2c51f168936e652c8bd718f535ee5eb87e285e335ec47742bf852a298a0fcc2bf03f20bc26dbc3d3162e16626dac5e710c936ce4418bd710812b062978ac09b6304bc2674daf88b22ece29e8bb2959f11645674b0f8a6e2c3a6d6c17316e6063e0d881ad03ca063a51fc271147d28ae13a8a2a94fb29f44684d998a7636626d5c86d13561fb26d4c86113561f826cbc5bf0e352cee13b84591675364658887ec979b16fc42046cd800a002400386cc800708f45e6821902b2000a5bcc53d16f134c614489ab0f221f3a694c61f0a763642239c53908b2280a1cdc39b0425023e047847307dd2f4e3038d28974710d45d14a3180162f4a00ac06b00290a7e2c68d3083c70a7c0f14a1d88b22872182c2570609259628d8964806f14545184015802a00da094cad702510f8e31583e296ab14945aa4b6388622d8a5f4c46917d10b1e13e82c68c4f0ba46cb45698c4e15a223dc47b07f5264612b899098e712c46394a1f8c0e287a682c06b00da0bca544c12b099d1806682887510b2205454487d68a1b180428687429b4f260c6414da581a22dd26b9cd7311a10f862d78a4907c12ace33d8b4d156515be282856f06390c160b98259060a06c26d1cda30a4a147c4034da390fa14843fb4da184a200d44c24b7382da2dca6cfc6930c32320a6cec4571b31366e0b9827116e52e7622b8b9c9b3309e42ea4d979b0a09143e84d958b76226a6c9c16d11f1364613c85cc9b1f09cc56b46ef8dde13526c6c27915ad362e12e85cc9b13185c2e54d87822e01ca6c2c23d04821f5241ec8d50b7a20f26c1c44b1459360612e8ca89aff22f42da88c69afb074c0274d7b8d8e1fb26bcc24d0fd935de292880099ff20842dd8818907333fc41c4d7582be30726b9c8291106203410d87ec9ae30af45444d6f904222f43f188631a022a226aecd5d119135b622c8a509ad717944694d69847e09343e94d6795fa00140544d658b7a1fc26b1c8e70ae623ba6b0c06105a2357e0c58b049967001c6594d5d8b6a23426adccf10e7d356619588829aaf16d442b4d5588aa132a6a0c0051a8126de0a989b68e93028413984530e91354e22b8a5092df0cac11282230106)))) (q (q (ReplayFast.packedGroup 6 0x199c37b86b10d3a1b5c4dd8b4706c61cc460584d3071207240f0829315fd06560038cb6806700cc66440758a7606ba033c44f12a900ce57e85850066098c11b82d3197d00ce01985df0de100ce0028007001200cc01c8c090e4500e621f877c806700cc352871d15fa161448386cb0012001c00287210072187c3148adf0d8e1c2201cc007001200143908c4d04ce2bf42c289070d9600cc352808d00721c8c5088007001200143908aad15fa161448386cb003a1b344928d410a5e0d0201cc007001200143908c0915fa161448386cb0e3a00cc352824b003a002400380050bc2178c03a83e7166e1c542ec86f0806709a4626401d806631dc00e86cd000a001c00484170efa1c8c21386a508421c246a98d968067007436684170012001c002877d0e4610843848c770c2e32fa00ec01d0012001c0028afd006624246a5401d98ee105c0038009000a007457e872100ce1c8c20c841f0e121a9401c8d671bba1c6c47f85b918a500e6003800500120074019841718ee1c84033872308321c2420d86cd06ea004420f86a5007208ec13b826904e609e438e871b0d962ab410083450a6a1a5434b815f0306065433b86e10d120faa1a2cc77000e0024002872100ce1c8c20f86a504d21c6c00e8033082e1064384841b0d9a0d142dc8c530c2e2a321bac5391625019e0048417000a001c3be4039882e001c004800500660074289869700721c0428b85230a3a10aa01cc6970a26105c0038009000a00cc00e8afd00ce004428a851f0a423504366868104260dcc1ba8ddb067a211439080390d4a107c39184d91a5d019e2898417000e00240028033003a2bf459e86cd18720d144848b3d0d9a105c0038009000a00cc00e851318720d1434b86950a361a041ba83df0e121c8c03384250d4930e659e86cd082e001c00480050066144c00e837507be1c241b98afd067a280c6528721098610642098722967b1a5c2898009000e001429285190d0235046cd84171c3e2d7c6fa8b3d0d4a18a421a8708885730e46a086cd06e60dd419e83df0e4210ac3844e519ca2173a598c279166239462e8853b0c61393e1ff839d1419019e2298bb28043008403381aa9c9b225c23888ee9c97126c4e640b3887e09cc2d480a11a12036c06f86230165385613989db14ca046470a4e498bce22c2723c4e509da391608380729c87231c50d84350a1d2dc624083bb16e2181270fc267149928ae3168455145535263d985e10f95143e100851f07a600d409984d50dae1b6433c86af0dee13141b1850f1689342622985a9194a31a44a18d03873a124a673cc49118d327e4478937114131b62ef85e31995317e2ef87e4975701242494b239a92219254dc035099e1b5c3338985150f26dc0664a1b8f0223ba4f7c89b114e11ac44c407d8e7e01f461849b59a1217a4458490d8d5e29fa467c5d9117d20ae6d88856858f2a6c1638ce687e32d241f888810656233a38cc7db1136272442e46dd84ba2882244c28b0be90f9629d891882472bec1f2806317f500c61348a7114ca02d44c783bf024600c212cc43f04b2020c1fe84671086122438845fd8b7220b212cc2590d3a16e4345880f105a1b74415401f803e2434309843f0ba2099c2ec8c9e8913190c12cc5b904b104860908bfa88f70a2454389b484b320d440787d3105a2af4415401f921a18843118613087e14f42e2801f018e02d4538898f15f60efc3af847b1646130c4ed8123034a08da063c613195102f6233879c803f243429e8613087e007c3ce89a1090e180c0b782591951007e48685c50a7a14dc57d80bd003e031c243860319d5031e21f890d0c26188c29e85c515f602e405d80c7081a188450680a309121d0c675804e89130cd465285dd005e130c5d580651435031e18b83e5006601945d585dd05cd007e29e8afb0a6e02f405c80c7182e0d9c0258489003e2832063c43f0a7a2bec48686210c46184c4f78495018e17f41fe40c78156020c2ee85d9018e331443285b50fc6340445e8821109e182438c8a4a818f23a443688c711061fb4414843507a6092c09980c695f710fc57d490d887e243449b85cf1b9614dc1388267134202f457dcafb11f902f621f80bd0243018c09083e5182d02f65fd80bd07fa0034244834293df14ec30f893693430ffc62f807d001a23f468184109203114c70f44dd98da0d746ac889711a21b0c4d084dd13de231c480815f1c85240636188d1112e0d746ac89a109ba27bc46386e312022674721c80d1a530fc41f6808d08e21fb469488ee93df390c26ec35d1ab2234437188e909ba29844f788ee9c8315245efc5d911dd26863718e4517be26844774bdf912e10c43f68429118e0d745b4841711a21a2c3108bdf0d0e39044364e45912e10a44638e4386ba35644688e4311b5268644b88d111d2268446d4bdf8c42354c3438b31108221b45ef880c9c87225c36186e30a3224040af880d1b3a1fb4046843107e1390614a828911de177442b42ff93b60bfc5324e3f8bda1324318852f0ba209a46544e2b9c56013a6d8c5e711c52c260ba804e8c6b057c294854916110d3e34589ab112d0d2e1a5834f0c692556315895488db11b46d84e3d876622dc4628469112931766f2887508621f7a306c60d18b9316640f88ad18b222ea71dc36b007d37de2ef8630963b2c7405086030e86) (q (ReplayFast.packedGroup 6 0x16dc0af88991136001c3ed45ab82be001a2c5c0230886175c6b945618c0221ba242c269144110ce2dd88028103020402d436d9052231c44b8d591b562484694430196f62882105c98d0fc5017e02f87891115073e3fa87ef0fe61f3c6b887f8834f203c41b87f1106a2a3c417821b106105de1388224804714bc30f85cb090a0db429785610a0e073c0a985050c3e176421985cd0476069c0bb820b001e098c13b83010c0a119c1fb8023088e1f94447882312463872242c36d0a5e158428381cf0a0a187c22684850c0a10cc2e681a7060205dc6f4800f18f10db62b0852f0c3e16ac2c5857f0b960db44958c828b17158430f852f149216ac2ec85d70b15082e1b6820b0a0d272640e89c91025041e601804b020e2faa5f6c0611b91253e119894f1783045c1bf43b78bbe2012153c485054e2fb217ac60505ea0eda102c20518dd06560ca87d88f2b20643ca84a10bc220a247dc4431b111d0e2e885cd088618c2017c02f081918960078d9289b338c442c43658c262752105c365039e082a219c4d90ac22f0430f852f0b9623ec312836d06ca082a20ec4330a461072312c625090a37a430283dd0e8515b604b805a896f15b465944b5896a12da5a3c52d168d313e2d1830e969b14bc6c54a578c461bfa486c55914ad159629a8564896f12dc0024077891a0e8c03b8065077205360a6854484cb243436b40b184ca02c2552c44d120929f629d82671a2a174248fc8ef118e22e450d86fd947605c64ee8b3481333134441885709e20fa42e58099101a05c42a38a7d0ab22c7c2af88ef11d21d7c1468bb70a5a0c7c385868b0d5e11f41fe8bf7118e18c41e98b4d0fda10d453f447d8106027c6bc821882e32f7c28381530132203442b83e902e21fb45a6886d04922b4423383fd013e025437e417190ae0a342f6850702a6026440685cb189a220c126821715a21a3431f81670bca286a0b3c6290c5a23a45ca886c8133215c1f48e1f108211f42828507067e0cdc0a9817102ce013c02d809907fa119c24588ef15a22a94627447d9c3e2104626888310ae13c42a38a7d0ab22c7c2af88ef11d20a345db870b0e1e1c4434586db0c86247c23e83fd0106027c10c8c4f84821fb2626c44f1551247e34588ef07d22eec6268a4d089a266421f88c71436129c48f4c4d8fda215c146823b04ce09d410c884110da020c5f08bcd141a2fdc4634c3984c6288261ac5d10b9e14e4318497395b2286a004c26914ca2f1c4b98008984718846a94ae795ce17ba604c4550c612ea662e8a1118f52e5e14a8b96821b027c08683fc974b114c13980a101b52d3644b845316992a9644b8453154a2d3613b85d0954b114c2e584831c7e231a37ec3fb154a0cfc58f8e2b0df91e066528780967f09dc4934b3d88d2301a009c2010a5a28042a38012962711a445c4aff95fe225c60a801f14412bfe29e83e915fe099c0e3844714412bfe5178c8295fb171c0e34adf880a2dba56dc5d719052b3643c85b511052ab636b86d50d8625041f88ba916952a362da88209507126c53d454b8a96005253dc5b5115d273e2da802d91aa21e401688c8936b16d443c492590fa284c46649158b6e2062484c5bb10c51e263f08c5910c11df62dd88bc8e4716ec4384721904a1f4440e88130e2a205238dc8c710da23a438ac3d3002115be226870107fa2a9404c805a8a870d3c38544098d8629646ca8a8314590e5644b8889110e34cc5e5429d8a0a151c12e8b7302e617245ba817502a625d420b8d8b017e016c2218447087e1024652831d0bf60de42a183950ade2f0430a85eb053a089404188bf0e421c6c406880b0e2a1ff2390c88310e61c54440471b994a17ac12e871b1c92149446c888d0e3b2e3c5c2471b9c7a1c6c43686970fda04cc6d0870a8e2b126c38a471b91c2223c5d2870b0e221b0c3218b491369172612e8b7500c2047c6af437d8896172421f8bd1194a170c5188bc31ac22dd402d81750a02102418e837f0e360b4c1be471b960a308c186437f9a7e05121bec2cd189e0b3c1bf837d041a17ac3a18dfe8443020c1108acd07dd1c562358ae714751c26625886c8e032fdc61a46f18a0e14140ba833f009d1b36051848307f910ce2198b3e8d9716dc3ed442f885e1fa4449843110fd1a9643a849b1105017e46888bb093622b202ec6231269016e02d805f00ba001234bc5ef11dd1a560af823f139e245453d4681912611bc45a46738c321a4a2c2c8a713de1f6c40c87fb057f26b45a682be8a67175c530452384b6299228ec61b0962184228bcd3f00e5138672284e489b3158429944d38b6e2172215c537095910661e9846b0c750fae29a8737067a23e43d3837709c22b0a1f3c44314410f7e402826710750e7e2c882f286eb110c70b434593562ef4416434185be001211bc2150512085c7068d311a49084e42f8adb0ff906be1368926833b0e7c1fd419586561f5a01cc25d044900ce3f188d5117a1a8c43c402d805a2732017c789042500b64bc8a12803b152451d4013833a19cc53f4011826610d426a40099bc6112c70a8bc7016a069471d8412800f11a4491400598ee1a5c6638cc9000e0024002802f032a112c35280070012001401c872115fa161448386cb011a110c38480330022111c36683d3003a00b4009826304ce1c745568133040200d4296899b0cd2) (ReplayFast.packedGroup 6 0x1f543fa824710591fc647388c110a61f9c4338cf3187e22ca04bc5df012d171e0b681508abb225444388470fb2216c61f888889d7139c2e384ea853b1484500863b152221b2135c43f126e13f43af41d78fbe126c3ee40978ab6157c58f855d0ab2360469b81d70a061fc460f826b044a025c14e8ca88fe336043a18c828f13059c3f6476d98ea2232390c30f0e420c2a3a4ce4d118d1cee42b88970fda2034414824d17c51c8e04c88288e43079c10640a9816a09a401f8a311c2a02a2060c5a9009d02ce0508273007e16a406080b30e920cfc58d8d7d044d02ce05989d481832e94139845313c2045c4808c6901811b9e0508cd2831b052c0c646dd84ee27da271c24309c503d6231846101ea0c4c47946b388a6173a271c15f0c8102ce139844b128602cc27189e08d2b25c410b464193c626b2317c6010c4f169c474461f863e2aba300c5df11b917fe14a89ad12d61cea2d5c5df1939169e2da88d487c3007c1f045a3814226ca2d0c44f1869162e21f83e487c310fc49b85d104ea18c20eac1d502f601341f041cf839e1f4c407824b105915a66d78dfc8acf008c46e456190f62d1c402453382be10a459244f98a5e280a274c8f10c6a1c2a270c537149d137e1d98b908787231c44b88b9000e1fb20cacde514ea0fb40ca87e087730d7c1e183b909c1131e1af8119180512f634d8ac4891f02344d6870b0d860fbc2188acc85cf0f1465e8dbd05ee0dd417388430e161a2c6f88485852a26aa1e2c3930faa38a43e843938726093412587f48727204c12887ee86eb1f8c2da87ec86bf300c083807285cf11bc1738c7485ef216c3ea885908620bda031c359076a018c723435b8dae1c2c4218302869b38f440d88170e42209c40889dd16950c0e473886b0fd6231438a888085ef216c3ea881318ae217a17acb13112d0aa662a84e8854f190433e421b90c61f8c45788d5111a22f443c80a708d207c2102c5d9043608143ba421b8bae238a102c2050046329452b85371bbe0dd42028dd704ce387c3098a2f082e176446985b5133222e43f6888308d21c6c36b86c3162a0fbc41480831a8d081629b8375119d07c64bc8714839f189c6c28812834f37343098afe827f223c45f87e511622c5441140a78fc622bc45e8b151041017e1a6835e8047069c30f8023121e017c21f8ada80bf029c44685b50bae225a011c1a7014e187c56d84050bae008c4ae843f14662662011c61f034e2b6c54c85d7014e017c29c853b0046177409f888d0fc6218c4278d0f1042236c21f868913421a6c57d8abd017202ec0e788bc827f177430f81a715b62a642eb80a700be14e429d8513004628d421f89a1063e1764465813f02f316d4406413f827e057c411413f8b6a21b4414891710ad04e633380ca814f175c65481f107d2329402f853b0046187c48782630272086c09f8205054a26441118d3f01aa05e405342058bae320c09c805f0046187c2eb85390a762a64153413f83e2175c15481f10272017c29d8023027e0a942eb8539054d04fe30f805f03e2098c09f82050272243c1f48ca50a7214ec302830b061e0b442d3859f000a0bd4085848f07260bdc22d8a31014d0bde09c81f104c6187c48785d7194a017c29c853b199a034425e8b75078a003c1ad42f583e2017c09c85d70a7214ec0118991054e0aa66668c82854f0fa4656413f8bfe313a09cc1f104c6017c30f81390ace17fc2d1813e8273187c0f8890f04c60a9c2218c230bae329402f853b0c0a0aa41ee8139040a2cac03882d105ea131a038c23304621214038413986060bdc09c862f046608c40f7c0bf03de1216005818a854f137c15341f18bae07c20e6cc9703990eee391887883e3017c29c8acd194a07c4180c8af05cf16d445c41f187d20c041dd832b0bba017c29d85130046187c2428c83195209744ae8bc31462105c22181531862052c4838b0501760b9c4b786e509f217fc23486e703e21f7c3ff86b3078e29fa242c3010c3e2754641448189a621b21ddc0231ab90c061f4805f0a7214ec011861f1952320c54c89f906020db62da88c88603187c6548c831532017c29d83011042200c5b187e28603008c02f85390a760fa430f8ca919062a642da89f884370134024848f0ad1073e24083bb16e22fc42d041a78bae32a202fc61f0bb2017c5bd876d0a65017e2eb861f0b96017c21f85cd0dba187c2e5805f087e175c2e68c390c3e172c02f8453089a10fc01185dd0bae27ec29985b71092226c3ed881910ba15843fd405f8c3e172c2e685d700be112c242405f8c3e17342eb8d810c3e172c18084430b56105c2e685d90bba176c2eb802306da162c11d805f04c6069c44781cf0fca232c40288230d2a057c0038874839f22b443987fd10361f7434a888680bf017c30081cf115621cc3fe881b04361f72300c81710b622243fc88470fb215863c8895b1579073e0e787ff10ea1f7c5b1881c839f073c2b0849b08d214ac19583ed0dca246c0af86d513921f421b6c5cb082e25145bd876d1052215c436828906d90c0630f85d7060218042d585d90046349a300c61f0b9a175c36e45ab8c3e172c2e685d90bae111c2d5825d1c2116ae30f8b650b96111c2e6823b0bb6175c01187890c02301c41488d1118e1fb440685ab112d1e262e584470601180611d860713f624543038d511412))) (q (ReplayFast.packedGroup 6 0x744ee8714894b18545bd449f863e268212cc2671ca1073e21f8deb07ca371c29d81cf1256096223dc459167d107622985d0882714dc28343a9909e21446ab425f87a626f42cd83a903ba194a0ffc4290a4e0cac2a681ff0d821bcc4dd423985a6097c18440ef894a08e2040c0ef0101029605283b5095e10320bfc8c910f2236444687c31179021e01a84350e161c3c36186670cf21b6c5a483ed0222020c0438321044e05fc5c643ab94b622f207ac01701e90e3e2f685f886fb2ccc1be423785d208da186ce33109d04d66d18134845f0fa45d441cd84922d02078c23d08f5026e00784e080b7026c02d40ef81de016a05cc0b900b5025604a805a801b0034078400b801603c205fc00b017d04d640187e310f223544bf88628127024c5e885e1045e12c425d84b9026a0dfc4b081cd03ca341c119875b0076054c203840b00b6175c30585e312ba0c3420e84eb06660dcc1b8831d0a620e3a117c17d0126178411781cd1786054c1d5823301762ad42f186110bae104c217849f0c3a186c30a84eb9c7a16c443488d7101221543f4887f11d6230c33d813304a2149401a89850e15127e049842f0b62127a217c42f0e4e209a24fc5df01261f9404985d7093e13f42ef84ea89fb17843408727076513ae6d184eb11ca201c43e87270c3200d44608ccb10ce1c2c0998251130913ae27588df0e4e22fa275cda311be1864665870b0e1e19e436d88650e2a1fdc1288b2e893f178447588d90fd6239c40588810e4e186471e88c510d61126128850e8827177c4bb8c8087570b7c4b041cd82e6061c5c381cd046508be0498bd100ca08bc1aa8c510756285a117c06501262f441178b87075705cc0c542a98fb21f745a587ea84d71ff423787f8845f024c01e806517a224c42078b7502e6088c1178a371b82170c702422f82e6088c1438d470106105c2f085d70b6222d444988eb013b2e3c5a540938a4602d45e382d305be0b7416d8c2512c204d4207822f089602740c5809300b502760b68c2d16e615042eb8223013a158c1598a9c845f0d54224841283af11a454441b789062c8408182a8827b04f406f8c8281e722e4420889710da11bc11e864081bf151c2ac855b163e03cc2f280970062037c09e81b70c2e375c5b741b7945a06dc3178e3d03ae08bc2f7870b0e1a1c3c36186f70db609ac6c68e0314b20fbc00b84eb0efa18f42518497093e22bc3bb83ab10e513ae44c889f0f621dcc44d8871093a12641d5c51f173e2c5c4dd426b98f60fbc47b879514ea1f6c3ca8a75092e1f72117c8b7118a125c45341d79c7a075c2f78ce283af06dc3178e3d0e1e1b6c5b78db903ae2f5c6ca89cd0775075e38786db0e161b0c05385bb0e3106de13a842b190504f606f80310a6e025c2f2855b0ab2151c6ef813d1c7a075c4178e1f082e111c2f7870b0e1a1c3c36186f70db6177c1ca810f036e2d2447a8b151be106de0db88b8821f043c3f641d78bbe32f20dbc8b3115e22ac4398573170104f6018853711f6110c6e940df806214dc04b8b1f0ab2037c09e8ddf087e268470f8afb0bbe0f842418b2102462fec2598c16827b00c40db844d027906de018853716de367c0188b6f1bae156c2ac8df6827b387c5b7413b8bce1c8a06fc537189900c606f87f30ab22c7c2ef882f01be04ec04b855f190615bc0db800b089a120c590813d0062305c6198103076a13aa0dbc82f163e177c06f813b0906320c09e879d096612bc2818afb036e08bc0a8413b83ae15642ad8b1f0bbe037c318813a83af2c7c2ef882f01be098c641813d887e1d7c27e85d0827709ac64140df8ab6177c65e8099012e2a3404c882f012e17942ad854701be2f5c29a813b0b6a22bc401876d0fc62e14046824d0e161c74361868b082e0fcc053831f15d614244318153172d04ee2ef8dbc81bf177c6de85591b4600fc04c882f0ab617942ef8b1f0a8e037c09d85b50fc604f44ed82e48277151c2ac855b163e17942ef882f013200fc6d180df012e02340eb871d0275075e6d1841708622bac43e88790fee2cb442c413b8ffa09342f3880e81bf38f42f7870b0e1a1b0c37b80df018602344138b49027622ca06fce3d0bde1c3c36d870d0dee043c31780df027722bc41888aa821f1f5c3ef81d714f1037e38586c304d2043c52886310276276c06f8db901062d22087c44b19050266417855b0bca177c04b8b1f01e615642a388ef11b620a445c8099106a225c237810f082e17bc38586c3169202343f6829d8896324a087c8b911de11bc441882911b623a42f7870b0e1e1b0c36d810f118e34744e68b15092a29bc3f6410f91de17bc38886430e1a1bdc47488db101a14843e5879709922bac436829d052a2d44124820116820eac2bb848f021e0bca41ac8290132220c2ad85590bca2c7c2a3883509fa1d7c1f4883711d120d61f488290132220c2ad855911d217942a388350ba220de226891f133120d64148099110620342ad855911d2179411d826904c6179c3f6886d0e46113472140998bca22e42ad85470a6a20d422785e7013120d65eb87ed11de225c237883510da17bc14a8542906b2f5c1318977177e3642418cac710e520be2ef8ca8904f379462e88888f1b1e34206481b8c32243a408c70b0cf21312407c81b0ea6212a3f9c535189915be241856e8fab0adc61f47698ed2) (q (ReplayFast.packedGroup 6 0x144c2f183a907ba3274402882302be13dc37486911206238203fc6170792177c6c485cf121e354c133807f05ba18442588d1a80ff12d403f82df000a391c1ec83d70a7d0b5e2ef8cfc85ab0b5416b8005096a0f241ec82fb13ed0f762ef88ca8793110c1a3cc0f0bbe282a167c46f0cf50b2e3f787fd0ff22cdc3e742a790e620544378b370fad041e458888f0fca208c402824d166d01ce30b85cf1b1214fc6fe8107180609d4039429188aa14f46c4425b88862baa12ac5a70752181c5ed89c1122a15245db85b70e161d1c3fd42078c56098c5f682d3127208c4038818b0c2202fc2cf8b56817b1b844a084f50bde0c7c05e41478c5211342ea40d19076114c1348cb90ba22b3c29d803f02d2208c43280631196114c13485d10a262ca44024063993616c446f806310f603443f284730ec90346031887b0eca16c446f853901a232144718c11111e10b420f88bf11f62282068c06310f61d942d888df11a603444478c111a3d034664d8ca5116211bc0688865172616c446f87650c2a018c43d85391046362c5088d22823b12cc540406380c63202081c25b1635021e5c185f280c7234c6538a0b11420d74043810300c629bc57c842280c703440438a0b11420d7408188d30eca1f9408e88bf0c52051c1a380630962347a0a3c04b07ba0e743dc4063982e0c5c031411d810e0a444118ca111620344432846b026610d410389ad07521c3c36d84cf09360952043c5ed194222c450588a106ba034443288d30e8a1d9420b843f0896110c44787e5117e0ecc099855f1046097455684cf0c7a126c24c88e31b82201408e8d770bc6021c21b4103941622841ae80d10eca0a9c6f58a6f04d202d401f80dd01b6046c08181470c52173a153c291104632844588a0b11420d7406888650fca2684447808d08de10c45c842918bda32844588a0b11420d7406888650eca09744ae83e50c2a18a4402811d007e35dc47188bf1c2a126c23587e5026610d454d4257887e09a412e89a084a710fc2e8897504d22682068c8d30b62237c0688253087e16b2129c5b111be1d9431588d3121e329a059c62b14a60b2c29d80b2828310fc4fa40d181a221ec0a088ca829f054c5e140d18b62237c06887650c5614e449a41418f8215540a088bf0b62237c068888f194a22c4237814f0eca18ac4698745059e10a42dd832b14262a4c35f86c512361b0c32886b10daa11d44e18461099a0ac440283c916aa0dea0a0c5b111be03442fc88d281a3223c2f685b111be3294458846f11a61d944118c8511c6094c45f81410fca02342f18c210b7a27c441d84a501a1094e64288e31046094c0ccc5e3075105062d888df1196223c65288b108de1d943158b3b028221ea0a7c14f193506064fa89a0829f16c446f85e11162178c1d4814f030222fc24b82071142208c21f8cda830316c42d788de829f1d942d888df092a178c1d482570fca178445888d3111e11bc0a788bf11960f8c43d851908620cac37283ed02a61b0c3858b4b050e30844df8b3316dd053e2f685e11162223c23787650b62237c31585e30752095c3f288d30e8a0b3c24c849d092e081c21688a1104628441368dc110f62ab4402811d1aee18f401a808712260a44143814f044608940c081530106066415383f084af178445885b111be1d9431588d314822cec465888f10f611bc09b814104ae208a2fccb330b5916be57b8d128283234c28c832b167609dc6ce803f0282020c1f986c50c6604dc64645538b7e327a167c55311950a6e25784b30009095e10388be84ab178c4714253840e3202123c2770959081e2f68207023a20141468ca5116211ac71c8694840f091c47185b71142094c4328207194a22c20e7c43f1826073a129c24711c616dc45087650a76151c104862b16be16bc49b8417078e223c65284711162126c3c242478eca091c6e38864848f17844588765040e22842df84a51075081e123820704961f92103c7650a7609f4103887b048e1f9421a8b37111e10fc50185d111c6099c0e742479bd61d92103c46b051a09f422389f1040e223c0468bb30fc9081e3b28c11182a073c47141e388fe28320a7c8cb0aaa195208ecc8101a3078c0a7811d04763274315868716de32e4652800b040e091c06889290bd60b4c5824247801624c42f542079b4a34d20f1c8e1023a053c64e88051046093c46f862b04761acc4478b3b10f61a1c6bb8ca5116211bc465815f0656382445041bb859e0b44002414f900a047411d8c9d10ca094c121824911be20ec4118acf007e053a0b4c0a108a6294c2d486291365053e4698c9d026e185431488e31c2a32ba09bc9d50b59047640287e504a2219408e883b0fca2014126882304aa237c11d8c9d197205a4582813717422f0c21f8d1a826f01341508137029d05a616682d3194a17aa0a7c62b009a0a841038c91137205a41bf8b7515ee01f208ec805048e1f9203fc4b50c21002e14d81e304ae0b344b3823100160a140f5814f037625f2005c07f023a002a03fc07f023a00322b7c0bb06a5157e04684de8ab31a540a98a948a9b141c378817502da15ba2a0c25d0462241c08f8bf28a6314b4500450f92ee320a284c62916c902a622580a8842314d44ab41d9836a07640a881e50421140e297890489fb04944ed44eb81722bea1cdc39b12ad0b2e22982ca89c3) (ReplayFast.packedGroup 6 0xa8c0bf829f119621943f2807304f222fc3bc87c316fe223c18f86b30b760254450417f998a238443d8c9d0546236c46488af10c61f8c0398279117e05fc51d846b0d661c3c5bf86db063e2cd444f8095888231a404188231c4e20ec4c480b514e2183404a42a3853e01cc45f88cb0ef222c4270886484cb099446e407180e6206c13182d30c32111c30880710466019425f42658a6a32744708cc50a7a144c47188cb11a620142f08073116222fc00e870b0e221b8c32184f7133e054c4118d1304ba099440d8931089e11645c3426584ba089c04189bf050e14f4402886504021cc43f286e7111e1ca450e88a08017002c2f541c99ac6236207dc5d911a503ae38586af100a297443d8ab90fc90006180844b06ea189c20b843f088e112c22182d905d60004087831f07a603ac44b8d59064e0cac00d849501f61b5c38584d50e3617cc2f7812504c60a1c2a3850b0a0a170c39040fb901a14b401a843f112e0f4c22584170d8619e43578b1516920d8c4148083069209745e88039044e054c20a8b95017221b418e837d054637e200dca770dae1b5436186af128219b42f985ef0392006a075c3d309362f2c36b86d50d861abc4a0866d0be617bc00e81c90a9e006e143801b08c6118407b831301d61ebc35440eb87a62c545a4808300721e843f78047006a14b435c8363075a0dea000c5ed091a21f435288830fee21bc3eb800101d61b5c36a86c312822c545a485f3102a03be04182aa81d708b426780eb0266297a075c4cf0266216426683c7063e03ac3618b15169220540418039044e0a1c60f815316961c14328846106f20e8c2a380eb0dc60c5c29484f681d71b3c385801d062d0006087876b10fa1a9439787ad110621bc3eb83ed0d7e246c36187130ca21b5438580fb08c6118426680ef0be617bc59c83a70b1e072432486090cde0ac4164837b000203aa087c10f0fb234cc44887f9072a14b4132410f87da1b1448d86b10daa043c19a880d157e23a219ac49b14ee189a18cc71b11050c5e24d8461179629dc1c58313074e0cba175c4431afd0b6621f84431982110c21f85e507650aae143803885230a94390822284bf10fc29a89a08453089c0ba894d044907762ca859b0386077431b40fd87a61c3438786f70db616542cd81c303ba18dc10180fd0d0a128c12f41e9867a14d4227837706e60ed41cd41e382a62aba0c2c4870556121c0ba822902f7121c0ba848b0ad60fe4285416f9a3e223c402829505d222c45a585b111be1c2c361821509d2232c0398123027d05ae4028521040221ec2b089bb0aea15dc2a785510ca9048e2de85bb107622845eb80a8809705ac15785eb163e0762010c11f088605bc091802109ae11fc24188fd182e2bc457183fe804305bc08f879d1642008418b834300962f146788afa8043047c0b78b2101061e7418c81230c4218b422180731632104419a84af0966012c024800517f615c41a1800f02f600842e882671be20dd40698cbd19d2078c40088cb119a08042f381850751078e2d381878b6a13a440140d391de21b446880d311d10086041803d0b8a14fc16c8187035637c41ba83a9004207d40f48545193a06144778e2f10d906166748289057a092c10c895b05d5048e08f844302462c6420884b3052206145fd81e28523110c49b82910b9d0cd65d38bc519c9079e08f84430f3a2c845f884ef18e20292091c4430b9e24dc0f381230523099c29f41e788862b92091c11f0246110c0b7811f134105be221816f126e173c138853e830b110c58c841109662fec6a6834307fd05be22186cd023e00f40c28b19082212bc25984d709b600145908bfb04ba25d429f8187186e079c0d5816f02ca013c19a80b8830b110c039818512ea32a20e8c29111d10616221811f007a17141a384db07f62fdc03f811d0a7e33ac0e88187030a10ea1a3c11f06ce0c5c23f839705f612bc1ac42fb88861b3426588fd1b0e2caa170c4fb136e0fca16bc8ef11a2356445c846f16fd0a46477886d11a221045d8880c823f01cc221811f0ee204745a184af1bd9047e1168ca881a713a4406407f995201ce30b83c900e6140c6c485cf0a6a01fc148892f01a6047a148c61700fe354c5b7411f896210347058c0280ff0f2403f81179036177c689407f8bbe01cc1e48d890a6a185c2818d1b0962178c03f83e30b0e0ee203fc4b100e60f246c485350c2e140c08e8b1906be0ed47234073868e0f24258807317de12c41e4840f00e60a4447d8617079201fc08b85cf09620f7408f80050b02175c2f18c9d16320ea41b484e509da119c0698e471666206c62d883b19a20a3441e85f70e1618d42de880280e7185c1e4807f11f6045c2588b19078201cc08fc5df0b0d045e258857f0afa167400284ed022e103a03fc3c90c2e178c03f84cb11fe257408f82d70962184458c83e305c2353c20742d780fe185c1e4895d05ae319a08fc617079201fc265895d1b1223fc5b78617079212c43088b19081e0da408f8e4685ab15245c5407f97fa0bec30b83c90b9e362403f83d704ea14fc16a851d16dd0f5e03f8b6b05f6185c1e48d8900fe178c1ec853b0ad20f5c1f1c6111976131a1ecc3dd05f60f246c4807f0bc60ea429f80230bbe219441f80630e56359217dc5d70bbe0bea1ebc4b116dd0bee14883c91b1214e430b85cf0476))))) (q (q (q (ReplayFast.packedGroup 6 0x2034414804b11d2027c552852f11a2057c01188ef11b6113431480371106173c11d80e10fda268401a831f12ca2abc0c186e90c662104348870d15ee1d3443683a9052a179c10f8063010630ec2fb40e1809623a43148d530b11027e070804b11d2027c31480370a0607444fc40e1809623a4314809f01a725742c4409f8886320a025c04b0886324a025c8e30bce042447185d9013e012c316803711b63294173811f1a39027e47180d311a21764477804b0c5a21b40848829052a203412480e10402026404f81530296179c2c48723183a171437c409f91c6179c070804b0c5a034c468858d11c6141c2ec858902120abc1d485c511de21b44148295101a092401b88830a5a07643808bf707fa027c23e87ed0d1a1a2401a863f0d3613145838a5482130384025862d10da163447180d311a2176401b8883101a14b40f3816d0a0e142c2e28c2d0446020c143810902ce0cfc05083f90e021fb42c481b5006a09442e3817d0312131433e863f0cd61a7c53382b5129602ac06484271152029463982fa82cf003c56985e70565038602588e301a623440b381e7050617940704283934a153438085c502ea08a4285833700b5038645c88e30bb2059c406804b0c5a21b410088ef006e220c296889708de03842e281b70fda00d412885e7075216241678bc317321c2a070c89703ce012c06988d1006e220c40689750a0a141c18f815301c21fb43c484310d8219da0f3c8e301a60264468416791c6034c468809902ce06de08f8c8282cf238c06988d10bb223bc025862d10da20a414a880d049200dc44187ed036e142c0a98167175a19da0dbc7ed11c6179c0db409d912e17a40468431013a22e20dbc8e30bb223bc025862d10da20a44068249006e220c1d481b7112e02342188b03036506de01b80d311a20cdc65484eb1905012e64180d311a20a0c2c688e3006e32a4652844d0b9e1764575825712ba179c08e8337067e13ac0f381b700962fda141c8e30bb223bc01b889703a21fb46418443194a22e42378ca915d62574436848f1051074608f8d531441034e47180d317bd038608f8a2081a700dc441854909e2238c6d880d3112e038445489fd08de06ce2f288b881c3047c2218037075217b42c6873b166606cc0e840d3889a36c41d480370b1a17b427880e101a6074441481b38a7e25d2070c44d1b620ea440684cb15d62bb44148d690ead00de46d8317063a18a4310862d0f2e1d3c3e5880d09920d7446888ef10da23a447185e70402152428d83a905162e2c51280370e161c3438285750dc61bdc32289510e5a13d42cd8157070e0f5435d86bd0ce2194c32581b305760384141431d88aa0c7468b8828863b0c5c08a8539063a0cd653080d2863b11545758588862f14d408a84550c4218b4477886d11c602641088ca5112e22e423785890a6a25d45eb88290fda0a542a189ac861f179c1d44309830e0db2181c5b501f50bae22c85031676116429a8a0310da0bac29a8a03118e008c11e829511c62b04486833d02a6393434a43018602119c5614301852a08f42ac414591f205146e1863085fb09c4526414591f21cdc3188275007607a206bc535067a24f406b84408233188c13682a506120c3c08c8b670289091e218824685d7363c41442d190e21f6c351885c857f09a420e4107820e0ea2155c6db10ca21ec45f87150fc90a7e48d86c30daa1c2c2f78302848f02344d7412791ba0a7c09385d711c1049e46988dd053e09941758127048e237414f826500e622fc175812705a2223c1558daf057e21ea155c2eb11ba2194132829f024e0b442f0816f0556208a168c41d04d2344a15fc5ad0f86112c6fa88ca8557378c2d6412791ba1f9414f85e100e61de416888bf0556219438a887b164622c413283a9142a049c41182bf111e330c216871109aa133c3218593092e2f8439888a107be28bc40242bf889e25d4689412791ba1f941558a1507520a7c2f080730ef20b4445f88650e2a21ec45885770aea092c15f8127187e20144478c151a890aae46e829f0bc201cc3bc82650bc6186415586731842208c41d824113e202342a942d191ba0a7c03985e10ef2099436a894105a2178c15582fc85a3237414f8073117e178445886d51282007446586df0c861f943bc826510ca2c8c16888230bde16441758a15073e1cc411d8c0510090bae46e85e3053d0b463bc89ac85930a1c64442ab84da12b2093c08d049626ac3a986890d3616442a78551073e0a6409386548547111c65741fd8a5a07f42a889ba84cb331404a40e788d2249204ac8e30bae0252056c0ad01cd05fe4a7829105a20dfa0b5c32b08620fb2091c44d099503ae13984530b52168a04ac26511c2237443d80950a6e0a7c2f0807301d622fc469803f100a21943bc80fd0fca05ac411817f024505ae4028201135a0a54124870d0e221bdc32182f3026204ac0b5417f88a609cc36885a281fb10d422440eb812a099446e88e111a614dc43d829f00e6178c45f8779075203ac44784290b762284580810719b60df465340eb853e01cc45f85e3075221ec52087e5086a16ec450843f19b6208c4d089e5063e03aa04ac26511ba21ec4708513193a14fc6528191012a0ba413a829f0f0e1d143e088cb116201cc45f87790f8600745bf89b1111e0ca407e88a1087e27da04ac87b11c2) (ReplayFast.packedGroup 6 0x22bc46485290a9202dc573870d0dee28041c183d50d762dfc158810881cb189c0188dbd003601846748ca509920d7465e80e518ea200c45787bd0f06232429484ab0952152405b870d0dee271c500857b0ca61aec1ea832d1c4103962da801a80c3355403040b78b6a152463a85ee80c300c400d80b70a2632940308dbd1afe38f40778cbd0c4e0db465285b50a92200c45787410f7a1e0c2f7870b0e0a1b8c328846308722dfc27b832502a6055c0ae81cb01ca0ea2084c32506f503be5418d7e80c309b4311847b02320a94148822306fe018410640b784da274c04cca1f003500c6017801b0eea098c287402f805e14d400d8099016e0f140778031194a32f428385e702a60ea46de8a8d15a216d463a40ef805e02dc652882311c22374432816f11a502de29a802f1952362c604897481332f5c654402f8bba14d400d802f0c461a4c3ba40378a6a24ca017c02f075200dc040801b0b6a35bc6de40818a6a2d6a01bc01b17ae1dd2017c5350bb2006c01785070bf60a8c2e5402f8a6a00bc19985050a6a17ec6c58ca8805f177429a84b70bb205b40de8565055a363c2b68cdf0072050c5ad82e3144200ec29a8447005e0d540c6849103e6001405b80808037238c2ec8109003614d407788e30132141c0a98037021e20344778749025e20a40a687ed049a2b44187414d91c6043c47785350a0e054c5eb8ca51b8603ca097c01b021204bc5eb8588825f00dc00d810901de238c0878897118e1fb4216853501321414199833b0a0e05d4027816d0ada23bc3a4831f07da1b0c38585f3050e00e4654409982120264471410f8a6a05142ad895681df006c0848535021e20a4077844f067a1cdc4d287a70ac60ddc50783db161103be01b801b0212043c414812f10da008c29a88c70e9232946548bd704ba25d43f68977082e04cc25380ef131504be29a890a821f042400d810f10da2aac60d8bcc821f008c477810900360d7401b8295021e1d244d6870b069e1fb41758db2821f008c477810f06022102087c737067a23e4227853518320ddc2d282108213203446881091052057c46d810f025e21b4124814d004623bc47185e70752240c5688c830d1a119c319861f0f3905360848829066a04be4718bdf00360424414810f089e255447188e911b62034468815f006e231c06781b2821f20344688109105200dc00d8077118e329445c88db02be033c08788e8819f033c00e410f912e231c65282f50bfe21b40af8b3b0fda09345ea41098212006c01b8ca9190609742238a611869042646888db003600dc463880d04da320c2238c1b035e256447488ef1952329445c8a1b003a3884385831f0dc625440a9822319220be44a585231a0e02ec01d83fb06a60e641b840db994a0bd2067ce250e1503263e6807c8037006c6414059814208a200dc03f0036112c02c8897195201e64c789db14de046c1df8dec80ef29844774065819e2bea02cc01b006e0fa402c80a91951016600d827707d21a1c3158037118e220c47483d314c21d244778429007e112c65288b900b22d240418d1901b5016648d828f1951006e5308ca900ca00dc3a488ef00b2225c46388830fda10d4406826300f20c7c6ac832b064e2aac47488e3019220a456c8bd11172000400d85d10bce125469b8bc30b922dd4206837f017206e41ab8077000a06ec60f8b0503ca0c1a064c8ef0fda093404685e7015f0ea414689f08117054c372407980ca00dc3a488ef00b2225c40688830fda00d446384350d82199404580791051022e131824d011a03241fa80ab0d86259c38589e5075101e602c826300ca00dc3a488ef112e231c44187ed086a203456c88b9021e0fb455586c511a2236c5e1863303c501660328897006e231c44187ed086a101440687cb0e9e1e5c4368079004623bc3a48ca9045a022c468899d1ab203bc02c408b806e008c3a4880d04a2231c0998897110600d421a852f01de199406980cd01560234414825d0c4a2dd203cc7ed10da220c47488e30bb2231c21a87490892236a02cc251026600d421a86650cee1a6c35686d50116034c066811106c229fc2678079015e0ebc1e7865f0cc6192c02c8b5903be07ea077c02311de225c48d89410d8e19ec41483a90bd222e404fcb4b01de2d22032c80d11061fb401a8037118e10d421f8589013e104460b80ab092a0194436813301a6199c36b8109004625cc2674109918e25ec4744065982e10fc20880bb121e098c65c8623127a23bc01b88c7110623a41e9851311c6125421a880d0a7e02643c085e7099a1b5c3578a7f194a0c7c26184c10a1601941de814c813f162421f880d11061fb401a8037118e10d41a4809f063e236c57d852501560d8435686b512821934069886d121e098c65c8623127a238c477853f0bce1e0419f850107523244070c9e51051034e09982510195027e21f83ff01061e742338589101a220c3f68035006e231c21a82531342027c29f8023009623bc436813304a2033433289410cf620aa04fc43f04ae220c40688db0a4a094c3ce84670ebe0ffc1a48035006e231c21a87cb0e9e1e5c297817b184e23a44718ca511de013c1e9809911720e041b1850b0d621abc0b686d90dea17245ba8a7709aa07f4205849d093204bc3258cb503b62292025c43f030100de02588e90c52027c22680d31906)) (q (ReplayFast.packedGroup 6 0x11345ae801a810f021c2788075017b0084641409980ea113400d8dd10ba1021e468813d11c501d664188db11c6179404388e9118e006c06d83e10a7a220c1e9853711a2007c47785490a2601d40c8874f0f2e1f2c45c8a1b003a033c20c8b7f017a1c142bb857506520c8c36a86f30ca226ec07182e90e2a0262071c1c303ba080c34282b10ca60dec071849d08c9036e04388e900ea231c00d8191112e329417a80db04f2236c6fa88d10a2a055c57f892711063564436842907a6284c4d481ff0a95055e04388e911b601d400d80db192637d4468851504f2329444b8a2f05ad036e3f688c702c6036c0ab416380ea006c0e385d082af055c04388e900ea231c00d85370a7a23444418ca509ba22e436b870b0632007413a892711dd055e4638897085a021c4748075003620a4138891912a60bf465285131ab20bd416b83ed124e246c36a8318810f01d4463801b00462d7c043889702ae373c1f2882882af021c03a801b0a76071c6d34087810e238a086c27901422c6c4a18ca507fe04346814087803601d45af886d004623bc46385e51436058c3f68157026620a41258a7d052a021c2f382c682c7006c29d8ddf1905055e00d853b00ea162c4ba8bcc81332cc43f640778a6e301203ac6ef00ea111c6414075853a298401e801b00ee09d444b88ef00ea14dc04c8a37105203861828dac80eb23bc44188c70036234403a87c311d101d613a862b041214ec03a89c30362052c0ea4077912e105c463801b10da01dc41480e104e21b5c36a86c312820a7422d815711de1d2433d85f310ae0a1c2f48c89155a22e20abc897003608146ac8b3d03f101de4368157089601dc36b870b02c623bc3a489ac82c722a44418897118e008c47488e307a62fa40d940779106006c26e809900ed055e4368883112e231c00d845b02ae1b5c26e820505e10386441841719520a743f68829112e231c00d88db194a0bd438d80230a76058c14380e10e161b0c50982211a8e23420b1c01b105209c46e28c8911a1055e3f68883112e231c65282f51b9e008c38d4099882e026464988410bda1d2444b85371bbe1fb4046824102ae22e41e18b4902a61b0c283870b0a8e1a5a04cc5ed0e92225c20b82150a6e099c64189830fda02341f786c30e16238c2f38098829b006463e80191a1503e62d888b4803300640488941176e01ee2ef8062803301ec07c80910032250414685ed11a2006c5db80e10a9223a429d8aa480f703e400c8941051a01ec45c8b4b112d052629d8147838e175203dc0f9128217b4039807a8123024407cc5e100322b62048c0f90032250414685ed012222e40708b4b089a225a048c941051a024207cc689128203e42e8823b176e2bbc48140f980322504146853700360534048c5f300e6177c3bc405784ea293200cc01919d2024402b80f195ee1dd2076c44d0a0502466ec828d1282244c2da8d6b115d015e652805680f738f44f2405792820a342da888d169622ba00cc9410e06006402b84f100c601ec519805705d202442788689042a039613e85b514d1024600c827d143e14ec0e7407b85d21a244a0828d07d2191c4d58b4b0bca1a244a0828d0bda084c4558d9d0551015e00c858d128226b432c82bd050203e4381838d038203c4344805712222ba202bc019128226b417482150476092402b807b0ff20f14400845313e501ee4a089ad0e060064125823b0b1a196415e828101f20e340e085ed0a7601ec6ce8983083a31fc71e407b8e3e155a02bc24b047a0ba43448941051a17b41f4864700ae01ec3e98da90fbe18a46eb407b9b3a329471e405784920ba410a83c5100238043ff4019928226b432c82bd050203e4381838d04fe0704174860701e21a2414682150032005c03d864f0c72192433a86830cb619bc072862f11e2015c10b823b0492092c04882cf0c8e16dc076826b17ce0f1422287fa81db03b467a8a2113f61f6c22b8e1e81db0b645268ca51159015e0a48163135a03e415e85a714aa06fc34c80570af61c4c076845f134d03964a08703135a0e3432c82bd050203e40e080f1051a1a2413f80190106119c3038a0d1905006610c821d049200640a4862f0c9e23c407240f18d122504146816f0f5e16c43e381670f56051c38189ad01e2151c23387c511e21eec0de808304320874124815308261e7a0a3c7cb1a9201cc4b187b681e3059c3d5816f0f5e16c43e3806b0d12250414685ed0c0e26b4233818d0f3e14ec0de8083043203c411d824b0f4a051c3cd845304b106f650685b70f61063602a805300a2011402080430f2209243dd890302a60606486865482cf060404185b10f8e05bc3d7894102ce1e940b787af0b621f1c4a0828d0be6119c50685bf0f6106060b787af0b621f1c02a805300a2011402080430d122504146821902ce1e94120879b148205ec5394167851a2bdc3db891302cd05ee2da87ca82df25044f2846f02cf32943d9415d978e07b4532414d8bc2335c0a6801a82af178447785e9015d053629b8cd682870fe41fb8228825f0f3424c84cc821f181420080a30ad5042624e81d681cb19d40b140e1943617cc477409981c2215a030c06101ca18c404c84471a2d0396264806100620d7400d8ca519d236f40728627021216d465e8803119208042948549187a02da084cdbd039215e42b98c751006) (q (ReplayFast.packedGroup 6 0xcac028805300860154020804514e61464006806f08d210a400a8a1280970144029804300aa01040228a730b621f1c006879f04ea012c3e58d4900e610ac30c87b70e7a174c3d6851912761ebc195846908522814579408782721b5a03ac2a5191d003600687c700a2014c0218055008201142d98a7280d7176432a406988a629c44ed811b1c45003600687c90096175c3e5404b80a2014c0218055008201142da8a72801b00343d8805100a6010c02a8041008a16ec539400d80a2014c02180550082011453980e300a2014c021805500820114539817b0f6e012c3d0800d0f8a0144029804300aa01040228a730a4217b40c8806d00de181c6a4846b00d201d431e86d90dee01e42cc40698f6e181c6a4846b00d619e4034800d0f8a0144029804300aa01040228a730a4201bc4bb873d0a92021c31d406980961e84028805300860154020804514e600343e2852100da01a411d825d0336060c3d24087801a01e62ef812680eb1eb401f807480d700343e2805100a6010c02a8041008a29cc290806d00de01aa025c00d0f8a0144029804300aa01040228a730a4201b4037804b00d71bd42cc81270ae6177c3e5404b8322012c01f87ad001a1f14028805300860154020804514e6148433c86af01e61e94043806b00f21ebc65280bd14de047c4ed8423077e02a408d881b098501e600687c500a2014c021805500820114539852100961abc3d680790f62025c1a884210f6d025e03985b70f9501e6028805300860154020804514e600343e285210cf203cc3d2806b0096021c0c8803f00f101ae028805300860154020804514e600343e285210096021c35786670f5a0854035879b012e1ebc06484350f6e038e039817a81932bcc24f8d42812f0234218899a810f1abc333806900d6105c6a1844b087e1e6c3d7824d1bcd012e2f6804b088e113c22c8455012e1ec43d78ca50f3638f458886d6809700343e2804b0f7614d4028805300860154020804514e61484043815301921bd437d86790c8603cc3d287330476098c3d580db852a3412064c7c500da01bc4f5859a810f00343e2804b0f7614d4028805300860154020804514e61484036806f010e19dc33c814d0dea1ea42cc85e7024d021e54b823b0ba1012e028805300860154020804514e61484036806f02be15244a88b0b0b35003600687ab0c560144029804300aa01040228a7300d603243d080db01c61eb4292808715e6350c18f868700961e6c3d78ca5011a1ecc4cd8bd91691021e028805300860154020804514e600343d580c90f42038c3d685250d5a1ad40a6867f0f5203cc3d2826315560b34118873d02fa021a079c05100a6010c02a8041008a29cc0368069047e3182071c5391836384c5b740db80a2014c02180550082011453984171972036a064c05100a6010c02a8041008a29cc06480db8b7a1e92064c00d0f560144029804300aa01040228a7301920b4c0bd40c980a2014c0218055008201145398aab04da0644582894b013a148c0a080c8813b16ec3d8400d80a2014c021805500820114539819100da01ac174809d0f42036c11d825104861e6c3d28acf0f5a00fc29281690f5e32943d9800d16961c2c38886af0c860bbc15a85230179003612187a504a21e6c11d8191050e0a2c4df87a9001a0b6c3e585b70f6205740a58bc681b702743d0819101b63414670828705160ad43d4800d0f4a0b042f187ca801b26fc01c8b051296052c0c585c919e207ac14285e90202003206dc09d0f420144029804300aa01040228a7300da01a434e86a10cf21b6c06d85130a4a146c3d687bb0a12025c071897502a61e940c1819281c70144029804300aa01040228180812f1edc2f6806b00de105c04b844f09aa178471e40db8d5e19e433387a100a2014c021805500820114539806d00d201ac54b819b02a605f40c187a504ba241c11380ab010603143cd8acf01422f1c3d687af017b1ec420d8350813b0144029804300aa01040228a730322085412482951a0a1a7433c809d0e7a146c570409d8f820a541248d050d3a1a2c51c890c8133184c0184097882e1edc3e586b70c7a128416c87b0810f057c03680690326065c124824f049a14ac3d587c70f362cec3d640758f6e10a421a84210f5e1e6c68487b0803701d404384550132006c515886d15fe23bc04b8295112e329445c8b4b0e160d3c5d987ec8133006c043853d0131025e00d808700ea11544a98828810f006c05e88e3010e20a404b8b0e810f02f403a80db11c618b4043801b0a6e2984477809d0fda2e7465280f3027a29aa04ec07501b618b443680bd14c223bc14a8087003614dc3148afd0e862da444b88830496027442b8b37194a22e206dc0bd0036375c03a8537010e0f9c07140bd91a2021c441807511b6146464388a90886036c47488e3017a173c04388971106006c138827910521fb4720824681c7051c00d40db80ea006c3148148817b234444188db0a32021c652889700ea188416b408780ea038c316886d0c4223bc06d88e311d2113400d80bd123220a404388f102762342043c01b00ea113405e85d104ce210448c882901c618b4436862111de036c043870b0d162f3c0a9850700ea006c22680bd0ba2099c06d8021144102f603a80db017a006a071c07501b6113400d85cb017b14dc05e40db80ea) (ReplayFast.packedGroup 6 0x6fc00d8471194a055c317849b139a071c00d82691306144c2da88031042197446480ef8a92275a021c0b7195206fc00d85ed08e217cc0218a990c6209845e94043837e006c23885ed07d217cc0218031018a179c5e94043994a055c0df801b0086072c43e40b7995206fc00d847104ce28bc07780b7136a072e0df801b194a055c24d84710c4e07264e686d70d86071e2da80a6816f17b400d862f0896329405b8df506d903be00d870f0db618bc65289b501de27320ccc28d0331070e62481c19bb2006a0dfcdd919cd010e237895f0b1a368c1f4882708ba17b424d85b50fc621e440183d3139a00d436b86d50d5e010c1b141bd903a20943e88815102e207c23481f1142506ce48a801a836301cc0ae41ad80e628820cbc197022906a6039819b990a006a0cbc0730606006a0c9c5411ab5060e2278a28822b28f465e40bf887e1b3412e870102760cdc61340578a6a04544aa8057017d0456316811480e301c42ef82d30c3201cc0c140d3806a034a03eca9904ba252c49d8ab700f9042e0278c1f021608920c8c28b0331033645e80cd113d063e0c8818f117d064606688a1031f17942ef84a6819b128424b801b0bc2055a02ac03503ee0154066418d8bc2055c24b8c0e830735b4131867316f2081c11882330b0e07ba0c0c357144d03e6453889d11461efc00e8c2a80ab198402a406b82ae03e2025c25113a2060414c8391052e012c0f0806a830336fc2f8417f9666320a0bdc549161a33b20bbc549169d05be039816082431e740908a0c82d3184c0b040e1887e1e743af849281b309b44bb85371bbe00f4070409b813605cc17e8163007a03645dc416797ae112c70f803f00d202a20b2c6290fe600ba0b1c1730a6e09c40d681b103ca083c4df818e810308140118081005d05862da801a82bb16dc00d4157988e29ec00d414986362d4c2a2414795761b4c23640cd826609440698c450199050e13a842a823318545a640758046097403a8623023206a40bf40c986260e1435380c88243048457d413d889a18a44ae413b81722dd202dc05b0b922fca09cca0d0f3a020c1d88afa80b3114c1398058818309cc20e833906de0302095c5730bae006a08dce1b089e008c58e89808103007c011808103d2035c01d40f58142121c30180f4822701345d5410190ee218439c89cb168d03de0b28cd481eb09bc11540d781ae07a2079c0f30a521d2a079c8070a362352071cbbb04ea1cdc01e86ff060a211206dcb091921032e16e834080df04ac03740c9870a0cc2062c0630bdd011e30e82d30c21010e33689411c7a17bc2f9846308c215442a780f7062a0eb40238042817f0514018400d85260bb2003c007001a03d205ec00d000e2a9a04ec007001a0d2a04bc007001a36da001c007000501be003800d162d01b6003800d02c101ae003811280ab001c0068656808f0034023404b801a192a022c5b5100500ae69d88d30a3e21ea014c907160a0b7c05f40278b9a173c223853e804b05d40a1850a800f1e0c014802b0b761dcc022804b0b6a16f43cb876100e62a643bd8755000e00dc6eb876b0eb210d429280250b9a14bc3c587b50d561bac2ef80950a21009602580450b761dcc00380370ed616f43b08dd70eb214942da879700e61dec54c8755086a17843bb8025004e00ac12e82630eba1d9c06986650cd2246c3588b1506c21dbc18f825f126d001e02580450b761dcc2da87970b7a1d8454c875500e61dec2f087770efe01ac3ac851b00aa08ec12e875d02be2524003867713b21dba02ac06b0eb2146c02585b50f2e01cc3bd85e10eee16ec3b980451276173c3b7844708d21dac509891d00a901ae02585b50f2e01cc3bd85e10eee01142dd87730b7a1d8454c802b16f6099c5ee878b127610bc3b583d30ede11a450340558b761dcc0258045004a00ac49d85cf0ede105c347405393aa097449d8bc2808b0114025c5b10f1d011602580450efe00a401585e10c2601cc30a87770f261dec3c58515003a1c2c37680790a2101461df860d06b101160148025008a1d64028875d0b6a1e5c2f0861300e6185430c87770f261dec3c5876708d6148412488111359014602887930c26012a028c05100961784039877708d61dea028c0450eb216ec3b985b50b7a1e5c3b080730c2a1864028825d0ef61e2c3b3875512ee03f43b54051808a186403985bb0ee6363c01f8e150b7a1d82022c045009716d43cb40458b761dcc29b8ddf0eaa08143c98025004e178447d86150c321ddc3bd878b0ece11ac0998dbb0eba26b4125870b0e1e1b0c33386db162a031406587150ede020c20b8ab10ed5010e35c837a808316e400d401588f21e62006c05100a6010c02a8041008a29cc04e805100a6010c02a8041008a003403587c8801b00343cf85b10f8e005413887a104f21e6c11d804b0f560a5406d869d0d361a2c4a082191356020c3d789e91419005602585b10f8e00343cf806d00aa014c02880450082010c03787b7002a24f400f843f145e144c29b853b0f9239443d6873d0f8a181c2a48d491376288c51d401580de1edc02587ab0b621f1c006879f0f5e32943d98469012e1eb421480150c7a1eec36b86d5040a1b0c4a087c916922d2c4d68083050e05dc3d040978b621f1c0068a2f0f3d01be2d887c700a2014c0218055008201140718a72802b)))) (q (q (ReplayFast.packedGroup 6 0x2c33981190bc6129467f8393166e0ea2013c2690c5e1854545400f88e22d2c38587050e1e1b0c32886db07da1184097838b139a0c4c1974007800a063c00085e102ae06fc23880071036003c5a5870f0db618bc4e680270016030c21689d112121c62005c00b0b7635ec43c40278056001463580270bda000440d85e3055d00ae0df8005000e000440d85ed0bc2055c0078b4b0c5e31ac2a4870d0dee1c2c371860707d209744ba851309ee054c113808308121ca46ed889f10ba1fec70385df0129009e0df8471000a063c00380010bc2055c0078b4b0c5e1524382865108c61c2c36186e30bc60ea455d80e9004e33fc4ba89bf0a2627b2013c4710a92009c0368ad109ee08ec56540278a9228644ff889e801f0004002881b000e06fc00780150bc633da00ac2870bc2055c0c889bf02a6009a007c0011036063c0df8471001e1b5431789cd0bc60ea467b828b04ba1ccc42c400f928231b2005c7db17ae21c2003ccb90002178c00280010c2a257467b818f0bc2055c0df83e90bda12945018a51078a14e463d800705ed001611680010bc2055c0df8405010e001440d800f094a185450185e30a7208bc4ae800b0751003e00080051036021c02185e102ae06fc23883e9001e376c00a825d12ea2f0c28981530056009e4338861019e218a00ac0010bc2055c0df801510ce218443188130fea057c0674015800217840ab81bf08e2009c385870d0e1e1c4436186f70db6190c31780a7002a0a543638ca30c6a1f3a00ac4710fa21fbc392881f085a04cc29082010a92005426a804b0b2d009e51d85f3135a38b4655400f8002001440d8087008617840ab81bf08e20fa46f28027001e011c0de819512d23192023c2670ba200042f08157037e11c40c88b4b0e161b0c1f7808319aa03dc0cf8907160a02e406582dd06ae1e32007c001000a206c04380430a7e25d4007402b8322177c1c7402790ce21843e18858801f00042f0815707d2003c0de8812801f06fc23883e9032a022470786c90a92190c6558ca2800b001400086190c2a111c04380430bc2055c0df84710bda177c03180c5024e0a7c38680e70dee00aa002c447010e010c0008005001e19cc169853f0346268c05d81a1047204144f3400f8086021c22380010bbe018c0028089024e178c20b85e102ae06fc23883e90bda0a7c1a680e707de031412e8d8b01061c2c013851319aa1b8c20c81530115001600085e30752111c20b8087080a08b42f08157037e129400284b90976101c3078df31296002a002c001094a178c1d48447082e021c0218405045a17840ab81bf000a264c16e807d001500160218447000212946bb85df00c6178c1d48417010e101411685e102ae06fc23885ed000a0e942be8047001609740298153018a2ab438587110dc6199c321886509ee04243f0887700aa2002005c3c50015001606580050ea202ec0c58415001e0d62045c4f710ed022600085e1037e11c41f481950d861c2c2c140878002112c36e80b504d20fa454c80870152108c0288a6e810f000454c86150c5e09a44c1844b0dba010c6d785df0002185428981bf08e2049c06280630e1a1bdc69c40438002010c58081668087000404380430a6a19cc62540438002177c04380010086050c4324043837e0fa46f28087008600042f088650ce6178c40d837d020d021e02180010bc2055c0df847107d2021c11d89771bca02246dd819116961c3c36d85df0fca04cc12884d515aa201a044c1bf07d2021c11d89771bca0ba402180010bc2055c23885ed078a022429b834d06b6157c36187e507da037c5be4087810e06fc00085e102ae0fa412e809317922c141d482b5187e317a043c0010bc6021a044c0010bc2055c1f485e71046157c3f2408785d206fc23880010bc2210c38586c307d2177c09f4043880a08b400085e102ae06fc252861509f204642978aab1422173454c84170476178c1d4800b87d20b2c15385ed05ee33dc23888430e161c3c38886c30cce1b6c3218007128e0fb45cf810909320c8402a87d115a22a8c04780bc800f11c40038aa113bd001e23883e918ca0a544c684df0e161c1434a87cf0fae0224361865102b605545cf800707d900060df8471003632a400085b50016010c0438ca5143e218c45788211006126c4c685ff0fc6059c4644087808606fc238801b19520004005853b0b6a329450f8863115e20846ef849b0415010e0df8471003632a4000800b0b6a17b412e8ca5143e218c457849b008614ec1f28a2f1bbe105c3f189d102662ab416489de808706fc00d85b507d232a40008ca5115e126c238800b10c6287c12e8803008614bc0b3897716e637943f1887916ea27440998251006a02ac0434043837e006c2da8ca900023294457849b08e2002c4318a1f04ba17b4464804312ea260c4e984170fc62ab44e8404384ba0fa4289853910f202a4214832b01162f0a005c5b507d232e47098263155618ac6e384170a2614e4464880310f2287c195800b15321b940a78820801714ac29940018036287c65481bf00360fa4238804304ba32940ab849b000228bc4e78dd701b2026a000cca504ba17b40308001007e25d44ae853f0c620bfc5e88bc302ea13fc280800b016f097409d85c90bce06040dd84c3160a10340dc81488087010c38786db0e161b0c37180b71952) (q (ReplayFast.packedGroup 6 0x6c674862705160af4022817706d9012e0cb80730179011e226819707d6012c0238b6c804b110c366870102ea047412e89751a6e145c05f8025036a054427381890535019621f83fd0f3a019409040d98b7a01b204dc827022a38f4000809b1119034e36a84cd099e0f4c26c40d18b7a021a067c89d166a21da065c775003503161d0819c818710fc72740bd809637c205cc5e3017102ee34d8b888173179c0cd40af90261fbc3e88815014f10d40694007800e045204fc1150002223a04dc85b0ff22244444886f08921f6204ac5130b9a172c133844f132d024e00d88ec812308d43e68b74811f0f2c2ba8594811b310c46d408b8bda065c01181e88113175c017408798ce32a203dc079083101c61748a1f02ce1dd201cc039032d004e009806d911a0004620401390c601b43f185d700e622f42f088af11b211ac009406d8bae218c02c88211776200c46a8073117a178445788d908d626b438686f70fe621e403c8b46802701cc45e88d9000222340098417086a21e432e8aa8802701cc45e813311aa00044468013099e135438a818f075621e421f8aa880272354000888d0dae1b5436c86790d5e250437b89ad1042234c03988bd01be0844587887910060f4c00940639192000444686b31b960344139880309c62082030cc4b0111014e6748708809701cc00d803919d1011e2268e1f00e6059447c403980e6006c3ba803902de2324005844d00e6006c0238ddb030e142446a404782de00e446480730036002c2268215008e16dc44f8021125618a45bd85130b9e29a440182570d1a057c18f8c62808f179c0d4403980e6002c2268dd300e6006c2da800b01da01cc00d88d5100600c41d485e711a500c604884bc801701cc003c01b14660006018800100e605fc0078001008e047c0058073003600e438586c306da001c0008073003611bc6fd816b136900e62378039001603142f3884c808f002c01c8031000e01b412e8047114622744388ca50a92149c1958157170a11bc38586e30d860b82005c00b000201cc0db800100e6006c6748ca502ae001c029894100960b3c1d485e710f610c43f2405380620fa412e80070072026c5e18153000201cc00d86770b6a04d2025c0311236250404f403980620004314804b088625740054031800e00e4018800100e6006c2f68ca502ae37ec4da8df108de0234218871d07e2018c361870b13ca0c3a01cc00100e606da018c00100e632a40008073190600c429b8ca502ae001c00083e90bda096c08f83c500c200e46da82f6807314bc237800718ca1c2c36180390fce21f4046843107dd00e663287110c861c3437b870b0d160a5429b852f0a2611bc003800100e6006c01c85e704ca2e6c02981cd04022d4416182c50b320bcc2a7887b0fca0f2c096865480a701c43e74039800201cc00d83a9090a2b143e74031994a055c237800100e6006c2f680310072110c49587431c3e08ec02987ef1026209410088230bce0ea44218cf7057a2dda038c08d10ca319438586c3169210c443d4053800224ac01885ed00e61d0c11d8b9d08de006c2da87e3011a02bc4f885e71a5900e60008031173a3294039801b00a600e4269824b0d95014e0008073036500e60ab846f000201cc00d85b709021f6c14a8e36806318b43494007800e003e6528156800f17b4000845500e6001c02b850307d2003c23780311086179c66e4031800201cc00d85ed07d2001c22a85030062015c6ed800f1b5e37bc385868b0b7220b43e982950689001e0008509000e0ea400084550bda0fa4039801b001e32940ab80391456014c1468b4b0b4e1c2c2da80450dc6232429480ee807300041f48ca502ae17b40398455001e001c1d4801b19ee2d2c385868b01ca001c03d800107d201c465281570bda01cc22a800f19ee00e45a5407b80020fa42f6807308aa003c546801a80e317b41f4800100e61154007801b122a17b41f4800100e61154007800700f60ea40388bb3000201cc00d86cb010e0004039808d0116092c3a9854913f5022e0008073011333a400d4087800201f6039862680f717b41f4800100e611540078007145601c612a801a80db06b40004007800e012a030c00100a701cc6f8404b800201cc3df804783620002021c819113a1fec274885c801f254c0304007800230042f683e90002001c2f4815708de1154039801b001e28ac6f88ce9135a0a5401cc70b0d16376c6f08771177a0dd2007c5ed07d200040038073003637c4005825b19d20c24317400b80fe0002003c45500e6254c6008060800b1f3c3ea87f4800300045fe85bd000a319c0004005800e105c0028001037e11c40058c6b001e00e422c83bb138a1b0c385807b0bed00e60078001000e105c002818f037e11c41f4845b004e380c4ef813300571f8c2dd87da804f18645bc8070801f0014000800f00860a1c12e81911c060b4c30c830b178224c2007c007000a11641dd800708b20a1c002800b18d6000420b81bf08e20cac3e1862f0bc612941d48995051a1b943838cfe801700040038417000a063c2f08157037e11c41f485ed09e2009c00782870056116c061800b139a1b5c20480830072010e0cc8cfe805706fc00085e102ae00140c78007082e13c4013800f0a6a19cc0c88e02804f00040038417000a17840ab83e9004e116c1ae85350c5e) (ReplayFast.packedGroup 6 0x18e00a802100c6011c066809080c7178403580d10c5e00bc08a80af08d6005400480210b76019403182ab0d41019643288710ff603f43ed4031884a1f5a017c5d71952005401786130062011c641403182d200be017825d12762b6a017c015004200bc4ae845b0bae0192017c613003616d40238a1e802b005429a8031005e09746c58737194a03b401180988063005429a82711c3628fc4968173194a1434076402f802a00bc01187f3194a026a017c03b002a0024017808b011100be01785e100d60014432402f8042051401740158012234c652806b002a000408a85d702c1005600480af004202e422e80d1006202fc227895d12ea144c29c81610c26045464e846b002a17d438587110dc6190c65184f709ea054c18f89bf05661d8a05fc009111d00c60048e1b111d00260608ca5001200c42ec809b822a02fc0008244806302e41d480c1194a01ac00480af004203bc6f2809b0046045471e800101ce223442d87d900620a2c0998dc113be03de24d801a813703bc060809b0bbe03d6652806b015e006c07b80f4813703bc0608ca5001200846dd85d9013503de2348a3281eb02bc652806b0036126c4e78a3281df09740608ca500121764076c02101720ea408a8e3d0002216c145867b0e22190c0738a2f13a614e467d40e78042000405c83a910b619ec38786db015e1f640998c7b031e133a060c0c101ce008412e85df0bb21682073c5d90bbe039a048c0af10c6200c43c88d501221f8a073cc8301ce002421f893b12ba09c42ef8025003617f42f2800500d5039e01085df0c62360407380ab0049039e2ef8c828013177c00440a18142114c139841d004203ac05c836f1636089c5ff840280df04c403740e59b9603d46954009990602e400d802100121dd206fc5db111e21ec03584691c9503062ef80ca800b0454057846b0ed2021c01080b907521fc40028baf0cf502fe08a8001004202e41d48cef0ab902f659184ce8177000402a40af804207040108c4880b71cfc02d8b748053241c01481928157008400f843f1ca1029e1008d74814b00846ca807f8bc201ac01080b9075201fc0668803113e21e441087e3084204cc04888d5004604542358a6c812316345d18013119101fe2f080210b76206443887db086a04cc03f88a30bae161203fc5e1004202e41d48023022a27bc0c78a6c80fb0094010823b078a059c054853f0839006600c85e1004a008405485d70135006601f802100d202e41d480250bbe175c08a828b1046006405d4063804a018c31380250c02018e0318c4b00cb05840234063808e018c1db816080c700fc0108e15008e00942e080630fae16d404980650bae045403c85c10b6a024c2f0806b04022d1460686f280cb02e41d4828b00a9018e10080b9075217046058731057a0a2c02a8092808f009401f802101720ea443188bd1006235443c83d30402011c032807d1042385403187e30dae1bd41288c0b026610d4008873103ee14c415d82bd038a0e2401980ff011a1264539407d8042200c45e886301720ea4144824914c633e427e87e280cb008401288d5117a368c05c83a90d3a1a6c34f86f71c6a049c0318821029a176408a40638cf2199c02388791006008445e8863004a00fc70a825d0fc604d41288133086a00d454340478042009446a8803117a218c05c83a90b8234343ba8093002614fc46480470d36250416a80558bae0452023c20101720ea452a83911042378c3f140258172008c08a8001004a14bc023888d087e13e400d8d0119520004446843f004202e41d4816712ea2084025cc95029a1a6a023c023022a00c4012843f09f20582018c001080a008405c83a910b622243fc8ca510de290c292867b0e161c3c38886670d5e1b6c32185bd010e02a43ec882704a200d45fc811100a900960118115000200fc01080b90752009442d88890ff23294446886f1116290c33d870b0cce1a2c3c885bd102e021c70a825d01221f6405580a6804b008c08a803f004202e41d485c1087e0094684803110c622f440187e310f2094421a80470126023430a87d512ba021a023c13304a202e41d4847715661a742338667027100c6018893b0c2a0582018c02504ba0342012c023022a008405c8cf7004a20744108bf50bc201ac2de86151226021c49d870b04d2095c3338afb015602ba012c023022a00fc01080b90752014c0a6869b004a24ec30a801b057a16d43ba806919290096011811500a61704012808704f601942dc8467012616f430a85df00c5009605c83a9004604540a6866500a600841348257063e2bec0558025008e00c440187e3014e21e2023c8010fc2029c43b4031845a02e41d48af502f2177c1ef4025917a1ffc57a88ba80430084005c00b032d00860398021009604f46544021804a06c4025844d00e6386c17e80210f7d0096018802500733294035403180a601cc313803100721fba018c0b90752065c0298073003601f40188a8c804b1174039807d008e01fc641811f089a065c2f6807301721b34380804d014a00942f5407d808e01cc010848100fa02f4023802101720ea40cb807300360af414585b70ff605dc44e40bd808e113411d853f0ba1011e22681970bda01cc00d80b90096011c67480450486094404383750dce040c0508bff03a603042014047808e02e41d4819700e6))) (q (ReplayFast.packedGroup 6 0x18bc014882111922b74401402980220342002c009003200440438013005201846ea80b907520adc2f0806b088e005405780210c2604540028b6d19ee11ac4f8862f01ae0734041880107fe03cc61440298026004406c80868033004c3038011010e069c08a8001148a02bc05c80130c0e069c004811519ee178403589130e22190c29e8011010e00845da85bd0619004e0658011802a002405c83a90056004400081150026111c6ed8019003602042d385b51042218c46488031a020a2412480a6803302ec0084013805600242e08013008e01f42da80190125004e0088001022a00ac1028267002a175c03b4011802222340298029002200ac00a8009015e02e41d4882110c6004c14480330fc604cc125804304ce305449e88790a260142021ccf912b629a2019c02b002a0afc01980430a7d014e008802b002a008405c801b1a0200c415f816704d200cc055853e806300244108015004202e41d48c950d3a1a6c345814d022a007c01d804703d229a2014c0150c5d004600a862f02c200c401480090a3e014440b801110b5014601585e100d60054057843f003e387c08a85ab00f50046057802907a600ac1ae803102c2010c2f0802101720ea43ec80510c26045471e814d0daa0042028c0af005600a41ae803102c2010c3ec81331bca0f4c2f08dd71116175c0578021022a38f42a48b268087099c05a844b084629bc02885ce80630584014835d0056002403e80198032014a014c0150b8216d40498043006218bc004804b00660f140148052809717042da802f012500a601584470bc201ac00a8021006600ec0f48055002a0024057802101720ea467b846b12261c443218ca30a2a15245bf831f07fe020c3a98028808717042da80930056099c517803d8bbe21ea019c02b00420afc034836b131d00c6015800910b201f400c402b805628b40008adb022900be2ef888e8057002467f802f002a32c4641802b00622ed42898bbb1b9600bc60a80af004202e41d485e100d6184c08a818f08d6014c0a689e50daa1bcc38580cf0dc616ec4b6854916fe21c44dd808f06520f4c03784d0806302e41d4802f005630541338015015e00f40128c83006217346eb8513006616ec3ed885d0e6a0b44438889d04960a2409986d70daa1b7c34586ed1282190c042821701f2292c54282f302a6056415c81f5035604ac04e817d0a2100ce0c680ae806302bc012802101720ea42f0806b0c2604540c7846b029a034a017c0150012235441080b9075200ac60a8015015e00842e08031004a218c3a080cd113e21e43f1803305ca0a241e9824b02661b5c36c86df01260234056868b0d5e1bdc009802f028e232404a8079042e26f41e884f300be025a018c0af0042372c066889f10f20f4c2108c83005f02e41d485e100d6184c56481148057005400480b9075200ac2298a530c5e380c64185e100d6184c08a802f1042200c00982490eae2322017c0af022a11ac00480b919ee0ea400a862f04d219ec38886430b7620643fd80430402092417989f1024a020c094402b9c06002467f802f190610cc0178009002a02943f9802b0c5e02bc05c83a905120024531869d0d1616ec534402f802a002405780b90752170444f88190fb621743fd88a30b6a0a240498a63014a1a743f9868b0f222272014c7ef14c61f42012c025005e1f6a012c4210061005600a8029004a006c6548a1f04ce02aa012c0210052006c00a8023022a002405c83a9004a16d46548d0110420afc02540258052006c29c8025143d00a600a8c110c2a00a421f84531c320024057807f00a500a630a80151822280c29d802516de00240578e0314a601fa00ac023022a0004004802101720ea42e08817194a38f4446885b0cf61c2c34585b50126185400a809b0fb2092c01484f916c208da014c023022a000442d80210012205c6528e3d01720ea433d870b0d16170444685b501260054073809b0c2a111c5bd8024802b008c08a80011b0618540118115000202e41d484f91b32322c4454009802a09cc0048023159e04540148001111a16ec4428deb0049002600a827300b62b5c004811b0141002600a805b1b5e09cc56b8981001202fc0008d210229016e014801500b6378c4c38a2d0002336408a405b8052002404f805b0a7e00a400a802100c601c403289d50152031a038c015004201b4038801a80cb00242d64063802a170443185b50b76024c1b2885c80b7144c29b862f015e00240148ca500d6016c09380b907522194031801b0936269c38b86db01bd018e01480150012184c09b806c80b7049c08a8c9d000210644374029802a00840758453007e03940864015801202bc01080b907520054014827100b601940938063194a01ac03b8089003e24f408a85ab0a2621942358d3d09110226004888f00520194031801504e2016c05d8077815603d2032c05b0052008c6e0858b000d016e02d8c8280c700a41388015007a14dc5b9816280b700a41388015001202bc01085e100d6370443285d7022a063c2358077193a30bc36a87e50266133c212802f886a21c2014c01500c60094014883901a200a6004802f022a018c0328119002a02bc2f0806b08d60084012861512ba105c073825d00b600a40a589bf050e24fc36a818f0179019600a8063004a320a031c06500c60582032c00911a5) (q (ReplayFast.packedGroup 5 0x5404985e100d638f437e4015822a000452380078026000c58080068023004c0018011022a000400a86191466006a00ac1150002004c00489d514590046001800904da188c0d782a514ae004414840138026000408a85d70012002c00180130002045402e80750195004e025888c801332940048013005e00246de80138b82007c04985d700d6005408a846b002613240c7800506ba000c2e0801f0126290401280b90752009c014801919620f4c2dd80208053000c33984a5040d009e0098b6e80431e1440c401f8026287a00cc06b002a11ac00280b90752208444f88d5029a1b5459a4013802a1324035800506ba000c05c83a9087e004c00d849b0032098c6678cb9127a0454235801f104223540a683d30daa29dc26887e3024a02d44c78a7101ba0efc01f81a5037602c4261401f8026058200cc0870026010200bc0fb0229004e21f8012802b002400185c1002a005c44488bd087e376404985bd1036021a00bc00902de2234039801b01e2000a00acd950012000c00a8017111a2bdc56f4017801216ec00ac003110a2bdc41940098002065c00488bd02c200040cb8c488013000408a85d700d611a40018001022a188c0cb80050036126c2ec800903921a1c50f40098002159c08a4005800a0022008c0d50449001600180050c3200440438d6d0006206c223802680230044002c0051906006c3ba84470006333c0034005800a002400a801b002e16d4001806711aa113c00c81af022a048c0a288c90a92032c6bf801f0c661c3400e8038803f000c136893d0a260084228803b089e256427b84f502a60c7c64889bf087a0e6417c83710ade252a00cc0210006019c22780190006015c00f4021800609d40c1401f9be2045400d800301720ea42d387750b6a011413188c9159605ea00cc0030036113c6678774802f1efc00ac44f0027045c00140118bbe3442004c03d0011003624d8038801326d400d4005880a000c56f8005089e206c6414005807a0572001c00300222dba001c011010e16f40018005002a00240578021194a2234023821b00d611a42258df500da03dc01640038026312c00880870b7a004404380b907520adc21f80050006011c6fa80308007002441080190006004404385c10b720edc0494003815e0044043823d01720ea414482b7087e0fa400285c1003e04540a6869b0b721e8c00680930bc201ac23589131c4e1c2c382801701061a2c32280c307fe0a041a180e90622000c4644019802a18bc008808701720ea414482b7000a005405785c114aa1a7434587910b72040403c8092800b002405c8011010e00541d4801900c20adc6ea8005006e) (ReplayFast.packedGroup 4 0x85df000500060008c7c800716c446f8001801e004c00b80130016232400a889f000e235400180090002048c45e800508d605c400e400b8026005444f80030012000409188bd000a108400388d507a600341f4835d09e2016400580110fc6368c4018115006a11ac59a86d70daa1abc3368a7f153e03242304015994a004c00388d5000600240008123117a10fc0d7811519b6006c006800506ba01ac23588d30032005463480e10fc6031453b86d51282007464c88c90016142c0b680b68033000c0048001087e06bc136893d000e048c002835d009a012415081131286048406d8be50a7d0056001800904da00541ce810a802b000c0048001087e06bc08a8123002622f4235800711aa00340028943141a1f8c0518a77009e1b5419f8941003a2322006c0010006002400c8015087e336c006801a8033000400480030246070a00ac00300120004091818e802716d42dd80030012000413685c10126186449d8c0e8023000400480030c460a940c2810e801714dc07140078006002400081411906000c0048001000a0d74059862b1386242c0a08123040e2dba000c0030012004c00380230c5604544ea80011459001e0098003000e333464185d7000f0044317800b000a170408a80011112222c2a48007110a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268193 : (runProg 6 (evenMask 217) (s2268193,get4 s2268193 0) p2268193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h53 h58 h59 h64 h115 h122 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268193 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4041,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1181,(R (R Z2168 u105 105) u122 122),Z3199⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4111,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1451 u25 25) u61 61),Z2367,Z3517⟩,⟨(R u70 Z664 70),Z1624,Z2583,Z3866⟩,⟨Z905,Z1905,Z2847,Z3966⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4057 u115 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1307,Z2228,Z3302⟩,⟨⟨Z463,(R Z4127 u53 53),Z463,Z463⟩,Z1518,Z2388,Z3618⟩,⟨(R u71 Z730 71),Z1695,Z2654,Z3904⟩,⟨Z984,(R u70 Z1951 70),Z2897,Z3983⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4076,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1378,Z2253,Z3337⟩,⟨⟨Z526,Z4143,Z526,Z526⟩,Z1541,Z2431,Z3708⟩,⟨Z784,Z1741,(R Z2698 u115 115),(R Z3927 u115 115)⟩,⟨(R u6 Z1067 6),(R u71 Z2003 71),Z3052,(R Z4005 u53 53)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4095,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1407,(R (R Z2297 u41 41) u61 61),Z3425⟩,⟨⟨Z583,(R Z4160 u53 53),Z583,Z583⟩,Z1581,Z2475,Z3776⟩,⟨Z863,Z1823,Z2790,Z3949⟩,⟨(R u7 Z1130 7),Z2059,(R u125 (R u121 Z3143 121) 125),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4045,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1207,Z2205,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z431,Z4115,Z431,Z431⟩,Z1482,Z2372,Z3564⟩,⟨(R u70 Z676 70),Z1635,(R (R Z2591 u113 113) u122 122),Z3875⟩,⟨Z935,(R u6 Z1921 6),(R Z2857 u115 115),(R Z3970 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4062,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1320 u89 89) u122 122),Z2234,Z3307⟩,⟨⟨Z472,Z4131,Z472,Z472⟩,Z1523,Z2396,Z3635⟩,⟨Z746,Z1705,Z2660,Z3910⟩,⟨Z990,(R u7 Z1967 7),Z2906,Z3987⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4080,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1386,Z2258,Z3372⟩,⟨⟨Z551,(R Z4147 u115 115),Z551,Z551⟩,Z1549,Z2435,Z3715⟩,⟨(R u1 Z798 1),Z1746,Z2764,Z3932⟩,⟨(R u6 Z1077 6),Z2016,Z3098,Z4011⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4099,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1411,Z2330,Z3436⟩,⟨⟨Z599,Z4164,Z599,Z599⟩,Z1587,Z2484,Z3783⟩,⟨Z876,Z1831,Z2794,Z3954⟩,⟨(R u71 Z1146 71),Z2117,(R u125 (R u121 Z3150 121) 125),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4049,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1214,(R (R Z2220 u105 105) u123 123),(R Z3262 u123 123)⟩,⟨⟨Z443,Z4119,Z443,Z443⟩,Z1491,Z2378,Z3570⟩,⟨(R u7 Z704 7),Z1640,(R Z2617 u49 49),Z3879⟩,⟨Z951,(R u70 Z1938 70),Z2863,Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4066,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1370 u89 89) u123 123),Z2238,Z3314⟩,⟨⟨Z506,(R Z4135 u53 53),Z506,Z506⟩,Z1530,Z2414,Z3656⟩,⟨Z755,Z1718,Z2685,Z3916⟩,⟨Z1003,(R u7 Z1978 7),(R u59 (R u57 Z3000 57) 59),Z3995⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4085 u53 53),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1392,Z2264,Z3380⟩,⟨⟨Z557,Z4152,Z557,Z557⟩,Z1566,(R Z2459 u64 64),Z3756⟩,⟨(R (R Z840 u89 89) u113 113),Z1754,Z2768,Z3938⟩,⟨(R u70 Z1097 70),Z2025,(R (R Z3102 u122 122) u123 123),Z4016⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4103,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1416,Z2341,Z3467⟩,⟨(R Z628 u69 69),(R Z1612 u64 64),Z2541,Z3823⟩,⟨Z884,Z1847,Z2805,Z3958⟩,⟨(R u71 Z1156 71),(R (R Z2141 u41 41) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4053,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1292 u25 25) u58 58),Z2224,Z3297⟩,⟨⟨Z454,Z4123,Z454,Z454⟩,Z1497,Z2384,Z3614⟩,⟨(R u71 Z720 71),(R u65 Z1673 65),Z2650,Z3886⟩,⟨Z975,(R u70 Z1946 70),(R Z2884 u64 64),Z3978⟩⟩,⟨⟨⟨Z187,(R Z4071 u115 115),Z187,Z187⟩,(R (R Z1374 u89 89) u123 123),Z2243,Z3323⟩,⟨⟨Z516,Z4139,Z516,Z516⟩,Z1536,Z2425,Z3670⟩,⟨Z775,Z1730,Z2690,Z3922⟩,⟨(R Z1051 u69 69),(R u71 Z1994 71),(R u59 (R u57 Z3012 57) 59),Z4000⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4090,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1403,Z2269,Z3386⟩,⟨⟨Z568,(R Z4156 u115 115),Z568,Z568⟩,Z1571,Z2466,Z3761⟩,⟨Z854,(R Z1795 u115 115),Z2780,Z3945⟩,⟨Z1105,Z2045,(R u125 (R u121 Z3136 121) 125),Z4021⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z4107 u115 115),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1421,Z2346,Z3510⟩,⟨(R u6 Z642 6),Z1617,(R (R Z2565 u49 49) u58 58),Z3830⟩,⟨Z894,Z1852,Z2814,Z3962⟩,⟨Z1172,Z2161,(R (R Z3184 u58 58) u64 64),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4042 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1184,(R Z2169 u122 122),Z3200⟩,⟨⟨Z421,Z4112,Z421,Z421⟩,(R Z1452 u61 61),Z2368,Z3524⟩,⟨(R u70 Z670 70),Z1627,Z2586,Z3868⟩,⟨Z907,(R u6 Z1909 6),(R Z2853 u115 115),(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4058 u53 53),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1317 u89 89) u122 122),Z2229,Z3303⟩,⟨⟨Z466,Z4128,Z466,Z466⟩,Z1519,Z2389,Z3619⟩,⟨(R u71 Z732 71),Z1696,Z2655,Z3906⟩,⟨Z986,Z1952,Z2898,Z3984⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4077,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1380,Z2255,Z3339⟩,⟨⟨Z527,Z4144,Z527,Z527⟩,Z1543,Z2432,Z3710⟩,⟨Z786,Z1742,(R u125 Z2734 125),(R Z3928 u115 115)⟩,⟨(R u6 Z1069 6),(R u71 Z2004 71),Z3095,(R Z4006 u53 53)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4096 u115 115),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1408,(R (R Z2299 u41 41) u61 61),Z3427⟩,⟨⟨Z584,(R Z4161 u53 53),Z584,Z584⟩,Z1582,Z2477,Z3778⟩,⟨Z868,Z1824,Z2791,Z3950⟩,⟨(R u71 Z1139 71),Z2060,(R u125 (R u121 Z3144 121) 125),(R Z4026 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1210,Z2214,(R u125 Z3240 125)⟩,⟨⟨Z434,Z4116,Z434,Z434⟩,Z1485,Z2374,Z3566⟩,⟨(R u70 Z677 70),Z1636,(R (R Z2592 u113 113) u122 122),Z3876⟩,⟨(R Z947 u115 115),(R u6 Z1923 6),(R Z2858 u115 115),Z3971⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4063,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1321 u122 122),Z2235,Z3308⟩,⟨⟨Z474,Z4132,Z474,Z474⟩,Z1525,Z2398,Z3652⟩,⟨Z749,Z1707,Z2663,Z3912⟩,⟨Z998,(R u7 Z1968 7),Z2907,Z3989⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4081,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1387,Z2259,Z3373⟩,⟨⟨Z552,(R Z4148 u53 53),Z552,Z552⟩,Z1550,Z2450,Z3733⟩,⟨(R u65 Z821 65),Z1749,Z2765,Z3934⟩,⟨(R u70 Z1086 70),Z2017,(R (R Z3099 u122 122) u123 123),Z4013⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4100,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1413,Z2332,Z3437⟩,⟨⟨(R Z601 u5 5),Z4165,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1609 u64 64),Z2485,Z3784⟩,⟨Z878,Z1835,Z2796,Z3955⟩,⟨(R u71 Z1148 71),Z2132,(R u125 Z3155 125),Z4030⟩⟩⟩,⟨⟨⟨⟨Z35,Z4050,Z35,Z35⟩,Z1215,(R Z2221 u123 123),Z3291⟩,⟨⟨Z450,Z4120,Z450,Z450⟩,Z1493,Z2379,Z3589⟩,⟨(R u7 Z706 7),(R u1 Z1647 1),Z2647,Z3880⟩,⟨Z972,(R u70 Z1940 70),Z2869,Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4067,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1371 u89 89) u123 123),Z2239,Z3317⟩,⟨⟨Z507,Z4136,Z507,Z507⟩,Z1531,Z2415,Z3658⟩,⟨Z758,Z1722,Z2686,Z3918⟩,⟨(R (R Z1027 u5 5) u53 53),(R u71 Z1988 71),(R u59 (R u57 Z3001 57) 59),Z3997⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4086,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1393,Z2265,Z3382⟩,⟨⟨Z559,(R (R Z4153 u53 53) u115 115),Z559,Z559⟩,Z1567,(R Z2460 u64 64),Z3758⟩,⟨Z845,Z1774,Z2770,Z3941⟩,⟨(R u70 Z1100 70),Z2028,(R Z3103 u123 123),Z4017⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4104,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1417,Z2342,Z3472⟩,⟨Z633,(R Z1613 u64 64),Z2560,Z3827⟩,⟨Z886,Z1849,Z2811,Z3959⟩,⟨Z1158,(R (R Z2142 u41 41) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4054,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1293 u25 25) u58 58),Z2225,Z3298⟩,⟨⟨Z457,Z4124,Z457,Z457⟩,Z1508,Z2385,Z3615⟩,⟨(R u71 Z721 71),(R u65 Z1679 65),Z2651,Z3896⟩,⟨Z976,(R u70 Z1947 70),(R Z2885 u64 64),Z3979⟩⟩,⟨⟨⟨Z188,(R Z4072 u53 53),Z188,Z188⟩,Z1375,Z2250,Z3331⟩,⟨⟨Z519,Z4140,Z519,Z519⟩,Z1537,Z2427,Z3689⟩,⟨Z777,Z1731,Z2691,Z3924⟩,⟨(R Z1053 u69 69),(R u71 Z1997 71),(R u59 (R u57 Z3013 57) 59),Z4001⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4091,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1404,Z2271,Z3415⟩,⟨⟨Z577,(R Z4157 u115 115),Z577,Z577⟩,Z1573,Z2467,Z3762⟩,⟨Z856,(R Z1796 u115 115),Z2784,Z3946⟩,⟨Z1110,Z2049,(R u125 (R u121 Z3137 121) 125),Z4022⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z4108 u53 53),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1422,Z2361,Z3512⟩,⟨(R u6 Z647 6),Z1619,(R Z2567 u58 58),Z3832⟩,⟨Z896,(R (R Z1875 u5 5) u53 53),Z2815,Z3963⟩,⟨Z1174,(R (R Z2164 u105 105) u122 122),(R u125 Z3186 125),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4043 u53 53),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1198,Z2170,(R Z3210 u122 122)⟩,⟨⟨Z424,Z4113,Z424,Z424⟩,(R Z1475 u89 89),Z2369,Z3545⟩,⟨(R u70 Z673 70),Z1628,(R (R Z2588 u113 113) u122 122),Z3873⟩,⟨Z926,(R u6 Z1912 6),(R Z2854 u115 115),(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4059,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1318 u89 89) u122 122),Z2230,Z3304⟩,⟨⟨Z468,Z4129,Z468,Z468⟩,Z1520,Z2392,Z3620⟩,⟨Z739,Z1701,Z2657,Z3907⟩,⟨Z987,Z1958,Z2899,Z3985⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4078,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1381,Z2256,Z3341⟩,⟨⟨Z548,Z4145,Z548,Z548⟩,Z1544,Z2433,Z3712⟩,⟨Z787,Z1744,(R Z2749 u113 113),(R Z3929 u53 53)⟩,⟨(R u6 Z1073 6),Z2005,Z3096,Z4007⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4097 u53 53),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1409,(R Z2300 u61 61),Z3433⟩,⟨⟨Z590,Z4162,Z590,Z590⟩,Z1583,Z2482,Z3780⟩,⟨Z873,Z1825,Z2792,Z3952⟩,⟨(R u71 Z1142 71),Z2061,(R u125 (R u121 Z3148 121) 125),(R Z4027 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4047,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1212,(R (R Z2217 u105 105) u123 123),Z3247⟩,⟨⟨Z437,(R Z4117 u115 115),Z437,Z437⟩,Z1488,Z2376,Z3568⟩,⟨(R u70 Z679 70),Z1638,(R Z2593 u122 122),Z3877⟩,⟨(R Z948 u115 115),(R u6 Z1925 6),Z2859,Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4064,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1322,Z2236,Z3309⟩,⟨⟨Z481,Z4133,Z481,Z481⟩,Z1526,Z2409,Z3653⟩,⟨Z751,Z1710,Z2666,Z3914⟩,⟨Z1001,(R u7 Z1971 7),Z2909,Z3991⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4083,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1389,Z2261,Z3375⟩,⟨⟨Z553,Z4149,Z553,Z553⟩,Z1561,(R Z2456 u64 64),Z3735⟩,⟨(R u65 Z824 65),Z1751,Z2766,Z3936⟩,⟨(R u70 Z1089 70),Z2019,(R (R Z3100 u122 122) u123 123),Z4014⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4101,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1414,Z2333,Z3439⟩,⟨⟨(R Z602 u5 5),Z4166,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1610 u64 64),Z2486,Z3787⟩,⟨Z880,Z1836,Z2797,Z3956⟩,⟨(R u71 Z1153 71),(R (R Z2138 u41 41) u58 58),Z3158,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4051,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1269,(R (R Z2222 u105 105) u123 123),Z3295⟩,⟨⟨Z451,Z4121,Z451,Z451⟩,Z1494,Z2382,Z3591⟩,⟨Z709,(R u1 Z1653 1),Z2648,Z3881⟩,⟨Z973,(R u70 Z1941 70),(R Z2880 u64 64),Z3976⟩⟩,⟨⟨⟨Z161,Z4069,Z161,Z161⟩,(R (R Z1372 u89 89) u123 123),Z2241,Z3319⟩,⟨⟨Z510,Z4137,Z510,Z510⟩,Z1534,Z2416,Z3660⟩,⟨Z761,Z1724,Z2687,Z3919⟩,⟨Z1037,(R u71 Z1991 71),(R u59 (R u57 Z3010 57) 59),Z3998⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4087,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1395,Z2266,Z3384⟩,⟨⟨Z566,(R Z4154 u115 115),Z566,Z566⟩,Z1569,(R Z2461 u64 64),Z3759⟩,⟨Z847,Z1777,Z2771,Z3943⟩,⟨(R u70 Z1102 70),Z2033,(R Z3104 u122 122),Z4019⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4105,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1419,Z2343,Z3495⟩,⟨(R u6 Z638 6),Z1615,(R (R Z2562 u49 49) u58 58),Z3828⟩,⟨Z889,Z1850,Z2812,Z3960⟩,⟨Z1163,(R Z2143 u58 58),(R (R Z3182 u61 61) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4055,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1294 u25 25) u58 58),Z2226,Z3299⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,Z1512,Z2386,Z3616⟩,⟨(R u71 Z723 71),(R (R Z1687 u105 105) u113 113),Z2652,Z3901⟩,⟨Z977,(R u70 Z1949 70),Z2891,Z3980⟩⟩,⟨⟨⟨Z189,Z4073,Z189,Z189⟩,Z1376,Z2251,Z3333⟩,⟨⟨Z521,(R Z4141 u115 115),Z521,Z521⟩,Z1538,Z2429,Z3690⟩,⟨Z778,Z1733,Z2693,Z3925⟩,⟨(R Z1055 u69 69),(R u71 Z1999 71),(R u59 (R u57 Z3014 57) 59),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4092,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1405,Z2276,Z3417⟩,⟨⟨Z578,(R Z4158 u53 53),Z578,Z578⟩,Z1578,Z2469,Z3763⟩,⟨Z858,Z1799,Z2785,Z3947⟩,⟨(R u7 Z1120 7),Z2051,(R u125 (R u121 Z3138 121) 125),Z4023⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4109,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1428,Z2362,Z3514⟩,⟨(R u6 Z648 6),Z1620,Z2579,Z3854⟩,⟨Z898,Z1879,Z2840,Z3964⟩,⟨Z1176,(R (R Z2166 u105 105) u122 122),(R u125 Z3187 125),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1204,Z2203,Z3211⟩,⟨⟨Z425,Z4114,Z425,Z425⟩,Z1481,Z2371,Z3546⟩,⟨(R u70 Z674 70),Z1634,(R (R Z2589 u113 113) u122 122),Z3874⟩,⟨Z929,(R u6 Z1918 6),(R Z2855 u115 115),(R Z3969 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4061,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1319 u89 89) u122 122),Z2232,Z3305⟩,⟨⟨Z469,Z4130,Z469,Z469⟩,Z1522,Z2394,Z3632⟩,⟨Z745,Z1704,Z2659,Z3908⟩,⟨Z988,(R u7 Z1962 7),Z2904,Z3986⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4079,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1383,Z2257,Z3353⟩,⟨⟨Z550,Z4146,Z550,Z550⟩,Z1547,Z2434,Z3713⟩,⟨Z789,Z1745,Z2753,(R Z3930 u53 53)⟩,⟨(R u6 Z1074 6),Z2011,Z3097,Z4009⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4098,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1410,Z2329,Z3434⟩,⟨⟨Z596,Z4163,Z596,Z596⟩,Z1584,Z2483,Z3782⟩,⟨Z875,Z1828,Z2793,Z3953⟩,⟨(R u71 Z1144 71),Z2062,(R u125 (R u121 Z3149 121) 125),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4048,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1213,(R (R Z2219 u105 105) u123 123),(R u125 Z3253 125)⟩,⟨⟨Z440,(R Z4118 u53 53),Z440,Z440⟩,Z1490,Z2377,Z3569⟩,⟨(R u7 Z694 7),Z1639,Z2613,Z3878⟩,⟨(R Z950 u115 115),(R u70 Z1935 70),Z2862,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4065,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1356,Z2237,Z3310⟩,⟨⟨Z500,(R Z4134 u115 115),Z500,Z500⟩,Z1529,Z2413,Z3654⟩,⟨Z752,Z1716,Z2684,Z3915⟩,⟨Z1002,(R u7 Z1976 7),Z2911,Z3993⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4084 u115 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1390,Z2263,Z3378⟩,⟨⟨Z556,Z4151,Z556,Z556⟩,Z1565,(R Z2458 u64 64),Z3737⟩,⟨(R u65 Z830 65),Z1752,Z2767,Z3937⟩,⟨(R u70 Z1095 70),Z2022,(R (R Z3101 u122 122) u123 123),Z4015⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4102,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1415,Z2335,Z3441⟩,⟨⟨Z607,Z4167,Z607,Z607⟩,(R Z1611 u64 64),Z2487,Z3816⟩,⟨Z882,Z1841,Z2803,Z3957⟩,⟨(R u71 Z1155 71),(R (R Z2140 u41 41) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4052,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1291 u25 25) u58 58),Z2223,Z3296⟩,⟨⟨Z453,Z4122,Z453,Z453⟩,Z1496,Z2383,Z3613⟩,⟨(R u71 Z717 71),(R u65 Z1670 65),Z2649,Z3885⟩,⟨Z974,(R u70 Z1944 70),(R Z2881 u64 64),Z3977⟩⟩,⟨⟨⟨Z162,Z4070,Z162,Z162⟩,(R Z1373 u123 123),Z2242,Z3320⟩,⟨⟨Z513,Z4138,Z513,Z513⟩,Z1535,Z2418,Z3661⟩,⟨Z768,Z1727,Z2688,Z3920⟩,⟨Z1043,(R u71 Z1993 71),(R u59 (R u57 Z3011 57) 59),Z3999⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4089,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1402,Z2268,Z3385⟩,⟨⟨Z567,(R Z4155 u115 115),Z567,Z567⟩,Z1570,Z2464,Z3760⟩,⟨Z849,Z1783,(R Z2776 u53 53),Z3944⟩,⟨(R u70 Z1103 70),Z2042,(R u125 (R u121 Z3132 121) 125),Z4020⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4106,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1420,Z2345,Z3509⟩,⟨(R u6 Z641 6),Z1616,(R (R Z2563 u49 49) u58 58),Z3829⟩,⟨Z892,Z1851,Z2813,Z3961⟩,⟨Z1168,Z2154,(R (R Z3183 u58 58) u61 61),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4056,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1295 u58 58),Z2227,Z3301⟩,⟨⟨Z460,(R Z4126 u115 115),Z460,Z460⟩,Z1513,Z2387,Z3617⟩,⟨(R u71 Z729 71),Z1693,Z2653,Z3903⟩,⟨Z981,(R u70 Z1950 70),Z2892,Z3981⟩⟩,⟨⟨⟨Z190,Z4075,Z190,Z190⟩,Z1377,Z2252,Z3335⟩,⟨⟨Z522,(R Z4142 u53 53),Z522,Z522⟩,Z1539,Z2430,Z3707⟩,⟨Z781,Z1736,(R Z2696 u115 115),Z3926⟩,⟨(R u6 Z1063 6),(R u71 Z2002 71),(R u59 (R u57 Z3015 57) 59),(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4093,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1406,Z2280,Z3424⟩,⟨⟨Z579,(R Z4159 u53 53),Z579,Z579⟩,Z1579,Z2474,Z3764⟩,⟨Z860,Z1820,Z2786,Z3948⟩,⟨(R u7 Z1127 7),Z2054,(R u125 (R u121 Z3142 121) 125),Z4024⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4110,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1450 u25 25) u61 61),Z2366,Z3515⟩,⟨(R u6 Z653 6),Z1623,Z2580,Z3861⟩,⟨Z902,Z1890,Z2841,Z3965⟩,⟨Z1178,(R (R Z2167 u105 105) u122 122),(R u125 Z3193 125),Z4040⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268193 ok2268193)
