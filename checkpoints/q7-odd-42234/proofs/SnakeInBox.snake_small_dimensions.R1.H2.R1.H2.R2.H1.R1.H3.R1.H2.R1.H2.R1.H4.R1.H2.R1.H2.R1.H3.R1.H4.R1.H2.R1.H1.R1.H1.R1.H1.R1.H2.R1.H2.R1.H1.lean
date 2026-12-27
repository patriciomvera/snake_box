import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2476683 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144046262788145326) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 3375457) (lf 12013854883) (lf 12013854883)) (lf 1414164371881812010) (lf 121510330785941)) (node (node (lf 1695919) (lf 2072701) (lf 1695919) (lf 1695919)) (node (lf 97318121824393) (lf 12482723845) (lf 97318121824393) (lf 97318121824393)) (lf 69823216705591) (lf 51133398294557)) (node (node (lf 819742003801809030) (lf 3195139) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11745452199) (lf 12886089792) (lf 11745452199) (lf 11745452199)) (lf 1613893) (lf 123710025212121)) (node (node (lf 6241361941) (lf 3424553) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091751) (lf 125356540198966) (lf 105015777091751) (lf 105015777091751)) (lf 7315529805) (lf 1621361844068098088))) (node (node (node (lf 172037) (lf 141303419363561) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 3441003) (lf 99517145063587) (lf 99517145063587)) (lf 35738222026797) (lf 66526426882133)) (node (node (lf 10403094675) (lf 1153060609606779068) (lf 10403094675) (lf 10403094675)) (node (lf 3959791659) (lf 16643981317) (lf 3959791659) (lf 3959791659)) (lf 140200551866527) (lf 121510733455517)) (node (node (lf 119307280507029) (lf 3178765) (lf 119307280507029) (lf 119307280507029)) (node (lf 97318524526761) (lf 16912621692) (lf 97318524526761) (lf 97318524526761)) (lf 8412670172895966150788) (lf 9445746397716005191840)) (node (node (lf 2080595991) (lf 3424565) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558569) (lf 12885606464) (lf 35737953558569) (lf 35737953558569)) (lf 5436465227) (lf 16712081641))) (node (node (node (lf 9739988966106397196292) (lf 2056403) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928731713944436742) (lf 3473785) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 106115557187765) (lf 15101272217)) (node (node (lf 46732801155093) (lf 140203773386943) (lf 46732801155093) (lf 46732801155093)) (node (lf 3020251173) (lf 12483354682) (lf 3020251173) (lf 3020251173)) (lf 11806208974138999439392) (lf 1826911)) (node (node (lf 7969822190145161560200) (lf 3277077) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12148170915) (lf 139648178307096) (lf 12148170915) (lf 12148170915)) (lf 14564335813) (lf 130307766132963)) (node (node (lf 14966841503) (lf 3506497) (lf 14966841503) (lf 14966841503)) (node (lf 94300641436780481776877592) (lf 14630469718) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 8781650092566125297862) (lf 8389501005))) (node (node (node (lf 1417373) (lf 141303956185273) (lf 1417373) (lf 1417373)) (node (lf 57727112241161) (lf 3506559) (lf 57727112241161) (lf 57727112241161)) (lf 7084401006900703232156) (lf 138003542139035)) (node (node (lf 7822230220957683957892) (lf 141304224751857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906218149) (lf 16644104312) (lf 15906218149) (lf 15906218149)) (lf 9445602264933595545760) (lf 140202833862815)) (node (node (lf 120407194820755) (lf 3490077) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996995733) (lf 105565196386356) (lf 103915996995733) (lf 103915996995733)) (lf 50033081278531) (lf 16040927399)) (node (node (lf 106113677893785) (lf 3375445) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614280873) (lf 138553498501216) (lf 136901614280873) (lf 136901614280873)) (lf 14295916739) (lf 1135039063399170220)))) (node (node (node (node (lf 1204357) (lf 62129722695761) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 3490145) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399648923) (lf 121510330671253)) (node (node (lf 270353) (lf 1711436585126035516) (lf 270353) (lf 270353)) (node (lf 128104984289445) (lf 14227767301) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405487) (lf 68725987057749)) (node (node (lf 31338296188951) (lf 3285391) (lf 31338296188951) (lf 31338296188951)) (node (lf 16040452263) (lf 1187926) (lf 16040452263) (lf 16040452263)) (lf 55531042086981) (lf 141302345490649)) (node (node (lf 12684861595) (lf 3162411) (lf 12684861595) (lf 12684861595)) (node (lf 100617327796375) (lf 139650191573046) (lf 100617327796375) (lf 100617327796375)) (lf 14027432139) (lf 15638241449))) (node (node (node (lf 1220741) (lf 141303419347177) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 3375473) (lf 125906229436579) (lf 125906229436579)) (lf 33539064504349) (lf 66526426882073)) (node (node (lf 12013723795) (lf 8523735135) (lf 12013723795) (lf 12013723795)) (node (lf 3959775267) (lf 17046683653) (lf 3959775267) (lf 3959775267)) (lf 9371810785588751548590) (lf 139103322218709)) (node (node (lf 119309428007063) (lf 3293453) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849705) (lf 98966247473176) (lf 132503030849705) (lf 132503030849705)) (lf 1630403) (lf 1876195)) (node (node (lf 6375596055) (lf 3178809) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136297) (lf 131954281152576) (lf 66524279136297) (lf 66524279136297)) (lf 7449731147) (lf 7449976907))) (node (node (node (lf 237585) (lf 1728691) (lf 237585) (lf 237585)) (node (lf 11342766243) (lf 3219847) (lf 11342766243) (lf 11342766243)) (lf 103916399665325) (lf 1794139)) (node (node (lf 86321931657363) (lf 1153061708313116862) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009381) (lf 14228185172) (lf 4094009381) (lf 4094009381)) (lf 106115691389105) (lf 53332690034719)) (node (node (lf 32437673615379) (lf 3277079) (lf 32437673615379) (lf 32437673615379)) (node (lf 12282388627) (lf 105564391079976) (lf 12282388627) (lf 12282388627)) (lf 14564237449) (lf 130307766132901)) (node (node (lf 53328528793625) (lf 3195205) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107974297) (lf 16643981398) (lf 101717107974297) (lf 101717107974297)) (lf 12396644407632502292496) (lf 68727060930605))) (node (node (node (lf 253969) (lf 140754200363192) (lf 253969) (lf 253969)) (node (lf 57727649128457) (lf 1106053) (lf 57727649128457) (lf 57727649128457)) (lf 9298010295745849426076) (lf 8191345281055680184474)) (node (node (lf 47830836387863) (lf 141304224686273) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719403) (lf 17046757502) (lf 3288719403) (lf 3288719403)) (lf 1597507) (lf 1144037465621381278)) (node (node (lf 981871590655615122) (lf 3211553) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (lf 120410416455883) (lf 15235342503)) (node (node (lf 8264866511433774596240) (lf 3490133) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136902151184537) (lf 138553766936676) (lf 136902151184537) (lf 136902151184537)) (lf 981901281160872082) (lf 8523751535)))) (node (node (node (node (lf 1335431) (lf 111225344864161882050265136) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 3391845) (lf 55528088969251) (lf 55528088969251)) (lf 7010609527555859234970) (lf 972894631594852500)) (node (node (lf 1319057) (lf 139105067180253) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 14630469637) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691372703) (lf 68725718556701)) (node (node (lf 48930482233353) (lf 3449251) (lf 48930482233353) (lf 48930482233353)) (node (lf 35737416622121) (lf 15033573472) (lf 35737416622121) (lf 35737416622121)) (lf 14295802051) (lf 123709890961617)) (node (node (lf 14832378013) (lf 3391789) (lf 14832378013) (lf 14832378013)) (node (lf 828762948696850582) (lf 119859250413626) (lf 828762948696850582) (lf 828762948696850582)) (lf 14027432133) (lf 2040041))) (node (node (node (lf 188423) (lf 132506789224625) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 3482023) (lf 125906229502117) (lf 125906229502117)) (lf 35738221977645) (lf 66526963769369)) (node (node (lf 7748434236364146507923) (lf 141304358985951) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102815948431523) (lf 10200743943) (lf 102815948431523) (lf 102815948431523)) (lf 9371806279240076607646) (lf 139103053717709)) (node (node (lf 119307280490633) (lf 3244303) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607913) (lf 116558433779736) (lf 132504104607913) (lf 132504104607913)) (lf 14564253893) (lf 1859747)) (node (node (lf 10805829783) (lf 3522875) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023605) (lf 14227783764) (lf 66524816023605) (lf 66524816023605)) (lf 14966989007) (lf 199018852991018))) (node (node (node (lf 368645) (lf 991287) (lf 368645) (lf 368645)) (node (lf 100617059360931) (lf 3441021) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021021) (lf 1558297154291458074)) (node (node (lf 117108525670547) (lf 141304359002337) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686315) (lf 14630838362) (lf 11879686315) (lf 11879686315)) (lf 141300197744801) (lf 69825498701855)) (node (node (lf 10404368998033204142098) (lf 3473689) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 123156577386536) (lf 1482805) (lf 1482805)) (lf 972891882010476680) (lf 1062977070778040484)) (node (node (lf 53330676293661) (lf 3162443) (lf 53330676293661) (lf 53330676293661)) (node (lf 136902151184567) (lf 125358956118106) (lf 136902151184567) (lf 136902151184567)) (lf 16174948559) (lf 132507057823917))) (node (node (node (lf 1302673) (lf 1153058409375531192) (lf 1302673) (lf 1302673)) (node (lf 89464347826474012186542088) (lf 10200743941) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356244527) (lf 9224371956382669815962)) (node (node (lf 84023517546404981246148614) (lf 141303956119745) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3154468903) (lf 11275477032) (lf 3154468903) (lf 3154468903)) (lf 14161584323) (lf 53332690018337)) (node (node (lf 2214830107) (lf 3506467) (lf 2214830107) (lf 2214830107)) (node (lf 846776247694688404) (lf 138550545711156) (lf 846776247694688404) (lf 846776247694688404)) (lf 119860593524939) (lf 127558517047462)) (node (node (lf 2617548835) (lf 3424599) (lf 2617548835) (lf 2617548835)) (node (lf 9150449853405433594008) (lf 139654083887216) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1531274456747122708) (lf 8523735087)))) (node (node (node (node (lf 1597603) (lf 132507192107241) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 3539301) (lf 55528357437477) (lf 55528357437477)) (lf 9224218816401005428890) (lf 6376054807)) (node (node (lf 1543675923) (lf 141304224522429) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 15301640197) (lf 1400875) (lf 1400875)) (lf 105015911309487) (lf 139103322218715)) (node (node (lf 84628054252200188107210760) (lf 3383707) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62125695672361) (lf 16107315312) (lf 62125695672361) (lf 62125695672361)) (lf 14295867589) (lf 141302345441441)) (node (node (lf 8117414157133615939732) (lf 3178801) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558581) (lf 136351925076026) (lf 35737953558581) (lf 35737953558581)) (lf 15906480325) (lf 16175145189))) (node (node (node (lf 1237127) (lf 9445818464107209818288) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 3375481) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723839311901) (lf 16711885013)) (node (node (lf 46731190509587) (lf 141304358756543) (lf 46731190509587) (lf 46731190509587)) (node (lf 102266125508770) (lf 12080021511) (lf 102266125508770) (lf 102266125508770)) (lf 11806208975238779568176) (lf 9298167940976811344028)) (node (node (lf 7969714099905612644488) (lf 3424531) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497287824) (lf 125354526933016) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14027382921) (lf 1603340847951945764)) (node (node (lf 12819095707) (lf 3375425) (lf 12819095707) (lf 12819095707)) (node (lf 35737953443865) (lf 131955623329876) (lf 35737953443865) (lf 35737953443865)) (lf 16040714443) (lf 7584194605))) (node (node (node (lf 1679505) (lf 2039929) (lf 1679505) (lf 1679505)) (node (lf 6715398561535624495238) (lf 3359103) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139101174472877) (lf 138003676373211)) (node (node (lf 117110136316053) (lf 141304358969537) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686309) (lf 15301927012) (lf 11879686309) (lf 11879686309)) (lf 106115557105825) (lf 123710025195727)) (node (node (lf 102814874558611) (lf 3195163) (lf 102814874558611) (lf 102814874558611)) (node (lf 1387141674337476628) (lf 138549740404776) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 1044953874766004360) (lf 16040927459)) (node (node (lf 106113677910173) (lf 3440973) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288703145) (lf 139652607492186) (lf 106115288703145) (lf 106115288703145)) (lf 132506252353741) (lf 139104127590573))) (node (node (node (lf 1433735) (lf 17114816731) (lf 1433735) (lf 1433735)) (node (lf 101716168335525) (lf 12080021509) (lf 101716168335525) (lf 101716168335525)) (lf 35738356211743) (lf 68725987057755)) (node (node (lf 100615985504407) (lf 9482770504547611443392) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702699) (lf 12215001142) (lf 11879702699) (lf 11879702699)) (lf 15235342531) (lf 12986944728738600517664)) (node (node (lf 2214830101) (lf 3260711) (lf 2214830101) (lf 2214830101)) (node (lf 3825655831) (lf 116560447045686) (lf 3825655831) (lf 3825655831)) (lf 5436448843) (lf 66528037642341)) (node (node (lf 11476967587) (lf 3440987) (lf 11476967587) (lf 11476967587)) (lf 34638710399019) (lf 121510599237843) (lf 140203907735759))))) (node (node (node (node (node (lf 286725) (lf 1974385) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 3408225) (lf 15235080355) (lf 15235080355)) (lf 1414164371881811994) (lf 117112149942421)) (node (node (lf 927837191354318982) (lf 208915598770268) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289447) (lf 12483338298) (lf 128104984289447) (lf 128104984289447)) (lf 96114251527134608588390430) (lf 68725718605901)) (node (node (lf 819742003734659206) (lf 3219847) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819226795) (lf 14227767313) (lf 12819226795) (lf 12819226795)) (lf 46734412128323) (lf 141302345490653)) (node (node (lf 85837127663781805736280084) (lf 3457321) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015777091735) (lf 131953610063926) (lf 105015777091735) (lf 105015777091735)) (lf 6241755205) (lf 16175145189))) (node (node (node (lf 303109) (lf 132507192074449) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 3457387) (lf 125905424130211) (lf 125905424130211)) (lf 35738222026781) (lf 48934106603545)) (node (node (lf 12013707411) (lf 1139548160517701820) (lf 12013707411) (lf 12013707411)) (node (lf 32438747488291) (lf 16644087928) (lf 32438747488291) (lf 32438747488291)) (lf 140200551833775) (lf 139103053766861)) (node (node (lf 101715631349911) (lf 3195149) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783085) (lf 17046683665) (lf 106114751783085) (lf 106114751783085)) (lf 1630279) (lf 9445746397716005126304)) (node (node (lf 4228112411) (lf 3473717) (lf 4228112411) (lf 4228112411)) (node (lf 35737953558553) (lf 119859653066816) (lf 35737953558553) (lf 35737953558553)) (lf 6376005711) (lf 136905372803241))) (node (node (node (lf 9740061023700435124228) (lf 2056371) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10846928735012479320070) (lf 3506553) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 106115557187757) (lf 136904298930329)) (node (node (lf 46732801187861) (lf 1153061709118554334) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234859) (lf 12885426183) (lf 7315234859) (lf 7315234859)) (lf 106115691421881) (lf 53332690034775)) (node (node (lf 1269787) (lf 3162391) (lf 1269787) (lf 1269787)) (node (lf 12148170899) (lf 98967321215016) (lf 12148170899) (lf 12148170899)) (lf 15638077637) (lf 128108474425541)) (node (node (lf 8191210140627843104918) (lf 3522881) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94300641405253634983526424) (lf 15033172054) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1712209) (lf 8389500973))) (node (node (node (lf 1679517) (lf 141303956054201) (lf 1679517) (lf 1679517)) (node (lf 31339370061861) (lf 3539327) (lf 31339370061861) (lf 31339370061861)) (lf 9298023808194401697964) (lf 122610245066907)) (node (node (lf 7822230220957885309060) (lf 141304224751841) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906349229) (lf 16912449543) (lf 15906349229) (lf 15906349229)) (lf 9445602264933595480224) (lf 140202699612367)) (node (node (lf 120409073901723) (lf 3359007) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447589) (lf 116560312827956) (lf 103916265447589) (lf 103916265447589)) (lf 6107553867) (lf 15637995687)) (node (node (lf 123708011454621) (lf 3391829) (lf 123708011454621) (lf 123708011454621)) (node (lf 136901614280857) (lf 139653010145376) (lf 136901614280857) (lf 136901614280857)) (lf 14295916691) (lf 1135037413527748780)))) (node (node (node (node (lf 1335429) (lf 62129454063665) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3514795) (lf 1351717) (lf 1351717)) (lf 103916399583387) (lf 990910679573217476)) (node (node (lf 401425) (lf 1711436585126035516) (lf 401425) (lf 401425)) (node (lf 101716168319113) (lf 14228168788) (lf 101716168319113) (lf 101716168319113)) (lf 106115691405471) (lf 53332555767837)) (node (node (lf 48930482233367) (lf 3326211) (lf 48930482233367) (lf 48930482233367)) (node (lf 16040583343) (lf 14630469649) (lf 16040583343) (lf 16040583343)) (lf 11953868503918561476612) (lf 123710025179297)) (node (node (lf 14832345243) (lf 3195179) (lf 14832345243) (lf 14832345243)) (node (lf 105015642742935) (lf 105565599039546) (lf 105015642742935) (lf 105015642742935)) (lf 13758980293) (lf 16712081641))) (node (node (node (lf 1351813) (lf 141303419347153) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 3408241) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860085) (lf 66526963769429)) (node (node (lf 14161207443) (lf 8523604031) (lf 14161207443) (lf 14161207443)) (node (lf 10994520702001000833058) (lf 17046741118) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751548574) (lf 123709890928797)) (node (node (lf 88520954912905) (lf 3326221) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607919) (lf 100065759117336) (lf 132504104607919) (lf 132504104607919)) (lf 1695943) (lf 15369789635)) (node (node (lf 6375858207) (lf 3359035) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136281) (lf 136352327729216) (lf 66524279136281) (lf 66524279136281)) (lf 7449862223) (lf 199018987487306))) (node (node (node (lf 368657) (lf 137454121795762) (lf 368657) (lf 368657)) (node (lf 100617059377319) (lf 3375485) (lf 100617059377319) (lf 100617059377319)) (lf 103916399665309) (lf 52233044189259)) (node (node (lf 99516071190675) (lf 1148555359906676926) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234853) (lf 704519) (lf 7315234853) (lf 7315234853)) (lf 106115691389089) (lf 69825498701911)) (node (node (lf 50031738740763) (lf 3375385) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 116559507521576) (lf 12550824099) (lf 12550824099)) (lf 15637979273) (lf 128108474179749)) (node (node (lf 53330676293663) (lf 3342661) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614297269) (lf 16912449622) (lf 136901614297269) (lf 136901614297269)) (lf 12396716465226540220432) (lf 68726792429613))) (node (node (node (lf 385041) (lf 140754200232120) (lf 385041) (lf 385041)) (node (lf 89462576903014139050622984) (lf 139269) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298023808193998979228) (lf 9224371956933029675162)) (node (node (lf 47832447000599) (lf 141304224555201) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719399) (lf 10200743953) (lf 3288719399) (lf 3288719399)) (lf 5033730115) (lf 1144036915530023070)) (node (node (lf 981886983952629915) (lf 3277089) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163571364) (lf 125356405981236) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410282221763) (lf 16040648871)) (node (node (lf 8265006124671624773776) (lf 3539285) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 136901614182553) (lf 139653278580836) (lf 136901614182553) (lf 136901614182553)) (lf 1744981) (lf 7584211023)))) (node (node (node (node (lf 1597575) (lf 13577312605488510795824) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 3424613) (lf 29140078338083) (lf 29140078338083)) (lf 9224227824150620029098) (lf 990909030104334484)) (node (node (lf 1450129) (lf 139105067180221) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 14630821978) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117047) (lf 105180088500219139439820828)) (node (node (lf 84628054144109948558278664) (lf 3482023) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 62125695688745) (lf 15301640209) (lf 62125695688745) (lf 62125695688745)) (lf 15369543875) (lf 141302345474265)) (node (node (lf 12684861589) (lf 3440941) (lf 12684861589) (lf 12684861589)) (node (lf 855785096552431766) (lf 123157785346106) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832771277) (lf 16712016041))) (node (node (node (lf 319495) (lf 9445818464107210014928) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 3506545) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738221977629) (lf 15101272277)) (node (node (lf 1220629) (lf 141304358985919) (lf 1220629) (lf 1220629)) (node (lf 102816082649251) (lf 10201653272) (lf 102816082649251) (lf 102816082649251)) (lf 1581121) (lf 139103053717661)) (node (node (lf 119309428007061) (lf 3260687) (lf 119309428007061) (lf 119309428007061)) (node (lf 7084346957107568115856) (lf 10201251864) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15637995717) (lf 1876069)) (node (node (lf 12819112095) (lf 3277117) (lf 12819112095) (lf 12819112095)) (node (lf 31339638497305) (lf 119860995244116) (lf 31339638497305) (lf 31339638497305)) (lf 16040730831) (lf 1941613))) (node (node (node (lf 9887797121271134814212) (lf 1040471) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11745419427) (lf 3473789) (lf 11745419427) (lf 11745419427)) (lf 106115557138605) (lf 1558296054712582170)) (node (node (lf 117110136283283) (lf 141304359002305) (lf 117110136283283) (lf 117110136283283)) (node (lf 11611234469) (lf 15033171975) (lf 11611234469) (lf 11611234469)) (lf 106115557171377) (lf 52232909938767)) (node (node (lf 87421711769747) (lf 3490073) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339638464533) (lf 125355600674856) (lf 31339638464533) (lf 31339638464533)) (lf 1044949476048404616) (lf 1044961022799544484)) (node (node (lf 53330676293657) (lf 3195211) (lf 53330676293657) (lf 53330676293657)) (node (lf 101717107875993) (lf 131956025983066) (lf 101717107875993) (lf 101717107875993)) (lf 132506252353743) (lf 139104396091597))) (node (node (node (lf 1433745) (lf 17114833147) (lf 1433745) (lf 1433745)) (node (lf 89464347826477860678582280) (lf 10201636888) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356244511) (lf 1810525)) (node (node (lf 84023517546408279781031942) (lf 141303419248833) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243495) (lf 12080021521) (lf 4228243495) (lf 4228243495)) (lf 15235326147) (lf 53332689952801)) (node (node (lf 1946378261) (lf 3227941) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163456660) (lf 139650057355316) (lf 846777897163456660) (lf 846777897163456660)) (lf 119860459299010) (lf 130857454583974)) (node (node (lf 2885984291) (lf 3539287) (lf 2885984291) (lf 2885984291)) (node (lf 9150449853405433495704) (lf 138555109113976) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1531272257522401300) (lf 17114734831)))) (node (node (node (node (lf 873787397950718084) (lf 141303419363565) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 3178857) (lf 55528894308389) (lf 55528894308389)) (lf 9224227823600260169882) (lf 12617996333166656798742)) (node (node (lf 1812111379) (lf 139104127525053) (lf 1812111379) (lf 1812111379)) (node (lf 3154485291) (lf 15301910628) (lf 3154485291) (lf 3154485291)) (lf 105015911309471) (lf 123709890977949)) (node (node (lf 84628054252200188107194376) (lf 3178761) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62126769446957) (lf 16643981329) (lf 62126769446957) (lf 62126769446957)) (lf 15369609413) (lf 141302345375905)) (node (node (lf 1302559) (lf 3211569) (lf 1302559) (lf 1302559)) (node (lf 31339772813353) (lf 138550948364346) (lf 31339772813353) (lf 31339772813353)) (lf 15906611405) (lf 16712016101))) (node (node (node (lf 1368199) (lf 9445818464106941382832) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 3408249) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68723570810925) (lf 14564368537)) (node (node (lf 46732801122323) (lf 140204578824415) (lf 46732801122323) (lf 46732801122323)) (node (lf 102266259726498) (lf 12080701492) (lf 102266259726498) (lf 102266259726498)) (lf 11806208975238779568160) (lf 9298167940976811278492)) (node (node (lf 7969822190145161576596) (lf 3522835) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827363070096) (lf 131951596797976) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15638143175) (lf 1603338648727093284)) (node (node (lf 14966579355) (lf 3408193) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023593) (lf 136353669906516) (lf 66524816023593) (lf 66524816023593)) (lf 14966972615) (lf 8389501029))) (node (node (node (lf 1286277) (lf 8121032793) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 3383707) (lf 1384489) (lf 1384489)) (lf 139101174472861) (lf 122610379350171)) (node (node (lf 117110136348821) (lf 141304358904033) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685025453) (lf 16107044871) (lf 12685025453) (lf 12685025453)) (lf 106115288670369) (lf 140202833862875)) (node (node (lf 120407060603027) (lf 3244315) (lf 120407060603027) (lf 120407060603027)) (node (lf 1387139475112755220) (lf 139649252048936) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1663051) (lf 15638225095)) (node (node (lf 106113677910169) (lf 3178833) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288703129) (lf 125359358771296) (lf 106115288703129) (lf 106115288703129)) (lf 16175079633) (lf 1135039063399366860))) (node (node (node (lf 1695879) (lf 17114816699) (lf 1695879) (lf 1695879)) (node (lf 92919941079177) (lf 12080685108) (lf 92919941079177) (lf 92919941079177)) (lf 69823350956087) (lf 53332555816989)) (node (node (lf 100615985488019) (lf 9482761497348356702400) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702695) (lf 12482723857) (lf 11879702695) (lf 11879702695)) (lf 14161633475) (lf 12986944728738600452128)) (node (node (lf 4093911069) (lf 3309863) (lf 4093911069) (lf 4093911069)) (node (lf 34638307581975) (lf 12214517814) (lf 34638307581975) (lf 34638307581975)) (lf 5167996997) (lf 62129454227497)) (node (node (lf 12013838499) (lf 3490139) (lf 12013838499) (lf 12013838499)) (lf 34638710399003) (lf 119311307530437) (lf 140203907735727))))) (node (node (node (node (node (lf 548899) (lf 62129856913489) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 3440993) (lf 12013887651) (lf 12013887651)) (lf 1414163272302936090) (lf 121510599237829)) (node (node (lf 1187857) (lf 208915598770236) (lf 1187857) (lf 1187857)) (node (lf 101716168335497) (lf 12885426181) (lf 101716168335497) (lf 101716168335497)) (lf 96114251522628260181950494) (lf 68725718605853)) (node (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 14228267092) (lf 16040452267) (lf 16040452267)) (lf 55530505150531) (lf 123710025212065)) (node (node (lf 10805813403) (lf 3506473) (lf 10805813403) (lf 10805813403)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (lf 7315628109) (lf 16712016101))) (node (node (node (lf 565253) (lf 132507192074417) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 3506539) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311931) (lf 66526963769431)) (node (node (lf 14161191059) (lf 1153060608667254972) (lf 14161191059) (lf 14161191059)) (node (lf 3154468899) (lf 16912449541) (lf 3154468899) (lf 3154468899)) (lf 140200551833759) (lf 139103053766813)) (node (node (lf 119307817394327) (lf 3244301) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849709) (lf 17046839422) (lf 132503030849709) (lf 132503030849709)) (lf 1468216364241534982) (lf 9445746397715736690848)) (node (node (lf 6375596059) (lf 3506485) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023607) (lf 123158187999296) (lf 66524816023607) (lf 66524816023607)) (lf 7449747535) (lf 16175145129))) (node (node (node (lf 11342651529) (lf 1859795) (lf 11342651529) (lf 11342651529)) (node (lf 96218610196643) (lf 3539321) (lf 96218610196643) (lf 96218610196643)) (lf 106115557187741) (lf 16711884953)) (node (node (lf 83417800140907063963435012) (lf 1153061709118554302) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703013) (lf 12886007872) (lf 3288703013) (lf 3288703013)) (lf 106115691421857) (lf 53332690034767)) (node (node (lf 32437539397651) (lf 3211543) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550856883) (lf 100066832859176) (lf 12550856883) (lf 12550856883)) (lf 14027366537) (lf 130307497681061)) (node (node (lf 1318945) (lf 3547567) (lf 1318945) (lf 1318945)) (node (lf 106115288719541) (lf 15301640278) (lf 106115288719541) (lf 106115288719541)) (lf 62128917192783) (lf 68727060930661))) (node (node (node (lf 1679533) (lf 136904835801273) (lf 1679533) (lf 1679533)) (node (lf 26940786647049) (lf 57349) (lf 26940786647049) (lf 26940786647049)) (lf 9298023808194401697948) (lf 122610245001371)) (node (node (lf 1237015) (lf 141304224751809) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 16912539772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602264933327044768) (lf 140202699612319)) (node (node (lf 120409073868947) (lf 3408159) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447573) (lf 12080300084) (lf 103916265447573) (lf 103916265447573)) (lf 6107521091) (lf 16040878279)) (node (node (lf 123708011454617) (lf 3424597) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288604825) (lf 131956697071716) (lf 106115288604825) (lf 106115288604825)) (lf 14698569923) (lf 9298240007367613317292)))) (node (node (node (node (lf 1597573) (lf 13577312605488510992464) (lf 1597573) (lf 1597573)) (node (lf 24741763391523) (lf 3539297) (lf 24741763391523) (lf 24741763391523)) (lf 105015911276699) (lf 8117540287063797563540)) (node (node (lf 663569) (lf 1711436585126035516) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 704517) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117051) (lf 68725987057741)) (node (node (lf 18143619751945) (lf 3350935) (lf 18143619751945) (lf 18143619751945)) (node (lf 8781505959783715651750) (lf 14630920282) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 11953940561512599404548) (lf 141302345490641)) (node (node (lf 10805813397) (lf 3260715) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552530086) (lf 116560715481146) (lf 855785096552530086) (lf 855785096552530086)) (lf 14832738507) (lf 1974505))) (node (node (node (lf 1613957) (lf 141303419347121) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 3441009) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860077) (lf 53332287332377)) (node (node (lf 12013756563) (lf 1720444884026638398) (lf 12013756563) (lf 12013756563)) (node (lf 96218878664867) (lf 1187847) (lf 96218878664867) (lf 96218878664867)) (lf 9371810785588751483038) (lf 139103322218701)) (node (node (lf 119307817394325) (lf 3162383) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751766697) (lf 102264782405656) (lf 106114751766697) (lf 106114751766697)) (lf 13893165251) (lf 15369789603)) (node (node (lf 86441664369572614550798358) (lf 3391803) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953542185) (lf 138551351017536) (lf 35737953542185) (lf 35737953542185)) (lf 14027448523) (lf 199018987487274))) (node (node (node (lf 630801) (lf 1040505) (lf 630801) (lf 630801)) (node (lf 11745435815) (lf 3391869) (lf 11745435815) (lf 11745435815)) (lf 139100906021045) (lf 52232909840411)) (node (node (lf 117108257235091) (lf 141304359002361) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315365933) (lf 1106006) (lf 7315365933) (lf 7315365933)) (lf 141300197744825) (lf 53332690001951)) (node (node (lf 50031738707987) (lf 3408153) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 11274993704) (lf 12550824083) (lf 12550824083)) (lf 15638077577) (lf 130307497435301)) (node (node (lf 35736342732825) (lf 3162439) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288719529) (lf 17046683734) (lf 106115288719529) (lf 106115288719529)) (lf 14027448525) (lf 139104396091621))) (node (node (node (lf 647185) (lf 136904768684216) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582308) (lf 1187845) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1564735) (lf 9224371956933029609626)) (node (node (lf 47830836371475) (lf 141303956250849) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228259887) (lf 10201735192) (lf 4228259887) (lf 4228259887)) (lf 13356277955) (lf 1843297)) (node (node (lf 981886983818403986) (lf 3359011) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163571348) (lf 131953475846196) (lf 846777897163571348) (lf 846777897163571348)) (lf 120410416439491) (lf 130857454813382)) (node (node (lf 8265006124671490523280) (lf 3359063) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7084382990303170461848) (lf 136355548954736) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 51132995510293) (lf 7584210991)))) (node (node (node (node (lf 1335443) (lf 13577312605488242360368) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 3457381) (lf 55528894275619) (lf 55528894275619)) (lf 9224227824150620029082) (lf 990910679573102740)) (node (node (lf 1712273) (lf 141304224653533) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 15033171973) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200686117039) (lf 123709890978005)) (node (node (lf 84628054252200188107210772) (lf 3514795) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62126769446959) (lf 15302008932) (lf 62126769446959) (lf 62126769446959)) (lf 125907840311491) (lf 141302345474257)) (node (node (lf 14832345237) (lf 3457325) (lf 14832345237) (lf 14832345237)) (node (lf 855784546461073558) (lf 125356808634426) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906513101) (lf 1908905))) (node (node (node (lf 581639) (lf 9445818464107210014896) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 3539313) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723839311925) (lf 136904298930389)) (node (node (lf 29138736029715) (lf 141304358887647) (lf 29138736029715) (lf 29138736029715)) (node (lf 95669055742114) (lf 11274616839) (lf 95669055742114) (lf 95669055742114)) (lf 35738356162593) (lf 9298167940976811344076)) (node (node (lf 101715631349897) (lf 3293455) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855234388183685070992) (lf 119856968712216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13356277897) (lf 57731139018789)) (node (node (lf 14966595743) (lf 3309887) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119913) (lf 123159530176596) (lf 66524279119913) (lf 66524279119913)) (lf 13893198023) (lf 7584194661))) (node (node (node (lf 1286289) (lf 1040439) (lf 1286289) (lf 1286289)) (node (lf 12282290339) (lf 3506557) (lf 12282290339) (lf 12282290339)) (lf 106115557138589) (lf 122610379350227)) (node (node (lf 99516339658901) (lf 141304358969585) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992683) (lf 15033491552) (lf 12684992683) (lf 12684992683)) (lf 106115557171361) (lf 69825364451415)) (node (node (lf 102815008792731) (lf 3522841) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608667668) (lf 131952670539816) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1044953874094915720) (lf 1062975421309026468)) (node (node (lf 87045020344130017658339344) (lf 3342667) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614297257) (lf 136354072559706) (lf 136901614297257) (lf 136901614297257)) (lf 15101206733) (lf 139104396091565))) (node (node (node (lf 1695889) (lf 16980599003) (lf 1695889) (lf 1695889)) (node (lf 89464347826477860678565896) (lf 11274616837) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823350956091) (lf 53332555817045)) (node (node (lf 87421443301523) (lf 9482770506747171700928) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 12080783412) (lf 7449468967) (lf 7449468967)) (lf 13624729795) (lf 12986944728738600517712)) (node (node (lf 4093878299) (lf 3211559) (lf 4093878299) (lf 4093878299)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (lf 119860593516738) (lf 130857051930790)) (node (node (lf 1306066984232058915) (lf 3359067) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 9150449853405299277976) (lf 139654620758136) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1531274456545656852) (lf 16175194319)))) (node (node (node (node (lf 1089541) (lf 132507192107217) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 3359083) (lf 55528894341157) (lf 55528894341157)) (lf 1548349) (lf 1777753)) (node (node (lf 1234000593027235859) (lf 1153060609606910172) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 32438613270563) (lf 16107044869) (lf 32438613270563) (lf 32438613270563)) (lf 140200551866551) (lf 121510733455565)) (node (node (lf 84122774184073) (lf 3211529) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446953) (lf 16644186232) (lf 62126769446953) (lf 62126769446953)) (lf 15369674949) (lf 9445746397716005191888)) (node (node (lf 2214846491) (lf 3375413) (lf 2214846491) (lf 2214846491)) (node (lf 31339772813337) (lf 139650460008506) (lf 31339772813337) (lf 31339772813337)) (lf 8707854109071898132676) (lf 136904835899561))) (node (node (node (lf 1630343) (lf 9445818463007429755056) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 3424633) (lf 1368103) (lf 1368103)) (lf 68723570810909) (lf 136903762026649)) (node (node (lf 29139004497941) (lf 140204578824383) (lf 29139004497941) (lf 29139004497941)) (node (lf 1417261) (lf 12214255623) (lf 1417261) (lf 1417261)) (lf 11806208975238779502624) (lf 9298154428528259072156)) (node (node (lf 7969822186296669536392) (lf 3178773) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12282405043) (lf 136349643374616) (lf 12282405043) (lf 12282405043)) (lf 14564253833) (lf 1603340847750348836)) (node (node (lf 12819095703) (lf 3440961) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023577) (lf 138552693194836) (lf 66524816023577) (lf 66524816023577)) (lf 16040714439) (lf 7315693645))) (node (node (node (lf 1417349) (lf 1693419987324829752) (lf 1417349) (lf 1417349)) (node (lf 57727649128487) (lf 3408255) (lf 57727649128487) (lf 57727649128487)) (lf 139100905971885) (lf 121510733439131)) (node (node (lf 6641530511650192507012) (lf 141304358904001) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906250925) (lf 16107233392) (lf 15906250925) (lf 15906250925)) (lf 7121298999747529801888) (lf 123710025195679)) (node (node (lf 120409073885339) (lf 3277083) (lf 120409073885339) (lf 120409073885339)) (node (lf 1387141674136010772) (lf 100067638165556) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 50033081294923) (lf 15638225063)) (node (node (lf 123705863954585) (lf 3211601) (lf 123705863954585) (lf 123705863954585)) (node (lf 136902151184565) (lf 131956428636256) (lf 136902151184565) (lf 136902151184565)) (lf 8855446076609906966672) (lf 1135039063399366828))) (node (node (node (lf 1433759) (lf 16846119099) (lf 1433759) (lf 1433759)) (node (lf 128104447402149) (lf 12214255621) (lf 128104447402149) (lf 128104447402149)) (lf 69823350956079) (lf 51133398294605)) (node (node (lf 711652314142883974) (lf 3162371) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819243183) (lf 12483436602) (lf 12819243183) (lf 12819243183)) (lf 15235375299) (lf 12986944728738332016672)) (node (node (lf 6241394717) (lf 3375401) (lf 6241394717) (lf 6241394717)) (node (lf 3691307031) (lf 119858981978166) (lf 3691307031) (lf 3691307031)) (lf 5436448837) (lf 66527500738601)) (node (node (lf 15235063971) (lf 3277149) (lf 15235063971) (lf 15235063971)) (lf 33539064422427) (lf 119311307530389) (lf 17114718415))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 62129856716849) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 3473761) (lf 15235113123) (lf 15235113123)) (lf 105016045559963) (lf 121510599237781)) (node (node (lf 139273) (lf 208915598639164) (lf 139273) (lf 139273)) (node (lf 101716705222821) (lf 12885991488) (lf 101716705222821) (lf 101716705222821)) (lf 106115691405495) (lf 53332555767885)) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226791) (lf 704529) (lf 12819226791) (lf 12819226791)) (lf 55531042021443) (lf 123710025179345)) (node (node (lf 10537361557) (lf 3522857) (lf 10537361557) (lf 10537361557)) (node (lf 105015642841239) (lf 138550679928886) (lf 105015642841239) (lf 105015642841239)) (lf 100344827939109294114947140) (lf 1908965))) (node (node (node (lf 1122437) (lf 141303419363537) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 3285391) (lf 125905692565667) (lf 125905692565667)) (lf 33539064504365) (lf 53332287348761)) (node (node (lf 10403111059) (lf 2089087) (lf 10403111059) (lf 10403111059)) (node (lf 3959808043) (lf 16912523388) (lf 3959808043) (lf 3959808043)) (lf 7084410014100092207262) (lf 123709890928845)) (node (node (lf 101715094462601) (lf 3260685) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783081) (lf 92369177608216) (lf 106114751783081) (lf 106114751783081)) (lf 13893165251) (lf 9445746396616225063072)) (node (node (lf 4228112407) (lf 3522869) (lf 4228112407) (lf 4228112407)) (node (lf 31339772715033) (lf 125357211287616) (lf 31339772715033) (lf 31339772715033)) (lf 6375989323) (lf 16712016041))) (node (node (node (lf 6198790635083801870468) (lf 1859763) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 3187075) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472891) (lf 1117015867454554264)) (node (node (lf 83418980732527781374738436) (lf 1153061709118423230) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315267629) (lf 14227767303) (lf 7315267629) (lf 7315267629)) (lf 141300197744829) (lf 69825498701915)) (node (node (lf 50031738724379) (lf 3227927) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388643) (lf 102265856147496) (lf 12282388643) (lf 12282388643)) (lf 15638143173) (lf 125909316706469)) (node (node (lf 35736342749209) (lf 3178821) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107974313) (lf 16107044950) (lf 101717107974313) (lf 101717107974313)) (lf 62128917192781) (lf 68727060930637))) (node (node (node (lf 918828892453732484) (lf 140754200363224) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727112224777) (lf 1105925) (lf 57727112224777) (lf 57727112224777)) (lf 9298023808194401632412) (lf 9224371956933029675210)) (node (node (lf 47830433718291) (lf 141304224686305) (lf 47830433718291) (lf 47830433718291)) (node (lf 1433647) (lf 17046683655) (lf 1433647) (lf 1433647)) (lf 9445602263833815416992) (lf 1008928926708908190)) (node (node (lf 837756402579759250) (lf 3178785) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973625493) (lf 119858847760436) (lf 101716973625493) (lf 101716973625493)) (lf 12175256455500821782594) (lf 16040878247)) (node (node (lf 7084274890716363292816) (lf 3473749) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136902151184553) (lf 136354743648356) (lf 136902151184553) (lf 136902151184553)) (lf 14698569875) (lf 1957999)))) (node (node (node (node (lf 1204359) (lf 13577312605488510992432) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 3375461) (lf 29139809902627) (lf 29139809902627)) (lf 105015911211163) (lf 990910679573217428)) (node (node (lf 1187977) (lf 141304224768237) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 1089622) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691372719) (lf 68725987057693)) (node (node (lf 48930482233365) (lf 3416479) (lf 48930482233365) (lf 48930482233365)) (node (lf 1450033) (lf 15033171985) (lf 1450033) (lf 1450033)) (lf 13758931139) (lf 123710025113761)) (node (node (lf 12684894365) (lf 3309867) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552530070) (lf 12482953274) (lf 855785096552530070) (lf 855785096552530070)) (lf 15906480331) (lf 16175145129))) (node (node (node (lf 73735) (lf 132507057660081) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 3457393) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860061) (lf 66526426865689)) (node (node (lf 14161240211) (lf 141304358985967) (lf 14161240211) (lf 14161240211)) (node (lf 102816082665643) (lf 1187975) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588483047582) (lf 139103322218653)) (node (node (lf 101715094446217) (lf 3211535) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607917) (lf 105563317338136) (lf 132504104607917) (lf 132504104607917)) (lf 14027382981) (lf 1859779)) (node (node (lf 10805829787) (lf 3440955) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542169) (lf 139650862661696) (lf 35737953542169) (lf 35737953542169)) (lf 14027448519) (lf 1630363545496010794))) (node (node (node (lf 237573) (lf 991319) (lf 237573) (lf 237573)) (node (lf 12282306727) (lf 3416479) (lf 12282306727) (lf 12282306727)) (lf 139100906021037) (lf 1558297154291458122)) (node (node (lf 99516339626131) (lf 141304359002353) (lf 99516339626131) (lf 99516339626131)) (node (lf 90673421238059478307651620) (lf 14630469639) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 141300197744817) (lf 69825498701903)) (node (node (lf 10404224882845128286226) (lf 3424537) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 6863008549520194945170) (lf 119858042454056) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1044953874766020804) (lf 1062977070778040516)) (node (node (lf 53328528777241) (lf 3211591) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288719513) (lf 123159932829786) (lf 106115288719513) (lf 106115288719513)) (lf 15101206735) (lf 132507057823949))) (node (node (node (lf 9961593105864873607174) (lf 1153058409375531192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347790445215167578120) (lf 1187973) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356244535) (lf 9224362949183415074970)) (node (node (lf 84022336846697872777953286) (lf 141303956250817) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449485359) (lf 11274616849) (lf 7449485359) (lf 7449485359)) (lf 13624713411) (lf 53332690051153)) (node (node (lf 1286173) (lf 3457315) (lf 1286173) (lf 1286173)) (node (lf 828761849185206420) (lf 136351522422836) (lf 828761849185206420) (lf 828761849185206420)) (lf 113263389532354) (lf 130857454813350)) (node (node (lf 1335331) (lf 3408215) (lf 1335331) (lf 1335331)) (node (lf 9150449853405433594024) (lf 138554572243056) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 1531274456747122756) (lf 8523735119)))) (node (node (node (node (lf 1597587) (lf 13577312604388730732592) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 3506533) (lf 29140078370853) (lf 29140078370853)) (lf 9224227824150619963546) (lf 5973401623)) (node (node (lf 1204243) (lf 141304224653501) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 15033475168) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117023) (lf 123709890977997)) (node (node (lf 84628054252196339615170568) (lf 3547567) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737416605737) (lf 16107044881) (lf 35737416605737) (lf 35737416605737)) (lf 125908377182403) (lf 123709890896033)) (node (node (lf 14832607389) (lf 3522861) (lf 14832607389) (lf 14832607389)) (node (lf 1515577) (lf 131953878499386) (lf 1515577) (lf 1515577)) (lf 14832738501) (lf 136905372803301))) (node (node (node (lf 1122439) (lf 8892402629997261095088) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 3252619) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723839311917) (lf 123709622493337)) (node (node (lf 46730922074131) (lf 141304358887615) (lf 46730922074131) (lf 46730922074131)) (node (lf 102266259734699) (lf 11275395112) (lf 102266259734699) (lf 102266259734699)) (lf 35738221944865) (lf 8265136760400524181660)) (node (node (lf 6789122479188201341064) (lf 3326223) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497320592) (lf 123155503644696) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14564335815) (lf 1603340847951945796)) (node (node (lf 10671579287) (lf 3350935) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119897) (lf 125358553464916) (lf 66524279119897) (lf 66524279119897)) (lf 14966972619) (lf 8389533805))) (node (node (node (lf 1417361) (lf 712759) (lf 1417361) (lf 1417361)) (node (lf 12282355879) (lf 3539325) (lf 12282355879) (lf 12282355879)) (lf 139101174472885) (lf 122610379350219)) (node (node (lf 117108525703317) (lf 141304358969569) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218155) (lf 15301640199) (lf 15906218155) (lf 15906218155)) (lf 141300197728441) (lf 52232909938719)) (node (node (lf 120407194837147) (lf 3162395) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387141674337476644) (lf 136350717116456) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1044953874766020744) (lf 1062977070777794724)) (node (node (lf 87046200935750735069642768) (lf 3391821) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136901614297241) (lf 138553095848026) (lf 136901614297241) (lf 136901614297241)) (lf 16174948557) (lf 139104127590605))) (node (node (node (lf 1302663) (lf 16980598971) (lf 1302663) (lf 1302663)) (node (lf 97318121824421) (lf 11275378728) (lf 97318121824421) (lf 97318121824421)) (lf 35738356211759) (lf 53332555817037)) (node (node (lf 100615582834835) (lf 9482770506746634698944) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449600047) (lf 12214255633) (lf 7449600047) (lf 7449600047)) (lf 14161600707) (lf 106389051217826615441096736)) (node (node (lf 6241361947) (lf 3227943) (lf 6241361947) (lf 6241361947)) (node (lf 4228325431) (lf 105565330604086) (lf 4228325431) (lf 4228325431)) (lf 1679437) (lf 1908841)) (node (node (lf 11208532131) (lf 3391835) (lf 11208532131) (lf 11208532131)) (node (lf 1531963) (lf 139654889193596) (lf 1531963) (lf 1531963)) (lf 12544200349672429617172) (lf 16175194287)))) (node (node (node (node (lf 73733) (lf 132507192107185) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 3391851) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738222026805) (lf 53332287348821)) (node (node (lf 10134659219) (lf 1153060609606910140) (lf 10134659219) (lf 10134659219)) (node (lf 3020251171) (lf 16107217008) (lf 3020251171) (lf 3020251171)) (lf 140200551866543) (lf 139103053766869)) (node (node (lf 101715094462613) (lf 3227913) (lf 101715094462613) (lf 101715094462613)) (node (lf 91882494582086001678942224) (lf 16912449553) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 125908377247941) (lf 8302034753247350751392)) (node (node (lf 4228128799) (lf 3391797) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136309) (lf 116561118134336) (lf 66524279136309) (lf 66524279136309)) (lf 1695823) (lf 15638241449))) (node (node (node (lf 1122313) (lf 2056419) (lf 1122313) (lf 1122313)) (node (lf 25841275035683) (lf 3449251) (lf 25841275035683) (lf 25841275035683)) (lf 95509714816837451367415836) (lf 16711950553)) (node (node (lf 46731190542357) (lf 140204578693311) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703019) (lf 12214919222) (lf 3288703019) (lf 3288703019)) (lf 11806208975238511067168) (lf 9298167940976408625308)) (node (node (lf 7969822190145161576584) (lf 3227925) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550840499) (lf 138548666662936) (lf 12550840499) (lf 12550840499)) (lf 15637995657) (lf 13134568226422339960868)) (node (node (lf 14966579351) (lf 3473729) (lf 14966579351) (lf 14966579351)) (node (lf 66524279021593) (lf 139652204838996) (lf 66524279021593) (lf 66524279021593)) (lf 16040845519) (lf 7315693613))) (node (node (node (lf 1679493) (lf 141303956185305) (lf 1679493) (lf 1679493)) (node (lf 57728185999399) (lf 3441023) (lf 57728185999399) (lf 57728185999399)) (lf 139100905971869) (lf 121510733373595)) (node (node (lf 7822122132367603810436) (lf 141304358772929) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992677) (lf 16643981319) (lf 12684992677) (lf 12684992677)) (lf 9445602264933595545776) (lf 140202833862863)) (node (node (lf 102815008776339) (lf 3440925) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608667668) (lf 102266661453876) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6107537483) (lf 16040927431)) (node (node (lf 123708011454623) (lf 3342673) (lf 123708011454623) (lf 123708011454623)) (node (lf 101716973658265) (lf 136354475212896) (lf 101716973658265) (lf 101716973658265)) (lf 14698586323) (lf 1080994217999302828))) (node (node (node (lf 1695903) (lf 1144052860663316666) (lf 1695903) (lf 1695903)) (node (lf 101716705222823) (lf 12214902838) (lf 101716705222823) (lf 101716705222823)) (lf 69823350956063) (lf 68725718605909)) (node (node (lf 819738705199775878) (lf 3187075) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16040468655) (lf 12885426193) (lf 16040468655) (lf 16040468655)) (lf 8338874188302428700867) (lf 12986944727638820388896)) (node (node (lf 4093878293) (lf 3408169) (lf 4093878293) (lf 4093878293)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (lf 6241787981) (lf 66528037642281)) (node (node (lf 11476983971) (lf 3318163) (lf 11476983971) (lf 11476983971)) (lf 34638576050203) (lf 121510330785989) (lf 17114718383))))))
set_option maxRecDepth 524288 in
private def p2476683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc7413a873b19ef33844bf4cf58ffa230a646c24f191933ce0118021003e046c1af8cf199c62532677c307010533b64888a0499d727a4443891514a933a61e5886a99cf338c4dd4cc78046007c3bb87a7198d33961ee886a99c7293c4cf4ce1949e284266fc7d500cd254e505895299bb1e844334cdb922228f24abca4712ad336651e8a3f1379333e64b8a749997107421a842514f22a04085c33f021321ec20a400381ca04240018a8d01d6042c5428a7d038a333c6654cd78c7221b2669c6391511332e5428a7d0046008400f884f15420f4465d838f072629e41a28a8119a62a94215835b133e2684487891112fe294466a84e510d20c3c141c2831995335647788850f6e2a72669ca6d11ca1384272886908b20bec141878b0669334626b8414999f124c4814ccd86621392665c26b14e93326226841498ff0d141c74a6786d21d52085cc7f03a62a5454680eb14fa000c08581090046008463b8aa114ce2a946628cc314f2332421a835e9993008c00f899f134a243c48a897f13d2327c544863510d6219c1ea8777198f09c453a4cc5952a235c4814a67838a299c4814cc38796330631f886a94cf238c5368a670946129443980830dbe230c2d9863f0e4932fe28f806698ff2a3407281090216000c0758a7d03a62a5463f8902997b21dc20a4cbb867a0f2c1c74cb9884a221a65bc913130531fe011801f109e2a8446b8cb7108621cc43d838f154a2a041e583d514f229d4631899f134a243c48a897f13d209c464f877718fe2a2265bc8d714da299c46388c50dbe1b843ff8082996b1f640334cb38f2632c61f38868995f1a242fb4cad849e32ae1e6839299531fcc4624ca78d622272652ca3b1947293c5264ca191e2219a64fc025004217ca64ec78510d9326e1ee8868983f21ec2468c1e993321d43354c978f4e26aa64ac7a710cd324e19e83c5071d32461e689a789260e4a1bec5df06f9013e4278aa080070394027800301d629f453a823d109e2a841ea8391003a1e4c4bcc529183924263d3886886fb1a543354241922e269a0d0c45900cd000e02781a100060004532837d01e6252448489790481323e527899f06b5323619e83c70721322e48a89e8991323944354c87942a28c44f34c8586b6320e4f48c819416269263aca4f13c526ae1f0886c92b330b44d144b594b62962028c679110d013e085810901ca01440278777151a03ac53e884f154208f44ac8c6b14f212d44ce89a5123224544d589e919022a140e9841f152a31d42004c8198d629e41e8839308da21a420088e508562a9263fc63510cd31d6012802108ea2aa446b88670c6a31d200eca67003a31f61a48347003525de51b897698f723944bac3d110d1013e028823d021206840728023003e2a340758a7d18ee2a84027827512fe243c4cf84b492b32a041a28395093a240e4298aa8896b31ac1fec98d14f1013e11e8a7d096a0bac6358a79009e008c0108003000229941ad8243133a25d448c8903135625640a783fd080131e648c89aa98ef213c5464c6d878a0e4250ec8d311392636011802106b512de1e8886a896b11b425a839307a22a121fec30f038a107425b842b150a2a941e888e509cd0d56520885c85e31e14433425d8c72219a028c25d03420bc402883fd07fe08f4085810901ca0094011802100060004532837d14fa090c4bc8909129203cc4c68777109e2a846358a7906aa267c4d2890f122a26ec4f488530be62aa45448a1d10d2219c1e88635150a074c54a4a1d91b212e4542498d8046008400f827512fe260c4878913133e290450e490787ba23bc434425d83420bc402883fd02160424072804f000209744c6815118ee241c5464a6b8a3a1d5250ec35518da29e2483ca7d05e208f453580230042000c532824312ee241c498806f0ac6213c5508c6b14f20d544ce89a3134a24644898915143a28544f48025004600843c8873b0be62a6454487290a3a1dbc3a787e70f661eaa63bc0eb151931d62f98a8898e71e1c3b84c718fe620ea637c45709cd26361788959120625d44c64c6d98d621745504c6b867a0f2c1c84c698f16319e476886698cb1e343b9498d86fa000c532824280a3014402780030002053c155895d144e2632631c42b06ad31862cb806698bf235c321886a98bb034c3074c3f8b1a30fa62dc2e9055527464e88a47138d31663a987510b321f440334c498b7a312262bc7ff0b7a020a62ac7b50f59314e12487930ee131463dd87aa989f1eec60c87ab189b292c625ca5b143931261858082988f23544614c458e62006a621c58f05ae019a620c2b3083530fe2c7889c987b0abc20b4c3b8e5a212a61cc7f9119e230a61bca11149e28ea61acb3701822da260bcc17000d30ce05985f09863065c20a4c2f82ca19aa616c91314293086003821d184130ae351806698530d2c1a6801a984f082c104492f925e248e02989031245309647e80069847001c610c05311fa291c4904c1f867e110420a4c1d908e304260dc7c5183310d444245278a4e15b427f4c1780de2404524892e982b24bc0374c1392222942608c24f0ee1303e3bb8c0d8a3a1d4a605c22106dd302606c8610980f08bc3a94c0587622dda601cb7718030eec5a24bff8a3a182a5fec39f074a2d825fccbf917f62ec43128bb497f718ac3108bc297f32eec5e4861f17bd) (q (ReplayFast.packedGroup 6 0x13026bec639160935ee3dd8c189af30f8414b4d77817a0d626bac0c10be535ce1d8841f06ad31c604a8093119e31c26b8c795049e0a426b7c92100a535b63c6883a9ad7214457c4d69910e359e528891113420d626b2c4931ac7093c6954d618c3a19145768d5f818217c26aec84d1649356e4278b1c9ab318fc58e4c2591fe30926abc7bb1105355658e8d53909e2c226a8c83d1631353e52a8c8b0be1353624984e49a9710d44434d4981820d626a3cc870bdd351615082a90ca2193c0a3814d0aca157c6114d43843634f46a0c9590e7134fe23a88ac9a7b030410d83b306b51196277858b0a41118e232806108c534ee0fb838506dd34e62ef866a994f23a469b81a10fa6329a69bc8a1113e1acc65e4d35879a34ce12782948343116c0d04d318b2a16443a74d2f8fee34b6129876e9a570f341c64d279a4e34a635687d71139349e65a889d113e1abc0d04d239186231c24b8c489a13166c03386af0fc5340e31f8bc299f7165c2904cf38fee20ea66fc05700b202543f1883c999f1ca43a94cc7913a227c22c8c2a998b21cc43a8bf50d8e2f52615c6a51855330e24a87fb11912a963fc85d110752a762498873118d2a1632087249503115c1b64a758a561db2532c8450c2126a63f9876c933f1e343b749838322166c66f49518a261d4a4a1c83d05fe20ca3a1c90f14061be21e1c52b0fea1db21e0c7b30e9d0dee022813e86f31b0c37c40f190ba31d451d401d85be019a001c3e310d10006550801d0002000c53886451a45000600e8aa100020e5c0728023004203c41bd8a8511ca2a941bc8a7d18fe2a04215835d1346244c50a895086f70eb468440f1872e0dea000ca79003a2a840008cfb072e0dec42f877701ca008c00f874314fa31ac11e87a1153a03c44c18a7481e3217c64b4001803a000c0008a6507860de407883c11286291c4d443c3954200741cb8a7906f6217c3bb800301ca008c00f800114ca1d0c53e80f118d6250c11e88ff13520f0c3d08a9d13070c74137897f121e28444a8c7770f36330a3a1c3a1199d0dee0018cd314e10076550801d000629c4546898319f109f63d98812803b2a845468cc519f6000c53886451a5233cc53c8023004200744a88a88803b0dec53e8d2719e629e4436827d0dda008c0108aa5198e10d446a835f1a062a744d086730cf224445488a510bbe21e460d860b1532145c3a1801d10950dee6938cf314f2008c010835b133e2684487891112fe26ec52888551552233446a837b154a2a744368a7518361e7454c4d299a4e187468e4d27800629c44c1c3d710ae29f21bdc023003e235454e831d04d60dec46689830971347e50a891313460d6a663c4b30046008455288f7086a331c682c95906bd340e01180211a0927c651f89f099fb296c4f64cf98c8a21aa679c791000629c41f18cd38c8a21b2666c3e310d5331e3bb8797198733f454c4c778f6e2212001c00318ee2a82657c6330c1d260e21a8aa4926f0f64666490d804a00846574617867e11041b5427180de243449b4003951a03ac53e861701ca000c1388d02920710ac2014271872e347c1388a79075e2a1447888e518fe2a545528a810856334a138cc6b19f60ee41278a7480072a340758a7d01ca000c30b827119f2240c54283d11a01240e01180211206074c54a86351512330c53c8951990a327a481c0250042007c08d894b129a254448c890f122627d44f18983198e29e46798903083a107c5528a8110ee228433985f7151218d434f8a9515223496361865099f333e453e427184e23312481c43519e509c653e827110c6240c67d801f0042046c4a78911137a349465d838f14f20d14679841f1501349623684bb10a62aa4466849d154a1094540427184e2240e0e98cfa84e333ec00f8021023625444898983129e24444de8a7d04e229e46798435154a09f6466890284e3008c00f8cbb18d60cf41e5846d047a21b425d8777083a09c41b5827d14e9348e1cb886a9a43278c5278a029a3f0e5c68ec79110d9346e3c888669a331e4468bc3cb10d9185e30b8a8c9a2b059420d4d138f9e019a688c4571141261e48b8986930328fc4c04d0f860e12b2686c3d51a171e9c4364d0586be013e665888680072a34001804e99fb0094011873a99d714743a74cd58fa620f265ec7d319bd0a0e2498c928007000c546861701d629f4072828308da32ec53c8cbd150a0f4463f8a8119aa0fec4348cf30766342266ac02300422394552842b06ba3354665cc13134132f62368143075e33cc20e83fb086a2a04552834519790a0e54680eb14fa000c30b80e505060e5c6828aa919d633f454284931976332a684c7a714e933ae14188d9119a235c5428aa5152a0ebc1dc8a7914ea32ec24e8a81084a1e9c4d58cd399a61a246758c9e9a0f304c4f24d0590a62a32681c3971a01332e53c83b3199534063c8886899fb0e5c1dc8ccb921229d2141c0230042007c08d894f12a2244448989bd1306332c6638a7919e610744298aa919fa2a141e8849309be0e4c187823d050621a263fc48718fd33fe127876e99fb050c20e81091502107c53c8cc798d60f2c11e8cc710d104261a2849d0211332e6658cfb950a23644814ccb828612ec4298aa9119a2a946658425093a2a0267cc0250046007c435886707aa0f443bb87a10f3629d45428a9d1532) (ReplayFast.packedGroup 6 0x37b64438deb9946280a6f4c86d07a223da6f3c0b31bb9379623687e71189378e4c08a049bc3034c1b84c718f1a31c26efc3ef01b20fca6eec5010c21376e10d87389baf2bf457c83450829375604a80931076225441b4dd1812a024c4708dbb8f1620ea6c8c855164933b63168d508e8303041ad4655961236cc02c80550caa1afc36d86bc8cab2c2467686551ab619cc3a089e3919a34023a0c6450e81245602b8a6f03f608ca3a0cb0516122bb46ea83971ac203044f48915134a215c1ac8af907a20d146ed46558caa364403880750e821b9c32d89e319d9365609981290161278e4258b09160a01c45578d53163a23343948c45162a248442f80b10f2221a40948aed020203041e58af48e871d0c4f14c45955e29bc3978c448e832c2438087409b2301d4038805900aa196435e88730dd533b658487418e82356a51ecced14791d0603a807100b201543a087030dd2233435f474190d61d043818d1a942b1e1458a4a118eee148c04a808f0f36154458a850104361cea3a0ca150caa2c24360867300ea01c402c805516221b9c37486bf10f223346ea8867160a187c1cb8091011e0154537835114222bb409c83eb016603840518af10be2212c4f48915134a0d6c1ac821b083a2c543a0889e9423187c06085f113c6243c4a68a03142203ac57c83d1160235460e986f894230e5c08a885703a6284250acb09160a19cc03a8071155e016402a80e51b222c4437486bf0c3e354c58e88cd142a21ac57a8d51072e2bb408080c107a217c458089e303a6243c4a681149b232c246ad8703142a19545848071155e016402a8d51020203f41a48853164a1b6c35e887310ce212c4358759070623126a8c091011e01545378d8b01ee0f5c0708140942b02440478071155e28546a98b1d19d204041f18140942b2c240388aaf013e040c6748d5a8cab2c243398095011e01d40388aaf00b2015453786550d7a1bac35b8a1511a21c046dd8b050122023c6c886210c462c745768139199a35426c8c0950122023c5578a6f1b2a2bb409c80a51b2136565828dd11bae2c144248dd1108236546ee80c11ba93656462884f10ae2c7457c8d9510cd37764f48915134a0e5c42788571ba62c7457c8af507a212741ac8ddb9602107c57e4dd9816603041b68af49baf374c6af8af49bab2bd46e9c84f10ae2c741e58af89ba321ac6ad4dcf856a106a6ddc0ab1b23006c27b84f10aa1354602a8a6f014a038250ac019002a19542f44913863a203a42fc8fd0e66187402c80570c7218fc5828b111b22354442f87a116321f7c3da8739142a244c4f38db30be219cc3448d5d9b622c826a8cd911b6635444668b210f7635726a8cdb31b2218e4582863f162223f4399861d00b2015c6a88739142a244c4f385f10ce61a245908873113a364c3ef4d838126023c6c14d918eee1ccc049808f10ae364c57c8b190ef62bc46c1c3d51a6530de2f3816694232c041e88af8924324844e1caed0c8a3552490c0b311fa18744e18dbb186e2c844908a11163935f61f08868942318fc5888a110c3a220c528891113ca17c46be4d5d91fa18fc5888b210e72284c4888a51110628463448d7c9243357439989210126024439c8a11121e28ec42e8851072e0ef457c8b010926137261bcdbb138623f4399861d1b8e364458e8d8311a6233c5808b19077a1de442e8c370e71360e39989c31b8e21cc02c8057113e1f7c3c68d829b2321cc02c8057119a227c6c887de9b9b20fc6e5c2550ee9372612a87709b8f2c946e2c8531611370e31c8b1c9b8321d434c88a09b77270c3d987bb0f6a2c8458c8db9164a36ec4708dbf909a2c726dec56f0ce136ee3da8b190f1a35426dcc873119e227a6dbc873119e22726d8c8731139270e6aa8db11611245e48b89c29b6310746d881051b6a1e4402a8a6f0c72038c1b288689b6b23346d9c853164936c6059861d16421eec31f8b111afa36be34485f11a0e222a6d6c64515d936ae43d88c491fb354c58e820b0126023c47e8b011b4e2bd410d8af107ce1e4c14b4da787ba368c5844c139826284a6d1c0930122215c4298af9164a124c46c84e491fb354c58e88fd121e26ec1058da316321e446d38af104360c7457a863f0c8a2c445848aed03a6215c1dc84c115f210746d4c3cb067a0daa6d3cda51b15368e6a98b1d0e66368a6d2c093011e0f5414b4da39b262c22490c7770ef224826d0c85115f20e5c1dd8af10126023c127828c91fb23f46aa4d9f8f76222a6cecb110d12220a6ccc68b0be136563b083949ae30cf46b547bd8f7a142439b48fd9ae22bc410d8af513c6082c47e8d95161218746cc8d7c9b371e2c47088689b3336642f980b306dd36561e58d8a9aa3025404987b30f6a3542490cd83163123fe3dd888491fb35c4578821b15ea084410c89e3041618745568a6d010a01545378b090c7218fc3228b0516222bb428485071b2a17c43458053124223fc47e8007012e037c6cc836f0796365a6ccc33d1b2f215c57c4d95955a29b404280b7017e308a6c9c853164a36463c58d829b1f10741b54d8d919a22726b8c20b0126023c6b88b1d0f260a441278d8b95f2362642b8b089b0f1ed43bc87369ae3082c049808f10a235c457c4901949224026c2c1d3098124be497806e9b070254049805900ae1fcc6388d818fc620da6bfc2c9058a))) (q (ReplayFast.packedGroup 6 0x3a0639484ab8a561dc2254c4ab00fa12a26e4c7311b9139fe24d8c489cfb0c1415a4e7b8d661ac40334e798d5a1abc0334e7789ae131c1c64e7580c601942304e73838212b2738c8d510cd39be30f85ee9cdb0dbc1b5819301bd39ae24880f9071d39a643c887d1739399e5ec887b1721399601687529cc71e8c6be4e6184461d42677c03b19dd397e3fd849f1189397619487fb1075396e014802d0c2139663cb87569caf12944634e5599e20d62729cae10105394600b80191c693936335866d09f615ba71dc5630abe0a9c497492d948e24b2718c95906ad3896277856e9c3f18e45ea4dd98052064c65e4dd5805200b43094dd39196230c24688fa9b5b243c6aa494980de03bc4998a271291365e24e83949b0b23347114d61863a205a637c3670ea52a7631c8e1e93d3220c68385ee93cb28fc4f2490f8f2227a45848867121e23546d94a4d868a212a487c9e918de2c8458c87b716122a742fc86731ac22c1434a8b1110da0e5c6d98879121e236457e8b01084a22245268a4f137638c47268af91b060f5c5788aed063a36126b0c9e918de016458480550bd6389435f4c6f961236d443349e996122a742fc8095011e29bc02c89e9107e21144238e3b0e5e1ca458a89210f22358434f8b050a42217c6cb8c6f1baa154a6cbca9d0d3e2c14048808f1132218c09b8dd915d9364e60987389ac3015402c8d60942728fc50949e980b227a402a8d618c7e18e435f49e9961227a47018d9293d32c246da8b090f2221a46e986730bf22c2454e88750d3e2c143c88c6f162a21a41cb807300ea2bd43228aed018235844f48a0b134a36b43a985310ee21db440088c70702365a6d6c20b06b531be434805700b21ccc42f87df113e31bc57a80c11b5931be03980710796113463784a7118e36ca71dc07500b238ec622494f947e253a719ce331649393e25388ca9c9b11b423788c711b22c02725c8d910d539263cb886c9c8f21ac43687a111ed37563ad87651ba9391603880551c8702b40b34c7d94de2abc63e4e418e5238fe19e884a9c7b029c20a4e3b802e029c6de4e3983a61bfa6dfcdbf16492a7654e8b089c6f233c3f98e22953b2a746ad4e35869e212a717ce21137d2a767178a9d1a3538ce42a8af89c630e5c25d84b903a60c7457683eb15e138be5848db50bf2025454e809100aa016435d8e270e4938b666d885c9c5709243b74e298f0a1dba713cb091c4b213c4298b1d11ae2c9270fc79b1c3d375e236847b08ea375a711c873118538865188a2e9c3f147404a808f0ab138663c3874e9c2f23443924e0b8686212a701c7cd012a024c470879710792a7654e8b089c031ca411787890ea537f607885f0990327a46408358953b2a746acc84f1ab131be049809107ba31ba6e1c015003217a2614c799107924c6498806e953b015402c86b71aa6370a51ec7cd1b7128460e986f9147a2172504c8d3153924465058a08921f016402a890f1c061aea487cdfd093a2be448788d71c01243e5908dfd093a2be42468b0108da21ec2fc8673155e016402a8a6f16221afc2ef8a11109630a419f840d15ea19c421a839909de221c5268a51121e24444dd89a109760d640e980b315da184431e8e00942321ec02a80590d7e177c2fc807500b228426fec87b0bf2016402b80551bfa385c46688d511b2235c5908b1911962c0435d86bf0fc2382c4238e190829382e3db85df0ce601cc557805714de212c1a28c2906960cfc57c82b515ea0e6420b84350cbe2234528891113420d641ab80b31c162c5447e85110c2138763da87389c3731343d64e179bfa21ec039807100ae015470b8413082a38640b480150569386632e8165188a212a70bcb1d1ad70d146b54e15856a105a709c52909fd382e28b8e098e9e1d7c27f4dfd80ae015444c8dfd068a0cfc57c846b11b238026fecdfd1c07235c6aa4dff8e522c526fec89910f617e403a805900aa1afc35d85df109628466228919802e05946de46558fe623ea2fcc67300e22abc3608655161237f46a98b1d1c162c046c48af912320f2c19e8df315da17e438188b9162232ec3138e1301fa280c069890f06da293470445f99b122be448c833d1aa62c741e58e0b1bfa19546ff807500e601c402b805519d218d430385f90dce0db41b788790cb6119c425849d03fa373a48ccd8915f2382c6fe8dff00e2015c02a8af508d6246457e8109068a127432d8169002a21ec039805713db0ad420949199bfe2c847058b01086a362457c8d53163a19547018b1916121b043398cb9149629345288919121e24444f689bb140626845098e15162218d4381886710d60e5c1eb83d506b22bb4578831d1422130408781070c353856048808f1c2e1be40e98aed0c72385270bc091011e18743138aed1c2b0f5c43681410f4e02cc57883ad06b137ce048808f1be5384e048808f0df2074c5768df38c720f8c6f94e1184161ce2707c7b7101d383631c886a9c172c246fe8d53163a381c6cb4e09883a37fc5908673110d381e46c80930122124c1e884e49c0b10ac4434e039bfa380c46a8d549c072c2432a884f163a1e8412e4e0190a22c726ffc65500ea01c434f86a90dcd37f632a807500e21ba434a86ea9bf7221c10d8df994ae09041ab4a5994b2296c5144df7867e10526fac34b056937ce06c81409be31edc4414def8df2) (q (ReplayFast.packedGroup 6 0x3cf60dd81689e772f8c33c8bd89e7306d40f44f378fba019c79ac51f0ea93cce182830904113cc612987749e5f1e343b64f2d8efa2842795c07700f61b9a794c1bf02013c9e2db85749e4b074c37d448188ea12045bb4f1f9e3e3c8e3dd8bea9e4306ec0b34f1f8e6e2faa490c92116293c763dd87369e371edc3dd8be49ccb00ac7324f1980fa1ba278bc02b00520dba78ac34110953c4e03d80770dd13c460df80fc9e1f14642a84f0d8a22154256ecd2715b93c2e397876c9e131dec3bf8be69e070db41b9834104693bee31386f89d932e045608b5c9d8719e45e14d279a4e2f0c3148b369b5f18440ca860a9b070d0c2f1884a9a4f18943188b32999327dc3128a3095d326b433c89f6957f00541a18abe95cb381444187c516d52b863b7853b0ee92b765ef8bc90c4e2cf256cc42b0f8a2b0456acccb11092b460318166959b00ac0148372959300f401d877494df07e45374ac596520f5c5ae4ac18436318a55fc0d315770dbc1b682df04692ade31c8d1c95670eb410d8356955f11bc1d084b8954f18e464e4a9383a60ee42604a6f85a608ca534c2190e71296e4748ec8949f187c6d74a4991d6349a48cc87d1231006e54f801a94632a3c5184a279516289a505ca87141527fe53f89fe93f72a9c4fd49f7952e27da4facaa313e9276655589d893af29ec4eb49d394e6274a4e2ca9b138926de53b89b693632a0c4d849ad952626b2523c8771991020e5378082932f29bc4cb4037804e00da51fc02b1d8528de17c8d82808f009c0234041810e0102021c087008501060178040808700bc021408394d2020a009c013010500460088082801f003c041401b95ba006a518cacd0035289e564801a94172b1400d49ff957e006a4fdcae5003527de56a801a93eb2b8400d49d995d2006a4ebcabb0035274e559801a938b2b6400d49b7956e006a4d8cac1003526b6568801a932f2abc00d407980f2006a03bc077003500f601e801a807700ec00d4037806e006a03dc07b003500e601c801a80a726dc0294007936e001a037c9ff00dd249e51389269217289c4854905946e24124b9ca3712e5251e51b8946927f28dc49f491f946e247a4caca4913a5262e524898a9313291c4c4409d947e02722c3ca4f0b0d258652789609327293c4fb4991949e26b249cca5b127106b652d81ac92e3296c4fa42cf938a0b3a495c9c5125525be4e289b092ab27144aa41839416060a4b6ca0b13f5258e5188962927728c449d458793ae161a4b2c9d90b0d0b3e4cb82ce92c72654167496193220b3a4afc993059d07d64b881f4927725bc0fa493992da07d20d6c963035924d64b281ac830725840c1493392be060a04ec939013924ae49d809c80df24d40374927926601ba029c92b00a5249649280529217249c02940079216001a482c905000d3b2643b8efa9c131cbc70449838122260a48cc5e71231348e01e8d229a770d1c69d4cdf8126337a744c3eb1d9139fe01e8e7e9d031e1c7404e6b868e3a22697c3cf1cd5332619f8cc8998723746614c578e6234ba18fc03d18ad090e045831e83ab02240ea41d78112075a063c021018d087e011821e81e700c407940ef806203ba019c0330485149601a85248a1b0094286450b804a142a2e4c08d0b9130e64398c3898a71cc46294041803e01022e5c08d0b95010e00f8042818b00840624ec385a63b0a765c8e51d953b161ee86169b07024c7814cfb8f26360a62dc02d19f5177604a85dc81bb00a406e40df8052037a070c02901c10cd604983348667024c199433981260ce219dc0930675079e04881e6808f00dc02341ed812207b215fc2bf18b507a604881e8989300f462440fd807203f2080c039020103fe01c80fe84b300ec12c41038072040a071c02901c50cde0498336847700ac11d41eb812207aa290c02d0a4108e60158238846b00ac11a4237805608da119c02b04653abe0488eae9cd300a47624e258b163892733ce691ccd119601684649e0f1e744364f05844208ac15a4f0385a20cda780c1d3075e12ea77fc1970d7e3bf6032846a9df7111c4c184e69df316fc2d8883a9def20d42d9883c9d9721dc7654ef58fe636aa779c5bd1001288e5188a229de309ec2a94eef808a0502776c3e71d593bae1ab89a1947e268250fca4f143d3ba60c284e09dcf215c5d84ee58a361d5a771c1bb0829260e44f8983114124b6496806e9dc30b5c15a4edf8dbe232276ec68f087a221a76dc0bd087a0d62494c05313fe24a276cc679176528be5178a31140d3b5e20e8ea09dab078c27149019202001a769c6791be13b4603e82b49d9f10742094ecd93ba272652489c89d97111c44f4ec98f4e3b1e322886e9d8b02840c380e09d8707e411c4ec1808a04da75fc2d305693af610081ff08253aee33c88829d73215c5bc4eb785a6104a75ac7e711953ace2ea871e9d63144c3a74e3d869a38f2757c1af030a07a2756c79d10d13aae3e28ea09d531e9c4374ea791e6176c41d4ea58b86155a751c3451d393a8640788851d3f328c5154d138a361d3a3eec7d11a251f6e3ed80650fb9273652389cc9d3b093c1c64e9b8ef6244a74cce951d2f215442b8bcc9d2b2dec749c85317113a465ba8e8f90ae2e3a746c84f1d1721445bd4e8984aa0e52743c06300c21f7a742c5df0d3e228469c8e838cce0b8c0c48c3f00cd) (ReplayFast.packedGroup 6 0x2284452884305c20daa871c21d0e71438606c836ca1bf018c03087e2a1bb1e842ac50db88ba117c0334c61913e227422e845f18c1007644f889d0ea2065c00e50d98b322272742ce850d3e228444e844f08a2166403350d78cea251a86ac6231ae9434e31180c1190217ca868c5db0aad433e3118d5ea19b105416a841aa19737dc20c83031dc143261178750a18f0c743bf8814a18b086c83f50c38ef61fa439b90c19d3642fe6708a2aa0cf172483389dc839b10e40e684c0a0f722144418439086e15fc83d4a599a7e296474d50938d52227445082e32126019c2ca871d0e4e13540da81e6a127063c0c99092a17b0f2c1e48adca17721ec24e84128a1715ec28550b99622004400789f69843085461047cb88761f2c44250b787960e3285ac42b0cfe3f32859c3db0c2d42c63fe88caa15f06ac60a50ad849e0f5414940b5816a0d627fdc8ef1ff532fe3078611032e32fa855c7490e961672854c011002600e2853c029005a1852852c635096d428e2ed87269fe7027c06e4a718ef22d4a000c021003e00044c68ff314e1428647884b6a13f0b6c19a509da0b628ea84dca4b12e2193a4b7c96f14ad426618a84b8a12f07943905095875e3522849c8e30d521854393854310cd42468458ba6a11f0b8c230508d8bbe1a54307508b8ef641f2357c6af1141422647890878c7e0bc2842c08d0116205265ac7d71969420e17a821b162541fe50987388bf317e483f5081805200b454586a90c2917e604880950bf21c9a83fc091012a1c9283ec21b1c3941ee2e4907980a6277a7f4c4291fd141de33e85eea0eb0ed41d68baaa0e718cc34a85df17fd41c61dc9014a03f0d1c80f506f8f922212836c5011cdd41ae6f58882a0d30ee40e984bea0cf29a4491501188ea40427c5c7871f1541962ef903aa0c73ffc7024a658c721e6c28e8a650ea506060e881810df1418630985011b0d417e2ef869f0c1d409e81381d6a0bb191464e505b994631da82cc79b0ea1415e6658e04a0ab0ecc6a450538c3a21b2828c8850d121edc5dc504f8f4221b218cc3190f92203a826ce051bd61bd2825c08d1e8d41261d78fd2a08f19bc3358faf0c1541163228d1ca0870d241a38a0aa08325c4500503f88ea3e4e20f8f92a07b16bc2ee503b8c722ffa815d02b0ccd40e63c38752a06f179c1a4884aa06b1e0c39487cd0ea140be33d902ea06711d4818c41f1e0140be0a38650a05b06ec058502b837619ba814c1d5204f249c4b550259c4a19ba811c6fd0afe1be2810c2570ee9407e128838ca03b061c05080dca03726444dd5019830e02840b3901789de162c03f856e9aef10a46bb42c3885a22141618400a02b11d4809c4252023074c25d500f95ea003c009801113ad40363dd8b6aa017328c7024ed98d123b62804c51d199d401e0c881409feb18747fa5005802226da801c01113e940064d08ac09fff295448886f89ffb304c4424ffb8f2e25d27fcc32f10791fbe3f7892c9fef18f45994ff58a3a18427f9c9a512a6045a7f8c3571f3a3fbe1078c229fdb145c3054feb8f361d4a7f4c0c306b93f9e05d85f09fcb1e844374fdf925a3f7c60a4fad90ea1a7c44e88a10bbe3eb47414fe390ea228444f87d918553f8639487509fbf35bc7e489009fbb1ecc39c4fdb8fd22f727eccfa7128d3f5e28087529fab24b460a8931120a35bc7d38fc89fa7107c7e04fd18c8a0bc27e7cbaf08de2e227e6cc810be13f2e3f48bec85eb021c045827485df0bbc17a826c9f93140c2f74cc790ea331a7c2ca7f14e619147c24fc78fd22f927e2c3e907a22caa7e1c6451a350c4e407880d06263d1a7e0c0c11e02339c1ac4fbf883e072c25d4fbd88523eee06183589f7306d42714fb78026003c01d4fb58a3a184a7d9c7290f061d427d8ce250c253eb622d81a1187e16643378fad0c253a0e43a88a1113a3a0c3354faf8b6e3892742c8750d3e228444e82e30bbe37547428fab0326019c61f866f1f5b02847904fab8bbe1a7c31c860e9f531e1c6674fa78d161a1c4914fa5876a3e722fbcc830bed3e8e1d98de7818232144a3c62d1abd03ce08c8931128e03ca39dcce119c61cec6f3835a9f43170c37a4f9f8ea61d3c17082329f3b109c7cdc21706ad07c613a827303e200ca7ccc31d15253e5e280820b199d3e560cb86b69f270c741d684b890e30fa4438493f927e256a7c8c7290f0a1db27c7c5e10a2e13fa7c6c7290e9d3e2e3948cea9f13211c1c74f878f1621a27c2c86b07a20f5c5974f658432108418b82a11ec93e0e31e8f8187ae21aa7bfc0e5071d3df60a68c229ee718f47b94f7b811a022437e4f798342227a7bbc3d719f13dd65ed8bc50d862f42586cb0d0026003c00889ac800f143400389ca9ee70fa44354f7192e2312c6a287ac9edf2efc7b6c85317613dae4298bc09ed32fac7b3c85317893d963df89629ec70f5c4344f61987e13fc2cc859711393d7e0ea890b12d53d7634385090bdd3d6e5b386c316c93d665da8bb30d862ec27abc6750be13d567aa83a9076a2d727aacb43073e2d127a9c41f15653d467a88f53179e1b545e14f538d8e1b2c5e04f5197c62f343618bd8998b33145ef4f4f97be19e45ea4f4d8b6216ec2ab4f4b88de109425c4f4996921dec5d44f478b8e17144974f458a82151c41b4f4393ea21444ff4f41994a23fa79fc7bb1701)))) (q (q (ReplayFast.packedGroup 6 0x29fe5458a9700160024006918913ae2a1c7d48a9b1c1a23b472d801b221229fc3bd89b69c1b2a2c6608a9694ff3ea454d800d001600243e28c1b14a242b453f4a8b8dda466c8798aab00160024006918913ae43ac7068a8b150e01740928105233e0e3c6ea89fb119a21cc78888c6a33f43ac236849d20922a0a8cec8531461466e539864500b7016c014802721fd465e3c88552a31f1be46f58d4aa2a7002c004800d2312275c2f58fa91536420431a89fb1cb621b2706ce0d21e62aaa706c00d0012002c8c7919722a627ec4668e0ca2a722048a95199893a36aa8cbc63511ae21aa8cac47f125d463e00680090016462e88a89f49f0b21cc46788c69e7301747d48a9b21d6049442e877d1d3a29da25bd0eb096e239402f405da22a2a8c8c7805d1f0a462c53b405d951e43ac02e84931e71463e0058009001a0e5c88a8aa32312275c4e983b3215a29da02ec00b001200341cb918913ae43ac02d8029004e2a1c1d68a77231e0174013802b051a0a4c3d19182a327236443440838b7e020a8c8c6890bdd463e1c58137027a06cc32181eaa31b23944344d7b9af627ea8c5c125072e3a74875517d91aa45f27c2c39721d6002c004800d2312275c1ba83ad0766282c5478853155623647c25189824a3c5a856d0eb004e00ac3c990aca30f43ac092884d1556124c74e51858b7215ba8c1c2fd066d20864658821118d460603e80fca2ff0c7421a8ea0a2fb2364884517b897245e64429177994626ea7d4c02b005a3ea28bac41d150e43ac02e805b08da127425184a50976119c04181d322322a5a179c8dd05e545ce574888285e7124c46242eb85e60bac25c51718dbe230a8b7c8d519b945b60928029005645ae2268370a2d319fc443516791c233728b2c67f0be13e6e2188f9aa2c71a2470251618f1e1dba8afc9bb1946352a8aec4350971456e15a84189fdf085c7f74fbb88663eea8acc7b50035375621a80c10d1218b47e64ae9952e003400580091baa2ba28abc3050835320606086231902357a8aac8771141454e31c805f80b600b4014805f0c22429c2ef86ba9fcb23bc7f2515191e218fc437514f84b21dd28a6c52b0ee9452e04d814ea0df10ec83751498bbe184a4d9c90b1365446e01680270eee446a840c00d00160024513863521013756006800b00121a246ea85df144d130e1b784c306e1451e2758566a28b210446151438d1237c28a0c63b027144fe37088c6a27b0e7485ac0c1216944e63ff9138a27712342238412a2731ff4041513785fe0cd27dfc4731f7d44d633985f09a47234c691417b897e05ec25c513391a2388a2bfc57d0afe17ba898c8d3113d44be1268327061944b636d88c6a25723ac450512990a227d2893c9ff08ea0d144d84dd5801a002c00486730d1237545134125801a002c0048125224b27d4891c84f146144864268aaaa23f1eec54d511d923a010288dc5db0ab1446636f8c38a22f213c4fa5115909e2a3a889c84d13e944464788ce4a21f1db4886c7710fee096287dc79121f5442602e802700564416149829705f60cda87ac3eb10d543c618e826c9cb71ddc006800b001223c44768a8700361f1460c8a510f2629fe86289b6824b049487a8a9b14fe2a7c62fc8ed159b1e847324a7f8016002400690f113ae049472d8a8b14fe274c060910513f62b343e28c5f15ab2b541ac50f794a22212732c63f10cd317e5478009001a002c88289fb21e2275c21590f7136129fe09286431a36002c004800d21e2275c88289fb18be0fa4543843507d626dc1eb8a7f024a2b3442388d711da2184555801b1cca11ec54d87c5220d317e0928a8f18be3ce2878d0f1151d2abe18e8aae9cb7212431a8e5a959b4414092805d00b60e5c8848a7b067e2b34233910b91e218fc6725109872e04940148027221229cc321814110da079454383ad0f2629da884c00900160034092839d075e0ecc4ff8a0b14ee23c43d38974a20f086c3bd831d20fe26f425c5105824a440e47191018c7e346a87fc141027a06c40f54125951e049479c50fb805a009c02f903d8aaa40f42ac50f98c3e1d0e0e987431abd43c619e90f0a1ef0d148784125824a0024005800d21f227ec87d88cd1086212402d805f21fe23142df87ff01061b9487b50ff951e0494004800b001a43e44fd90fb038243fc04184a321e143fe424805b00be1b8c87b50fd8f221dba87dc8cd10863614463830b0ffa020c25290eaa1ef43dc35b50f9824a212402d805f11021afc87bc6391cb53e8e24688d9118d049654b8a8f1092211c016800d001600240158dd5151604944fd90eb21ee282c7d18feb15353e8e1e8800b0012003419e89d70d1243e43d389b704363e8c8228a72a1f30f4443488d91e7143de1a28a8300160024006833d13ae2a2c3448cb914a227944d0894714e60f5c87a8a9b1ea629dc3228d0a9907320c2f750f5908e00b40158fea99f30fa467c50f390a62a3a092ca8f024a3ce64298aaa903316dc33741259086017402d88cd113a2284875833d068a118450483d1092625d425b88c5103216fc79c90f301f2049404182ff09c943ce0148027072604dc18481db01053ce61e8805d00b600247888f39072613943d38309066943c642b8a7ea1df191409c50ed867e26c2875ca7f001a002c0048857146143a60da81eaa1cf0f8c67c50e588ba) (q (ReplayFast.packedGroup 6 0x39ec0338289045e316c2c9855294f70024096898308ae01e445090e5108621cc19a836b13b20a246589112825b002422b8077007600e403c8a9b025a22844218c6d150d04b6004803b007229ec096833d072104b6004845714f6139c4cb8aab1536260c03b807913fe2a1c44f8cb50b361f7c1708373184204b46729128984307a435480de95572a6c22b84cb14f6139a543c873150d132e22b84cb032206344508aa390860db254dc45709be138c1ee83db078a27d44ff8a9b032222844398a9f90aa276254dc00900ee07a442689d910e6344438288c6952f227c439884d13b12a3e0c684e2950f21dc2584a83832207a24c1c98314f70f144ff83dd2251296e0c58168930700244cb88e908ae01dc01d803900f2260c198832f14b636e444f8877108629ec1ca8e9894b7002465e87cd046a3c0c1b58195108622824c1c00911d2115c52d84df09ce29ec4c18cbd108606341b64a7b9b72227c4218391096129ce2d190ae896f1f9c564412586da0dc41f08234810723446d8405f886a223202ec5090a0e3082014c2190422308a013c3cd090e3a8a006c0eb0229002e3d1886e801343ac006800b0012009c0148a7b00ba0f2c1e489f513a618a4518405d8052462453d402d91e24292014c027001a002c0048029005a27d43108a30805b00a4013805d005a2a5a02ec00d0016002430f8a30805b009c30e802d1f522a6c006800b001221b443588e31cb627ea016c029004e43ac006800b00120f5c4e98623146100ae08884c080533ea454d80270c3a43ac006800b0012289c8538673005627ec01680291106294488a8aa300ba0f544db90c50ef6446c54f405da2a621aa014c009001600340138029144d00b6015861d00bd00ae30e90a7001a002c00486a919922a3c016802b1545016e82b8c62805b1874006800b0012332425b8aa2805718748758a970c4e29cc1eb805a805318748538fa9153643ac006800b00121eec3da89fb153e1aa454b8a8f1992189c5518a7311c23e02013d0eb001a002c0048083004e29cc1eb89f522420024006800b1f522a6c8758083004e29cc1e489d707a626dc10d83cf150e0f5c4fa805d0efa217451d8ce31ae626c4651849d00522a7c77a88cf1af500a6004800d00163ea454d90eb0106009c53983c913ae0f4c4db83d713ea01743be885d1476338483e40279f522a6c006800b001200ac0138aab00524562013c08321d6009c53d800d001600241e591128057020c875802714f600340058009079627d4890808321d6009c53d83c5150e00ac0e98a97005a45b45418f3900ba00340058009079627d47d48a9b078e26dc3be885d148a245c5208e2110e600a4468801b063a3a6c6f284b88057020c875802714f60f14543802d22da2a0c79c805d001a002c00483cb13ea3ea454d83c7136e1df442e8a45122e12ec2608475063a2aac54f8029805a21cc0138a7b024a00a4015837100ba00340058009010643ac1e589f51f522a6c1e389b70efa21745228917078a1fcc8ba8a7f919e2312016c02714f60494014802b1e2e0024005800d13f6017404190eb004e29ec1e589f51f522a6c1e389b70efa3d0442e4027801200340058027144e00b453f89fb23160024006800b144e42046af863921f542b60db80fc9c1b06dc0b44d5f8c72459a69ec81d0e4529fe7d48a9b086a29fc52888fe94ff29fc006800b001234f454f918b11023ea454d800d0016002485689b7218a18e488d805e9a7b336c02e8fa915360034005800915d22a8c85689b7191f1dec8624ae98ef2217253bc78f19fd00b6004800d00163ea454d90eb0106017450583d1079a27d44db877d0436217451d8ce306ae107402e800d0016002404190eb14160f444fa8fa915360f344db877d10ba28ec670802d13f629dc89087b31c1a44c253bcfa91bb62a6a016c05d001a002c004808321d60f444fa8fa915360f344db877d10ba28ec670821b14fe1ce2013cfa91536020c02e90eb001a002c004802714160f441e689f5136e1df442e8a3b19c634f2013c0c11f522a6c02e8a770436321402e80c11f522a6c53b821b191e26ec4a684b301060d44082825b07ea0034005800906b6268c6168d5f0ce6009c31f8863152e2ba40e9867513f6046c4d688751142227420e87b3098209a439c402781823ea454d805d14ee086c259808306a2041412d83f5001a0024005879106b6268c616802d004e15648b98a9f0bb62a5c6ea916713f545ce7d4908b153544e64718e6494ef29dc006800b001243ac04183d52249447e63a85f2a1e710c410e835e9e73107c53d8125005200ac78bc41d06e138367d48a9b001a002c00488730f7627ea53fcfa9223d020e53f805d1f522a6c8758125001a002c004808321e62aac249838f1c1a26dc88489f51e7228ec6518ce322e644e443d8f1715062b044eb5139918a231c0df9138a2e73ea454d800d0016002446e88df00361f148b951098f22464a706ca7f21e62aac7068aa30f4e45f46584e0da30e29fa041ca7f001a002c00489fb01062aac706918d2225383670687911545383653f9121010743ac09284931412020c0df838e810743ac09284931412234c439838d118a0c240414a7f801a002c0048a31001a002c0048a7f222d33062e988329517074c08a4a7f801a002c0048a8b152e29fc4fd88e31981) (ReplayFast.packedGroup 6 0x41f480751d18c622ba24cfc7f3133d473e00b80dca39b1e448c651cb8aae13b429051c990c60e3a8e3c63d209d0b1e16382cd09814476491911ca38b0ebc6ea50b7867a42da8e1c7bb11fe1ce420e820b06d547060fb8234a37f46ec42551bd8f1a20da8ddc5e70bca265a8dcc297052a07dc11c51b78c961eaa21cc4390d22221a8dac091011e01540a0813f013e03828d9c3d710d9389e1f1904498c30c546304dbb8926231a6acc09501261fcc6dd45f99612389c6ac85f8a3631e1443451af8f6e45fa8d6c0c106bd46ae2f3816510fa19aa8d4c5010e9d469e52f8a5d13ca328c2f783c1910614041e04e458eb619ac425833f1c8946960568e450696265a8d1c4251109468606f8370a33f10dc25c4c118f1230428cec31d098141e6278884a9c670dbc04f8ca69bff2344450475b8eb635526ebc165083104ce3dd873881c704cc0714dd18f8a2c626dfc43506b1248630589210c25363683c85ca9b031f147198f1c9a0b1a244f4475b8eb637fa4f4c7b713d123f633f88828eb723f458c87330eb6025404780590f16360431c87651a09360604a809300ae01646e88d8091fb1ccc3ad80950126023c02c88fd0eee1dec57886450c722c245768b052316154c42f876901820a541f08af49a0b462c2a948fd9612341457a88030e661d6c4878847107e015c02c87310fbe2484092841d1b6623f46168a5311fe363459048fd91fa3872682c75b0c722c143228b0915da030442f4c458c8a18e4071475b921e211404a8093011e01cc038805700ea1d6c582860f0166375c58c919d162a1cc46228791156e034c2ab8397201e08e43b48dbf05222bc43bd907d043634128cec845121e1d6c81d8b049baf37fc68d88ed1622235459288e1164223bc422890f0eb62c1430787a110da0e5c62287bb16422c0441f807300e2015c02a8075014203340698aed201e11ac0e984351832375c8cdd17709751d6e02c85eb0e52462c04a808f0ab21d6c2a8518b89e614828c4c1650cdd461e3ef889c9c6730b452988829b7f015c398872900e60ad46d6883f083a01647198b211142228c3ef88e1119e36fa719c847107e107421a842b16022bf4209848d090e38ca8becebd04b145d621a8ad4a2e7050409f809f020545b606c860ea2b31e8c8a9c3d510d144c6226833f082544a63da87aaa24f245c25c5123802e037a890d01b0801444e1b7836b0326444a88dc33f06d6445e224844b00cd44561a0872d06de0dac3a8875303261664889c2e300cd43ee1a5834d13fd43ce1f083e3008d43b60238552a1d7106c0c48f3c9e4f13f479350e58b36065c03350db867e4382857c44f113d42a643b88a1113a114462c50a79142229442088430c261d341b850a58bb618cc38e50938f1e09343b75081892e231a82bc8d310e63f8e3ff8fd9892a23127dbc8d919653eb657c8011001e004c4ff4fa98bb623cc3934f79804a008c39f4f398ede3ce43b64f418a5200f279cc52904aa00f240cc5df103234e279bc61f01863c0c795cd210be13c5e0558f109e272bb40088013001e274a781c1d10d161be2742c849071a0e440de80fc9d07064c06e4e7b918e3c441ca4e7986de02946534c61863624ba004c00918c139b60048e849cb7002486d4de5801242a265ac00919690076004801c997f002465f4db18012424a6bdc0091d05357e0048fe2998f00246634d3780123eda684c0091f5933260048f3680f3002403c4077801201da01cc009007101ee004807a8077002401d403d801200f2564c009159132f60048e7a8fbb00243ee4cb1801239e2653c0091cd931ce0048d3698db00246844c59801232f2621c009194d29260048a48834300240d04c2b801230aa611c00918852a6e0048c5880cf002403340438182074c879811b1fb2247402149ad938e1432473c1970316105a25bc84718e50d861b0863922490d860048c23138a26b447387b31086212401e8037132e183c3058a310b322a6c65e801b06c222846368557222e0024518884700ee00e401b88e5119a238c3d38861141607ac4ec89f7136e04fc25b86cb14b243b406e4a9b8012239c42489ad0c16166461185010c1e27143d98843007a00dc06b819313a6228463685571052006c6588a19122e448c4fa88e5119a238c3d38a0b13b227dc4db831d153641a2658c7770e6d31b600488e700f620ac2ee88e32249308e4d68849224640ec4fa4c218c7603721b0c2e310921f7c74385190c16184c31d836101b926b6518911711ce22544c1c6391a35239e51891171462002461086b300ee1aa44cb86b1184607ac50589f700f6239c2ee869f135a19cc00d8843007200f401b86c3130618e42ab87a7136e0c7409c89d303a6189c1dc86f9141a245c2609069083a2a6c44f88cd13b1308e004884311ca3de2610c843113a44944668a96866f0b6c19b4a8780123c4a473c84311ce22746db8a86955706240b34a9b88f6449a473c8e7152f46744ec48e78d3e239c0048f2b1c6d2a1e4708a7ba2262762473c8430d52239c44e412d825a234c4ec88e52225260e0ca86b70c12181c2a844b7801212da096c0091306115c03c812d14f60f741ec89f5066a0b7454b4a7b801204b44c1845700f2265c53d8a871086227c16e859b066a019c3ef8195045e0dca543c009007a01e401b899706d60db416c8195066a))) (q (q (ReplayFast.packedGroup 6 0x29ce43d8db2862335e45788b01160a17e4588875b155a021402b805514da2bd420e846715fa212c67d836f07c62bb431681d3152617c42f786ff0df212ec1888317017e15f44918a7299f7016458a805506ca029482e80de95fb21ec6e34af5960a17e4588836b06e20f8c0598aed0c5a17c2049c08f1602016458a8093163a0eec578822f1b41024e1cb8b0100b22c546bc8af107724174576408f95fa01d40398071201e016458a8093011e2bd458e83b5073e0ec45788af916021e2469a4af580ea01cc038900f13862c142fc8b110d1233ec5768af5128d33ee03a807300e2403c8e58b01075a0e645788cfb15f12bf603a807300e2403c4e18b050bf22c443448d53163a2bd44a38aed0c5629444d091cb160210d41ab820b15fa46d41eb8d8a95fb016458a875b0c3a17bc2808fea95eb270c58285f916221a2450ac9e514a2220a315c9c3160a17e46ce43899b86212a048c389163a285403a807300e20e2458e8d71201e2bd457689c3160a17e4588862b0d12220402c8b150eb6015c02a83f7085637442348a5113ca268466d809106ae217410587771fae17ba048c07500e601c480780930122023c02a8397073e0ec457c8b01069213740708387026d2bd657e8d7115e92bf64e18b05076e03042fb8a159ad62bf22fbc42b15a90e264e18b050bf22c44344807300e201d41c480a3069a02a41a1834915fa403c57c842b111629444d085f715da2456060839d06b117de048808f21dd0e2602c8b150f3617e458889c3160a1a242fb833f15fa220c52b8917067a2be41c48af1122a2c644cb8b0107ba21a446c8d90932f10945574915867a241c5808d5915da000c432c8d51d3117de1c485f91622270c582868900b22c543ad807300e201d4807891510ca2bb431680c1142a1d4c28085f70eb60e2448a8059162a2bc44328aed13862c1403a807300e2403c50a875320aa10ac57e834b0a26265a50ac0591429219603a807300e2403c4e18b050bf22c44344888120da2c0402f8a5113ca2192836c05501c2024c048808f00ae0fa409b907d070e0d1423484dc90cb270c02a80e10712245458285f916221a2402c8b150eb6024404791bd20fa475c09c8865161241b43a951d780e2040a83ec05501c20244047807120f946f602c8b151bab0f5c82e438993862c142fc8b110d12015402c8b1501260244047807300e201d43ce8d79201e03846ea8b0107ce0a5c14a820b110629444d091d715da0e248de51d781821d041ae839d08562be41a28afc9bab01d403980711af2403c02c8b150f3a270c58285f9162210d460c8a511342475c1cb83eb1baa2bb28ebc0930122023c14b829504160d741ab80c107322bb457c8389871204da8dec0551af20384048808f00e20fac83ec103026d35e602c8b150f3a024c0478d789bf303641ef836e9be710d46fc4d79845e35e26e8c42b1109371643d884a9387270c6aa4d938f0e1dba6aec20104b1270e02c8a9d162924864778870812b23647b9405980e601c403a8dc5164a02545768d551aba016446a8b191b2637cc8078dd114a224846aa89c3012a2bb47c1c3eb1a15374603a807300e202545768d551b2637cc8078dc5164a016446c91bd1601364e6c98d551386025457683e31a39364e6e28b251aaa01644668b210bf22c44582868911aa2c644e188d91602357404a8aed00e601c403a900f236a017c1f58a511243323c57840599aaa0164490807500e601c46e8900f00b22c846ae8d55121e025457689c31b263e0c7b9886b20fa2c041cb80b322e9364e02c8b21163235544e1807500e601c46e8900f1aba025457685f916222c148da868907d20fac5808af100be086c3bd8d929ba3355404a90e715d935766aa890f1b8a2c943d98dd10f7635726e8cd551b8a2c9446688d51ba22c824e1c0951385472e1f48645236946f646688d51642306c58c51a583f208d24d9c44d114510fe4d9843ea0fb0244047807120f9461e31d860e8c4b17e45888625161143de21a90c521ed41f68a0860f0bc6040a6d6c247071931c6053866a80b331c46e28b2510e61ccc6d6805700b2461a703c3df0c7603647774c719b8a31c45924d598bf22c440e9833f067a2bf457c8425074611bc8cd8884848712ec26082ed0485337e25d84c112460bb44cd824298fb123446249218f421ccc66f485f8f4e15621aac3e1121105ae43988d31a2102566aa91d702d60254059835515ea1ccc6c58c7d04aa0cf41e58aba86ab05ac58280c11aaa02563998095011e01643c88b0910be472c2ac416b9b5a371459285f9162201cc03880751ab22c743188d8b18fa381c12a824f15e21df40b5900f124230b41aa4921843637145928095012641f439c8b190f661fcc8de416b9b8a2c94399875b00e2015419e8921132e178c55f8d8301a60e1443d887902d602c2490c5e10a2224826accdc5164a1e4431c8867119a2c8404a808f0ab214442808d59163236b42fc8b110eb601cc03880751c4a475c578877b1b0219e458688790bbe19bc8d2884aa3af33ec6c551d590f2230a6acc8d51ab1474e2498d2a9c0f0e5c1df83bd076e2bc45808af509260cf474e4c7d9aaa1d6c6e28b25133e2c642fc8b1100e601c403a8e0719f61e445808af10ede1dc418e877b0fce14a463e87b5101e28b451a8a13122e41a4236838d0796) (ReplayFast.packedGroup 6 0x480602a86a10d3a019a8ffc8490bc2178c1b78221007147f6439887517b147ee1d780b4a3f31cc439789f4a3ef1cac39689f4a3eb015472d889f23e70b841b8500380aa004c8014dcd8b7616fc6e64e5380aa1b8c3728e52a3e32c2449151ef918a35541ca51ed80aa32f43f051eb80aa08bc86487530b32444a88bc055222d47a60cb8466a3cf0b8c1708372a3cb40548f1d1772345363637a81811b1947863448d56a3bf01543c885530a9e191402351dd80aa17940338c2b0ad6199a69ec81b1a79401602a80132009362602a83910ee236243b751db9d3e20328ecc18b1e593b8e0e08ee2a3af211c3b88f0b23970c2412c51bf8afa1cda355c0550d4e1aac03351bd8692005463583cb013e2aea8ddc0ff038546d602a851d17fe1d3c3a98daf0b360b84033400b87ce23bc005502d908e21140df902c9257006415a41458f261dba05cc923120202e40a2892aa353005c07e51558ffe232a796c1b71e59452e3db8b6ca2771e0c3b7513187562d7288fcdf116d9441e3db91a2834b194c32781a5229543be3fc88c2a1c7015441a8833065e176465881a11149430e07a8076a17705847358076a15b092c695499585321eb24c5c249052510be12b876e83071a246ab8a53144631546288a4b12e238845288a1314aa1eec6c087bd0e722034407850703e60b042e282e9209630544c5899512020afc2b3814d017240bc21786f30305424e4298b64a0fb2db43f48b72a0db0b7c20950678c3e1b0c37a5029972a086c5a34ec99d922d127f5c399075a2d127cdc6710cce062c0b34f8f80c21afa7a3cb970f8a2e52798c0c10bed3cb605381669db301544638d891185397e5b08b5d16522d7c722c3a308de404a71ec055001e3792701ced9176a19fc5e74dc78a6a14e42ce4db58b1a15ba6d9cda70ce2199c0c585930d7d369e2d685890bb9369623286710cce062c2cb86be8e8718b43a14da384960e32545c0c1075e2a2a6d0c19308d536760df8d549b2301540088013001e27ea6c5c5550aae16442904d89837a31226bcc21b1bcd35ae02282969ab7011414a4d55861201ca6a9cb77238a2caa039c05500e534de76c888299df1ed48614b1587762c52508c63114212c863df90e28d7301540c380668d6b1ad403186b8963b02348334b19875a441a014c02300510176011805c962b18c47964b11811240a2508c3bd14212c261d68f9a960b1fdc8494b0190f644ea57cc7311e612bc643d8e5e95db21dc898450b89d6142a556c34521752a763958f8e94eb15542d7855894db16ec3c8876c927f0154008800f0026282a487ca7504cd1d6e02a87fd063e01d43b84625814e42b22fcc415072a06dc71e80fc84cf0154007801300222b220d3c24f16ad02461eb83d3169a213c5ab4085819a02c203ac05519dd01ce0088d3680e32fdc02cc8531795015e119875480ab016458a878700ae01d403980710c4a403c6c5805507620ebc58e91bd15d901565848db31aa62c7402a8b21119a21cc2fc8b1100ae016458a80551642354c58e8e03163201d403980710c4a403c54e8b051b1646f457680c1121e021443488a107aa1074578835f063a338c0d340858416024404241a793762a4a048c07500e601c4312900f00b22c543ad87530a3a2c146c585010bf22c444d28c8b1aa62c748de8aed0c5a35d2042cd8b00b22c543ad820b0ea61474582875101222c6428087b31aaa01d403980710c4a403c02b8fbb0bf22c441058aad010a29b48de8da515da2bc431681d301823e6c18e911f129a26ec5158115023641a40d38267062635843f68f4680ab362c02a87b31ab62c1449f8aed237a355249fc05700ea01cc0388625201e17e48e28b1080af2c046a98b1d00ea01cc0388625201e015c6b58aed073a24fc57c4d6b80ae0e5c02c8b151aa6417458e40579aa62c74580805707a2362a315c44722a9015e6b58059162a354c58e879b160235e402b918d1641015e03a807300e218948078059162a2c2454e8b050f361d6c02b80550c561ecc4f587510482082c1198741002a41f45764d799602354c58e893f80b22c543cd8ffb12ea2c64472893e9ad72c246b58db29ae31a246f34d6b9aa62c747db8b009ab7016458a875b19d518963128b011b4e35526acc3c509260e3249fc93f164133ee20e8b2581660db257ec6891cdd18ae02a87b300b22c543ad874f15fa147458246259b16016458a862b0c3a189458e83cb19392bd619e836d071a107423684b88c572c246ad833d00b22c542fc8b11121e2a743cd83cb160a21a482e8b0915da074c57a862b140a279457e8db516412bf602c8b150bf22c443ad80550d121ecc8d48e6e95eb00541148ca68c5717e4588875b00e601c403a862b0df21a2433a8b21161a21d48df462b8bf22c44365862b164929ce21a8a1d87320d5a4e1c34b109524fe3db80548c5717e4588807300e201d436086c3161a21e48dd8e4486230d1424e838c8127005406e409180b22c543d987cd00aa2c82047c873143901565848d5b1612015404783dd1b4501566aa862b14ae245c52a8911149625c452889e5012617e45888b01011e0d4404889c3160a1a244408059162a1d6c039807100ae015403a83110452362457c83cb1612187c2f880b306da119c1fb8a73109646ec58686c31e061be432881d30396026c062893f029d)) (q (ReplayFast.packedGroup 6 0x1f1c15b45ff9082211445185ff0ea91f1e7998d928c2f05542f185e114622124422861700c21f1c44b868304120adc181921910472104342c7ff11891a0e12a8e8c8c2f211465a8a6a8c07180c22e845f0d05180e424884106e2208c3008cb5114505560aa9218859310640dc816882ab180c1648bc51cfe28ec4c985e30bc228c42ef8bc11092210430b86851e7a019c90e8413082a0acc0a1818b02aa487c0088bcb0ff2232c36086df1d861942411c84901b60dc2342d21d083a0b245e286030c2e39fc51d8ca30bc6178451885df1782212442088450d0a11440cb8189031e2f2c20d8885110e07e43d986790eaa1d445e185fb11b636ac41187268d0b28c43ee8067044e3eca30bc5e30bc228c42ef8849108221140318065199207dc0fc885116f612741ca8e0d0835180e1648bc51cfe291448b8a41196e28ec6718ca30c2e178c2f08a310bbe21244208845178e48645808bcb0d0a30343d98885083a180c81c4f3d80c20ac42098419094205a2301c7b31796178c2f08a311092210428f860306e22d9460c8ba1091a104c15887e0981b210442485df0bc6178451886171cfe28ec6518ce3148232dc522891705922f145e3921916022f2c34287c7908a29aa222c4450886019a342cbc1160e2a3410581f703f2088c1148b4d16ca1dfc3428ba1091a104c20d844502d221440db839516f51a168378c19063a10d46a587c704ea12e4260835f0cf21a14485819f021a25ac0eb4b01a4322f1c1648bc51cfe291448b8a411c4228ec67186170bc6178451885df109221044228f3d16022e849108bc3181a082c0fb8223044e08a45a68cbd16ca1dfc18e92291146107422884b9152628742368b3316f6106c1ca80f902d148a63d98749101e1f9c3b74c0d90923cf45808ba11082211460792290f6632d460684510fce106420981b9093e48ae3c3890ea453210442287550a3e17fc913c8a3244b1144911c44f00cd488642088d10d52486e450889d22e3114465a4f3d8bc617845188841108a07e415881ff197a1a0c22888a311421ecc4698ba1181e30343f38d92981b2114407831d169a1e7c6064c0f908a303a79ac55f125d1a0e4228067196a3cd2164d21910821a0c5e582c91267233c90f8c73089e32f2164cbc70f6a2f1c3bc82c910921a0c5e58b01174239fc5208e2119b6177c5e08acb151a178c420921d0826106c576841d08a2113c0a18b6500ce3cf40b48cbd118e232c0cd88d10fce2f0c406880f06360c54825851903a219ec49980b3017a185431d8b328d070b2473f8a3b1946338442c85e30bc228c42ef8bc1109221043418bc70ef21f1444288831d7610743398bc30832104c55681b902d2061c2468ba118362d941b8836d041608841f9873f0c6e3b3e28086148d07212442086830ff21fec3dd8011110a128476746839782212442088ff0f76107475d841908262f0c0dc849f11b645c400842c99cfe28ec50f8ca30bc6178451885df1782210414c82b3109a2f3490d8bcb11fe1eec6ab8ebb0f5a1ec4342868317861f9c2b182c911b636ac46184a10dbe0042164c7bb147633845838acb151a2f1c3bc87ed0e720b246b7892d03360044858921d893a3a3290dc84d179a178c2f08a3103fe0ac415982991cfe28ec50f8ce11092210465e921f178e31543f38e8d093a487490d8b4ca43f233c854521d893a0c44465839507a63c4290dc7e7108221144658dab119e2f1c8458b65242e291c0dd82669cff39fc746521591fe1eec70d50eb8eee178c2f08a31108a07dc1248b4d0efa30345e24e7fa1d61ddc2f185e11462211412a8dc90ede39fc8759215243321345e652158eee178c2f08a31109221044228e6b04aa37243b787f3063e2f1c0db877908362f140fc8c0ca1d7185c42c85e30bc228c42ef8849108221744268e8d0c3a2f3424e8e6b04aa43ac90b8e3d037e06dc0d880f90212106c56e921505aa2d943558eb3222d485e42088450ffa232c2dd8774a1d71274159915521d62ab2858c8410dbe42c290ac49d062248445d08add1cf63c4407e88d111b6232c0db8bcb178e1f9c20d84350f6e0a6470d8884a4230f3c56e88df1cf5185e30b8b7b073e48445b24617872e178c2f08a311092185c5b283b507622d345d082472427121c1c64617872e178c2f08a311092185c1c8838d1d0a121c06c8ba123fe0eec5a64617872e07dc1238617169a0eec5d05211872e0e941d58ba11666110486d520f82d2019c0dc844f0562104a906c8c5118e0c142df800ea1cb03348c3405580aa4392879c05521e5444e02a9112a237015488d50ed80aa43b2854c0552151445602a91149a470154691400980aa0022736c0551cd9396e02a8e5a9bcb01546f24cb580aa32d200ec055003932fe02a8cbe9b6301546d84d7b80aa35ea6afc0551abd331e02a8cc69a1301546844cc980aa3322008c0550021003e02a800e802701540094cbd80aa32f23eec0550fb939fe02a8e7e996301546584dd980aa3762639c05518e531b602a8c6c98b3015462c4c4380aa310a524c0551491068602a81a098570154615431f80aa0c7a611c05518452a6e02a8a9a808f01540234c4980aa3122033c05500cd296e20c84130372296a905c78d0fea48262958772a40f214c5fb520580aa01cc0078013002200f43b952038fe6267c3b6852b00e9) (ReplayFast.packedGroup 6 0xe441c78fdd094a01d425180cb002a093c3fe9039108a41a69158abaa0730f2419e80f707220e3c25280750a56032c07b833d07920e441c784a500ea1ff41278015207220fc3b68787157540e619e8e4115753f76426884f1799373e426884f1b9e2f32078c67501e217ba6e7c3c9067a127443d8311071e03e407b825704aa01cc3fe8ec30dc63f74224844b02d2373a7eecaad021205a403082b49e7b2d6c5b98e0117d53b0e24e887b11953abe19488369beb0d0c1a089d891230bec19a47f18b36224447287f109c6137c0c883e900ce0b5c20b84131d5e06bc1a6869902d11fc62cd889105ba019c0c588e7082a0be46fa47ef8fe21fba745c3cf18fd39fe06a836c9c3b093c1c84e0d8cfe194a6ffc45508a6019a6b9c4b919ce0d5a6a0c3d707aa011a664c6a910e637fa648c7a70c720f5443643ab87562cbc1d28b2a87570ef41d58b76981b31cc1238c0c981f18e48b74c0d913e22743588e5a95eb21dc4254a6b849e124c6488d2b01f2211c60e831f19fd28e61118752904b328c02847c7863a41a22ffc22106d51166450889d048f1f4c72d4155a432178c2f08a31109221043e3815514a2336c57a8bc7181a17fc1cb845916f6124c1c6838f048e2d341da83bf16ca2ccc06c8d3a8bff216442e8e8d09260954908838c88b30e5c2f185e1146221241cf83ab07522d945998b4d01b2302a0aac7c708b22f2c2ef8bc102aa2e3c2f185e1146221044228a39178e17fc5e1867900a23aec702841d16ca29ac3d988dd118e23142df87fb0f7600445e281b50452138c41287508bff237442085ff0ff61fe40088497227d28e63e38a3914d7124c7464a399d1a1f1c22c8bcb0bbe2f040aa8b8f0bc6212442087b71d7622146e88bc3083a2d9446f8283078a231c8708f109047011c2a847c7904628e446d8bc7181a29ac52889a119b61f1a606c5e30bc228c43bc877f178a2d341118c0e94d7208c51c88db178e11645e58ba102aa441c5c747c788b22f2c5d087c710ba18742f185e114623a344118a3911b62f1c0aa8b8f109221145298a571446245c66485e30bc228c412a88231472236c5e3845917962e840aa8b8f084a21244228a6b181a39aa664ce8d04aa10943f387b71d421eb418e8299169a1d241044c0d90920e342f18841108a3ce43ba88cb0a661c0c788811f0c2929ae12a88b7094a1dd42958a6a9473208c22c88590bc61784518884511f628e4746482388b22f2c0aa85e30bc228c42ef8841108a208c5e08ba1171e10945e18051149625c463c8679181a231c461830b0ffa00442528e8c981b2e845c78bc1181a1b9c04087fd0b7623143ba8255094d30363608b0715962a340df81c11cd62dec6a2846f0801208e22c8bcb02aa2e3c2f185e114622bd44118bc695eb178c2f08a3115ea3a323e3c5e30bc228c41d883bb16ca2d3411087c695eb211451cc255133d208e5d08425109221044228c7714a2295c4d0891714721b7c3708011104629ae008807509460c0c5bd8209155e1d245a64a39918e230c1858a390ffa004251cc4a51d151a0e35480828bff21048a288c503821b7c24a801088b305542ff8ba115ea178c2f08a31109221144268bcd11a6415c5358841056e116416b889e8c2f0a6410445ffa4322bd42ff8bc50c2e2f1c3bc8155171e21642f185e114621a0c5b287c71d1a095451c885d199203643008e8506ca3032664c61d10922c041b8836f197a396c85e86150b32020a51cca3b148a264448b8a388f8f21243e34a39971e178c2f08a310bbe21244208845041228e420e83710c02228c45082d711a20adc040807d1e660c0c37388ca9473178c2f08a31108a2124104829910821004236846f16f60e341e383c9169a2ccc73d831d11a22a4c5e1468394622124422868304120a641d88779083e1a0c42c884910823a34664821b169a35cc1ac80b31c1a26e451c885d0c3a350423684bb038a043c59980911ddd38366258c79080211b41c68e6b01223c4446587e718a935ce7468859133a338c63c8a3b080221742368d41871a024473d88d115b933263bc8d4095eb17fc5e28617178e1de40aa8b8f04162bd45b28cc9174235066b989a3185a3872664c841199232f422c82e11a82227a664caf50bc6178451881f70bfe21244208cc911423506469921899930b7c428823b16f634ac249921895eb178c2f08a31044a32f457a8ba102d6486257ac5e30bc228c41108b4d044a32f40fb85ff178a185c5e3877902aa2e3c42c8841077621345e68af510ba3a3430e8c0d1cb60da4621c5190c29303642488411142234456e90bd21c12bd61058a3b148a338448b8af51fba228a57ac31d083a0d8c1b48aaf15ea2dea30bc8410c2e1f4c62c86b3181a2d9472d88a1119e4862606c5ff178a185c3ea87b31082310c5d081550bc617845188845181a43ac4cf9218981b2e3c3418c0d041635046b94c0d9092211410482b71e660c0c90c884114fd185e2f185e1146221244228617197a21345e68db905aa0b7c5354b019092089422e83708f8f0e5c1de836f01b22cca3a4c20b044235cc5b246179b6e48622ffc5e30bc228c42ff8841108a21247c58229044607dc42c87490ede1dc44268e8d179a0c7c2528e6b071a06fc07c8d2307e917fe30b85ff0fb205542f185e11462212442287c714d71a0c10447c783fe))))) (q (q (q (ReplayFast.packedGroup 6 0x128c58a8b33151a2c1c5658ba1171e441c64683bd0b3e1ff436f8047169a44cc5e5842502fa35b425c89bb1946264465c91a30586100c2c28177121627f429587fd0ae61ddc3be913f0ed915ce36f87fd0dda217430e862f17621a4c2e78f0d1e1e19242b985c09adb1ff4187831d178e236c2e98d6c82fb109451d8a451946264448b8cb923460b0c20084b9097605f42c282e9038e24ba76fc31d1d4135fe0c781e6962b00ac251849d08da0e141418131109e21645998ba115ba2f0c1de8c8d169a33645e38d7f0fe63b7c36088bf21d62f2c6068bb1220e1b8c5e086751629441e009800f002228c2875c3bd171e404c41289bd1782336c371885d0eee481276fcb8f1c46230c5e58879104a2f026bfc3bd109e2e3c23688b7117222cc71b8bcb084a404c41289bd13762f0466d8ca31322217465c84030eee19cc3448143240a20645d8443f84ae01cc3fe8ede80570cf41c2838f078e0e5c1ca823d050604c4427843f04ae01cc3fe86df1d8623245c788d111b62ccc5d08b4d17962f1c3db84250efe0c748d18a5114ae260466d891704e600ac42e443f867a0e141c783c7072e0e54141813106a2213c21f90ea996f29045218a450cf632dc488891704da1bf46bf904a887f1b0411e885904ae01cc2cf87fd0dc616ec5998a8d160e2b2c5d08b4d15ba2f0c5e081d3220e23148a28881119e2f1c66c877f063a21745088a41148a19ec33b8cb7122e09b42608d7f087e248c2398471182945165e18ba1179619e458aca11162a42f489fc7291789441e41f88730eda2f2c3bb8679142143ae19e8385071e0e5c1ca82830262213c42c825700e61ff476188cb107e21cc43c8b8f178242f45e58add10ba336c5e18a5100a210945d050bd8eee243a84ec7f91aa9108e211904a88ab11540f44cd98c621dfc66c87c6904b10948098825137541a60ca80de9c5b0cf41e38da29bfb380c4434de58e621cbc01c4d87994e037c657c06104692a066518eba8a9b255452b4385909e385c1c287770a9a2f14394860d8ede095c487454d867a1df43bc8b4d178e0f1c127920b1eae38f21c2c54d026203f4055809f002a385c19e838509460e0c1c588bf1c7a39042dd8e2c870b04c44278b3315022e841de854d0d8203f405580a7013e385c0728dfd078e0e145a68d87179641a45e18caf213a2314720870911b61c0c5e28bc71b021f1428088830c1a379284ec3bd109e20fc43d87750ede2e3c29d8533197218446f24caf8db62f04339867f195e2ec2834c6c1142219cc33c868917822ec443c86e31f633ec43374d8796660ef442c8873118a390446788d1178a2f1c56e8bc3162a47440e986731476290c67089531b0e045428085ed0c262ec26fec6c101560cf47ab8e9d1c7a1b7c3718bc31782284433c867517962ec44398e41157d2a062a6813101fa027c4278b33067a21642498d63078a2a045a68f5717960efc71e86df0dc62b745e18bc10cf2217451d8ca3110e10741b6454d826203f404f8015109e385c599833d10b215346fe8ba10926358c1e28a8111922d345e588df11ba0efc1b68add178e107481cd09d10b9153670b87771b9e15342958e3c9bfb04c407e80ab013e213c5998dfd026203f404f80150a9b385c19e854d107e1ca44658383071638b655d87950ee5153670b854d067a1dd49158385049e2aea6fec84f1c2e0ef47618b8f0a5638f412b84a322aa20fc439876f133e2f2c29d8533178e10943088c771bcb2ec4528862f1c59373e12b84a322aa20fc3b7454d84ae128c8aa813f907e1dd2098c33d07923f7481c813101f2385c7ab8de5027e01ec12a8731229913a631b86ab0c1d07d6114836e827f04c407c9039067a0f247ee8f571bca385c4278dcf171e0414274872f0a5a37f4785877501660364090811d0eee08f41c5824f169a07d45d083bb0a9a1b7c371813f178115364278b4d077614b478587770e5e232c43c8bc10a9a04fa0fac84f1762216425981f51196282446488791796237c46e8e0317f22f1c2f88d071be107d64278bb115962c1c54688590d821b7c3718bc317f22f0433a85f113c231d4645897114061944817864f0dea1be40a5814d0af207544b38969184a248c14f820d03e93d5e12b84a3071937f63978fdd026203e470b8775049e37f270bc7fd0ffe38f26fec33d079204c407c872f0eea095c397801920d104c681c8fdd07920cf41c8838f1c3a095c12a84a5007601d439787fd026241a227dc8fb118504c67ee8283109e0f2419e83912072095401d838f094a01d42968ba11c3a2d341dd872f0ffa1db43bb80b301b204c427d85e5178204fc36f85cf0b8104fe4278bb110b22f0c5fc86751bf904c67ee83c9067a0e4481c825500760e3c3978131117e212a098c84f01b23f741e4833d0722095c81c825500760e3c25280750a5a2ec40598283174238745a683bb0e5e1ff43b681310c3a3cbc320922b0a8e2f1c5e18bc509fe2ba42b68a3b178231d47ab41319fba0cf41e48e1d072208f412b838f094a40e412a803b00ea14b44278dcf171e0a0c5d080d90262035439787fd027e07ac2a6d22b0b9e170423285508263213c5a683bb0e5e1ff4296876d0eee216401f813102561534797922b178e2f1418e82730f6a25fc65b8ca31482468c42e8bcb1c2e2fe266cccd910b940e61e4833d01ee) (q (ReplayFast.packedGroup 6 0x21040488b4d00562d941da8d6d007e1ff43ff87f30222441c5e38ba10efe2b643db8d2f178a37442fb8b3314a202cc0608cdb17623fd442e403f9ada213c0158b651fba21ec5c78873179610ac0488b4d076a232401f902314a226845608787178900fe41f8fdd109e1dbc3b682551fae236c46f8bc7007e2e827ebc84f00562d947ee887b171e21cc5e5842b10f22f0441f8091169a0ed45e1867900a2016c528821b13ca2f147cf850104e617bc28e8bb084e7210441f88590c3a46d45fc403f84aa08f4427802b16ca3f7443d8b8f10e62f2c215883f01222d341da877f15b231dc18e8ca5178a294452b80b31f3e260466d891709da09cc42e84c1007600fc30e810f038a2ccc07b81389adb213c0158b651fba21ec5c78873179610ac41f8091169a0ed423684a30926129445e88b31742441c7eb876d0b5e03cc6b68bc69faf10ac8118a5114ae268448b8ac11f263f5a811c8ff18ee3f5e5e28783178d3c3601d83949db310ac6e88e7b92de100a6eec34700ed36be2158d6d9f26416c4dd4cdf9342257a047c08f1142116c65a4cb786020e5253fc8730ff629fa613c0b306b233c408a4ae984960e52508c6111b5e03724bcc24b07250246427809106920d1c30b8a308243184c090860a8c2f1e544bc45f387a629121d8c7ff0a521dd2048c84f0be63f7465b8bb1049e096c04891d31742185c41f872f0e5228c45e28c110762128c88389fd8f2a2c5242dc6df22651d263ca828e87633f7460883b1109e055442c839501ee027c70b8b33119623143608749179623444678add17862f1c3bc8ae9142228ec3398ce120c11d261d8884f160e2a3421a88ff0f76294452a8a5715aa284c4d08cdb1222245c05e8357043a1d2442d8779178e236c5e181d32046337a3a4c84f02aa217439b861d1bb9185e7ee824f01221e543b88cff063e304429480768123213c7ee824f04b61cc46b68091072a129488387fd229902467ee85f3196e213c5d881550e623a945e5824f13fa2f1c048846d093a124c1c18b8f1742362420f8789178a306c5288a4b134231e43a48617080102467ee85f3196e213c5d881550e623a945e5824f13fa2f1c6b18ba1012237244bd87750eee2f143f38c26812300547ee85f3196e096c74e80911e22213c6b18ba1176205543988ea51796093c4fe8bc710b21e5467f87e71cf623ec3db8c191db22944529887b1342288c5c787ad0e92185a752c873109539ee00a884f02aa3f7431991b5178a1de46138bcb10e6234473d4c278f6a10d460d921514a20a64613907e9adb005403e84a31eae39ac04880fc996f00ac4278b648be700ac4278b651fba213c2f983b1076e2e845998c1d8f2a29aa521c327051917ce7ee884f049e1e5458a8cb70ffe441c25285f3072a39ac1a48c1d0a5228c22f9cfdd109e093c3ca8b15196e1ffc88384a50fe62f1c07281bf01f203ec5998de501821dc42948a31068e34ac5d08ca5179617cc4398ed88be70304317884f11a22f0c5458a43129a2f1463a82231fae17ca66cc7b715a932de7ee824f0f2a2c54427825b0ee61dbc294883f108e1cc43948a31178a304488384a31eae34ac1ca88c501222e840728b330182290c5e188db11a22f1c5e58ca58f6e45d2521c62f151647144a98bcb1486233c5748bc69823129407d8394962b1ff49044a45894a03e41c949fd8fe6458225dc435097526566aa877092f71ca460846938a263e7a2c2c7c5110515ce1e68e1c877b121c20a42c79b12358a161c7b51a8500ae426884f00562f320bec00f00262762098c49100ea0cf41e2848f1c7a0e42085c7f50fee38f2079c83b10660b74199402b805612940cd8131067a213c42c8b33151a2b2c0bb8047169a03cc5e5887302162e840be8395047a0b0c36081bb0dc21b945238add17862f045c782c7178e0e163f98a7e858f074c1df877f063a3364508885d08e232da161c87316660efc42c8e37118e232c5e388d10fce1d9c3b587610efe2b74425885d02aa29043238e211d4a431a0bec10b174221cc59984a502ee2d341df8acb151a066c19e885901ca06fc0db80fb1c6e231c4658a471bca2f1c46887e7171e212c3bf831d15ba2f0c0aa885d03a633645d88a41148629142388e2112a6245c863880f022a0b1c05f904a8217129464981bf141103ce01584a5109e05dc098833d01e62e8464983c5037e06c41c6810b083a114c0be82698fe62374464417d909e2ccc5a683bf10b22f1c448877f09ca237c56e90388217138426e88dd11220b641b540f3909e00ac2528177169a04c4599833d10b2044407986c103761b843728add17862f040e986790df2280c6518cb9110e2e3c20e810a8223213c3f387f3178e1dfc3db831d1d42203c20e842514562e3c50f887b132a104a079c131109e2ccc1de802b094a05dc5a68acb160e066c42888c911963b0c41f8879171e2f04212817d08e204443bb885b0efe2f1c46d8f391786025c0e980510cf2294452a8a57129e244448b86f909821b1413480f28223213c5c78b33077a05f4238842515962c1c42c8111178e236c56e8bc310ba32940284111877a214463b87b7063a294452b8ea11302336c48b87eb10ba1304037811112f607c20becb8f084a20945e188db178e31dc18e912714ad05de19e83c71d3900ae098884f070a0a0c015846d093a) (ReplayFast.packedGroup 6 0x28ac2f78c9f101a4214344907b1749449e4298bf0a1d721f4333866f0b7e103c85e50c78d122f6a860c853178d42f639890bd03ee1dd285ec73106960824837c2551d3121365fb884d17e541863c89024a0b7416c8308b310c4e2ed2830c61f0c462cda82dcbc3176218b4599503997862ec46828bc6880f21f42038569244d101e43e866d080e228a3b1c7630411409624e9000a04700ac5f9500180563fd65c28fdd90ae2f227ebc02b16dd3ec633385df0a42164429985c09f4b1cc44254f7d837a06dc20d4ee3836e029c08149a9907e1e2c4d44c2f8f3233aa524c5e7185d1abe47586af149106a60e486f9035204620bec01102f93a362c885970e4d39fe24784e49b730cc43c782949b5f11743ea889e9b1b0cfc8b54d278bbe20648124cdb8d3e177c6af889d196a06240c988191f61162628785530b1213fa606c0671bfe39fa4c5c22113152a162ed8a8497f7176c3914a3b8c663b724dac84b06820d0c01e485d908e0dba318ca230f551576394876d0eea1e2412c448584560dca015c02b1d19120e46488cb10e623ea1d8c06f136a120a189c9b509090bbe5c087b5170505fe39487890edd05560a38f7c82230c1c12c40c788ca154a048c7310e5e27fa01fc873119e3032015c84f00563f740488b65151a2c1c5a683b5007e031c40187f302221b041798ba105de0c4c46288cf11b62f2c5e1843502fe2f143c1876f0eda095c2dd91070dca2f0433c8d4b14a2292c52a89a112e2244458483590c9e055437a85790b4236320aac8590c3a2fe40aa91b482ff213c0158b651fba00fc06387f305e62e840488b4d02220bbc18988c5119e05fc5e543138fe6128c25291070b763cba177c84f00562d940488b4d0e522f1410d877d02223f7406387f3007e0ed417790f70e722f2c50c88cf048223147a9849d171d0bbe3d987bb1796233c6dc88c5083a11b425184a51ae6441c18785b1107104467ee80c70fe6213c01f8091169a00ac5b288c31c6e23745e58ba102221ca45e2817f8efa05fa088c84f1fba031c3f9803f1196128c25288c311ba2e8471b8bcb01222d340158b65217a04445e2817f8f7643da088cfdd018e1fcc01f88cb0946129491540c7909e3f7401f8091169a00ac5b283b5178e044406388cb1d8611b42518493094a2e3c5d0841f063a35cc10d8bc501e31ca491540c7909e2f1c06380f10f6a2f12087c0f707e903c6394810f0222213c0488b4d178e1dfc3c3876f04ae0954078922a818f1b04427811101222d345e3877f00562d941da817f1796031c42e8a3b19c2376c5e2872905de095c6c942ef909e00ac5b28091169a2f1c3bf83b51fba1b040bf8bcb018e217451d8ce11bb62f14394810f02220bbc0aa922b0dca370c07842ef909e00ac5b28091169a2f1c3bf83b5007e1b040bf8bcb018e217451d8ce11bb62f1408887290f0e212c1a48f3882ff336c528884f021e2f0c7ee803f00562d941d88d26818f213c0158b6501222d3430e810f10b22fe40aa8edd178a086c1da8bc70efe1ce450c824106ae10741ad817f0166261c5e1863117f6336c51689f91fba2b2c5838a8d20be183c5e08673197a193c32882bd0286026c08480c7171e24f44a0814b12160c4c2ae82ef1259336e087884f01222d345e3877f00562d941da88591426336c42e861d17f2055476e8ddb1789349e6e888851d762e3c20e8bc1068a3b8c3719106876322040878111109e02445a68bc70efe3f7401f802b16ca0ed442c808100fa095c25186e7118a23ec1d8885d1476328c6e88885171e10741a2831102120e541e7816501f90ec625182571a4e0f3c7ab901f108e0d241d88ac8821f04444278091169a2f1c3bf8fdd007e00ac5b283b515962c1c3768a411b5e1b7c88382e70946231446888df17962e8421a831d0f6e30648bf8ad514a2294c52b8cdb1c42245c42e8d61097213042d28179021e067c8134daf9186232c761913311be11b45c78bcb1b5e2e82520c4a50dc2232a088c84f01222d345e3877f007e00ac5b28fdd0fce1ff43ff9107094a04444638a4111a2237c5e591af174129064278bc702223f743ff87fd220e066c3f38091169a1dfc0158b65076a2b2c5838a8d10b22f0c7d28a0917961edc520885d0c3a349c5fc8d2f02aa0d1476e8b8f15b22f1276ec7290f0e46d2520ca3b1482328c7108edd20de0c4a7d2cfdd109e1ffc3fe9107094a2f1c3f38091169a1dfc0158b6510b22e8445f8bc501e235b61a382551cd60e3407c83f481e31e1c394803f012200ac42780f11f3e2f04289903700ed22fe84587b5218104467ee884f0ffe1ff488384a503361f9c0488b4d0efe00fc0158b6515962c1c54686c10dca1b840df8bc1178639ac16a8b8f02222f14078c7290f0e03c216ac1bb068a106c77182d5056909ce14c8345083504463bf908b0f6a283c50c8ce112e20904515902f1f4a0c4a078c84f178602445a6802b16ca0ed442c8f9f0a0214745d88bf901e100fe427802b16ca3f7443d8b8f10e62f2c2158091169a0ed40888bc7007e408c3c18a5120022f1201fcfdd007e22ec41f876f0eda095c12a85bb04ce1b847eb41119fba00fc427802b16ca21ec5c78873179610ac0488b4d076a1dfc56c8c77178a294466d885d0f0e22ec45888bf107e1dbc13986e1087d00fe4278fdd10f62e3c4398bcb1086))) (q (ReplayFast.packedGroup 6 0x4afe8a0813d07ca07aa95dcb971c0a2db26eec3491bb945be3c6813f0a0245bc2ef8c5b0a42119403192baa57b19b438f81af02cd4aee2f385df10824aec20786db23a14aee3368f2d02ce01dc95cce6b20014ade12b9000a56b232c9578666a55b140495652b384560daa7ebc84d1fad4ac66e88b68a2df45bc8e852af8b723892933c255242145be3c685470a021ddc957916f0ce6499a8b7c87922de349c30786e50a954abe43c850118b64ab623286670db6103e5fc840ea5572e2c23d8b749f53077c7d452a988561012087c395071a043c01c52a38cce4a8c33752a78a960dc2952c849072a0e341e48f16a0bf21d4693905f254706ec2a552a190ea199c8b78464a53f07947d4529d84ae0e5294dca5311fd4a662a385430e394a5e5cd847517594a5634f8c5aa5270cac41c5291801e059a8b7c667202e45ba947cd5724e9397e72f8b68827f1e4409f5289867e4a22946c30305fa0b928adc499068a456a945c5010eee499a09fc13f23a149a60e09268a5130d2c11b52879796409642b8b86827f409409f5263867e498a942c7b7170549e693b92791c094a0e5cc8e0516dd48d65f18bbf16e62ebc3a18b408d371a6c033511fa23e48d4441528180f248fa88fce05223d49fe1b8836b0792037a93ec195032e0dc2317c3c7248d04fe3c3813e8c4318bc3108b32a35f2d5c5f68b6f235e2eaa93dc3c9248d130e1a184c2a4830cf4920527992de100293bc42b084a2d8293acb9519722e9a09fc791027d49ce6ff836ca31737fc1b9413f827e462c34f86730a021ddc3c692678056499a938c02b1ca549be2519000a4db0d1c1a4807aa4d7124c800526980fe06e47128670a4cf2f9c5f98d8117d923a619788e8a4cb0c1c1858774a31704fc2cb84650a66316c8c5879123a2005c93285e510f219c40e088c10dc601d43ba5265831606e40b35263a22e0dc2930c1b900ee179c335516f8bbe45bc335525f9146113c228851b00cd497643e8a492492199a92dc00f0b6e462643e85e7231149665cc921d97e62fb490e8b6ea4af37fc6f0c3431bc141468288886a4ab2e745fb8b7324123742908c02b24222fd2929c80104cd04fe3c3813ea4a32e645f68b6f0f6e3b62927c6e31809492e2018b98a47b033c05852358f6e2e5a904c7b717e128c620f8402881f00ac207414182720e0c0a044078102129a09fca31027e121c2468e98827f04fc2ef8a3110fa101c69381652492199c904924b246a48f4257523590fa127c91a524b8932127492586d9249b05f44299106a497144454352499c4a13bc03d523b8a8e417a518ca312475491e19e836ea48b40a45af52438bbe12c42a5860ea4830f1455d523d8a2201e2904c07f241145be2a5916e946304fc43c8d270372152c2ef916e827f28c409f84072479453e3c9914ea47b1e4491e91d0a47f003c0159002a47b21f42328669093a48d691b8c059f5a2ff642b9106946304fc24f84991d3121364268b8507322eaa426cbfd180904fe2328669080e04fc91a8a31109a12b48e888e5113921362328669246e2b4442684b0946311943348777146248ee3c891d09463119491b850115a228c291bc6e31e3b199c6a3c5e50bce01ea518d14d0962004c0078d910db6289c51890b9138a187c3448d471e392b46009800f15a2148291ac791243321e48e848e991d220e209fc791027d12a655588a2827f04fc2328407246212a4333884d23a300ac91b8bf4909b22e444e44a9827e101c3c692350952123c74c454b81424742254d231246a01f4040879109521194337854b0a8e199c2a185010eee23d442686e90e4e06140f381671e5a028409e83c9243248e6015923790a62f2291ac4a30f224002919cbf9081f103c5f952318bca179c03c413f860e0c2c299813ea45f3c6c442522d97362dc45d68f5316b148ae031806508cd48a62ef922786963e92910cba7086a2daa90ccbeb16e62fc45d78f1f1826306a203c407241248640085209838206e4904521f863a2e9a90ec7b71ba14866185853315f1373678d8dcd17d1484601588551709482671284b0a2eb0acc1045161893e12840084dcd8f6a2fba334c1c1037212c633488410cd9101e203916122ea151c299807f010212c42ef80151b9a20648e8860e9b9b177c03f80150c1e474441f8dcb1b9a16e433451d1830e059a8bad1610bbe101c03f801510f220640b3818722df151c307516b8eea080442544fb892613ea8b0c78722c1431e8638bb6a2c3101c040807f08ca005400c852100c6059c8a684b10a664584336866f0b7e21146e5516190823734334514d90f21b8c33644078f1a101a8a2c02b17e917fe1f085fea2670f841b5512797ee2f2c3658be0a1d744cc5e250bd97e22f1c3658bdc880f1e44203506197c62efc30f8bcc993f327c5e6440f881e2fb2203c787080d327e5f18afd177d103e5dd8d0517bd101e830840710fa20642078c9f0b6a16e485e503997921b2c5ef4c9f90fa101c40c840f0bbe418433385bb0b7e42f2203d06108ca14cc8758845080e16fc64f4fb19146227422388f8993f41bc3ba44078a02418423280190a42151c2c8887d0b3e1ddc2038fb10fce327c38e871f09a223d264fc07117f23c6c81c9127228a327c4298bbea28b214c78f4c9f993e44fe2438e98a2671b2c5ed4c9f942e30b46708c8b14a6) (q (ReplayFast.packedGroup 6 0x1947c747598ce2163488b84419bee106418182b486770b7c23543398e561cb401c413f8f2204fa15dc3dd157504fe19d8441027e474443c91551042231c46587fd0eb24abc9458c2b1132234c3c392950032179498187950576212c19c82e5046e0cf4800528b827e0cec8e8887910421104339878725154c0e2f2801302c619c2980cbab086a2dba97fc6cb176112062408fcea5fb34bc96852fb90fa212432e90cca5f3445c19f92daa5ef1c5c27152f5934229ca892d263067e0b4c89252f397862da48698b36a5df2d545f78be5172e2db459d821b0766016a96ec445082d4af65a58bb7173e22fc5b14cc791ca331a19dc791067613b4279802b23a2400472987ff204130f62278c3ca54f4314528433b888204fc19d8597254e1e1c29052a78cb619649008695255a43341a692a6a55b0d2c158841aa54f01e49388a86a5270f5c97552678c7a45b2911c3dd06d548662df8800a4230cfc42544418f2211028a2cb7f0d122de2858ca4d1d3113be55592a689530fd41c74441888213bc2f280172162451443a866f205612a28a2d219228942b642190aca28b11042f2914523a142c6220850f216146865b1821b169542c6220887d09de1794337815d2162488c45150b1888221f42f290b1228b144c3c68511255942c622084f32161449688b8412a16321f42f28a4d24210c8e22182af06453ec6125830c9807300c1d283a91691386e2d885bf107134165e38a7b90ae2e0a47ac8d515e111063c884408a871fec46e92928a67058c20d44418a860cec43e813f0882349c0b181650a6623d453d4ac98b7616fc3ba48f58e620d2c43e8d2702ba146403382b108260b7c9338ac88a674ad43718533224a1cc400887ff04cd11063c38543067621f4220852108ca14cc0328795231240ac333823b11ea474257cc34b0e6245d4129801091eb1b8c57c884711e92be6892873122ea1d841334ac9856208224ebc34b1dad23d66e2834b15f1150e3c885428ec71edc70d8c768a87177c3c3852100ca14cc2328543067621f4220878d0f2a08ec68288a3088e23d47d8914d0bce211476b91a10db21d8a47ac5df0a420194220879504761e3423285e7108a0cec09f88f513ae2714564801b136e282c3f388be9a0b34148e84ed780f201ec03b92529a0b1e1c22085df0a4201943ca823b0f1a11942f3833b027e14043bb8ed711ea2fe44fb8a2713f6341400d4ed7909221f436d8ed711be231a75bd2dd17711d8e75b8849108a21f433685c108161d8a75bc849108a21f43b085bf0412102c33648f59092211443e88f51d6e3af490b91749d6f2124422887d2162106c10486630ec2232a677c43518ed1d2e424884519dd110619d887d027e0cfc220874b0b2e182490091171d6e498a3a5c7910a8e1d2a859c7bb174d1d2e19d84410bbe04fc30780db01a60cfc43e8519222e019c20982b12249110619d833f10fa04fc220859718b6445c3a5879b1bee0dc41b5927d02ca037c1e490008883151c2204cef802209148ba44418f22110247ac1630dca4af2220c78d067621f44d984410a02103a220c7870f2a1e34290806500c60cec43e89b30a8604fc9779189067e1ddc8a692f311ea11042098cef00f20ad2677c33f10fa1104209918903f242ca47ac7950f1a140447a914525321b6497a89b7138a006c6778a0aa5eb0cfc43e873100220acc20d866310954bce43e852100ca1b6c956871d11be3b5a978c663083545360b186dd096142c620582b3257a45348585175a2ea00428d0c2672502494a858c6e500213b5e8c4887d0db642c433688cb22aa058c3f38011200a364449f801b056a0c743db8ed7082542ce19f844121664682977c33f10fa162c23291170e96104c6fb926302ca1ae41589248a5db2e545a38b5f17161fa445f52eba59603f278cc0811e314b6642192d8a5d3095c1c652e7a38248ac1b552e597062d147c98b76a033177c95190191a4d0cee3c8833aa5c7304c39b52e1867a0f2c923884b03fa2aea96fd16f17954b765f7868917b94b6e1b8836b07c6037a96cc8490cde40ac721512d90f2235c896527f88ba49fa19dc78706754b5e443927716be352c5c552b9a4ee4ae45af52d581f238f2969c8830f6e2e5c65c8ba8a4ff21e419e8e3f0bce49fa08fc38d023e0e52968c0731c7a0e4a960c5e725814b3e05380389f9f3f3c5ce52cd97362e4c3448b8ca59706fc9655039a0722fd2904cb9d17ee2ebc90491a2a59706dc258432386460b92964c33d078e0daa963c1891c854b166aa8392a58721e4335866f0dc63892960c849072a01cc950803aa57b21e446592af0cd935d65988b4b1f322e7a314cbb516d235d459b46218c422f245dd8623167918863108bb10c522cc28c8cb6323222da295cc43517153ba60c48ee8a54321241288394a50321247999230951f064c547523b9ef62c3a8b7cbc30d122ec257cc6e325010cee8b792950676179c2ef8af900ee474443a8465027e1b9433681b72571487e90f8b5295f347448b788750676177c23292950bce148403181670cda227429988450dc622d4133c26715f22b2219dd16f252a21d419d807f1c4a40aa568c09f00710cee8e8916f252a4a8443a878d027e1b8c712866f254648ec299852115a201943ca90570ffe0cec57c82b9256e0c321dbc6dd25790e7e1cf83b71655) (ReplayFast.packedGroup 6 0x196632c9306a61f351c987530390fa4c0a892c065224940663049018a4c3070493052c18bca4b028bac34b22e92a2e3168a8aa3af00648eb50678cea419a871c8f321c5480e3c692029cdb21d4736525b8dc24dc2877c87921dd48de43c9236987b21dc61e48e98faa23a28f6d25b235517fe1a085fea1cb178c8724dcb8e62372a6c9c7291b2547762cd91ec810b178c04244d190ea4772265c4d10995348e4398d2289030fdc240539b89664fd29c6c72d27194cfe34f933ea58f21d49cd50ad891e42b26ebc87d1bad21361a8884ca50321149404cdb90ea336a0fac34103e926ce43b89b2a28f15ec8a3440988124b1a02ac2e300a935ae1f28d6aa823022404584c0a81f030c3458fcca81b1b34a05c1cb0df13b9644b8ee51cb550269ed8c98a80f163c3ef4cd387ae334aa02cb4116e641245d753b7a76e2dca763c3e91d8d500e2a0883ca76b4ed45b24fd396f22d745bf8fd3165532960608ca4a02b32e48bb9014a7b32efc5d78b7327b22fdaa00c58f0e9d4ffe11792c8a22b08a488a4df5845e47ac3a985131be94ff62cb874ea7f7381468390cea7ef190c9fb53f98c8646ca9fbc3eb10dd4fd69f083a316514fce4c38a34a7e30f8c82e53ef880e232a9f6c72b0e9d4fae597846f16554fa61f5905ca7cf215c5ba53e59d722ec2438c8f10c8621c29f1c3cb10d14f861cc839d165d4f7e5db8b6317722b645a5519d883e0e5c0e99049018211bc1ac8b8719c60f544dd919d16b14f768e28b6a9b3f2e2c5d392771b3d4df69ed836d06de48ac9be4e85867a179c2f28e852746329a9edc0a1030e037a619cc3306d94f665f193d7a38a2d029eac59b0b2620f29dacb8f17622f0c5d0904916654dd65aa8b9716da2ea49ba83ad27694f4e5ca8b4716be22fc5c553d1978a2d945d088bf16994f3e3da8b6aa79b2dac5a18e9b16c14f2e48b8d74a79321d46af939b1cb54f1e5d38b9516d62fac5db8bdb16724f1623a9048a787214c5a653c190aa2dfa123c24711414efe1cd83b316554ef642b8b44a77747641c953b98c7e428294bcb9b177a2fdc5f08b3f175a2dc494b9048a76f2efc5e68c8116814ed65e38bb919022cea9d9c72d1e294ec603b807b00f236f2725c3dd1c954ebe01e807b22d94eb62ef86950c6a182a9d5cad115754ea616c82db06e1476e8ed8882a6c3003c9b053a791b236ea9d2c3b321a53e063218f80a74707dc01d51c399c2328c8e153a18ad219b29cfc2d905be138a9cec5df0d3e35ea9cdc7d70d4622729ccc39b16dd476633391d90ce14e5e21289131d3e22229cac0f907294e4e2379048a693030c9a4448388da120a9c8cc4b14514e3e24a8497200539ee21291a308de39ea9b2c4fb14824d94465538d8fb2089c3aa538b985622541188754a713287c3d5538796962d445a18b4915162c9a9c2cb93171a2d7c5c58a8b1659299e8a48a49196a299c451538380c615ba9c0c22f0c5d4dfe5ee8bb917522db45458b3a880f01fc203456d80fe005c2b681670ce14df616f818900cd4cbe997933ea6f72dfc5bc8b5d128e2caa9bccc2b11324dde11592c8a6eb2ea420f8b6ca6e7237c6dd537191be4202411c647104513ee27d88caa4e70f64939536f865a13729b6c879094201dc988c5e726214c863e887dd02ba4c829b5c18908cd4da62c686709a7334e48a481b90a954d9e69c854b2291429646d90a4a6cb128c801536397622f0c8f08bcaa14b1b6c85253618022004c4e2535f8fce3b0a983c65b260d4d768a48abb06de08949004dbda522004c6de535b894623129accba723462e529abd28f259a431c3dd91a3173e47845d241e383c61c8a9aac3e509c94d4e93b8884a6a3318c72f4a4980c229229a7cbcb25be2e8465c8b8ea69b12848b08013001e289a9a5cbc317962e3c8098ba0a69302ec02e53478d3e177c43a88a1113a113472d85990b1e4a8c8a45345a03a183a9a1c16500f54d0631d860aa30f177c8c3516d8bba1542521c24514853ee631d916c986f07047dc430386061052336c667186e19b26ecc2af082531ce43a869f18e6227462c8dd90312349c8a450b9802642e299fc5df0c1536b604680890dfd2c861a38dac8f972c8460987caa67b1124115833f06d54cee03d856ea673220c6e892cca66f0f940f284e6a66b289c34489f6a6670ee48085311869a4c4221cc47d08714c26044808b097d40160079004a33f396c4514317862e467a8d2c5df0c664c228cac2d3234910e621c9194a62f21f498b4a8591e607945425331835e06140f3532fa29218ec80e50a58d2a4292996c21b02654c4e50f8ca31aae4c4c628413182620e3a995c0d322913b7e2128ede981318ec604532981ee00e2993c61d17f22b74604c5df181129262ef80db14914c962158400a6470ed41df8b28877b0d141de5321a40234e298fc56f23114c160ae846aa46f4c1491b50ef8dc643ba98ec40d0ada19c298dc44f18554c6624d849900214c5e1a5841b061a058c0084dd7869a375a524d2010c251d6619f81650eb2292298ac5e50cd6199c0ae856b00cd4c4e339855b0ccd4c460b28a49219a105433892010d36065c2c686bea61f149c03d4c0d87b63032801c00f20054c36424841aa617239c35f50fb868a43ea34dc6970d3541b68368232a6131a543055307a19a4802982c56d00f54a2e2b680129f1f)))) (q (q (ReplayFast.packedGroup 6 0x8eea52833910fa46ac3c88f1d1092179476b853310024b049408413089e2bb411d453390fa1dbc12981ff0a6648128c0c7911e720954735838d10020f5c8c054b98bba246401e80370aa552de43e91ab0cce497401e80371b4e154aa52cea31d314be6436853d05293c7643e884b0cce326478e89d69d470f547514f1d89ea058c3a5c7711aaa1db219cc7850e523c7447b8dcf10d20ce4255852b1fa25294629825503ee4be41f643398f0a3c7447b88691b9e1ca443e8fd10e960ce41f6833f1096179492fc7850e524be41148ed68673373c3c2872906723ce403e88008e973c7447b8dcf0f0a1ca48a9874b1f1e525c3a8874f0446144c76b474b9b9e1e14394887d2802058c602874b049a270c333877109ea01e278ec7850e5221f492f807f010212aca5a852b01e216cc78e94a323be46ac28d94a5244a3af278ec72928e2092478e54b58b7216d43b654a390fa1a8c615922525f629348be5171a94645c43a7525f8f0a1ca492f8c2b26364bec28989d715e9497e43e940102ba32d492f874ea80312c4726858b280152ce250849f29632ff46cb4d5b8f4e0fac6ad54af8c4a0e3a9fbc8ed0f464fda6d1c3d51b454c5e2da854ea60b0d2c43e93170826106c16d93049a2b21f468a474b80fa020491882230e9552b6395872d00f152ae5d094a990ae2ddaa53d45728d55296987851300f534561a68d14a9471d4c7cf8a6f294550eea1d833a89b723b4197869b0e46136c43454a38696104aa50c33305a20b6c209549f85c208e2986c87d25824c34335549d80fa020443e83051aaa106c209829102ba0ceaa21d40f17994b068d582b3055e3de403c433990fa373c19c80fd2581428647890a1090e0f4438584e528860bec9684f0da6361d3c2c780668673270c1a28a4d0e560ce4786531b8ea60b843a7514d873235a274fc87d11c61a646e0931b0c5611449128595187e1c8c38e914d0c86079a446cb8716ee2e0c5a291451d3e2232a4dc86d024e156295dc48d118d24ae03f892a95cb2b9495d549981820d72071c87d069a059400780b10606064c071492f95322b5c589892ea92f166c3f04741873a1d02a4ac3e711de1e8c434549390fa01fc03e816300ee4c0c15a858d25b91fc647287f0a92312b4968548f8652092c14a49c38e5a270a181c3030831523641e883305fe0ccaa45c8e1263642a43528c58a18f221c44287bb218d521ea438ba6a7bb4f7459c5489967e2a2c5b854879106352c806548591c24562a41c689175952062ab85550b221772a3fc1d3164d50165ce8fcf177e50145f1547d97262ed45d28b3716d2107c84a547ba0222ca2756c3d51d5936d63388db50cd551e65b88bad17de22fc5ac52bda57a2ee2a3bc55509e6362a6d1c3450932368aa3ac7b51d3551ce1cc83a116854f3e9e78b6c99e333c454554718d4a30ac65a946f845a1d42a36c2df047551ae171846aa8d300e401d8390a8cf123446c87f18fe218aaa32cb5b1af22d02a31c3e920b951861179132a87321f4a1c545f97b6293c5f44b21893a2c8274fce9f1d35517624d945b81f632ea9b6c6e526d9515e0319456a8b3293c5c352f98ea21d4c2cc92f928af01843f04759867e21f43ac81651e5211041b280b0a8ab01841188a9a8f9f1f3c68954538f3a0f848f55451867e445c88d836d04620354033544f8eaa04fc3a8544d9baa2cca87dcdd520b5365e03980131c7a3eb487d8d96a897214c5d75449a19a0ad29ebd3d717ed511e21a8f98a88b11dc18a84bea8870d141c654419baa2e1aa1fc853168150f66ea8b889237246c6b78041042e09d2a1dc15d083550e637284a1118d1bbe21a84c1137626fc6518e2100be1bbc4095437901e38bc2605435839e1be2021c9e5129e26840215433862a203a98dc87d113a4c6c44f54318c8a3e0a9a6c49f269950be1eb942d8c8a413a495c87d00fa058c33586710b1a3bfc7c78419125615baa15c63f193950a63d093e287831a2463a8ca307822bf26d7c879119e36bc6158247848e36daa13c2311819509647787a112e9508e42b8b80a8431e9c8a983d510da22e4968864504960e4c1c6834901f9507e0e98ffea83b215c5ae497987a625e2754c3e71d51506e5d790951681250e47687a10bb6250aa0ccba7212a2ce2a0bcb9317364b343db8fff1105285650a90cea82b215c7d64fe587d219147f25413a19e2d02a07c85717114fd624992d0a717003c009938aa75f23543fd88c4a717004451351538f4e454a9b8c41f212a3d4c593532f8f42191473849738b2a17722d5d04b0df9168e2d585a31025087e6b78925184a25cc05d835906ba0eb410f531588e628c266ac5d719a936660618d98a60f030c2f852bf808a4afa93cc35124f105b600a816c9b63238c6d84a67a60e299a4ebc34d13ad417e34f905e85ab070416a47f18fe23b2a7bcc87d2629373e43e93109a531ffc6e74c1186923042357c8eb0d5e34a40d04043875e010a58ecf79163941ee046907aa4ff018493f52bf8c764afa1dbd14d076d3f061d78fc0a41f00dc9d74629a0b618a20b6d20f02d9374e43d8dd29b6318d46d851f58c3e503a8b5c69f265d299e43a8a6693af211c4eb4441867e110282fd05f267d226e398916a85ab01f416a42c38ef60b0a3f8c89b0fe13cde03291f48d171a2c79b50cb867e432a983d38b2791) (q (ReplayFast.packedGroup 6 0x70429489d713b3512420d46dd851604d436e87079fb61d2c929869b1a2a3d0217dc2ff05f61dba380c7070e1a219a34dc301060a1dba26dc7010e06219a145c1350b7e29b211dc2b51bad04d611d8c5f047604d439487310e5e211414588f11966136c244807900ee20043c8920489b701ec8d58c5b25110a2e09a872904763a7c6e687310e5e211443e828b091201e403b801b13f627644e28a0b10021fa490293130eee1e4c515891320090a2e11d8e9f026a1cc4397884510fa01fc040807b02ca4c448d58671095e16e42da87910ee60e04434871310d904d611d828b026a1e2c47687f50ba652d441d883305ba1a6c391871d0962190c26d9330826b08ec2228134a4bf508c5e241358f2204d28ddd47917d119769e88bc6826b4b048dd834b0032005411d828b010201fc74f887d0956092412a81f703fe12bc20d8ebd0cba04d492f94a70ea104d631f852b0b9e21b46c5871f026a011a960c87d244e46ea944c5cf252546ee3c8887d0516351c04084ab1232293412c4fc797e22d6c74d8bea9e672e9c7a487369233093c74c47f1977e504c5e64697a8322eda145c23b18be08ec145844591e24402145c791088a0d2c43e828b076e2be403e8163100210640ff876e876f0d2c0fb81f90ede373c209428b84761114a5e863f10da005474f887d0fe20a2c88b844b06c643cc34b85d515f20edc712855885170054145946d15f201f44008f391d310a2e1a58249028a200417f8f331b9e0a2ca4e47f1847618fc00c80151d3e497ca5387510e9e089c19d852f0d36063c38f44458f22465ca5e84891e810c8e7e38bea847721f4191948b04762114398844502ca46ac24486711f1e02042b491ba891321f40b28919235508ee191878b0912315c11d807f0fe13bf63b588369d973bfc726858d80c63bf2244c3230f1621f48cb823b0fea52d43b686710a5a4d0a11dc32304761e2c7ed849b1d310c8e43e832301021224422872f0e6201ec0b291ab0ce2163476592659f1e46ee35f82b5032e375a765c32310fa122442287310e5e01ec0b286710b6a16e46d387292356316c2c6808100fe08ec9128dd71dc23b2c2578791227f1dcc12791de891308ec89f8488a3030fa4822448984761224191808100fe12bc12a92c0925724ac2584a978b7216d46e5492b869621f43518c2b244a2456158841889130c8c040823b122a121c24485b9296a16d48a7448984760c8c6a3848910fa199c3388f8f02ba0594033807b2512145429684fe922b08ec191887d1a8e020403f8a4d095d12266a3887d07862bd498e807a864721f41918489108a460448a816512334da448c448984762a5c244448b8a7a0a42244c23b1256122c244925292571e44191823b1fb652f449591978bca179c315492b82c621f4908892b0ce213d44eb4fdb8e9601d4624876e86471e4419187290e621cbc48a86a318b652e26e7c30b10010c8e11d8323152f4c6474c432387860c8c206c5e51dad0c8e1e1832310fa2bd4526840d0ce23b5c27a92651fb50f0e2f3834d15e90c8e43e862b0bca2bd4206867109ea52f211dc23b2916373c3c5844507860c8a3f8c7f5121d1356a2f8bc4888b1cbc3988a968647522c6e7878b10fa0c8c47784450696315c0088163082a25d443483e909aa46ea222d48b1b9e1e2c31585e5088a3e3ca4985290e950c8ea458dcf0f1621f4191834b18ae00440b190cd082a106c0fc81ff0fe2018c0cb8e4c8fe311ac85b87f107c607b607f81ed03851fc6a168ca68647522c6e7878b10fa18ac2f28445064613d498186710fee05743b786bf05f6166c2c988368c5700ec01e8770888b21f4333866b02c61d2c27a803c8647522c7c7878b10fa1dc43b6803b0fee35542f282b502c6484477f8416847721f411d87f11b9e4604191862b232e4a2422292c18f2212aa222c01918b63af412484450b264a4e29591dea51346046a38ed71b4a149a8cbc0811f1e1e1425594970ea21d3c0fb8597056a4c2a8c0c8450e5e1cc439491968c5708ec3f88dcf23020d2c315518184761fc46e78ed70f22455e29494bc932b2394659432390fa46ac48a832325023b5c4eb852b22ad2456422872f0e624bec3c994b686470c8c2f291ab1dae2124315d1811d31110e48a8b36867345149bd4323847646ac43e86670cd6058c929832313ae3e9476b4323a5820ce443e8f7909ea110ca5e899508261e1494487db06450ce6472862a847721f411d8339108e1cbc398807b02ca4c448d590cd18550ce611d808100fe0ce443e87910a56243c2d99293261a373c987801918a6316c8ef530f9a8e3694987530da52608ec040879109565294a515293847614ac43e91ab2502275c03d9157a2ae3a62940c08100fe17949458666a2af09546e58e6b071a16e4949423b867221f411d8dcf22ae21143978731232f36946d9803d006e465a8abc23b1b9e21f49408791297a14a44eb8ed7109614cc32e915710014a0611d8dcf11ee21f43c88869297a14a44eb8ed7109614cc4009281261a4b040ae841306c60ceaa5ec7710eda0c2440049958f2609343b84267932a099a11dc339294a08ec397873125f61a8c94a85dd123200f48ef52fb8e621cbc422887d2356199c92e803d1b4e477a11dd4a510fa08ec61592fb149a212c4eb8791297714a48eb4fdb9002453a78ecfdb17c5) (ReplayFast.packedGroup 6 0x21e4913904713f6517c03f87fd0a562c544878ec31e16096442394b700f63e0c14281650202155430480b0a8bf177c2449449a892144401b803d290151262ef860b0d3a483c2ee85290a9d411e43c85df244e18e43c888670dc61b9445c88b5240a282c1a681650cb2411a796d1d90ade36d40318f2ca877028c1a75413849a1dca9f7c34d0cb14e0e19f926308920b4c20c536d90f2232c0dc8db50ce24da627a8f0aa29f01f443c88cb037236d433880190e5e13d48a753438ffa4fba99ec8d51f0d4cee397884aa6631fcc623531fa58a45ca98ec4a325394c662518684a6270d1c7d24a979f364a2c54b933a9ae72eb45ac8be917362dc418e821b083e35ca988cad916914c3e3128394a61b0d1432c530b8946232a981c3ad164d4bee1a38c3aa5f31b8c3728012a29b10d48a64d67886a017c1cc8d66a5e3003c0098036a58b07ac0c681910c1d4b063bd8d80a4cb177c9325289819a1842932d2a30c1d494e5e1921190ae2dfa906c639192d47b642b8bc6a1df294452b89a1122e43bc72f515da2ba397a8abc857179544fe89f8b8b0bee2d8289fd13f14a2295c4d089171b7e397a89fd35300be2d7a87ac63d21e944d61f0933c918321e425388c1037219c46da8017003213f471a512d90ae2f126cfc9bd14a2397c02f8d9e81bb177c30992a301ba13f49c14e6d9cda4cfa877c43506ad428674184169f47177c34f9347114239b474186129dff18e464a409591b2025474fc8790dc633d204ac87911b23f8c70a8095001e3a7c6024ecb8f36097274fce1511b221e49d3849307a2231478892c489ab1e2c26a4e1591b221e437290809b0f093c1ea8d891d392a7e471886693a752d427a874a8eb3361c55d45698f661d3c6e6413590fa024409a807f0dca12840b194391f4644b446693110ad20d2c20a841b1d9607fc22590b71c4e07b22b4c16309421b9403e807f10fa4db44ec85e5067e19ac7658f8f1c2904d604881350f16235447a90ef09ab1fcc9024135812221f43ac813509aa0dd41a2849d153e274c00b81650ad2345420a86e3241a365c4668f5707960f0a54fc49d0e6239ac12a8e1706221dbc4308daa93a71e4454f4759812221f446c848d1f461a1437194b089ab1e4404889d30dc604d443e8533153e005c2f3834d02ca003c18187ff093e1a1420e8d15219a233414c82f906021a6c1e187730e523794713875909aa2ee45a58bbd176e27dc3bd91c3137513566e68165069a179c82d8101016202cc26a928711fe294452989e514461ec42ad9135231137961f092f88a671cc41a5801122c21ffc2994a9f8122274c37194b114171ffc03c85291e15274e09a809110fa27ec2b4879113a515a643e809113f600542f381652356003c33887fd0ad2361493249fb893e45524e9c9d30e62024400887fd121d27de5da8d751771274e09a809110fa0a2c422872f0e5200f401b807b296e316c2a985930bb90a2e315823b1fb64554009423b8ffa14b43b64135812244b443e86db11ae038e67a94b2812321f409a828b0e5e1cc4048816303821b72048c0e30f16024411d84db91de25d211dc23b0122038ca45878b05161cc4397884709b604d236cc7310e5e37944fb803b144e01e450589fb13a631ac8e2900e89b721f43748f19150e16ec2d885bf02ca47b43b989d91f1e093c199915b00aa20da048c0e305161cc409a823b012252543748f1904b2482a048c23b05161cc4423813510fa02440b28f191d3d0f0e2c68eff263d0246398872f153e024211dcc5f01c70a2c398872f108e21f41e180e3090e0f44974946902ca2762071c79101c60f0c14587310e5e211c09a887d0dd23c6454385bb0b7e05948f6877313b209641f38cb3231a131c7c7823a81c71e4414581350db20f0c85088f10e621cbc422887109b621a44338c9b0202038c01e43c38f220f0a74fc4af13b129b661f9188878704d41e18a6d0b761ba26e0c7b5163129b614587290e621cbc423813510fa136c04085b10b7e01ec0b291ed13b2316c89f84ae89b7136c03a8dcf0ee5136e26d92050ee601e41808d1489b748641828d1500f10f0e09a828b0e02136c36c87290e621cbc423887d0c7e219c43688e307861d9401e920502ca46241818faf0ade1564879858c8787155c2a7803708ca4622145c28b07861e2c477870792ea3a6236ec07d00ee0d344ec440998ae00421e1c1350812070436e807d00fe20041a583c288131e4420446658cca15ac96e4409826a21f41db92531fb61a6c204884925e1102643e9227026a0edc383428b826a0a2c3c583b70812315c00881c1037e10367358e98881321f409a828b08120b5474c44098f160edc7ed84090c56003c34d8d1488131e2c1db80130dd21fdc17d88ed0e0220ea1dbc5bb0b7e1db2145c13510fa0a2c1db834b1f4a198c74f807d038220041e1c7910a650ede1db83c3081a1e441db828b08120f0c8ab8076881321f409a83c315ea1e4431586e90e96238c34c84f51b82102433743b7851604d443e83b71092198c5368e9f00fa070420d81ff100243f274fc0110566106c6ebc7911fb529b61db85e708190ede145813510fa484436e879106960edc03e81c1100214ca1dbc34b10fa3f6c0088af9056650ec1db46dd8f221b724ebc8870f8a488236ec6dd051604d4a5e8f1910fa0a2c09a925302c6))) (q (q (ReplayFast.packedGroup 6 0x15bc675875500321e7c11946658f0e52922a3cd1521410c8603a802b1ca62fb45f385470cca140472a867324021a7c5f987db027e4b045ab87ff049a08ac1908d090ee539563328faf0a3214442a380750056394c37285df10f2349c72a901924ca14c457087ff113653748004ae1a33e3a1c3ef8e4329b519962a380750056394c1738be717be2fb456f8aa10d824c9c6048b3d0cca19cc900869f057a2fcc6ab8a5512221bd437c81cf839e07260e4904a8ccb151c01580751ca62f242ef932b0c161ffc8fc8ae104ae53222a3c07500562f9c5f687b51ca6199428085470ce6480434f8bf30fb6220c09f92c114a22d5c3ff8a130642093439e87730416342629a82908a8f01d401586650a2214647d788791a4e39545cc814316de2f9c5ef8bed1ca61ffc2a38bf324b24fac5288a4b08da284c63c868521164aa447d8b57053244ba2a3c0751ca61ffc5cc88792032349c0a18b6f20be34248c385310a8e2eac59e8773083e406c12b846f1709395637286e310f246240ae89f500ce52fc16f8af88ccb01d40158be716de2fb472986e310f2199433992010d3e2fcc3ed8d5714a2284c4d0908b16ae39545cc842b1d064e3c2518bab08c62e1450e820b25193a0e3ff8795049a1dbc4238bc9118a23ec6b194c89cab01d472987ff2589199603a802b17ce2dbc5f687b517be394c3328e5524b22944509908b16ae1ffc03a8bc91ca6535c3ca824d0ede211c42b9149170a027c25183949cab01d45cc86c10bbe21e482f8f331a12187431d80b325462eac59e855b083e0ebc0e98359134626946718a23122226ec3d586fd100e1302332c07500562f7c7298e550ffe21e403a8be717da1ed4729849f17e6451c03a8e53093e1b9437188791b563a0c33288faa28f34548c4834d02ca0a642ad84150f621074511929a9d0727d4a6b94bf28da2be272ac0751ca6127c5b78bc90bbe21e499f93471e6645ac30e863b11a602cc3378c3d167a2eaca0383af03a6228c20e8e831a2a0d3404f8301072a2e1472a800c93a3142c4e89146a99f445ca5f52ad8cb6480443c92ad25dd42862ef860b229218ec80e90a0a68f1a7c9a3889d1142533c17187dea9bb128c71688c5248223ea696d4d11a594b1603a8879093e4b1446254dba33e396c8f954d98b0615f437a54d78f2a093450587310edd53566d3866ea04339d44514e35a04238d2a69c0630a323082a68c72f0e6201e2610c5df0c1630848a446658bbe1444294872f0eea13fc1808664a99f177c28c858f22d619baa66c5df0cd640748a4509787920e3a31bc637212d532e43c92baa0372dbc925901b1e01532642b8b84984721e42ef869f0cce32640ae8c231d86127457692af203a3ccaa63c49d10f20dd41a28ec3219a1fec3fc81631b2d531646e8879118d089e39682270ea13d0e0088f42a98732d403388a305be1d42611c40b1846228a9cec8d327395306371887902ba064c337830325f215baa5fc34b00220acc8b08412a9730f7c8f5508f9d0e423aa5bc2e3280d34264698d08a96305846da54a58e5252d4712874f28ae3c32a51cbab1cf62e12a4ec07f26d9137619684dd04f20b92a49c72f0e6201daa45d2d3250d51e63ff91551186125447d53599b9a328c50f945f18a24d62a2fcbef22522fa2a24c8d127394fbe46e8fe2a45b338c651928f245a2fa2639c8cf18e54ac69588b92a7d749445f9535181a64e0a293c72f0a4e004a977c49f27de01e21b0c34b06c14b16900869d0d3e196c15792dd11f54576394851713864574425523790f2199c8d5913e84771cbc11d4f798bbe1ca44e1874f2636212c8ee8f7922bb0d34315513fa96a1cc491b485190a2400a877cbe70f762fca823c24d02fd3cce2ef869f0c2502560158bec80eb411c55b8791012a21e479980750ffa4d0c58a8e5f8702232a03acf330bbe18e476e879110ce23346078dcd208e235c55b8397012a21e489f85010a2240646da8f2d0c1e050c33992011cbe058400792c50ffe34a48aa846d00ea1dcc29a81391a0a43bc906915d175a2e9c9608b48a2bb4a1c9478a4b18f245742128402a2bb2e549608b46a1df1f6c6e68463250e4a3488f8d9f0416295c4d090ef122e4d445c54e5f8c72177c3c88ab71dba373489f90190c1e480433985111b6a3cb471287db072e51247cd87311f4a081498981fb040206bc1a0877108c614d41728139061e52ac9299287223e295c48b8e5f22ba10d426081d327d62cb2799c5df0c723b743c88867119a303c6e6904711ae2adc04a88790dc61b9445a9205227e144479980790e623e94100876e9e6718e42ef8791156e3b746e6913f2032183c32d86730a024b1436083971e66324468b83d725de517c5d68ba71e923602a2fd2ef1b9a517c5ac8be917362dc44accf5312b2422aa2fd11f14a2295c509891728be1094a3c831d09824b0459c81d317b551e65a88b4d164e2d0c0e9862720c5517ea3c8b949e6718e430786730a023b746e68791156e0e5ca2f884701623ca47138f831e662fbc5d68b87173611bc6b94f33a23e294450989a11e66522c7648b74a917215c7488bc516ca3d4c5a65479a48a1cf2a2fd20510961d2c3b78d83015214d4126914107d944fe1cb86390bbe182c30886730d3a02cc2ee855921e63504097913f250d411e31c879110ce235c6078ab70bbe) (ReplayFast.packedGroup 6 0xc942778836867700ec3cc87fb002e00542ef8879048a452406892a30fba15bc3ab80650bae3abc119425180761b8c372815d001e1fec2ef825106864cac0698c092402196c30880b10cb20c94794878d04ae0cec156425180761b8c372815d001e1fec43c8c4d04a113be2e1802b17be2dbc5cc904d17e5122e12b899e84a300ec37186e502ba003c1289201064a005400b87fb00ea177c1cf90010692128c254878d1eae095c1568ad107ea0c343088a3f091512a625184a8867714dc41b425180ea057437186e5001e452404f80a3263a4002122c017007631cc43c816523120d3424f84150ade175c2c785430b19057603a927104a214440ae803b00ea1fec03c824510f21b8c37285190a2201e4a67901906823ebc28e803b18e601d42ef8d271f723c4419d8f211556499427790df06da1504110854307e5094637286e30076094497c8073002200f4156465784621d5a156c7f318c9094601d85df0cae05748a48c091e2201d42ef887904a24a8c8008e3f067613f403c4251893e0cfc800838f072a0d94180841282bb01d49388ae90a2201d401d87fb00f20574122d201064a0ab480084a304a20c320aec03b0ff621e46268ae910f2349c0a1851100f200ec28e807518e60914788815d06762be60158b9917e643bca51433b894609441a3839482bb21e4693803b0dca1b8c63994bf02ba0cec57c424595d221e4693851100f23ebc31d92650c7600ec3fd86e50dc631cc03a8879093e52fc0ae82b328d611ac8749305027e0c941288245106e0fbc2a2917295d301d493885df00762ba432bc657184132ae95f83ef02753086a688c20989b23747ec44a9864212a2611c28f147e0c32610ce13133e094c03c4ae98dc6177c43c8c2129a645240c3866f0ade13f427a8ae897ff0ca47d84ae980761fec7974ae185c60b846f04a398efa2d52332cbe517b62ce45a9921f15262e9a32cc05523e5130e43c9036873f18ec944437d8f3e28e2190c4a315d1079e1cf9131165100ee2ef887900761a5436d863306fa41cca2486670fb60c84712813f00fe173c2da871d0e3e155c46f818503ce04ac8464321a34a00ee01d83210cca130c3328a4900560c8401d80750bbe21e4508833d109647e45ff869f2655130e43c851d0a322b8403a85df098613ec19e92af1096199c3508bfe898721e403a851d0a322b84a3c87db027e406428885df099a1a843028c231b4e197c9578e250cb2226c4659343162a49242ab84c304f60962611c5df10f219c4611816129263c5403b4c2390f2177c3388f9b2522390c00a9343162a49cc12c44cd90f2199c95a92af1c4a49a425388c3227e37fc266834306d92b8680c85df0d3e3264333901715c12ffe03a887909f6177ca3c87fd0e5e1d9c6da8f2d072a06e49484665864200ec03a85df10f2199428e851100562fb45f38b6f17fe49645288a13211651e450884fb034e1ff48018f2d24d237741ca4bff80ea0c840158b9916de2f7c43c8665203200ec2ef869f19324e74333918702862eac9578b3d083e120c80d4665807621e433284b724022a763c387292635199603a802b17ce2dbc5f686650d3e0c8492c8a511426422c5ab8a531446373401d85df10f251e450884fb034e1f9c3fe87ab2006156c25291d9118e32ac47d4a1180ea400244dc5b509ea36d232cc0190ade461432c4665864200ec03a85df10f2199c335855b028645ac6e6802b16de2fcc5cc9251085611b475a80dc86f70f941bd453b80c615ac03b8166896f177c9a094cc864300ec29d803b00ea00ac5f38321096e21e42ef869f0cce49749578e250cb316d444d432180ea00ac5f38321007612dc03a8c0918463fd229fc49f1bb10c8601d83210a77147443c87871ef10c8601d807500562f9c19084b780ea2fcc5f685df10f227ec6e987e70ffa400c0b1866b0ce219cc2ad8df1189a3142190c0750bbe21e434f8c9922d6199c173d2af055f3b0c80041cf90f212840b190cc81bb1eac626922e807701d42ef88790d820c8428e802b17da2f7c15780dd264e302459e803b0ce6480434e869f04622fcc3db81cf23ee495c6f08bab083a074c7ff8888839f38fc800403b8a3a177c43c91490076199495140dd80ea00ac1578b991ca60b9c5ef8bed15be2a8419086c10bbe2dbc06e867324021a7c15e8bf3096e2b7459e904d039e418a25bc63b1db9037628e86e30bbe21e48a492a301ba005c2b7858f1f15037643c85df0a3a4524951807517fe18ec72986e329a60374684856f19b6006427a88b51c690abe03a802b1ca60c8428e85df10f20abc54e833f26563952006c1d307460032157c0750056394c24f83210a3a177c43c84b724021a7432d8ddf0cb20abc1a692dd0a7614fc50844b780560c842ef84b70a8f0d3453344b790f2177c5ff863b0a3a452480e866f00ea394c24f854706020acc61094d313ea530427a84b6953b196c34e920110f20cfc9c1935108920c0c30386e50dc64be4008920e8a77195c900851d093e52b4956931b0a762a726efc49d261914fe28e85df0c76184406686570dca01d424f94ad255a46d454e879f0a7e377c98f4e55a95a212a533c7291b8900ee2ef8bff0c7614749958f110dca1b8c66d8a671172211c396872b295a00ec1ca8c049a13177c28e914917fe18ec80e866f1842534c06e806128ae)) (q (ReplayFast.packedGroup 6 0x3a42266cb8f28424f9a244c03b028204d437286e310f22e34244839e896f389c82d4489a7ca0fce1e5833d1ead0e7e5d887ff073e1e14394876f04ae3ae21cfc7ff0f224f9412b93190ede23344238bbd28423d5c1cb93de828305040158bed02ba2f9c1f9877b16ae0e7c800415d8ffe1b94371887902b90fce01d802b17762f245d58bdf17da2c6c56f814117f21b94360887917ce1ed4800833d04ae128c98c838d254a0c9471688fb0792039431280fd16ae2cf404b809f03a6122429183f30c351226023803b0c8e2fe436088790912285c48886f90dfa19cc2e192c31045122639c8737041614041b88551113253521f9c9ef13e2338450282518f7a1ce439b8f0304a10e7e2518176864b0cf498e415d8e52364c3c382530e9648c429489b4828300ec5fc86c10ffe05040158bed17be2dbc5cc8bc917562eec20f868b02ba0c865f392b71b2505765e487ff0f6a400412b8325134626746168cfd211605745ab877729ae1dcc1a485230642039430d432589461ffc559909516ae2cf4a6b80f712f1057658d8adf0ffe376c39c873716ae017404b94d682831ffc01d8bf90d82127c6d588fb02ba05040158bed17be2dbc5e48bab17ce2eec345839f1e120c921cfcbed17ce1ed401d8bbb17562dbc58d8aa1093e1ffc43c8b570f2a535c1268165069a34548c48303053228dc51f855b083a308c19d8397167a010c0e989bd140a288437e84c1100e1eba192c7b516362a84845821b075a0c7450b8a191916261c1208f5d04ea350c584911c828321e424f81410dca1b8c3c385330a8e282a15cc795282509462838028848b2f6c5b4908b16a1073e450908f1139059e16b82b882bb30ac32d8c3c828321243318c41246101d62f88bb4807700ec8528074810b005c570407582ba00ec03a87f3184101d6042815d00761e340a086a124021a740b385110c1201d4508833d0cb24ea43f9803b0bbe21e498588cb106e49a42e88dbc80eb00ec03a8879067e445ca6392632706073c1b6822b044a05940f583f3006e00e48a0416782824804350808500761e340b387dd0cad059e12280850282057401d878d14221fcc19e869d0d4200ec2ef88792616232c2528dbd02ce034c58a8af907024d720b3c6a10bbe15b42e88c090d3a48047cd81672762226c19282250aa6181c3178046848b021460481410d3a48040ae807500761e346398879067e445ca6381cf0a7e0e7c12287f904a10e7e990865684a30cfc88b853f048a174412892630cb20b9e16c883684a32b7433980b300562f7c5f38bf317922eac59e8b851aae15340064141810a057401d878d0282094443c90190bbe19ac7dc86671c4a18942da8081255e146428e84cd1b96323458a92b5067a0e0455d425180ea177c0ae88790cce0b9c0a0c03b0fe60502122c8511b2d050643c815d028234e4465414182ba177c01d878d246e177c43c866b02c62ba424f9204810b057401d878d18e6177c43c82450a3a14640428cc311ba050412886670ce21a84900832f154a4a4493488c684a323749578e250ba22a94419832f0fc5050601d88dd2995021601d87f304a201d401d8c7302ba21e42448673010a31344654085848a122430286a110f2094480c85190a22057403a803b0f1a177c465926903d60e7c25181411b7a14d42a2926d0b82197c58a8a97071602121cfc5df080e3cb41cf4489848a21e4128803b18e601d40ae85df0cd6050c24492b508da408c015858d17bd1226122887904a240648c34251848a14440ae803b00ea177c43c84ef255e1fec3fc86670ce212249008163298e3d0a122c15d0076177c43c8251096e091446e8c210ff23194350869d210236f2632c03b0bbe21e433594c503724d9a610c03b11ba4752570d4b11b7909160ae803b10f2308425b82450ce62b8403a803b18e63136236802b17be2dbc5cc8bf317562cf4941917720612be61278b1495c318ec122869d0d4212dc128815d00761e342ef887915c22be46de84a518431fcc4654af98ba214ac2a74ae180761fcc25b825102ba00ec3c685df293a2b82574c87911952b8643c8e4e8b1b2eac980901b167912de0ae803b10f212dc46e92ba896f01d401d815d096e4804a639000896f09440ae8075007631cc2ef88790cce19ac8d58163251613bc8c285b900ca163400884b715570ad455644ef80ea057415744b780263d0a192c5d1262d094603a803b18e605742ef887901021fec6618245240209449858325002e36d40a18a9d15f10e7e0f5863b19550c9601d878d0ff60204122869d00fa057443c85df04a23e6c2b786a102ce226c7854251807605743fd8879093e232a122c15d10f212da0aec07500761e340ae86e30dca003c12888790ff63ebc122839f0a32349c8c4926502b6019c1928ae11e89091603a803b0f1a057437186e5001e0944122839fa00200ec90083250ff6128c12b8773061a14bc16b8836867709340228290848b00ec37186e502ba003c3fd8879189a00ec37186e502ba003c128851910f2349c0ad8067064a029c0568143048a01d46398faf0ff643949328f450f6612a4a55802b16de2e645f98b8508de3b62128c15d007609443cc833b06864cac06992010cb2195a19dc0750bbe0574128839f15ba00ec3cc86e30dca003c3fd8017002a1b04639833b0ce61a8490092ef0fba) (ReplayFast.packedGroup 6 0x400439484c30086026405488791c82179415b8d4700ee0a2a15bc33d0e5200ec12a8229041249fc15b454d92f6093c29985f3063d152e3fe80f08a67093c0bf411d991a047471e433781f2425a08ece9f1c6e00ec43c8c8d26f20474940822100f6351c638428d849e27f208ec33d191a093c31792c9078e38cc08e833705190a2e394800f00221e1c14545258e521e24a38940102ae32d481094c2896f1e54a4e88451c56465a021c0991c6e00ec054887920020dd4761849d068a1f9c3fe88c71b2e058c5238109083627649128897053207e40ff87311cd624ac2c5831101f21d541fa809504b6156c5fc802b15422c6c5ef8bbb17562f9c5b78b3d0f6a010c51087ae87e71cc412484aa87e30e945f68a3917c90e967848a7116ad0b0e3fe923e815321e404c82c322aa0c1c05487ff108a43f2054c08100760b0c3ff809910f24554183807d026a02a46c98d85188e373417e84a3092a11b46da81430a961e447ed8773108e1cc474894ab074a2fbc73d8b828787215c5d043a5873e1e441d2928726ae3b6473d8a5716562d7448b90131bca0e5c55d43a59ab6411471383971ae63b6473d8b5c873f2e4c5f08b7f174a2f6c3dd8e7a86431ca489d430d874a3002063cda7018d0b0e04c812d90f249bc8aa40e1a61231844918421097102a600b872f0eea179427a8f9a813300ec36086e30dca02649c592f9220e003c85c8011006e00f430f80a909aa006c0708d91266a37c44f48a550a0224443c8830c81c31b94371809900224be4007803d015200ec19d936109aa006c9c5910701c224fc0968fb7201e401442b82c31f5a3f149fa40e18152233437186e50132004497c800f007a00ec19d807309aa04d401b8e3d220e21e4259832118d603840e7433b8f0a1ca43a540e19c7a01cc635900f096642e4007938b0d8219cc35290f921d2038478983d7026d0c8604c86e5249d0c367d085528153026493840a38062252204cc8790146026446c8fe2813302640158bc8813300ec05190570ffe21e49f78bf90d8202a44278adf16362fb45ef923317e61edc344888314a2295450989e513e224442f894d90dea1be42e281790132094c04b830d16ae0c84192c5070ef600a4099430da0ae4fbc24a8e8284a71ffc6968a0a81332c6c56f8aa10eee1e543c38b5717ce04cc2838219005235bc04c89cd021f149430d40a9807602a2051c87901461fec08793af11aa1e2c18382fd19ba1dcc29b8cf282bb1a2496b410f81461fec08787830e524adc3b7410f8076028c360810f1b5e1e3462b8a0b02ba2fe40158bc917e64d5c528900113e2095c19282ad01ca0946291861a82bb1fec43c849f02ca34546fb82f9222e175c41b80550b1e46220a0cd0715f9043e05186e30f1a315c505801702820574800825709460d24087416780562eaa0aecc570ff60ca412682b902ba0cec148874907e214e42518bff02ce20da0aec7fb147e08e418682e1117220d20a0c017007621e424f8165069a29fc1e18302815300ac5dd40a38dca1b8c01d8879028204d4051815d178e094c5f28b97178e2ea45b680a916aa215c7a98b8313424c6452888cd26ae2fba0aec6e3028200ec051815d026a1b9443c825107e60e7c25b84ef978a1dec5a644b7a77a1deca11439f80761b040a081350146057443c86e30dca0944713905b07e64f941cf8f290eee1ffc1f08d7d29ae23342f383431b9a4df405880b32956497c92984b716f62ccc9b1846f074645dc9a544b790ae2e1c2129458873f1ddc5c98b8b172a2cb43bd81d3168e505c4668d7c84a309441cf87770d8214cc24484b720b6181c266c3d7208912de3ff854d04ae128c98c87730ede233429188471b9a3d5c1ca839707ae0394302858d0c3512267a48ba6873f2e54266877b168d09461cf8b8c82bb0504051803b026a1b94371887904a22f1c5d48b9702ba094e1f98a7a82bb2f945e38b6d01522d5442b821b1ea62e0c4d19319185a23346e6873881532f1ca108a7a814700ec3ff86e50dc621e43c287291f2205747ed876f0d0a095c1268253119a3e7c91885350a62212c505851b193a02a405680a307da4b0c09c81910d7d0946244803b028204d437286e310f213bc25b8141007621e437186e5026a122427783f30d821e4471386571d2219645838acb17862e845e28b4d16f62ccc23782510f8e1a144dd88cd19464d8a32cd4a92846215c57b8abd16fe2d1459581d304a21a144668b8726ae1a247ff42518f6a11b47ed87c729a226f44e08097142624441284657828200ec1f987910ffe04d464b83e11afa093415c853d052623341058dcd24be1ce46168a531d2252ac8d19025269d13be3ff84ef0c3a416c3c88f830c0e095c1eb876f108e3d5a303c6070cae2d945d08bc5169a2dec20f87b508de2c6232bc61f2421181e5c9861f171d13be3ff86c10f2213bc299854d04ae128c98c876f0ee6233442385231b9a3d5c1ca839707ae0394302861b13de16346708b6121222d22302cb65178a2d3456c8bca8b1b27bc4f98ce119462554122935329111536a55854708de215c5b28bc5169a107c6e0454797022d744ac8b448a675084a5594310a6611bc2a2c857276914cea188b7f16ba14cc6a988cd170d14ce7448685165611b482444ef97262d7c5ca87b5099a40a439c8c2d14a647845cd88cd2632)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12dc45b87e70f22026443c93e502c2389c82d8d0524a603fc9be886321e60f8494392d314a2294c52a89e51c4224442f785010ab2170c40986ff063a51fa0b0c03b008604d426888d5013a129c70a94ab0bce12dc45b87e7013221e419c814301fe4114a1883971a0a19748dd93d325a629444d088571d9103fe03f80ff03da070c03181911c99027625b88b709a2010c46a84a71c2a00ec09a809910f236946d98161013a19cc3358143073e4b7c9f286892049058603f816109fe3cb485d8db489ff1e44294872f1b0e477a0b0cddd0c2e14a48ef409d8086235404c803b10f213446d98da5096e129c70a807f026a02746da814302c201dc7d294ab06820ce63f38dcd067250c468291bb27a639ec2a343399d224a1c6cf8e7b13ca0ce204ec7e70f222354294872f09fe153c2ad864526b226eca5592531d22522c5298a2328be02747228c51167112de021803b0f2223542538e1500fe134409a809910f2232c29d84b708da12940dc8845109217942f3876f274634142c6867325be4b34726806324564b6ca54858b0a8d163668294ab27ca1e442c68e2720b6011c653928710c64b4c52889e50bde17c428080b30ab20dc491585dc8b1b48b44dd8e910b164b945ae458ba8e6215c302454ba4fa4b6a29dc8791196129403f914f26d9129e253854b008600ec09a80a9013221e467a8013002214ec4228dd6894f152c2688043007604d4054809910f2236446a88b7094e1e444879205108a2be46d28db3252514ee0078db51f36003c29d856e8a97010c01d81350152026443c88c7119623543fe831f001e004c00892f10f2218ac063858a89a3010c04c8879119a231c67a858d037213443c287291abe4b1ca008055003913462c6854b0086026443c88cd19ea231c71b85ab0bca179c03b8c5309a21a8c94a85dd23bd16ae04c887900862334463858d0372129470a854b0076361467a8e37026a02a493488c10ce2369c1aa91de8b1b152c01d8043013221e44668cf51c6e04d4054800f00e60044978833b0f22031c3b8858b908a3e6a2a5c0430132361443c88cd19ea231c3b2831f0ebe06e443385310a962a7461594008a9700ec02181350132348c43c88cd118e361418f84a51f864f9423687e71c6e3a44929852505dd134644e88a1296e19a2177cb7717062e041778b2b20922d741aa84d116891496241912d078647b43f38857276a1ed41aa8b4d09a33a6c71787c68907215c59944059d362d1a1fcc99114610b0e0b18db4856f1f4441b42af8e521e0c3b6409d970244a45c14043807602a404c8879008602740158bdf17762f245f98689056e2e641578bed2466450c2808a511426400427d87fd20060b0c5b793fb167a34bc1e78847068e29143b081a7049e422c7cf8be6866f1d3ca528ccf2636525c11491970ccd0ade43c8099013a123405488cb118e1ff415b9000858721e415784fb0ffa124c01d82c2856f0dd415b8d9685870f1419e817702920e3432380470ec21daca4042b7892621e41a2816302f6276412a8e7682a330944828d6f12b60a84213815108090abe3f988dd1185027604c80a900762fe4021802b17be2eac5f98bbb0d1221e41578337013a2e6465c8a5113ca17c42f780b30a02400425290030ffa13ec16182b70702482a161c7290f060b0a15bc33d094a0a3415b433790f2026402182af08da00ec5fc802b17922f7c5d58bbb17e61a2405483371406503458d8adf15422dbc6a58a511496279463c8d991fce02745cc9001094a4c9480182a705520a842cf8fd4855f232c32a88c6813b026404e87f3055d0cde5f9803b17761a2463a8ca30be2352c4438883197202cc5b7841d21de2e6419f837102f608a48018d4714cd0b0e43c8e3f0ea608a46a342b7a4060a2e3988aba82f721e40b184a1082904761149196813b21e402188fb0132230c05494390585010e04c88790086234c4638cf500564e3a021c0991c6e02548008043013200ec5fc80a900562f7c5dd8bc917562e6404e828b16de0adc20f8b5720ea47d40f8811d0a96400a08ecb6f16ae41d439484c3175621e425288cb0fce35b408e877702f507c620f8471054e44847c9417b8d2627d208ec19b063a107c56f8aa1023a26f44df89a11c423e748258814823b066c18e872915be2a842608a93038a2cf407c8e6b038627d40ab84d1196a0af48258815145a26841ab820b289d027601d8bbb17322eac5ef8b1b15be2a841ba80991c6e02a443c8be70a4a2dbc08e83a516ae0cdc801859f0ffa3a7c24180e1013a0e5c1dc8b3d02f6117c72d8899274105ee3fe833d10f20db4065852b23f2372c6a38e3e81c31ed43f682a712264e4462a409d8f6a0c7404e80ed182a24c448f897701c226f44df89e513023d940f889231f4e010405f85f081c305ec0704337863a1ed425288cb0fce244c5158a35143e245c62a8149167a1f1c1fc8a9282930cf419b40ed9eba321c3de409d8d9a072c25f89bd1382284c48887bd0e6e1ce4a068f030a0e17b4014814901da027208ec177094a0472292cb99175600ec5dd80a9013221e44ac8b57034e14941d78b3d0be60a3480145259756107c5ef91f515be2a84127828d2006066c25285f311962cf43f381d32092425423889a3134a288c4a9891118aa2a2c15086190b550ade43c897b0a6616f4292831e8517) (q (ReplayFast.packedGroup 6 0x52d42b745d7837e1a722e6c72919fe25ec2488c4889bb14a42898552864f019c65a8d1282c301141f28327066236e469a8d6b00e6076c0b082e105a60b7c26e84971d310586022804306620f946dc8d6b049217340ed8d35064e019c11c85d7274614a428985530cbe058427381bd032604da32fc8270ab9175e1f280c90cbd173603180650bae08e428d87dd1dfa154a07ac5d70dc61fd42cc88368087010c32280f5191a40021bdcbbd17962f5c33a837883c33ffc75d40438b9a078407a837b03b601141f2813d01b21e5402183270026362a2e6c0f5008a0f9409e80cb06f6076c0f086bf1e8107860f080450f2a14ac2ab85cd00ce08ac1968d6a8d7f088452180108d3b1b9c01d86e88b23166c35b41e187ca03540f08eee82071afc2f840f58db60f94022879513160c9c07a8e3d0a561a742ab855501b2032c56885b30a2651dc67f810281eb1e541f2804513161b6c07a81bd03b601dc777852901aa155c2aa85911bfe4dbc03346db8c8a1b6c8e84327849a0c9c14a46e584ee1dc2371c52b0b9a154a36dc7950c8a29ac80046bf9c0619d45eb469d87ca011477785570aaa07842c884859bfe1214033469380761b9c4644663802e040a32fc0f503b63b022c4c5290b11196e421883f1d3a093c6c446598e52386232bc89d0b2a1c9a32ac33305f20bf420942ff8c5e1d3c17f8541106518bea01874e8c53115c472889e8c0f238c44f889d0d5a396a302cd0b0bef0f54a2145f38f4e0f846fa43938be603945b98b9d239a2ebc20f8b410dda2efca0d8ce31376366ca028baf075e074c5f88fc1098211b418e8393049e2d6a2f9d1cd179a2dcc5ce8baf083e2d041d781d30c4e309c5b98b9d175e107c2f68fab177d17b65d78b4119e2506a2d5c33f06da446c06d82e100cd167e21a831d22be12e22c6c4b306a24b5a2c5c3af086a19fc6404579972237445b34547973217dc5b7453b916a22dc0e144c390ea406225ec2ab0f61010e39487890e9500ee01d8043066f235c880427387462cf2104c2310ea105ee3c490c8807700ec74f802b008623445f988db17da1edc46f8bab0076167c58d8adf0db61bb443c87fd119611b4800849d173210948d18a4b14ae31e448b828d16ae0c7425c84bd0772100c20082a702e306740b89026825b1edc3de83250e6d03fe71085c31ac100ee015812d200600ec07f9000807700ac02188df175623445f988db17da1edc01d817b1732468c52b891714a6288c7108a51134210945dd812d2006066c58d8aa10db61bb443c900126ca1f9c29d820916ae0c7474d881304e641d47dd9095161213040eb89690f5615e4491427380562f9c39484a500762eec02188d117e6236c5f686db10f22dbc71f81490986529419b91970c42140473589e90ce64baa104c4a5049e17cc0bb8209167905ee015804311a22fcc46d8bed0f6e04b480186db10f2058c250817b14a6288c46590010fce09cc3d6453b94a638843bb89130f2a2d5a268c49d118d12de83d8d6082f7058c02186db10f231dc6f8841d0ce605ec424866a843f107c7de821e880b1ffc4614209a12a2dba0f6c729136904b602186db025905860ed935481ff21e43728e5681531fec9ad409d8c3a346a04cd3df1719010e01d804309a202743c2887901324cc4a528729026a02a407f93a721f637542618f390ffa07b40b084a51092465c6c38e6b04aa4b2c85b838d0ce63e3ca4b93750e9e14041048b9f13d22eb2104c20925ae294452b89e5122e17bc3149191086a35d2104cbbd17c22e6c59f919d16e103fe01d8043013a1ca43c2813509a221e404c9331015203fc0f68e15041219cca008143080a2e7ca418ba4880b3adc9669287228a1edc73d42098076010c268887901324cc404e8785015203fc0f681610e52465c70a813504121ecc2b487510a02082c1148405173e2e845d28bad1752187c4f44405a50e4a1496b914b05df4bd452842098132010c054809d01fe07b470a94ab0076010c268887901324cc404e8785015203fc0f6816110921ca48cb820905de1f9c0cd8135073e4a1c4418a5114a6295c4f289a11c42245c20284b727e20cdc82d8d050a4b14044f444b79a0a109425b8b7b16fe2af453e8b4516ba0eb418e8f9d03e247d48258812896f265c253c857169910163948b93171e2dd457e8501199e0cdc1058a7316bd0e7e5de8b8d16f22ee45a58339884a265c8bb888884131ca4124822306fa1d44104859905ae1f82177c8790132010c01d9331015202740f681610bce17942688785294a1ca44658d930cd24e8c7c794970ea107b63948785121e0c7c19d41618076010c268809d0f0a5294394809910f2199c3388f8f292e055c9fe806681ff00ec09a88791d3e23649a1409d8086129c70a84d1007604d404c8879013a231c461846d094a1e4443483970fe63734a558fc324a634143f393e501fe4a1c9ab8a5314ae388448b816105de404c2414161880a2e5207fc7f30f2221a41cb94ab1f86494c6be8e910a4a3f4a04ec043094e3854268803b026a23546e68791096e1f9c45b809d108a21248cb80ff1b0e095473590b7071a039407c92bd23760e5c82d935714a2294c4a789a11c424e1c9bf9385279a2b6493b941881ff134401d80ff27ca494c344928681ff00ec021813509a2129c70a88d51b9a52ac04e85e71092) (ReplayFast.packedGroup 6 0x3196246841498bb332435482e3010531362ea8f0e98931f346db4c3d987a21aa620c3e1059930f643687a311ed309e31e8f82984706fc07e8f1718b9105e0cb86bc8823105c42184108d4f1a9c7594c21977e1a245fb4c09867a47aa600c6c70e852ffe743859096330cf41ee90b7192609545214ae9a3c63d2a570d1cb0ee12a66117874d152f011c2ac4a878b2e0dc493e86090d6d29ee1ea8f0694d723c431f8ea8923f178428b861300aa1d523d4cb0b00762c8a32ac6cb0d862e2401d8b7c8b0321ec95d417583a205d42604247859a0f2c62f878b0b02091c5f18b7f1ce2215c6814247848e1b0416882cd07c20f2c3c5890711aa39c43f99331119220fc4d4887b080e3f6c03e853701e50b4643282cc848f16043d48bcd0f520b341f1824718be04043c589070076247c1688d5717a10b463c589070202317c12382cd07c61ea448f8e710c3a1fcc46a83e11d761ecc41a88330b861bd45018993110e10743288143251e0cfc43d841905a2195248fce710c3a295448889488f530b341f183cb0f52245642b8b2a8f530b341e5878b120e52a43138581059a0f841e5824718be1e2c48381d30df2280c6518cb910ae2e245ba88d50fe621ec47a89151b55160616683cb114e3a6227fc0610d750b3662f933d059a3d4462f933d156e0b3449884ff25fe2efa27fce271b364cf462f82cd224e1e2c48382470b0224c43d486cb175e2e7465c8a5113ca13fa3d4cc5f156e366c99e82cd224e1e2c48382470b0224c43608bcd17422e3c599901507460ee45bd8b4d067a3a146c3824f0cb63874397920b1e5913fe3c5890718be091c827933d1b362adc166858112621b0430e86cb15fa17c45d78b410a0202cc0e9885717120cf453592471d0a4df41b686ff24560b7c8f485c3146212c427f92930add16061668ab7267a317c21cc1351ea10b3655b891f1762247c8278d03267a247c5e6878b120e0404123904f1b36247c5e5861d14f631d44f28a0314a21bd44418581251e1e2c483810118be091c8278d9b156e247c5e589e514a2221c166861d18ea280c91d89e112e212d409a847b0c9e158c6ab87a915ae2a645d38439115929ee3c5890718be091c8278d9b156e247c5e5861d14f60cfc09a810301660db4713841d1bda252253dd34f14aa2444713894894e32e9c59c941f24e9247e713933d18be247c3c58907267a512c123933d1b36413c30e920714d61be40e9943e94d7040499e82471406328c4298d5717d51026398949329a201ec9024247848e0f2c55b840894c73cec5fb4a6197862f2c33c8bc08813389c62f82470796366c36d8135267a0cf43c586730202241c9be8e85146228e43c58c5f0ce6091c1e5833d1b361b6c09a890726fa3a1451881010cd612c441f94b508120e4412a8759002e197c03292e688130cf41e581010f16290c2048255037a42da521cabb013e1d6251cc33d07963c6473990b7197609549d580171e2128c632d8e1d0cd619bc508c5b70bad282e8a28b86922b311c07984a10b621a72123c247122927d62ef9249150e01dc92e924293e71cbc4f949158f162452123c639048d27ce276910e848f317c74c86730076235436d8873048d27be42a8b9c939b2d044dac853166512067e78481255525a679f8b8692ab3c8c5fb447b97a21eec5eb415996fa11ec5d1410182b20abc3f9878b02024454432c3cb1d3105660ac87290f16040411487530a62219a0acc1010f1644541e5886482031ca43c58101002e056479c89690202206c4aa415982021e2c28985291c0205624b4c1010f164f8c6be852902b125265998bc31aa22e82080c78b0e5218ac1a1945302024f8c0ac88670a6e0c1c12c899f1d310c1e17d8cf282b31ca488682ae820323b4470878b0e5218ac0808d830686212c2f386db11aa3d4405580a528a6241c18382af0ee225240ac87e70fee09641e5945d197643ec1b6846d27e210744b488ad14c2298c48889170df226d48d38b9f03a62cc24dacb3f16b22eb49998b9a92d32fdc5d78bd9136a2d6a183c78b0e5218ac46a8969060e1dac394890f04ae3a624b4c8ed11c21e2c394862b02020d0c42585e711aa02aca298733120e0d4403e93f112d2096468b945d197614c423686590f6627344298bcb16662e845e18b4d171e0ee48f249cd97ee2ebc5f18bd91e7a26d65a08b9d077220924b4c7290f161dbc40d874f0a622452080c8d50e521e2c3158841020226d44b480fb1d3126d6394878b28aa26d2080c7290f1618aca2a8159060e04044dac7dd1a26019a183c76f09561fdc0074159855e1fd419d41018f161ca431580cf108223544708343060e0f2c1f18101016205640ad887e860f1dac06788410e520d0c3c5836d031202c49f8890f02020c1c9744979884a2222225c44b082125a61a1815324792556394878b1d61252615787f312632f8c495c8531785247e4298be2922b345c460ce711d31226e3d189aa8497092c8e941eba19a368420a41af835e07aa43ccb7f0d8e2df21b0c877244a0d8420a485186962452413c635153d208e118806686c30d341b048158c22156442285e3104e3ce23e8c51d0c7240ec30a884501661d4c105835e8f5f086c3bd87c520fd1dd64d09095177d1d962c9884520751b9e4778cdc8dc719eca1a46db9c062f5c5f0867517791afe3c98d868cbf))) (q (ReplayFast.packedGroup 6 0x1dec593480997b61dec5a8477d97a21dec5a744a98d8612a45288a5314aa268471089110dea1be4402880903a64f3459c8b27086a2aca3bccbe90ef62d62254c33b290d09365e98bc716da2cec5ee8bef0c4e1b0c0e98679231d078607b8777107e1cbc20487290496093414684a9162a2f1c0f0886d04a6397a0f0c03b17a61874322863f0c722cec5ee8bb90d8619d40f08863070223120f0c03b17a6464c4348ba9119a074c6e681e117dd12a612680f70eee1cbc204872904961cc4423883f00762c5429584a9092612741c08ab7208a21b443480470c3a18fc45c88cd018e1b6c6e685c10b861de43bd8b51169a2d645a58b4f1d7637ac833477997b62fa47ba8a70895300ec3bb88cb118a1b0436f88cd11b2094c30e864510c618e41c786db01ca4eac05389d9245a25349c3877b17b629c45f4425390da35047a6424d81ee1ddc39784090e52092c423883f0026290460884a501f61da4462838f10c63504a40424b84960e94127828d1822004a125cbed17ca1df41258b550026093c608424b8efa0a345aa40f78eee020403e8d290946095c217869d107e211ca688729118a0e5446b80f70496213c5e28779178d092e36f86e100261ddc1298bed0ffe10bc1d2824d108e092a129c77711b61fec9ad883f085d09365d58bc917ce1b7c370801309461b043bb83a504a6093471687ff06921dbc3b984a916de20fc422852301ca027c46288d10e121c0c5f9860f1836188452889f10c35271646f8fe28e8b07dc12c4715975e00ec5d146978946129457c80128c5725c452545ff87be1e7c11794b9222a333c1a185130c5517a63ce91928b5723c443744f98f362a9c28e8ecb21e6156438a903b0c2a21146374407913a1d3c00ec59700390fe6252801285a70d4420f83570d2e4dc48d041b9880e23142df88c6832b06e40ca83f9119a239447189ff067e113416985ab01a613e22d5cbc117863d4482d8bb10cea252450289e50be202cc27cce99095f0f2c1b642d387f2238c46681b91ea206544ff833f089a27144298be317b22d040e9862705a62efc33a88570df22e2450283cb13ca30ca169c0d306da0b261e5940e837306541fc88cd012230148d591891f5e4caa0cac3f911c227fc19f844d032a26cc0dc82d305920db474380de85930fe416981b9026a06544d988e1067e11341f082c91d0e4b6a164d1951d0e0b22169c3f9067e1134257836d10c60b4a257c19513661f64226833f037204d44ff887727b6110400c85e918750b4e4ff844d067e5184023819513660fe443b836d1b1a2184114874d0e8a289c42584f70aa906e60ca89b307f211340dc8cb50fae036c2d58d8d10c61d3430a41b985a606544d983f911c218e43ef83f913fe16642ca933f0372011c2ff88610ab10b5e31c933e85a706544d983f9119a239419f844d10ee019403082d70b562bb420c82c90796058c2ef84af29a22bd20cac3f911c2233447288e313fe0cfc2268877112a301452d8195197a1acc89a86b105a60ac4023836b06e22a1c51383cb10c6180455f8af500fe13e48b641958a9607e41698a27161a06545fe836d0e56218483c874e961b289c06f806706da04942cb886127d90fe6226887711420fe4586803b180b1a7c04843f9889a21dc44f88a10b360fe419f801517fa019c86580a11e6d2ff6030819502492c362268877113e22842cd83f9067e296c16b8cbd00ce152c0ca81f9024927fe19f844d10ee0f8c86d836b06da04d406a80cb05920b4c03389ff113e166c45049ff867e11341f1836d01960dac86d813501aa0b240fc82d310ee239446689ff1da22afe19f8169060612bc6fb4a2780f601e403b800e85930cfc2268877059127fe19f844d07c60db406a836b21b604d40658a2705a607e44ff91951b460ad2513c33f089a21dc5768419093605a24ffc33f089a0f8c1b680cb01aa0daca288229196a51a439585150f0a1d3a4f6c1f91d7d217e022885e8bff0cfc226887706d60db455f919501b60b261648aec83730cfc226887707c217fc959836d01a6036c865816900fa06e415a8aec938b239446689b7926a2eba4d8cf4d290124fe1e58ab6926b214c5d0445190c2218c2ac43f9867e113443b889f114232d43ec818b24fa08a4220433b8f8a3aea133c45d113d05f6a6c85ee80231e240084073996a1f6422889ec806f19d46f3401b909221046324013801e48fa008c7290ee1003e883817d006e42e431f80372172235c0098011001e006c64a89b6807b052c0e384730dae03a41fc89348037289c49f8bfd00260044007803d067627140398267003638f44ff8d9718d626c44ac900e944f38f4009801100e6003c9268bfd18e627fa01bc2670022004c007803d006e01cc376869d249a1e44a408771144e20fc49f93a71809289e926803b161a0044009800f0c72289c33a86451e26441c3618e3d00e6215c3a189ff18d6403a639c3d1134d099e883826728291b9e31c86e68db302cc5324267a84a099c607924c82fb214c0be426798e63c4c49f8e3d00e631ac80780130022003c513826711c223b46c891c52171099e88380110026003c51384d502fa31cc789893f1c7a01cc635900f007a00dc3c5826718e2211c85c86d9072a1b2c25690f90ce642a2638c63f18e131ce1eb932f002600440079469068a5242638c7a121a1) (q (ReplayFast.packedGroup 6 0xa1c02a8c590fa6241c1e581951cc60b440dc81fd0ae2211c4248341068601dc4f98e1283fb49f45fe81fd0711021604288e1113a227c0cb886910ce0bfc0338e5b0342489416d883d0e22191431c85371b2e1dc426982011096465c6298dc907d908061bf8201069d134e01d90371d310216470889d113e065c422886705fe019c72d922505b620f441a8ef70e2218e46228d970af21fdca49902d01090bfe4708869032e01949ea86ad0d62164c269948d0872398c230428791c21e5c3e6854105fe20fc434889d113e065c16d84d300ce165c2c98e59050e523217fc7cd0f2e23843a7801d05fe219a00ec01d11390bfe2a087970f9a1d44470887310d20a1c17f862f87a23a622a0c7cd0f2e23842a0862f10cd15063e6879711c220f441f8867113a227c9ea819700ce150416f8e5885ff18bc17f87508e1f21ec46c8c7c8e17231c24b80128e0b1e643e745438926150c6d082688a87124c141833d0656330c393901f09be1c3c385818f0e0a150c61187dd157e38ca36fc0a90dbd394e195849509c9393e3dd8b529c9b234c4398a091a5e390e6e988c49c7b0c044ec4e358c824a7a393c32b1cfd1b7e6dd925b0dbd108e0f286410e4d108623884730842108a570cae10ed9072637c81c90de938be4b68a24996f32dc15a48eb91d622922c8c8a10b22227a4fec45f13f91b7e36f80129c5b2d947ad86cb00762dca715c2011a25389639483e1045e05ec14b82dd1c49035606a90069c4b08bc8824e199b864eca6f0c1c10d39181e47186071bc2117c65a4d97913a3e5444f42898f2e1ca47d9865919ba1504298862f10661dc414482d91b2e08ca70ac72d04650bfe17f8df785b20cca6fac333106d37b61a0834300ed37ae6f6845d08be32d46f54ded90e623446f04de581aa37926f5ccb1010537961e4836c950f2a1c4514de1913e22843ec8cb0819f033c03b42098fb208226d0c6df1b41377e6e189c29bb721a46eccfc307d9375e1ee91cc8d5f21cc3574dd38b7e1a726e0c79727c527065988b9f176a074c4fb88f7138200ec4888bb30db60de26dec8d710cd36e6411836a9b6f23c464d4db389ba14a42ee85b31f2136be3cd83269b431b8400947498f0a3c321a6c34d00ed0ca62dd81bf0025042e127878f1d3a38740de8d8902161cc4127878f0ee6482c0098329291e1d2429c949f106d367e31a8c669b3745dc26047478e8e184a6cbc019002a4e8c3b087509b23238c7c04d8d91ca1e6c4ba94429b1700546e48ef31e71360e471889c9ae7426c4414d6d8f2a0f54434886d1ad718fc47b4505920214144914d5b9186231457881c10025354e21a91ac9a8f0c743bd826c99130fa46444d3987963a14720819525c228e4a044d2996b62dcc0ca8b9d168217ac376944307960cf469488751d0a212c7208fa525c21cbc51c8a4327b636d465d807f010212b2694cbaf063a074c31686ed17b23d4437c8a03141a264c48b865115260fec3e34d238cea2f621c9c393177e17de6488e98872717dc2f587a71a4644e45f18d29012241141c94d298f4e44e47a88d29231a2eba691c7a707c221a4691920d177d348e1f085eb11ca348a694c4b30bd6242482288e317c6348c91a867517b202441c94d23832a510c185c2cd1c4e1e9c19e8c8d02ee093c71981bd045612b48c1830b1bca1dca643c46d1d4510e609a86b50872233464381950ce63d44a18923519b7424c7b78f511256214c6948ba0887304d435a855d290a494c66d81350ce61ad40ca8c8708721574a428e892956348c33981350d6a0654a558d3590ae34b65b28d298e862cca691cb5d0e862caa2aec55d1a46454c5bf4d238aba336c21c8c87026a1ad40ca86731d12454c5958b7716ba43e45bd4d0990ae2d943a18ba08abb0dd409a86b510ee1e4c4848e970aba36ac46386850ffa1a740dd8d091a2b0d2c689cdc31f49342635a88770dba2764397852910921dc47b082850d6e48942ee84dd13fb3a1c44f455d8942127c00987fd07e627f467a85bb0b6208ec2ae828518b6154a683c857178533c65b38ba3179e1d0c59a4cdba2a64f9221cc6c1026a1ad443b84391c46231c18584a119571ff40094c9590ae2f02643c135132a1ad2068c0d100ed23f647e8c739a0e4592637c729199e1d442cc911286cb02cc1b290530be1319633c909b1d75078e47981e2898b13146bf4c3b8bc6178403b8845186714741be4c118a8e2fca57cc78715f12c360d8871e95f3188430e8edd15eb178c2f080770452402255fc2e104691d2e1db874a94e3212473c4a5b91062fda372ca2f10250a2614486e4944f2df433a8b7e93ff211c1a083431dad01e64728c9a80ef01dc03c407b8b1e384a03cc07b00f2004a4a6c64318d11de65dd867f17a915e63fb87f5002513be6e6911f0af219e495844a98a563cba0f0c8d912e903de125877703c233fc07b84a91692124c6498f3901f603c2254c24b0eee07843b680f70efe12a45d58f3901e214ac9c780fb192512a679c80f1094a516a244cbcb14c22ccc5b28b4d1a9645dca23424b8eee078467f80f700763ce448783490496129407d838f19760e5c1e883d7091213bc46488c51b564404360887310ce093431c87790efa202442786db013212a43a18b6489df122401d88d7119a09343bc877d101213bc254c84f0cf2189c254484f9672) (ReplayFast.packedGroup 6 0x12b611180a70d461a64615803b198e23940d082dd0c5e114627384df03662a0a1bec7850411089642485e50bce152c1128076869f1ca4a3840a7814e088e01d815ba08a0f5c74c411d90a62e3a053c87505ae021408e84510446238c1a7815b0076005c4ff84650bce005c00a803b01220f2c1be8a43014e1e4c518437d807632ec63592611a1d056e11188e308a204742f382d70076024443a837d0cde40ac33380ad014e056c232803b0f2219b434e8e732392094a232c03b1d310df6228822311c600ec16b8091069e047400b808510ea11946d3837d230a15bc2da92930f2624643b9437d8b1e40821a7c11d0bce0b5c01d809110ea1ca481b8e0b109602b43378c99069e3ebc03187488447114408e801710ea22741be87850e524f249638cb510d240dc32f822307d90df643a889d11420b8c08e85e71af6114404282d7007602440e794070fbe0d5481585990b2a0df2228c11d0bce00ec43a8cc711ca22846bd81a1187e16642ca902b19660df694991010dd104763c8803b023a055e4728706823b0b5c4d784c30076024443a84510f0a055c65a92d92986228c3a8884b023a39d20abc4510f0a26bc261803b06fa055c83784aa82af00ec261845106fa1e144d7887525d612b4a0081571fb61032256c4c3010a26bc228837d22061e1401d8f191b163a621bec785135e21d41be4223810a1e1443a803b04460df68cb866f2056199c0c483b71abe238c34e42238f0a088c1f9824918a60df40a2853510020bec1484451810a0b5c261803b012221d422881cf11c612b474388a3031212c43378f170bca3c6403b8e73081912b601d82d7012221d40428451039e238c4d784c325b2212c975866d0bca01dc74c8e6b0cd212b24d7c72f0e6201da228c4c3010a0b5c01d809110ea274c06f92d908a227cc4d749d380c63a1c8cf445189860b5c01d809110ea4b6422889af80ee179499d4451898600ec16b809125b2037c02388751f4a2c0403389af1142228c1b685990b2a11424d7c791135d19b601d807d1e3219b24d7c03b135e225c9f18e98935f21d416b803b1b0626ba261c08505ae00ec04888750986228c66387910812018c2b58e7501be01dc4ff89d313e70f8460549d3810a00ec16b8791081221d42618d83114602446638e75135f34e474c44c3810a00ec2c787910813130c9b484090cbd130e2dc8801230a01f4a6889d286d3064c16f836908c10b5e4d782d709863eaa4d7c63910ea1a7c2ef860b1a4e269447181650076489c28889f4934b00ec60281351cda228431e922514da3e8a4a9ce1f1765038e07188c6927312840094073a8ce23340ca87850a821ca46ef8ddb1f3e0d1498c849d00e60072498c8cd1dfd0c0e20c8303056915062a08cbd0fb242ba473cc1b0f5e2942470ce0318e6352a435d3d7175d20f631586508ff7529c82c47f7937640fa35fc849108a1afa3eac7d5165e4c0c59447d58faa0ecc1d78b488fab2d841dc8b428f9f40c47c98b268e232e7c5d28947165d1c065d68b3f170e2dc45f08bbd27262e6a2f6c1cf17fe07f22dbcd23177d164e9cd93e116c1160e5e98b3b006e2db22a0c8772435134e5c88b8d165a435c5af415d975a2e7c0ae8ba488b7158c79a44598c6a36c443540858f420212143c94f0231098659c8b27165e3d4c59442058d5a06820fec89f1cea365a042c8e110ce18e447088670c8a021207dcf5319ce40ca042c08510e60b4404288e1159a21a41cb887510e60a1c10280fb23fa2dcc5f58be316822d6c1308bbe81f70e5c0fe40e7a1ae2cca042c8e1010a316407d90a908b2228422d88670a822b3432280e7114e3dbc4298b65171e2f0c59993c5174107f64538f692126229c9e18f6f10a6086c5e08bc3006e2cca073c1fd11c203ec22c8869010a3164450845b10ce19141f68acd0a8218741cb841d215205bc3ea87b3050e039c054833309a5098610d803681cf2aa45738b2316e62fac5f18bcd173a2d045d78b5b177e4edca0d821b0bda4e943ba80c103a6160c33a899d134a039c0748507135e05444a98d430552046c130893885f3446417c80a907f11506470825c89932da45af947b16c102c60588076869f19bc33585b70ade1cbc72841fd91c2456474c88e101f642a48ac808518b222840c7845b069e07f221cc85716c90d3e1a78d3d188d0d3e6d087011cb90be653f8da11f0907f647081b9069d03ee04287d5050e23846368cbd03fa207c07d88c51c460dfc43484c905fa1a74199843922b206e207dc8e101f608168ac8e9881f70a1c04287d518da32f40fe881f18b2062c33988e11f0e459c16883970c5e0ccc17e82f905f6239c42288470e5e10246ca80fa83fb238443481fd07aa3a6404287d5050e31b44708205069f0d3c3f9837f918a0704711434f80261a743fd8c46840b3be461c42018316239c20a8205056907f604287d500aa31640c588e110d208041a78f6312ea07f465e828718da19cc1bf84d381521fcc71b8aa500260704462437f872e03ee17f8f68807303ec01c42ff92623dbc1bf82ff10a62d946bc8b3286ff51945b9434f868a105424d841922b60e042bc82070edd0bfe5a48b43168e2c9c9e28b4a840307f4470886910ce021462c819100aa3f0c1f684e3040220ec29b8f2f0ee61cc408842018fe63a620fec8e110d202143ea8cbd1856)))) (q (q (ReplayFast.packedGroup 6 0x1c8c4578d92874b02f491c8bf510e61ddca528bed0e7e2fcc3db86e900761de44418a57122e29444f28bbb17aa1b741fb884310820e945d58997170a0f2488a8c6f0e264ca41188aa326d602c21d2c0bd24722fd44398777294a1cfc37486dd17da210c1ed911518de08c4606851b0cb2525c1d2473f908220fc2898e12874b0f6c4398bf30f6e00ec3bc888314a227945dd8bd517922a8456f8b1b0e262a8c6ff859508462f7c5fc83a48847237c21140f789662fb491c8bf510e62fcc374803b0ef22eec05e8bc90eee20fc310804713d2140498d87530fc2165454c85530c8e237c07b88bb063e077c39140f797da03dca6447138166032c31091648dd302f45e48bed24722fd44398bf30f6e00ec5ea87770dba0fdc5508adf1636210441f94a5236a14746758a3b0c3a4c6c3a98e13292e2f7c7a78613074a49641148076874b1b0c5298a4b14aa288c4b889111a8a1bd440287ac817b2f245f6923917ea21cc5f987b700762f543bb86dd07ee2a8456f8b1b107e2f9c1d28857170a33fc32d86e90fce0e5c1e983c717564ae46088b3d16de00f406e9215017a0a8471d470797aa40045dd865b072e0f4c1e38621167a42d45b741538072054c05846e9879a196a36ecb9910f6474235cc03b10e61b6c6e6888b14a2279430e85f08d4b233443988c48d4705a4425430b99220c2a081c5eb02050b4e25982d28d4322049ab459f875a167a070c77b01c11a666f693aa8c2f0ebc6a9460580761812006c6270019027604e8bf88bcb057c36e45738bbe15ca2f1c33d1bc9112e19f844a8a4f179429345e18bc23fb21a4c61701a505a62f0834881a70d1c0b4407781a601da0a9c15300ed057e0af80768193032403b40cd819a01da065c0cb00ed05960b28076815f02bc03b40a5814a01da1a4c5e300ed0286050807682d30d2403b40ab815601da04bc09700ed005e00b8168802b00540b440fd802a03f2337c3b921e119b659d8b2f164e3e4c59646698cea502a333cb6517822ccc06088fc85df2f5c5f086c3179505065d68ba102823aea02fcb6717ae2df45d182ef00bd19865f08bad03a62cfa126c24d1751197e23788248cab2f2c5e08bb11a9e3aea317cbbd17662e345988b9f104a2ed22f3cc2117c516d634489468b272e745df8b4116b62dcc1d98f308b1f033c1b6434d86960d322c1c59b09c2137c0c882dd00cd15be37686c30ade42f22b9c0d70d42183a2b7c03b17a515b606c927a899f0e84267456b892623143b087fd148a4b422a5c79110e1133e21a8dfa809f013c1ab44c39be6352a256c1c11fb501ce03990c117e1121633c8481886a352c206cccb156501ce039802b17da3edc5d494311a0a103464891530c7e1202039c02b17da01cc31c840c80e72d540158bed0f2200ec5e98bb9178e34140f08ba9081a191431f8b3b17ba0ee433a848127c62db42c193750b16086c43d8bef00e62f92240cbc700762f4c5ee86c3177219d459d81d30c3a34140158bed119a218c12686f917de0cf45028a0313ca328c8b28cfb1bf910360158bed0f2234140f08ba90076346c6de886d1a2e23341eb824c8813271c4e58989125a014c15f86c9205d0fce2ef92010c16183c69385190d710d0e06c90fe85ff18e472342d7812218e405642c39ffa1cfa147c59316562d741d78b7684732dfc32a8b7a84472ebc5b989551831037e43e82c2815b00ec04fcd0b07aa3a62048d431015a5254053809f01be02b401d809118be088a112c76f04fe20ea111d297136a3dbc4298bc3174247145b240df8076181431f93d8815b00ec05380ad1ada3a62056ca6b01be0f9c05685e7002a027c3c9803b014e3a6412783490ae60a3c31282391f1e28c206fc3e7007632cc26780df108e3a7474c40df815a00ec74c87930692361a056c03b015a26bc3c9852912321dc2056c9af0f2600ec03b83f304921dbc4008dcf00fa03f4206409f8f2600ec6208c9707c2027c4d780ad076e52f429e8529131601da056c09f015a00ec3c983e1044612c483482ff0bca089433840ad98821e4c01d8409015a018c06f82fe8447027c620879300764f6c17f80ad0076027c9ed82ff0bca088c4d780a705ae19846d28e1285ff31044ff89f300ed0b5e3c983e10076179433382258cb63a62111c63f192d02b601d856b0811027e64b863f015a00541a18223024a027c64684648447029c01d8c410f2635f447b84c702ee3a62056c3e1192e1e4c6be8c41007602440538065045602b41a191331bfe35aa056c22b00c2019401d8ca701be102424292d90e2623da053c2d7014e30ac11180ad05fe1174112822b07c244cc1b9834320d108963c88224844f0f2c19e93130eb2212c3ae91bc844b088c02382d7014e30ac05682ff08ba08942568699010a00ec0488875044e212c4d7846525c228e48de93db0ed2031c338434f9a522f8a113c03b108e0d044ff833d0a522b82056c0a70d461a643528c2b010a0b5c01d809110ea1e1439487d90e9e089c1a79197109612048cb803b015a13b42b694bc815b465c32f8077015a19c2240cf19076e004c90c94bd0ede13b46ee825885ff0bfc240803b0725120601d82d70122047417f84ad014e1a64111803b05ae0244240885327691206236848108ea0f5474e861720850bfe25680a70d32088c01d82d701224f1c33987d505fd) (q (ReplayFast.packedGroup 6 0x4c1958834931715e441b48af8f762f6a3e1c7c30f7624ba413c7bb17891cfe3dd8bb6877f1cfc1df8dcd1fca1d2601590ee8e83123c248801282630cf4098473f877e0e5c6e6874116b21cfc5d64741877e0e5c6e68e4f0f762e9c39fc3bb285a43ba1dfc7411c9e16941dc90b30e7e25a43a085a51c9e0efc87794251b991d0639f896916b22cfc1df90ef07662dc46e683b9175a23bca14473f8e7e2d641d38b3e8e7f393c1d385a58f762ce22c6cda11191136e3c685d11065134e46e87f3091a36aa22ac455036e005222ad2cf036e005a1bec8df1a990de66c4838c823b1e447478b75051222bc08e845517363d1c4418a55122226bc5c884d31726262c1be81e110da0de45c544d38b1a11545cd88af023a0a247a3888314a226847478b75099a2cb43c88b8d0c7e44044788d0d1a2e2e2c5af92450c2d115688187490f222e4c22a837d8b1a2e347478b75099a2cb4324811d072e0f2c1ea8b5f248a134c0608c84823b3a3c5ba82890b1a2e3445787291baa2cb408e84db119a238c4728b9d17260df45c58b5f0b4a30045c845a5814e047226dc11d1d1e2dd46ea8b2d0f2225d45c78b8b014e136c5c8411d823a2e7419b87911d1e2dd408e8b9d03c22e2c01d8b9117363754596858d171a2e4c31685a51a2e2d7c2d5c0c111c116963c88e8f16ea04745ce81e1171600ec5c88b9b0e5216345c688af06f22e3c1e08a028b1f1e446f48d1a89b73a3c5ba858d171a22bc9f1910116be2e4c36190f886fb37543c2837d067a0f2c6048daf222a011c031845f1b66163a267c3d10b55115653f886885131e2c14484551716133c4b78e710b4a2e7459688550e7d133e0428b9b099e091c5af44cf88aa136c596873f172a2e2c1448085173622bc2678f83168d1cfe144878b23662dd226dc45517160a2463485a485130a242c688af0c8a2cb431f8b93171a1e2c2d28b8b120e2d7c4a389eb0482136ca4a873f16e90a262c688af0c8a2cb431f8b93171a1e2c2d28b8b120e2d7c4a389e514a223bc0428b9b05121ecc99c45a5972602145cd858d171a091c8e28b5e8b1b18e43a085a5104e011c2c6882b99ba14747c5882b21b928c631a8c68904f16343c285a5165a28c45af8a3917160ebc4578a991726209c5cd8d4b257229444d08aa58a3a1f4454e86aa953316943a080470b1a28c4376855495071ca43c28639187646d22c6c58d0e832e3c42b87408b1b28c49228b47172a28c45af8a831432295c2c6808521162e5a22cc8e308b1163651c8b8b14622d7c457858d17352a0e5188b5f0b4a2cb451c8b8b075e09045418b9b25720d5a541c98314ff23344c54a39947229b64728982947327cc3738a390f0a29142d28a3114cb011c2aac7850c7214742aa85590a561772522c635194128e651c86e7172d28e64f98b95168e1dec5188b5f17361f1445792a7110527be1e88ab68b4b16941eb8ab68b4b309c5a38a3116be22bc5ba839b23022e2c2d28b9b099e453495c8b950166013c1058a648b4b260c5ba88cd13dd12fe2d294450982305421b91bf1245071e23c81c7097d28c649f8e90936b0f2c19e8255136927fe19e931310961cbc03b49b5871a31ac46bc1bd01f922be4ff89b5171a18d446b8d19136a2e344ff863511ae34345a388af14722e3a457cb5f146226d45c689ff0c6a235c686802d18d22e5c45788e3173a0bc49764a39936a2e344ff88d7005a2e6c31a8c6916be2e2c5cb88e7172a1e146de8853173928c64da8b8d13fe235c0168b8b0c6a31a45cb8c2727f236445a387851736239c5ca48d793fe2dd451888d713dd28c688089ff93162e4c4da8b8d00762e4433c8b9b13eb23344c149f387ce2ada4e9c1f7046526d62f589b50dda19d43a492cc936b1e445c9863f153e2e6c33f8b91135f00ec4c5c11d173925be3cb8c668bbb14744b985dd19d61d5c0328e148ecb15642aa85af12e617743b28cea926f18d427c491991e23b2a36cc04f229a082c36c48fd8e5601da45dc8d522b122be46b887308b11d661ea8c3c8e93029c5c8474199222dd239fd2450e810de630e8645165a2e3c0e983788e43191464447138c7a21b2383c1e5079e1392374c24f06920e5236ecded06e1172e2868ecd0b95115647787a112ea3a420d8c33111ba124c14186dd126e06c422a46dd89260f3426f46038c0608a40b442f990e60be235ec2550071173e2e68d62882f368446343a58e721cdc10a8504821b1cbc3988ad081ef37444b79324817b48e45fa887317e61ba401d87770dba1c1c5f6923917ea21cc5f987b70dd200ec3bc8883149625c463c8a5113422eec05e8bd517921b745508adf1636210c5ab80f716de4fec2158b3d021a0e946a286510c9e4c940a681470aca157c2368ff1072e0e6c5c28d2f07b70e3c9748e1701e10e9601d8bd50d821b0c5ef88df0c82079439087250baa173c35e8417271e0184464913709c5043621593fb0f6e220c52b8917149625c452889a115422b7c58d8bab20ea0c742cf81f116123eec260847308b6383432786c30da605c207bcbed16ae48e45fa887317e61edc374803b0ef2220c52b891714a227c44c089e5177602f45e487770dba20fc1d28b3d0c42011c4f485f10a02196498d87530fc2525c2ca820b01ee2a642a98bab0c8e148c18e83b9084a13040e28107021a186c13586c1047a) (ReplayFast.packedGroup 6 0x23144658097108a211c3948731014604342eb92e104a6187431c80810646380c2eb85b10c4a01cc25988810652276495c91df0a4a2702051c847072a3e243b488631361025e36084cd06ea12cc3f3876d0ede10bc48785230a520ca412a819b01a6025c65d82d510964ae40b48e0320b64b5c5288a5514ae1fb43f589a113e2244448b947d0c363dec7cc80a2864701cc3f487910fce1574290832303c22b445d684cd0cc20dec55b863919220e5c1e58d4116b22dc42aa8be92116086c4ac8a19023a261c7618345093a351c129823d0bae0e521bdcbe1099a2cfc31382ef177a1b6c1bd90f9140a28345b889e5122e17c405984af083a3e645ac85f98d2e05da191c7e90aba148403987911e3a2fdc7a8839318f613345d78b4106462efc2db90f91a510c8e3f4879118f62ebc1c98b5b099a2d041dc8073063a011c78e8ab7079641f42aa83232116086c4ac8a19023a261c48b8877068a351c54987c7047a107423685f88abb00ec0538bf68a431f9c3c89025165a3a646c28873150e1a944668639038221a434e80810b760edc58a823b0b621cc412c8fb7050a06e42a9855d21b21482596c7910fce1ca47c8852b1d322c066c284ad0d4926b631c8edd0a3a05a40fb8cce825b24b409689ac95a3361435288cd094607044348013070216ec3b94acd87ae1c4a55fc75303ee3e7a559c3e90e252a663db8338950f233443346fb875e1f9c21a81d309761304236880711961b0437d4a7181ca050c0584a1b87ba464a4ffcbb90cea4dd24d9cd171ad64f8a4d7c3dd156d1fa63f4807288a332f402a82dd08a1266e1d98ad893332e8c33c8bac931327fc97048918f0a3e32383c7951a650b6e24983cf03ca1c1c27082db11220cd489b838d10864d6a20bc8df1fc6105a47ec1430ca507ae80e81ea860721ec181437386e608c465f861106da145c6f6437386de23f41b947158d861b2c38a494390fa04d42ef884a927318fc68b491f869a299a257c33d095d23f6423891f1bd91d1e65e845d0e8d225639688fc8e8f1acc65e8cb504621d1c1b888471bda145c3aa4747997a08c43598cb50c1224e22a0c8770a820cfc3a38cbd0d3e22541188a8706e224e63aa938d11f91d1e19f88770a82180c4d987cd196a1f5c47c80db24c61d1c752405780ca1f5c02b490790f6106a457c87d0835090e6d0824290b710e45ae482797ee2ebc5f58bf111ce2d6a3f7c18708a91f2e3ff8da08f831074215841302391e063e291a2893f21ec6d588c3093e368239fc8c326b63682370c87310b60dfc9ad80128d0b212c55d8a71014a32bc89143418682344a25ed3bf16520e9c5ae447f89da3e7a23ec42f0b19114e0ef84e109ca114c19a43a58d0a105a176c073023a229c0388f6721261f146e8885314a2323c5a640ad8dce103423e80ad0dc1090e49c88c6815b11f41cb80ad16ee10345958abd14fa2bdc5c088030006096c3d183e116ba090c6cf8b7e848710d40e987cb183229445298a571426268483f8a23122e1cdc8fd82151e02090c260899913360bb44c48c25074a13ac6bb84bc88fb1e8466b40ad815a1ddc66b40ad881a1b8460786391712337400183e116ba2ddc60c8a57122e10d4595880311da2dfc780847d08fe096c55e8af7170221643c080ad14362df43f7892d0ac6313a370c24707d910360018105285e2e047f28b77238e0fac1f18b45158a10d42068c188b4b04141f583e3168a43dc562437d90fa349a1a1c3df06850ae61e490e08513466c443405187b20cc424986df215a0cf41be858d071a077c84e400391020ae44b48f1b00061fcc566400391020ae44b48acd1e36220401590ef0f161ecc01d88d508f620cc37088af0e920a24028900d267a000c39f85a48e93235443d80e30b62356a39fc3971e36220401590ef0f160ae44b48051201a241c32f90b28dc33c6c440802b18be43ba2dac8db10f62bc46d088c2877f1b844d742cb8f1e093c3b942b98b6a3c6c16587f50ba214ac3d984db05721e3453f874911de133480688af2166169402391c50aae18e439f42cb904e3c6c3c68881077e14a4165474998e21f0402343bf8e920efa3e0c8ed1eed1d2626685b591021d221dfc8810b4a0efc3a48827115e3c6c4408a7f201a16d46078a988b6b014408e8f1b11021cfc34485b513ca29444298d4b12aa134c85943bf8572011c78d87b31102176c1df802b21de250c31f88ed1462004c86e81b51d1a14821dfcf1b0572011c44087490bb618fc4768a3121ba316c38e42cb9e161fcc54c42b991021ecc78d821f07aa1d2210fc24f24160d243c68e9d1c3a06f4009857905fa523c15c8539106d014602890b311022b441df8b2d00762afc23d405191022b441df8e4f08561bb4580847b0cf201440278a511496008c165821b041e26844b88ad716261f04559873f043e15947ba864e95672acc59d8f1b0c7a39c45964ab38dda2b441a885a515662cb259dc7a11e352c06440803b16012cb64408b0095a322045688b0192aa214c4134ad191023c6c4138857117625a2566c85512a92afe78d8fe50dce169439f862d21692ace78d88af110200ec23d8679201a10ac1df88271902303c39f4a9990a6255226ac78b11aa4c643f99331195220cc25285b109a929fe1e582cc94731ddc9f1483591e615e46608834935f125c13448358af2))) (q (q (ReplayFast.packedGroup 6 0x14c2e28baf131e27542b38005057e0fdc92a83dd10d9094e04c81d5177e094c765879b156623da129c099177e18f45f881d517ee2f8c5f587db0676355c5ec86730bbe499c3058223027e0fa443641d5977e1e440ea41e991ca0f7422b84df09ce06cc26581e883ab06145368393175e2fc45ad9443159a011c0ea8169136a2dcc45f855517d507565d786391dba345c5f588bf16e5026604c879103aa094c191c18517e217ac5f185b706722fac1918d8d06820d3e6ea8e9886832f8c2db8f5124690ce65f1839316b60c8c5b9908b117e285c5d78c8b0e42251c5a0432387260d4403c8e27069d094e5f18bf122862fda0eac09917c62fc48a1855c813302645f887b7110217ac441867f17b204d42229208830b1fa404b8337179a215c04b83370fd21e445c4818507a245420c2c097066e1fa45c480ff00e61e443f3818512722dca0c2c337175e2e244408cef086a29446b68827287a14943ba8b4081ff1fa404b83370133440c5fb40978fd21e443f38097179a2f0c01d8bc101322f2c6c28873150e23345688fc30d820dfc31c8b7b16661a745d88081076e2c5433a873104b23edc6be8d088133025c3f48bcd00762f045e180730f221f9c44087b70cf203fc5d0809916f61334096848916662d341e58d17156e187469b865514ae02cc48b84af083a3e6207fc03b17821c3c46c8a1b023a260c434809d16ca2ec48c08397216a2cca04cc09717861fa45e6803b178219e403987b70fd61fb43c887e7174203fc5a681850672047443d80a301321dbc58a87310e5e004c25085e481330dd412c80990e621db204cc5291bda14ac5a683a1063a0dd401d8bc10cf21edc5658b0704b2004c0ff819b182a272404c85eb0a4a2f147698ae92582292c08e850b12e221ec8b088fd0835026601d834115d202620c2c097174203fc5a683a100e60c741ba8bc30fd22f3401d8bc10cf21edc44087e716ca10d4473859f15d22f14027846d023a1ca46c9820b10f6028c3fd917c81ff025c3f4807328622e845e18bcd00762f0433c87b711022b2c5468b071666074c1d180ff241a2ec469b905b13d2294452a8a570caa14045098911122e02fc70086ff12922f1440388050d9212fa07fc3a31786074c01d8bc10cf22d94677843514aa295c1448911122e11bc37d809990f6047204bc0990fce1e441918881012e3a646b6824f0692358c3b9852b0e8102660c28097064601cc3c8803b1f6e04b407f83eb10ae2ddc5be8b2b0cf2026207fc791012e0614191807301fe1e4404b812d1f6e52a207fc03b156e380c096943101fd061604b87911e3a4844096c69707aa0d2474e409786461e443f38097028204b478e8ba516a200ec38788d9143607845e7811d130602747e18b69097a2ed485a8b3682831edc039412d8f221fa40398323012e061412988810fce1fb43f5839f02822b9c5918baf0bce296c5df906114a2292c52a89e9142627944f88971122214042f880b3025a04d40d786cd124e25ac12885c30dfe05e40ea81050b260cf44da8d17057614dc7c8425187a2477c94985290e82034c974838d071e1af400941af87a21bd42e191df2526148c29487410c36034c7bf412d93d22c8c57387eb0fda1f9c0d78f5118ca419ca6c86510df21594402809b02e606740964141910200ec0f081af133234dc2668715173e294452a8b2f20b605044f289f1122214042f890670df2170c083825123bd0e7e4408ab70c7214941e883cb0b1e2e9c5b0803b211606bc6168a531d75094e2328323012e1fa43c887e7035e19e442b8b8916ee1c3c46c8a1b023a260c4348b5d16f24fec7e241af97b22e8c38788d9143604744c18fc316ce380c5d993fb166906165ad8b4903c24ef204bc32300e61fa43c887e7012e2d6c5a887b700762d3c361867910ae2d142668b270c4e074c37c8a0319460cec69b852516a5025e19180730f221f9c18e80971d3200ec1298e27030a2da45bf8feb11ce1edc5748bdb023a364c292887b0146377c12c4185864601cc3db809704a616947138645064601cc25987910fce1484a11839f0e523e446c98abf1dc639a429a8139030a06ba1cfc3231d3200ec69b8a5113ca380c44087910fce508c3948f911b262afc29585290a0239bc1cf934d10f6028c6ef834d13b114863bd852120891696191807311021e443f38ab70a4a3734a11877b0a43215c2d24253812e3a6401d83230b82148412945c1812e4842292c9ad1b25148633c826190ae2df2129c0730646484442b8b2b0133189c04c40ffa0b6215c04c40a390f6020403e869d13f5026611c8b2b283e37c204bc4b3064622043f48791012e00ec47b898310ce4f8c32293d8812f0c8c25988810fd21e4404b8f511e7623dc4c1886727c6191491a4097864601cc25988810f221f9c2668047012e127425184a5002603c42958b15049637341c08ab710d21a8406388b914a603fc2e040978fce1e44266832300e612cc4408097107e21ec3b6876f085e243c08e852904aa00e42128cbb0faa026446480a3135a13bc5288a571426268448b82451f320982051c323023a10943c887e70ede01cc25988811c06416c88f89c114a2295c4f489a1122e1404a3e8f99157e098204cc52910f6210c420883f116206ec4c18867016214c40598abf0d72026204bc7e70f221334023832300e6) (ReplayFast.packedGroup 6 0x328c2158bb50b9e1ccc86345cf994610ac6e887b319c62edc3c287290ea2082c1ab8397236223bc82845b7888a05762d28ca311020d441fb815d173e338c651842b0b6e170663b8ba88b6f23b47c3894d072e352459745a5994630642d28733000516962d28ca318321ecc67185b718c6082c7d980028b6f16946518d4b09660d441cb83ad0b6e17045a587d516a618f472445c19946352c2d285b7075e0e64a188b2b16622ce453d88531fed16de1d783990966338c651842b110217ac8b185b70b822caca0c8b3711da3ab22e0d3f717b6375450545b7875a12cc1a887d516a62d44321896e8b4b328c67780728b27214c583458f98c6159e1058fb28abb00ec56745358a22473c3084521992204d227cc78909f1142e2e286c50de913e61a485ce89cf1d3c98d87e089bf229485380db1969132e36486688903242c492895d120a13ac0d2440994c6221c5fb435f90f60b5426842bba5d24b541c740cd819a1842128c2df0326019a111c0d31095016602c879104450166885879100b1031e4fe859080f31d0458c4059813208c403c83dd230212fc64d804704a201643608855047226d458c924114861d0426393db18d614ac1b591c1018e3e3c258405981321fa415d8a5d00b2328c6e6888310a64b7a15dc099115a3a642368b1884a30264118918120b6373436d80591ede220c52889e50be202cc74c89b5057508c61af848102ae3a643cd84bf07ba31bc11884090cb209442ca87e08903055c1a78099090204d408e807100e6214c7b78b65169a2ccc21583b301823362240cf6f02ae0d3c1af844520b6026402c885321821edc33344098f360f7488a851b0a2637fc03380cf095d0d7e1a7835f02ae02643ea8853218226dc7b78bcb16ca3294599435f82ae1e6c111c9b31d3106be2ea851b0ab1055e04c81af014e088c0ab834f19b624ac7b786751ed5055e3cd815684471e6c89c41af8e521e6c1048daf08be06bc6d48e98835f1e6c1048daf00c64fc402381af0a261d3c11186071b65088e3cd93f1008e223c7328db2835f1e6c10482291b5e117c06784af1d3102660028223013204045b94099844602645d78ffb288502660428bf704460c8c21a80990bce352c5288775035e2d0204cc08517ee0d7c04c8b8886bf2a9c31c8d411055088e5ad8beb09962dcc1918409175e00140428bf70446179c240422389962dcc2048baf000a02145fb843516b60eb43c88beb043618e455b898312aa088c5288a1313421cf4539835f0a022e240598d41102910262048b5b17d6132c5b9821b06462f8c5a083b3000a02143738bf71ae22efa265d44314fe001225fc33d297637b2204cfe500090dce06c8372874704741cfc42b1ad10d0605984ae8233074c1dc811886730f2c19e89b50d090c8e62f800485932f5c5d18b4f0f8a45fa15fc413093612640094253810201f437541af8c8a37543cd88c081330264339906514c5026621a83990db100165f8800514a2284c04c8b73035e029c1c98b5b21162fac3cd913904a507564788eec835f06bc04c8b73000a29445098bf103aa29ac4788b5b210e422c5f541d583aa2f3404c8b7317ee00145288baf086a1dd45a082bf104e215ca1e42bf83aa0014528809916e62ebc5fb84350eea0afa0eac1af01322dcc0028a51134218d404f8bf70c6a07545d7843516b6209c3c883ad154907564788d1a835f06bc5ad85f7035e2d6c5f1809916e6001452889e5177e179c0ea82d717b2435c15fd431168108665e68c9f20ce14042e1885e83ab4fa43f841af81322dcc5f8800514a22794509908b17d604fc2f38bbf17c62fdc0d78baf11ee47147e88b40835f518c3f8413f9d9604fca3188f68133001452a8911149625c45298a231c4229444a78a1316462aa45738bf1030a02645ad81af17d61ed462a91290ef607545fb82bf02663c7c1ee820b042208642bd8ec5023a0a9c8858be31c1e203413282630b8a0b242f589d10812142a164cbe317ee2c8c5548ae7177e179c0c18d1d0c3a19140d48b4083ab440c5548195023a06140028a5314462fc40d78beb18aa0a840538bd922521594573855f16460aa40aa8a4b12e22f8c0ea86751ea2194215fcbf112262eba0d7d3f1035e17ac31c84f903aa04fa0d7cbbf01324fc45a0879b000a29544888a5113e2279415f8bcd0c460b246eb8db717ee298c5f18f51193e503c28081ae85933a6468b93e30c7e094c47b42bf979a0b24394855d014e02643cd800514a22794a158869193e23dc280889126361f842ca82511d31026604c87290be5026616b8185000a294c5118bf117d631541f08a4b12e21e4c484809917ee238c129c32303a902664408c9707c224245e68bd916462aa4573920d0c7e179c7a888f71a8a503c013811c800b0ce404c8bbf000a18d4888920d057e2fdc5d78bf104a62fac3da833924120cfc0c28b5b1f8e1dec515886523850ce615f8bf717e200145b98cef088a2eba15fd1030009094e04c8bbf000a094c4718eca84a700145f88bf704a62dcc6779089175d094e04c8bbf126e001604c8bbf03aa094c002813f9d962a9c47b83dd07ce2992002cbf1013207545fb87b717c62efc5918aa9030a2fac3ed833b1aae2f64339868f0d1a177c16b8b5b0ef618e43058501027e1cdc5078ce1189628ac6288c550632383c4068e9b1252)) (q (ReplayFast.packedGroup 6 0x26458d83ad15fe012447288ef163e2c5c3db854a809301e404c8b1b072e012c036804d00d60124034886923623e1c4978b17030a1ed43034099876a0ea4579833d15ed01e631b804b009a01a4035806d009209ac4978113041601e404c877b162e317c0428b0f163e1f0c11b8085163e23bc1238aff0bce2bca11bc983160e17cc58140998116023417a897f130233845168133163e021458b81850f6a204203cc791072e012c026806900d601b4024826b125e044c105886910da0b9c30e8b0f00f225fc4c28ce1122248ec04c8133163e029c4668b0b0d8e2c8a04cc39704b61dec58b82cd11de50b43ea4079872e012c026806900d601b4024826b125e01e43bd825f162e02641668af280f30e5c13581130416096c045808704de08f403c87310e5e08dc55d8699019631ac57583a715ed01e61cb826b04b612ac55b904515d60ecc1d383b915e62bdc03c8afe85cf0c8c4788afe84d7044c173826b077618da292d39f04650eee7c88669160d09ae3c387290416096c0458087011a0eec58d8f910ee20c2411e89ad0e8a2c0c11881e11baa229c19b8b0715fe2bac3d48b0f0772419c6f1826a87772c5c3c387290efe022c04387710eda08f43f3826f27e64212173c25b05ce0eec31b827d96062c5c583808b011202341188185114e0cdc3d48b0f0cea1b0c30f86f7140a281c4f28e210bde140413e865887770b9c58b8b070f0e044c394808b011a14747c5931b0f6647741dd8b1b030a260c55b85250c7240ec1cb8615108205a4409836703f228b457989a10fa2214c59188cd116e1f0458f43bb9f161ecc1738b170a56044c105808b011a1dfc1dd8981145a205a1ddc08b010e0bd4137839707520eec11e8af715fe1d041c642e7960e1e1c089872904b600ac58d81010cd21dbc55f81f70e9a14bc17382328cd31fcc32ac8531645190e3c389830a4a206c7c54113822618de0158b1a8c0b01b40358069009a0124025892f210633dc84541138c0a2c7c0899103161d181e025806d009a01ac0248069011602343bb87851022181c49741138c0a2c7c0428b17014e2c2c0898af3023628b45198a131222422c5898785160e214c3618b231ef618745434605822617ee3c88af3009601b4026806b009201a427a85e715fe17ec5878b070be62c0c045808d0c0a24bc3738b17030a204c303d0bf211518165838af30bf62c3c27a85f320122c0a2fdc4f50bce2bfc045808d18be2c5c0c28813145a284c4f2908b16261e146678871148a14045758b0321aa2c1a2a5c5e715fe0e5c1d98aeb160e17ec2a58b0e8bf717cc55b8b028be7187c344906b1b59179e21a83ad22f2504227ac06d00d601a402680490f661f0c23fc72920b1044e0158b1b02260dbc1b8839707ba0f8c20e8aff15d6504423f89bf163e3884123811b162d044e0158b1b09ea2bac089861d08fe179c1ee8d1c8bcf2c7c1238b17023628d448b8aff0772504420e8da907270e4c57b447f80562c6c04281950bce2c5c57d8aff02360ee451a8917261211fc2378da915ed179e22b9222822700ac58d811302362c5c0428247163d046e40181850bcd044e27a8aeb016600ac58d804b00da0134035804900d2021c0448a2d1456253c651811b02260e5c1d383b901ca0dac57b8aff1926107422b84c7163e46c447f892e8bcf022c0468813210a1ecc3da87771fc22c4a27ac02b1c4e2c6a23fc41d08ae504457f439390ae2c1a191c397077221b43218aea84333ba422a40998436022c043826b075a0ed41d98aff16363f94575400b88fe475a002c323000a0e4c5f18099010a002c27a8bbf043221ac44d8b7284330e4c04c8219192e2dca10cc4f50726026404285e700162ebc5fb8d4b14aa244452889e50726026427a860517b22efc0428bf704322f8a27ac0991922510a1c9c63917c602645df8645072613d44358b730b1f0b4447b835489eb0264a4a80048447088c27a881b09da38222b3c6410275059e0b381d523a1059e0158ca302ce22040ea835124390e7646f8417092a1ff49c741678056328c6e887b302ce000c21588870ce6102401d81d519c61de42c788db072e159c5c2839d167a079431b8e531b41159e46d84930dbe20fc2f94167994637443d9840903aa059c01580030ace181c3f985fa8c0f328c6e880030f66338c2c745fb91b61cfc41f907514ee2d5a2b3c1d519c610ac5c28567143917ce3f9878308f9059e0ea81668b832b7c5508c16892b231446184951b4116de1df883488870f3c2498cc31b76232442187f925f9102601d81d5194610ac443802b1e9d07562db815d881200ec0ae84432016338c21588810c7202645df85e70c860754a0d44ad876e12b2204c42b02ba110c20483371102402c31c86da8813328c63a888117b2102431a8643177e19fc3f845a58a2e17ec111444399c6328c221886d072e374463187b304163f82221cca308561e5c63b8072866b138c19a9137010201f4349415d888616940ae85f3194610ac48c922e8b4b17cc2d28ca308561702221c4430be7328c6e887b30b6e159c2db842b02ba338c1ab8397154d173e5d18ffb16f916de65180031ba1110e651842b245e2204453813f02bb338c651842b02ba16dc2e785f322c6110c63b8bdc888723bc5ed8ffb23622dfc1f484428be7328c39985b70856431a2e7c5b702ba) (ReplayFast.packedGroup 6 0x3ab49f18f63169e2d9c59a86e517a610244628dd31782175c735835f1f3e047428085a5083e434c5d94409979e229c4398e6717ae10244dd94468dcb1e149f18ead05e21ca465487f3135238a42988abe8dbf32545be45cfa38a254a2cdc59b0f362f040f082608b3712cc2cd8bd3192a173a2cdceed1006160e7658230873b02147658156866b020403e869c832321cc469889f11420e745e4859b196a1f640c894c90926160c1e683348b3721cc46986df1142227c2cd87df05ba30dc43988d3073a1b7c6e9926b11891b8e3f6845a8dbf33d49c788c68dbb1ffc6c946d98126184a36ad02f20821b8a366c1a111d51af615382a108b51ae631c8841107e1e6c8da45e987ce17a2350c8d51b811a4e59a86c3166d1a3e5bd8ba117962d345308a988cb70f543c9865a8d1b23947b9468580a6272a08cc347023107d631e83e303e919c631c8ce88cdb0ed451441e991ca3dcc0f4466981021fe46fa44ff80ca13fa331c84911a6124c6dd8e4d1e2e39aa0f4c1e91a220b7465e4655867a0ae21b9c49d261e04220fac0d906e607d40b44637931226d40b4462391ca0fb22b7c56f178d101634e84050025181e37286fc8c0b047423a90330cd917ee30a8611197a4e340b4413d81b20f7c31d80451f7247fc09e45f38e5e384a2f3cb4d0ef62f1a15bc061056e0b6454d45c18e52477467543f989460fe202ac0550c250da61b487548b6b3af41808ee089fb072c22243ef830a3f2a142c72b0e5a032a0b1cc3b1f69037e06f801910fa058c16a846482c721f40b1803b01be177c33884fd216104ee0018882827304ec09c828507dd037e1a6816300fe177c43e80df038222bc2f282071095164e31d86148abb237424988c88a972f7c5e490390d8600ec5ea45439eaa2d5c9cc8b848a1f0c1c13e450585ea09f2005c00b0b8112060058f5e805f00bc005848088b7002c017845a884300bc21044f5801600bc28241c9805e0722274c00b005e3fba0a8c00b005e05420b8c02f001605c2267c02f00163f52192c00b005e0c92003c02f000d12fe005891a888b00bc0058c60880f002c01793488763002c01783b082ab00bc00581548307002c0178182817300bc00580b88777002c8f843b5805e002c7b84029805e002c014405d805e002c02e43a9805e2c421d3c02f00163f7a1c9c02f20950ce60178900864700bc4824307805e309217ec02f0016305217ac00b005e24b2138c02f001609c2037c02f001601ba173c00b1215014e0058052859b002c49242878016248a13ec00b1add09be017800b1a8909ae5d287151741077632090ec82330e4446b838c818f00ec22b887311a6031a08bcbb30d862ed203dcded1092211c25f87870fca143c03d4035986e1c92018cd2f0af21832017c26b006200d4565802f19fa045c5698119158e187c1374119822e2b4c0178cfd0f222b2c018803504fa2b9c01d8acf03ba186c313885715622b3455e411795960cdc143402f8f222b2c01780311296046456182cd14d636dc31f8a4510e22ad455c84cf158e2ac49df80c10c46045a166c119158627843c88ad3059a00ec50d88d9159e2ae44c18ac721ae33e455842cd95960a1e4298ae684fb214c56541199596046442b8abc8233292c3c8827d02320cdc31f8a9f1a2e34345718ab918be08c460c8adb0f8a2b5a08cc27d158e12cc4a58791159600bc0188ad30c3e0a1c55c8e2707962ac408c8ab5025a163c0ca830a850f09f4563894b00622a2c2668ab084fb252c3c88acb005e00c46488639159a2ad468b8ab1157209f45698627023109f655b8397156a2674525879118be440c56d8ae311ce10d46a58ad70ce61f42137c61b10a607742ae8ae684d700ac56f425f845e00243ab41dd8daa1b0c002833715a501a606c8e0700d201141ef81dd1bda0cf4331813c819b2114396872b0199096e3c6830719e620fc17e8ca8848721044228338846f2ec433a8bc282370cf41278177078e32346c4810d06d9044e7168b6881d72f4c0428bd48133275c441400b8b2600ac58d8b2300162bbc3c9812d072502362e9801281171d1c309851f0a2e396c36e408990e62344203408790f6236c2da8af10ff2090a03cc79f045e0dac423806b92a237b2034c06b00d101b63cf8c0880d737e4110816880d303646fc822b09d101361a2921280970f142a184431b4207943934049867a3562005c049009a2bcc0258aff00562c6c0058085163e10d42f3941109ea26f41058eea801700ac58d804b15fe013457980791086211c12d8b17030a22fc0058b1303f61e147cf82330e9a0194030806b163e029c00e94c300d2238c35b8b230a2e034c42a8af680d7012c57f804d15e61edc2f34069919a0072005c02b1636061458b804b15fe0134579804900f2210c424884704b622fc08d8b13146a1e1448b9411083e2bec9138a4d00160d32025c637009a2bcc02480791086211c8c08aeb00d201ac58b81850c0a2c1c02588d90ca9012e3c2808b010e022404682f1009625d430e881115ee28b4075828680d301a4035c049009a2bcc0428b1f18be2c3c8c08aeb0dce17ec581820b1ae101a612d9181008e013458b877b162611142aa827c809b01e419e839280971ecc3da87b716262c7c3c28406809301e40248af3067a2bdc02583a715d5012e03c809916360e5c822404980f2))))) (q (q (q (ReplayFast.packedGroup 6 0x9943c8826b0076003416482c7052a468c11c8a510cb64f8c0398a13048a098c9e842c7807600340c28293023a099413582c705260474132826b0f2200ec1648fd1234629444d0800d1102196c9f1807305b21b0c35c947c85b312245e142c9807600340c28293023a099413586c1118e33d41fc82c78472468c73d8a530c9a18c214ac4251cf6193406e42938f220a4c12e813485271b040718f5084cb09943db8bdc84cb1edc2b742638d961b0c002803b001907a643d88c7118612843fc840481c721ec07141a984d24cc441f8497240505b61e68349049e0b1a0b5c893112e1aa40c982e300ce195c2ca871d036a1664305816902da35fc0b5809282db1c740da819300ce108c06c812b08c2313418f849e81d71ac465e869f10ee48940b6885081ab14740668c2e818f01141ef80d5068501ee29585d10aad01e614982d90529017e3c687f304b603ca006c07917a2017c5a7807b066e2f3c07582f117a600345eb88cd10e6031c5d1831d01fe1ed445f880f16ce28d44fe89170352164420e8a9321ce2cd20d4c00d17ae0bc45e9807917a2017c5a780c7174601ec19b8bcf01fe22fc5b38195023a03ac3da831d101e28d448b88cd0ce22df423787c71c4e2cd2063c05f169e01e45e8807b05e200345eb80c716ce086c19b8873119a2f4c8458a19048206a43468b3507660d5c20e889f114211441e886de835301ec0068bd710e62334178833700f22ecc0d4841d113e3a1c2c841a980f22f441788bd300be01ec0068bd7018e2d9c5a7908b1432090410d8873119a0d5ca4c839707362cd48c68b7d263215aa063c873066e18a40f480c6801b0bc45e9807917a21f1403d833701d62f3c02f8b4f030a0b245b381a917460c7476f89131d4204745168a2b083a0cfc509894f238604cc1f183cb04162cd45be8371178202cc00641a985922d9c178818517a601e45e887c500f60cdc44080eb179e017c5a78a911c9618741de8bb30db634dc0c18a5114a62954509894f1c42244432281331c1e2cd4131826503510ef603d82c916ce392c42c8e1e85930bc40c28bd300f22f443e2807b066e22040758bcf114e017c5a7835121160b245078c2d11b2312c5298c551ba213bc63b8d3702760a64733848d083a1f0431c8f730ce61044424934485e303ac02f8b4f00f22f440428bd705e22d9c1de8ba308f643da1dec2f116ce017c5a78fe5166a0ecc03c8bd1043602145eb807b01d64cb450c824118c6134c08e42f1810a091c5eb40eb80be01e442c877d17a603ac5eb82f1048e2d9a178c07900be1df45e9807b169e2f449978b35267a0e5c607833710b203ac36d8bb31af22f3a10cc3d118fe121c10c83bc85571f1418e917a84c323dc4c1415990aa001202fc07b00be23348a986de80bf056402f86db0c7e056402f84090db5056664886de80bf09845d98eff05e22d9c1308bb300be02143d188ef11aa23b45eb8ba3000a2f3c21a8d4b14aa295c4888917038e2cd40e98f0102b21d6430e8f510df1071e1f5871280bf017c5eb88cd000a09845d9885516fa0f542c1405f84c22ecc02f8bcf066e18d41e0405f84c22ecc02f8ba307ce160a02fc26117660bc45b38079038e295c48b8a551222294c5118a511342309c59a8bd317a21f144408a91096610d41d781d31e02130418a831b192206145be805f0ec631447228479042a0aac76d8393131e3c942d3806e8b07216470f8d0a85e309849068bb284c30984a188b3484c30bc45b387a700f62f042fc82608977214c00242f185e218743168bcf08130cdc1e0c00510aa34345be42f18f4e0bc45eb83c107ce46321e0c2f117ae0d440828bc110ae2df48a988cd11c63d4467842f1818217c44f28a51038e52546a58ba2838f01e45e8858517a501e617880791746236403dcf6b000901e617888591ed6001419b88d508122d9c3cd93f100f2011c03d8e1f0a3a1d9203dc2f11ed6001446a807908122d9c9f880470f36233403d8863038e14041afc7290205071e54882f11ed600144668bd7066e2f3c46a8bd308122d9c9f88b3500f22d3c36d8bb30c5a01ec1e58b7d0bde0ee418e81d313d631d448b8a031f3207340e394450dfe10dc1c94103a6361d3c2ac8d310fc101ee394879b17823dac0028337179e10245b393f1166a2ecc31682f1119a1b6c03c8b4f11aa2f4c5eb83c113d237c44dd850114a23e6498d874f13ca107403d8b25020501e62048b670f363dac0028337179e0bc44668bd711aa12cc64b83e1045e483403c8bb317820d7c20e85490ea61d5c42e87b30166293a204cbc104c210245d9851d08122ecc1788f6b000a23545e98337179e23345eb87851122333c56687b304162cd460c83af03a6294452b89a1122e318ca2384bb023a321c5a7440985e23dac00288cd17ae0cdc5e791c51baa2cd21ceca6f20d90d7e3ce8e2485e30bc4002885505e22df4756835f073a2f5a1afcb7d1d5a0bc42c187971ec64f8c59a8b6706be317c5e7435f8f2e219c2cd8ba310b2173a178cbc10b362e8c178808517ae0cdc5e78fd1166a1e5c738885910ae2df435085cf16cd0bc67e88b350dbe0cdc5e7859b1746074c45382f11cce21cc5eb842517a61edc0c28ead169e0c741dc8409286e28e45b342f185e2231c67a83f90dbd0bc636f91b1072e1ca43c283b7095a0bc419b859b1746) (q (ReplayFast.packedGroup 6 0x5c619b8bcb0076054446c8661175a23545f78791250e04b41bd80470aaa05120a8c791066e2f8401d89830db62ef41778bcb1f862cfc42b8b8727c62dc487c81e1175905160c291ba827f427c2704117a2ae510207bc3351195039e43d807d0942276206ec117027e3d4409a80e70f0a03dc44094a5000a0374360885504720f440a2865b049e1afc2e693ba828b04fc08b80e701ee08c209fc0e701ee05c408b80dd0d8200ec46c85810bd2380c7ac811d052637c452889a102a2044c2159055028a0fa409f415181ba2364073879b1935039e07b81710f6e061408b80dd11021f6c0738005007623640068e030d6a3d647ba8df114a2294c50989e514461eac2ad815107ba339464d861d0eee17bc8b291db0e72140405985c3041616748c5415181ba1b0407b80e7000a23642c0811d02e21edc0c2803b022e380c6f88a5314461eb415082a7001a1eac326855f0ac6292c63c8a5113423d642598113120606ac1d8837705ea0ff47de827c81ef045c06e8183114e3d443248135048e0474089842b0352431c001809121d629445298a4b0526214c45588a91ede086c50989a1144631e45468bc31db203dc3d58fe90e7a0d74368809b055215ec275815083533fec74c418381ba1b040d48004822f03743738116827f1a4c59941179102045c002813f01cd045e08b80dd0c72392a08bc11301ba1b0408b8f5111b2160408e818300063dd46e88a51142608ac0b8908b1f6e0a4a115c6e701b9060e06e81171ea22364765414581ba23648d841178076045a073c0e721d5045e06e89ef1d31039e0b888a71ea20b5c149877b030a03744298e99151a2f0c1e886d103062adc7b740dd910209ac07381451ea2003446a80dd052605c408b8a2d14a208ac53086790da62a541228f7510121f1425b4245848a051408b8a5104d6039c7a888d502e233bc0894245828a08ac4408e030ce603740738f5111aa07d4023879b0a3a18e481d8845020508ae08b8a51028a039c7a888d51be205c208bc0e7028a3d4446a817101ba0a4c006826b030a1edc08b8f751d3628ac6518a1f236e220a0b8c56f17b9045e07381451ea223540c289a101ba0a4c006826b0f6e045c3398e030c9605c40898435075a45fc3bb87d082e3220407381451ea2235406e81f5008e05c43bb82238a3a18e41af417181ba0a4c13581450f6e039c7a888d5030a244c9c48a2a822f1edc13580dd05260c7407381451ea223540c2800d1be2294c52b8e21122e204c08b82630d921bcc546817102264fc459983b91f32073421b81e90726511411c4171863a0eb4377411781ba0a4c13587b71be2294c710831d0b46295c48b8a4b12e226844f28145001a2a545e186d7022e041471384cd20ba044c11c8397086a167c8a684c108ee2c240bc817108b6194a08bc145001a2f0c36b80dd052609ac3db8df114a63884394879b063a168c52b891701ce3d4446a8881008e1a4c1dc81cd022e147431c8102822f2f0c54a811720b617bc2bf85010b921d4c4ed89dd04160bd414384370536258a110c18908a9061e0c384ae83d3107421284af023a061e24e81090fde32ea06ec0e7028a3d4446a81e9024a03747ba4125845e088a06ec145001a0374325879303d20f840738f5103aa08e446a818504d61ccc3dd8d57052a294408e89e5067e04941b5836f06ca48347ac4125828a3d443dd800d01ce23540c280dd0c96355c5298a230f5a0a6452a891114a2284c13581d504721ccc14a811d11021f6c2ad879303d226ac30e83e104160884115873d0a02049488b8857241a50c435a81870b8616720c3cbc31c722cca092c33f10f611040c3836c81bb07a407381451ea2075411c88d5030a00341358881048a0884115822f1b9a0a5408e80dd10f6028c19f841d1e0a049418181878826061c05084a1002d09160f483e101ce05147a881d5047223540c2800d04d622041118dcd052a047406e833f1b1d088e3c989ab1c4a152466741e9828a3d4407388d500e609ac006811319de29444d081d504720e644c68dbf14e6295c48b8a53144610d43db81850f26215c3d587631786158c2af8565058207cc36481e91762071c59981d31db6111426041e98176030c28741d58f2604b20a2c03b1d320514149826b007600140f4811d08ea039c44088f70f1629fc089826503aa0eb456689bb10a62f0c8098b32828b00ec073888111ee1e8c35f865b049e0b5c122814504461dc2122c72905ad07a60738881007623dc3c580e7110200ec47b813508ca14842ef887d0d822b3402381e910c60f2c1f980610a6a489c03d81651b6907a609a888100760bfa073c2450f2207a40738869048e3762073c79104ba1e449f181e90d8209947a8800d1c060a2496b8a5113ca26847b1947d04c638b40738bb0851321ec2684265852609ac01d8135000a047495c847510a63dbc5468bc316ca45bc8b186d10d9e07541d683a3051249e452889bb062e05e405d86f1054e0aa44f283a683d309148ac8465048a1b047a8826503d20472132c24522b208e4006879104d611bc434839707d6494c131882516650916122826485272d441318b4c84cb09ac149811d084a09943c88005058e21a41cb91a314ae214c74c891717863f449f183d50c0a1322163d0bd000a3d440c2879105ae214c74c93e327a109160c28293023a) (ReplayFast.packedGroup 6 0x242083c8810e5217ac82d86890ad2220c52a8911295625246768914803704942f580270f0a039404c804720b60374062803b001a014c344885b020e278463a89e512e2280c52886510dea45a470281430b86107408e84dd0036247a083c85b0bd61a2408341258e66026407285eb20b60374062802700760034029885b07da52ac21a933d033a341204cc0e50bd6416c06280270076003404c85e9024a52ac42d85ab09062caa092c10102490266013879301ca17ac82d80dd018a00ec00680530d12000c0cf83511882286c0c2813b18ca29445298a4b14aa27945118971122224342f885ef295619444a48f0300e6536427580990136508c49e894118aa0c1c14f82e6833f03942f5905b01ba03140298689033e52ac9ee813b14a229544f289a1122217c42f7937b19da2ca42038a72833f3edc0134107a6f6435c24140e5804e041ca1880e4820f236467c40e581ba014c01387910c8a39c403981851c4e00ec006868901ca211442387310e5e1ca49e8813b0c3e29445258a5513ca25c448885f115fa194483380b30a02050c2e1949b016103967e1819f01ba014c01387910c8a39c403980c51c4e041c01d800d0d1217ac44081e90ffa1ffc00980e515c214a42f290c3023a4ae496b868f1496187c4b88def0ca2071410c40e5804e22042f580c5020e1e443228e711f86067c0f487fd0ffe004c06e805300e6389c01d800d0d12370c913884b023a4ae496b8d5d0d1e294452587710c3e27c44b885231bde186c32881c501ca08660a1853a83d300ec07b876f04b235741c4419f81ba014c01387910c8a39c403980c5030a389c01d800d0bd6220443d811d25721a3c30f8857033a4a14446418791aa32a2083c0c5004e00ec00680530d1217ac7e188d511b222cc45b80731c4e1e44a1880dd030a041c6c987730ede04ec9e885230a522114423873114a2292c30f89e513e225c42f8861b0ca202cc53841079c560442062c4cd004e00ec00680530d1206a40629169083a041c0cf818725a5067e0298689004e06a406281070076003444187b322d21074039819f25ae0cec1ea8aad244229bc23f410791061ecc12384d510f64b5a062c5eb004e06a4083873300a61a2452a891120b6037401d800d149625c432786f50b4229444f285ef09d615ec2e580c5033906a61e89108820f014c34485eb20b6037452a89110dea170c013810700e6235445d805e820f014c3448a55122217ac82d80dd12921bd42e186f9004e00ec0068a5113ca17c452589710ca205cc32785ef09d615ec280809b13e2284c0f481070352186a0f4cb390f8a1e44096884f164e00a439c41a98a461e4409691de833f45a496b841d068a1274a578108833b1a248b48def14a2292c52a89e512e2244448685f10bde193c328850b29b2026c275819d0a1a001c4e3895705ea067c3f682a30ec5031620e80dd004e00ec00680530d12031486b84351baa2cba062c0c50c5a33b42f8834116c10316a26861f0be202cc2578dd51651009e01380c500a61a240028e99284a214c06e89b716ca1d0c2668b32818b3a6453f8026813329445258a5513ca25c448885f10ca233b4781809b018902468a18072804f1e442f580530d12001474c80dd0352009c440809111ee3d8c04e823100e6026452a891110a62522048ce99110217ac029800503521a2406e802707a221b430e82312302024400188530ccd009e002888107aa093c48488f7004e0d246954027804e04743c9846d0b9a2b945258185096a22b20d4ce99110206a41aa858f02ee1e4c263811a835322042f58058833f026c0b9814e80eb2d746a58b7680a7014c00293c1043206ac2f580530462220475684f911ed014e0298b69043217ac01d800d1c0601d42f493e9174a2cdc61a85ab229a18746868b7e80eb067c03a8b7e833f00ec006805316d208643cd85eb19a6078461a8ba520b6238203ac1ab17ba1edc10c8b51007600342f58e0300a62da454a839b00ea518c5d28d67086a167c06e80c3009e11dc23c8d73042e116a03ac03b0bd6380c0298b69043230d40d48d671749014e92982190f3606ac2f5888100a6016427c89b280a717ac10c83cb01ba1e6c68b861d03564fc459b873317ba2a5401d8a1b001a380c5d281e922d229445298a4b14ae27944b889170bde01d4327865109d615ec059809b02e614349239381138e272c1058b5112ae014c18e83b90f920c5c4b184c1033e0ffc0a742198f2206ac5ee8bdb0f8a17ac10c8e030456340c3228b37048a28545b4424583562f745ed87c50bd60864701822b1a06191442b8b7f0c3a220419e93e3079626d44418a5113ca01d405984af157604b40bb84c70b1d08ae5e184bb17b606ac5ee92531a2e04b45b48b5111ce2e941e888d910dd08660d58881007600142f5809083571e840d5892b17c6235466e82190a6e017c0969252843323543f9933d13520ab4462838124a506ae683942516fd013638788d907a20a240268c7f0b7e36720d4c79b03c2494a0c1c877134a111c10c4171978e2d3410d8d1f211505462b2855f0542143a0a2d10300e1024609a809100b20bb208bc6391a1501c608b807081ab15cc3ee80d4822f05c4713815111b22354a188117028905c63c88171030618e468b928683070cdc3c8815111aa2f2c46c8661175a2fbc01d837b250d))) (q (ReplayFast.packedGroup 6 0x4774a2b86131e1a384c03b40d78f0e1ca404991b50c76147454e8ceb1f3e4774a2b86d88127147454e87870e5233ac049811701ae040c08fc6392001045e08186432001040e61d851d153a1e1c6678af513a61ca40818643133e4742081c84904460e5c04987870e5230ec28e8a9d199e2bd44e98e8114de177c0b488410416045c02381030c7218cc1fa8741072a03f47be807d023e198c6c5411fa04600ac7a78b6f00b62e62081c51d0f0e1ca42fd8102822f024c28e8a9d0f0e1ca4675863b01af477430a40939876147454e8787199e2bd44e98d931d0221243948ceb0bfa035c08b8093023e0fe46e7409390921e1c3948ceb1876147454e8ccf15ea274c6c985fd01ae045c11186011d0205a44208047012615640c985dd28ae116489583f481af14743ee881d01ae2a5a08bc5fd187614743c38af50e5233ac095819d022e4002095c5fd016630ec3c3851d199e2bd42ef820b0e5204ac0818047025e417411c412b835e0cdc09541af98761e1c57a85fd0bbe05a4121812b8bfa30ec28e8a9d0f0e333c57a89d31b263a042ef81690e5233ac400945709ce094c04981af02561a9a121c0b30f0e14746678a9d13a6082c3948ceb0dba515c27380931a62156409582391b421a9a11cc543204600ac5f68bd517be2dbc7698ccb06b508c6015854684471e1c39483790a3a2a743c38ccf0e5233ac127825513a605a472091b50c76011c11180db00ee1624033422380aa2a8a0e3c38b1b1101ae1ec806a81ab1cb461940ad837e2c32037c06f0625027e03a802b170902661c986fc80eb035411c809910063a6401d81c716ee02b45c388cd00ea260c5bc407596fa2dfc04f8b4500ea2cac513874319da2d745018a0d032a264c48b8b750ca21f1c1fd8f98838f3a6401d8b7d00ea2cac5bf8239013e2d1453e816f16f2006c5138b8728ce2dd46eb8b5d097a4dec4f0803712e2085c107864f0ca205742b2815482df23644c14117956e188c4c14099970602145c3801b16f2190c04c8b8281ab0cdc74a40ad813e01d4023888100362de40568785044502b600d8b79110201d41228260813f01d459580e516fe08e45bd8627013e2e0c0428c41292a2e1c5ae8b77003610d40e98b791bde19e4006864305ad027e04f8b87015a3bfc066c8cd1d3102b604f8b8716f602b45ae8355119a3a4a056cb79013e2e1c4ca8b7716f6039411c8b7f00ea2cac87c8465144d027e401809f00362de444080e500ea045c77f83e7048a23da04fc01b15062de204cc085170e006c0568b7880eb389c5ae807523022dda03ac0cd00ea218404c8117019a01d44308099154e2d1403a87771702027c5c3896921ed01d604c863d00ea21b204fcb45010a027a066c0990c7a3dcc87a8ccd10ce2ddc5a28b5d0f423f4404fcb811706061445f4099a08a2de400d8b87013223347e1409987c60fac1f48b7716ba2d145bc801b170e02140ab8b8110b205bc5c4407587d62d141f48b7707c62d7431e8867019a2e1c03a803b013223dc121863d01a9026601d8b8911da2e0c4738b81013e026408e4075819a2e1c31e83eb168a0fa45bb83e316ba01d45c188e71702071c6de834e838f0fac5a283e316ba0fa45bb80cd170e01d45c188e717022df421a839716fe19e44438a5113421f4427f85c0819b029c066885907c62d741f48b7707d62d1431e8085150e2e245c0816f97060fbc45f40cd8c7a033428e819c819b18f4543807507d608c4675851d019901d60428b8700362de40e38b450c7a2df4490871310ce39c45bb839707c623b45c48b5d16fe21e433c8075149625c4261816f04362e020b7c20b010a2e1c5bb843514fa1ca47d98a9b0f6605bc56a809b8ca2193c04d85650abe13a20e3c7a3038d09165bb8b2b066e2dfc0e9803b16fa19e400d8b791702303c5c1833b14aa244411c8efb16f5090e00d8b790c722e047c18b4523022ddc1218c0f1706239c7138b5c8487220400d8b7923022ddc31c8f83168a04145c08e4707c62b14473840d170508ae7218dba844f1e0c25642199c3630e2011ce370fe632a416585bb07f1007e00f802304e907a65c28b3d17322eec5ea913d16dd01ae117806b23d50146142885c806700cc4bb82cc80970144025419f908612520ceccb501ae17ea0aec55f0cfa193a0adc8e91961032e0f5860f0c22165c35d818b1861027e0ae87f6813318d434a93ad10fa177c1be85e113860592048c243044d009e398872f01960a2a00dc5eb00360cdc31f802712de027c1184027804e22042f5801b066e18fc04c8091013e049617680048123006c04893b90036039619b8e988123006c19b863f013e006c19b88810bd6317c31f8099026a003433f80e5024a2db40488ba8824b006c19b8005020f214c080c0c516c9039600d833702b503165e28b4d11ce2e8204ccc9700b102466a58a5113ca268402990cf0c2e2f1410d8b4c80a701cc59387af1671009e62f801b803603140138003012203942f5803b001a014c3448d3714a227949bd88571666435c5b24091804e02443c88a1a8123091c00d809901ca17ac82d80dd018a009c01d800d00a61a2409d8a511496295450989e512e224442f885ef295619444a48ced1e0601cc04d94d928460c94593401b804e1e1400d8a1b020203942f5905b01ba03140298689020e14042f789e514a2) (q (ReplayFast.packedGroup 6 0x16fc073844f0a7e003a026c097018a00b424e804d066e21ec1a284ff01ee065c06590b71976115471e890681ef12741a28aad0212062c22a8cb68197065c23540c5805a21ec24e833702ae0d1404b86a3018a05a406592cf0c4a13cc09040cb90f6241c86689d91cfa03da062c02d10f6055c1a286a302d2031424e804d066e32ec1c783d703d6032c309886309e6134446285e51ba5025e01680c5012d03fe43d81ff1d7a08844834097805a21ec0c38337012e0034038804d093a0d14735873104aa489c18890b7242e01cc2eb83d702c60a241b9829903f2218420e94a70ea2000c118922f1502294c4dd8a2318aa1992062c49d066e21ec35282490ffa374c2eb8e6b05a900b60ab8c91005a01c404281950306031407f84bb0cb90316016807110ee055c1a280c50e521a8a062c02d00e221dc913873104aa02143c88d8b0956126434d8163254100b60ab807702ae27bc0068005005a03140ab8c9110a62f0c5d08bc516ca12145a641079d7622145b484351749031649f8156805b00140ab8635005a041c5188243127e34345b58be510a60312121c07702ad041e0838157068a00b4002865b1462090c4298ba1030a1ccc0018bc7169a3a6c0808a2b0796470a121c00510a6179a083c157000a041c51890c0820f055c64880050f8a1ccc0ab802d0c6a0d140838d170c6e1ddc15c856d01b21074224820b05861aac7674187893a061a0abc15700e2006c09a8345048621ec19b849d0db609140c38bb8848b0cdc06e813500362ed443d800d1da6292c4b886510286028c12289d88487055c11cc07100363dba0abc0851102051404b818310ee06541218135068a08e495e8ddf04a202141218156847322040a28877026a0d14122823904a3233424e8dab0492039c6e9423984720012124c8cd0511091609a8d1484870f5409a824f062200144298bb10473006c0388183032a051400685eb099a3d4442989cd17862e845b282370e8508c65ee8ba517b62da445f8b50830723940c142298a021672113c11d1731089644a808a844700145fa41ed8aca157c28741e98fda50ca045c6130116147c3a6919e83cf0f2419e8e5b0bc636e20f1c33f079212742f1810908aa0e3a0cfc7291c6e089c0cf41d990e6234c82b8cf50e15023e43988d3011d03ae35980ea835f062400a40e78376039a0cfc8cf1de90676439849311a6269c0df822a831b000c8d141818bb6236c02f4163868a0afc09ec221083504e61e78345057504de479813703421ab42ec87d30e46136441c413791e604bc09b8c59105e3b5209bc5d911e6438c366883125ed04be479815b114a078c62c412b91be271492d8cab0929047e46f8843033e271492d8caa822f384496440438086031e31d80c70279014611780510bfd040e6d088fa81ab088420940d190ee234424f87cb118d02660c08098814b00ec006c00d00562f5204fc0770f0e1ca401d809f0fe622f43ad849709420344603822f2192386428d85131bda212c05283711cb60b8ca2b846681a31ca43c3809f0eb6128424b846d0206034403b90010a8a01d204fc7290f0e01dc0bf876d208e03c4124852b0a5206f40d98497022e2124052811f013e4fa402280d4823f1ca4a299000822f411c07881b30f0e1ca43b6852900ee12b408b8c07045e37b40f685010a5e14c4637945310e622cc1128725081d045e3c387290eda411c07880770a56027c081d3e92001035609b813904f214c4667409f813e2c04800409f892e128401d846d013e034619b9000813f0a3c317809f003601c204fd05b0e0200ac0f440778f0e1ca404991b50c7201dc04f891f23a1027e3c3851d00aa045c6678529020609ec008407780aa1e1c3948ceb0a3a2a7408b91dd02c60354049811f00ee1ca40688787023e12b404991b50c76147402a8e0119d62a7408b91dd02c6407405986390f663c3419384b110fe1a5c04f411f80aa147470080d50f0e1ca46758a9d022e47740b1812f023d034602a851d1c0203543c3872919d62a7408b91dd02c604bc068812a825f0d24a1d40d180aa1e1c3948ceb0a3a2a7408b91dd02c60354049812f00ef018ca2b80d110ea01dc709412f8f0e1ca404991b50c76147402a8e0119d62a7408b91dd02c618e47f986e92001027e04f90230462079c7ee412b8e52047e049884a822f045c3c3872900aa024c8da863910960d2480041178f0e1ca467580550fba024c8da863901aa210c5828117023e14a406881532001047e02a87870a3a333c3948ceb055e004440e8ef0822f15e40784077a96a15c202ac7870e52024c8da863920021e1c3948ceb00ee1f74049851d023e088c08b80550fe6122c7cf82af0952004c06d852902a5047e19e83471f3d045e3c3872919d601dc3ee87cd0126147454e8223109601547cf80db1492184c43f818b01ae112c1c0849b0af20c8206bc69b056901563c3872919d601dc3ee8093236a18ec31c851d199e08a412a8c5707ea0c8490580130e82076440d881f151e015427140778f0e1ca404991b50c76011c31c851d153a333c675810300ee1f5c65a8cbd0c26036c0688251031a07ec75280d704464bec6c583f5111e0bec24784e281af1e1c3948093023e46d203bc07701ad040e0498a3b0a3a1e1c3948ceb09ba384c2d6897280ef1e1c28e8ccf0452024c54e872919d6) (ReplayFast.packedGroup 6 0x16405a800f119a21cc2f64055803601545cf409d806e01d4007811d08de016495c82aa80ab00dc03a800f023a11bc0538059019a006c33c8bb916c6167c5a54053806e0482026cb6116d64f3c3369474806f014c01b800d007600140728f6c806f19243c8800f023a015402980a7019a02d442c84cd20b600dc33986750db6013411b867b17722a247ac8b31083e074c01e885304462334439812d113a2d2c6ba81850f660c744de860703e226845848392806f014c05a84cd20b619243c88055014e0334007811d10b200dc5dc8b9f17623d64598841f03a6214c37c8223141a04b49e54037899a014c04e8071016a192402c80cd006e23340028f51017e214c69640bf926a001201bc4cd00a602d482d800f023a1e4402a805922a61f5401b8b331742030420f8fcc806f003c08e80b520b6216402c87d50002033405389ff04c602fc5978b490e221b54640803713c2109c10780c592e21944327814d03d902fe0668263001e047442c80590faa000420f87430d162c9c18e80bf137a27e450287cf1f7e1944833847107fe0e4c3dc821712bd02fe20f89e5134217bc1698f9706ad015602980a700b2033405a800f023a2d8453c8b630226006c03880550076003446688730cea03143d98185099a2ca467683b51401015602c84bb16c9014e6488053000a0164066800f023a133402a84bb16ca2ccc5d08b4d01f62f12029c0a700b2033405a800f023a00ec00684cd130601543ea88cd00e201cc95c80dd0cf22b940808a4b14ae25c448b902f0cca014c9888b6080a7003c08e80a700b22b9452b8917257203340298b431f322ca2029c0b500b2003c95c80a7023a2b9452b89170cca29544888a5113421f54066804f00a626343e7821d0c4e11c40e440a7814e303c04280710036025c053933d010a01c4066803b001a19e41eb809c814f0214038801b1ede001442a8075014e1e2c042807100b20334007811d159a214c4db8b65169a2ccc0b389bb20e1029e002808500e2006c429885500ea32445d8409d816a006c007811d173e32e452a8911019a2cc40e9905b01ba1be2048c1d109f901660718859014e088c46689831c4e216405382230076003402c80b5046e038c466809d176202140078873030a041c5a68ba1019a2f1c08e8a8d1666024403a81b908de10143e3819b137a26ec4df89e5143e38842f785f10a0202fca3a8bc511221ecc092c7ad0d7a1eaa048c3cb27c646c404840a780b2041c5a68ba1019a038c0428bc7016a003c08e88a708ea389c59980a70f8e3d444dc84b5030a34fa083c0e3001e0f841aa88cd000a0c2c06f40e39c4e01c400d8059019a02d4007811d17622e845998ab7130604941cb83cb11ee01d401d865f0019016605a800f023a038c083814500e21b6c00d8247173e109465c8a57122e389c02c89f703aa4f920a2c79110b2214c11188cd27c603ca013c847004d041e01d80a700b3038c16880b50b1e0162072c01b014e01c2071c857127e01d2066c0e3019a0f2c05a9252819b02d45e184bb001e047405a8ba516d2107c07180e5019a04141f6810717ba2d441dc804702ae15543c2803b176a006c97980710a0221cc0a24157801e04745b4895917b505163948f9f1b864c4a092c085048e01c2083c0b50355038e0718ab7016a2ed400d89e300e103ce42b807481cb02d40718bc303aa4842066c0e3019a233405a8fc3166d038e05a892b0009033605a8b37174a003c08e807100362ed431e80e316a203344dd8e2716d20eb4072807507ae471c64e807315b22f6a072cb5100362ed431e800f023a265c5ee878b1ce20562071c0b5166e01c405a801b184e2ed2066c0b5166e006c5da863d174a003c08e8ca302ce2da41f181f510da2f6c3d0878100e5031605a800f03f902d605a814500360cdc7b740b598be02d419b85f6816b2adc05a83cb01c902d603b814511020cdc092800f818a01dc0078075016a056426980f2816b03144c1800f016a236474c40b5819a061405a800f00ea215c32e40cd819a0cdc0ab40df90aa01d2066c0c5135e065403880c5019a091c13040cd819a0654079818500760034038800f016a031403a807700062a04515925f094e0f0c74d8d04819b003c6838074816b031490680c513e603144c1800f01ca03343c980c5016a00ec43e85df01be0b5c47b915d0e522c144a18527069902d607180c5184e0334007807500e20034001810714a6288c52889a1051e055c0798185049a10e44c68857178a2e8459987ab18aa10d45398edb016a0b0409ac21503d9038e03b80c4819b038c00780cc81c7260c062c00f00ea031400d8071028a055ca3388cd01c61b040c18e891a0e006c0388195026a003c03a94ab001a19d469a418382ae031400d8071119a519c0ca800f1f860fb468041659fa20fb48d840f390f61e2c3f9933111aa23d46ad874901e64cf441d85bb04fe1dca0abc00f0243056403a40f790f6027c289834d0825031600780979dce01d2026cb9f0cea2e92016c5bf0b661c7a007c02d02ae21f4914804d07960f5c0ab8639005a177c43e83f300c214d46a0834501be05943c890cd09320e0c00780b11032182453a404d956e055a016c345005a21ec24e804d07aa368c590838f13b21154030818915550136016849d10f6055c1a280c5012e01343528249197a)))) (q (q (ReplayFast.packedGroup 6 0x5ee43d893280a30f7c02841718fe60c82075c34b01d505be46886e082cb00ac0624163919e0be20afc72902f505660d984c482af00ac06641458af204f203cc0450f2a01e209fcc6d0e3901e612783490e0e01e48c18e9c827b1e3c127817f19fe042e423810a800300047eb412d80020fc2094c0010a95049e00081908017000400541238002150205ec001017904860008af8823b00042a34113800243ba083c00109f5040e00093008203000442640ff800248ca07ec00123a103ee000924a81eb000492c40f380021882073c0012001039600081a681c7000483a40df80022b7206ec0011989035600083f4819b00045ab40cb80022f7a062c001154102fe0008baa816b000447c40ad8002191a053c001170902860008bf2813b000447d409780022f2204ac00117f1024e0008bba810b00045b7408180022cf203ac00117cd0166000803b17e62e647a780150c5632e2016d1a31d762e4a00bc00107562e141398baa802b000401d800d0a962fcc7a7864e802312741a28015253a000400a803b10f6020424e8163060a3b0c1598301002e00441a28335010e1c0c386870911be37343ed802d10963c9c0158bf3179201649808b6f110a04343978a510c1e4ca44f287791776433c59e4059800200ec18883450792308c1b98621013a08a488b402d807621ec040849d02c60c147618335002e1c24386830106220acc05584f109ee3c5c0938550802f01f4040849d068a21ec01d919923de0c140b14015868a21ec24e8075082a107400b803b005a0054103829901fe004401580590fce3b0c6d08ac90bad01d61a2803b093a005c43d802d01fe0054103884b03f206dc90b917480b300045f9921517cd00b64ec805901a9005e24e8345072a093c1a2849d072a004443d803b002e1f6c03a81ff005a106c0dd8ec310360a2203ac011002e1f6c04390df068a12741c7887b1dc21fcc65484d308263b0c414882d28d60b5434e83c9222e011c07a401780020d1424e8395002221ec01d800d002e212c10189d90eba1cbc3b385e501423b0c9028da10b6201d41f8805524820254015800117e62f9c5ab8bdf16de3b4c609932c80eb21ec26994a1106d005e0008345093a0e3c1ca887b007639ac4ec8169015e13c427b8075056a104c0c4801700ce039c76182890fe61d8426b846b11f60f2402385d50aa501d6000849d1cd60d141c78395002221ec01d806500c2005c0738ec30fce1fcc3b0808500ea105c7458647008e40f203ac0752375021603083c92246449203ac00107e200ac03a4011893a0d1443d8011072a021475e8aad02120c0477089ed0e5237143aa84f1015d02161a2849d00220e5443d808503fe0c0420589d8810b0d1424e8011071e0e5443d8085012e0b8c3f085991cd6093c0538093199d025e0428011012e029e1a2849d071e0e5443d876104ae466426b8054813b00045f6877913d22eea04bc345093a00441ca809710f6106c735872904ae1d3c009851302bd025e3fe8729076e3b0a042c345093a21ec20d818900221f74042409386c60e72042c087068a12741ca8093010a0c2419a8ec281270d1424e887b08360e5401d872d03ee00b40dd88210ea1021643d87f3055e1e0c76185bb05aa4812008c49d068a21ec01d8011027a104a008c345007621ec24e801100b20c0436e4075800246ba038c72b09e21d5202cc9d9056a018422a4011893a0d1443d803b002a0acc00840159efa00b2008c03b10f600449d980931c31004643d80591b424dcc76182b1068a00ec24e80ff0622004407c812302520054009401180b2021c43d8da126e628dc76181f9056200041a2803b093a03fc18883f51c2e00443c483730522032c29c853d015901661a2849d007603fc18880591d860a24000887b0fe6385c47d81b719a101661a2803b093a03fc188887b037e004c6e980fd079e049c09480550f323d32016c413035e106a00ac02d0196080400a810880ab00046d581031195014e0009022809b1fcc3c78cff107e1cfa01bc00115422e640a6814703d9006e12783490e520de2007c74709bd001609f84e4800301340008075035200da000c005009a00043c8803711b2003c7638036801f003c01b801b00e202148c6839707ce3b9c42b8bc5166603040b8400f806e286c21c4001806e013400294630f36078450d8075003601c400780010871003e01b86c103b1000601b9193072e0784007833720b62164000805300ea006c038808f0ce617a401d800d023a341c02a8b33169a030486b8de71f9a278410782170852031202ac03703c203ca029c03703c2025a00dc01b1dcd01360028121006e0f448e68238800b013400280370dce003c03b8983156e23941f383dd05d901360b78037806e01d41e180a7009a041404e404d814e033402c800f023a00dc05a885900aa088c029841f00ea11bc0268b33276a3c044dd8167126201c2053c03701e5027659994310099015601b80de80a701645b2803728390136029805500ee00dc03a83c3014e0164007811d006e02d401d8073001a01d4a3980bf14f2044c5b58b43013a01c44668873030a073c339804c817f029c007811d006e01cc03a841f017e2abc25340bf801e047402a89bb02ce27d4038405580a6015403888cd006e01640b280be80ab014c01d8055001902fe029803b014e) (q (ReplayFast.packedGroup 6 0x22c112812301b632d48cf88a30a3e0da200bc02b002d010e28c8592802f02fc00b8043019a0ee4040856d01b2195431d82df1cb632f46214043802e06540384017802e010c0348c03017d056605789d88233095408c41518d920bf2017c001018a1eac0a887ac801b075401781cf083a1b04365800d0286100c5c7407d82c201fc03e4045808a1e948dc82e1052d04de3ff904681a70cb41719336811321cc095407d8f4a0cc42e8898a80cb00ac000c0fd00ca05dc0a080a100021ecc044406580ca00040698113026e01f41168097025f214c0c0822280fb1ecc00080e700ca034c0898137025e1ca43c1815900fa29dc19985db106d05662bc8a77085e004c2e98df7106d04de06981130f663eca097c7f301f903de429822281af029407e40d381ce03dc000406581ae0004479806517f604dc3d9800111e60194452811303be034a032c13701ae0004032815903be1c5c2bc812e82b300040328cb1065e039c09b88f309c6056c3a0406580021ecc089806501f904de06b800111e61ecc0c585d3035205cc3918113150a056426c81a119aa04dc94c85b90b3906a63d980010316065c0d48799040a044a0d4c5d311e63bdc4198331065e16f403385970351056e00085d311e61ecc3fa815b10661e0c089418b81ce1d0406b826901f905ce479872309b230a206bc00101ce035c08980f782c603f206bc79901ce1ecc00088f30e5220d425681df037e324c7358cad0a4a1d42069c783106901963c185b680c3215c04b401d8c9e19442b2850d02e61a12004c64f20821be2000c00900ea1ca40da82230f6606ec00087831f6605c43f9874f055e14bc15b883704ee274a000c1bb001201d40da82230f66050405080010cb21e1c06b88730e5202943a8801d00ca034c0fd85170a2a0184119406591a621cc39480a5109601940fb8dc902361dbc18f80d5116e4e52032c23302d20194030c06103c6530a06bc7290f1206cc299824f12f61d3c3fe84ed063e0fe40698039072900060da82230282028443981bb010a002403a8729014a032c3d9818b0f1206cc0c487510e9e035c1058501003a234c05f800101ee089c20f8077012602541ab8675190503de3c487290e9e146c91280f68317029c0da82230282028443981bb010a002403a8729014a032c3d980770f0e196404980950ea2140400e8675041617bc46989eb017e090450e841d083e228c0c58226837706d411183510006039a0c5c8770ea21d3c537801d0b2e22640f18061031608cc0fd8418836b229c07e41b38e5a39820c4c7290f1251ba0a9c44d15da291c9ed836d06e20f1c8ca413d8cea3cac67640f187660202067c1d10396141204ec085072e0404071813d0199002600480718446214c04b40098e66044c0bb87b3119e21cc71b8385066a07040c4801280070434001883f108221cc004802b0f66028408981410fe605c41578783085e09543a7945509da01c4009870500ce033c0a940718b7616bc134809c80130fe400184a5117a22cc251887300e1000e0868003001200ac3d9849307f2128c0cc80f100e5066601188cf0366099c19940f187f21ff425284a30f6a03c403a4009800600241c2802b02ef01cc3da807482bf23441d24009821a0cf400483c902920f6a004c003021a1ecc00488d31bd6390430180950cb2146c280919f0ce600ac05f8081012604a406581078bde348467640098e52390400488c7118a1d3c3b092a480070434001810719520e9446388c502ee37343fe8dd31c82175c0a492a51cd6011c3b0876b02d202b4a404107a6320fe425287fd00e303c43d981891b99000e00183f900e2041c0c38dcc820f129445b84a301e102760af878328aa19a2013c7310e5e0cf41e493291c3a009a001c00300e31ca404e4003821a1ecc05281bd04ae095403887f311b6232c0018fb3013b00ac0894003867a1e343b683b70652004c1c781bb036a0d9c1b1884b02d20784029819900061c144114071837a095412b87b3067a02946e68e4102d2070c6d088b5013a041c0f082830156175c78b823b00e216c48559426838706f412a8dcd1c8205dc46587fd0ec21dac6aa8569029213c40238039015e0a0c0e1809d0e321c6c2ab41bd80a6000c0b88140820f02740838a11050502263c3872901110436015808480d30c3405383a10199009e394802680371e3419e811b07220e349058069037a1ca4397810d00261a641b68499043e006c3e9922a82371cc412a837880370f1c00d821f23ce019c3f1845f023507ae43b917082d705ac34141ab80ca536a045c6030115008e467802280d30e0c0d5404380d2010a068c49d01a1078e32486b683c3192435a41dd8c92370a0ecc6490ae90036335800c83ab1a7c00641cf8bbe0032017c87500190086010802e8137008404d401f803e12fa0b5c16b1991071e03e84528367233c10c41b1892608aa0d7c34506e500c63c6803081171d1c045403b8076078a011c873004506ae1c381c682a7034c0a940698c8201a20d4c1dd0a9d069e46f82da82471134091404b809606c2012c02509e905863ca8160800f0094003409f830a027a09cc741027101ee3c6807a832b1e542fc416d8f2a05b20c8c8dd088501b61e3806c8097236c0254131878a04c20c4c7f509b5061e3fa84a8830b1e5434b418390e60dfa0bfc78709b9) (ReplayFast.packedGroup 6 0x8403086c902ba0072030c0a500c20a64152890708b623f202fc0a5000219d4062841d086610c40848aad02860a6402f8a03099601845108a2513ca25b400f85ee80c31eb437187b080bf02944c98a1f0ca21b049af87ac80bb02d407e402f883e19d463a89911326003420082a105520a9c13786c5099d008e0f68023005e171c2818fc9008327944b2402f850e0b9c17e895d0fda053c3d58e2f0ca5008e00080c50646002c16683150fda171c409402198ea17c42f78fe71326008c7e48020804731d44c98fe70be20c8c0f6895b0349007e33a85f10dda031409480990039006600480cf012a03f401580bf0006043400c80fd014a033c01580cb0012024c33a80bf00060434439801f119e0e143f98e3703061b043a18081005e280c37a85c301ce008c02f402f814a1b04065867518ea264c2f785f10ca2140405981430f1a480c42288470e621cbc05883350d3a0ca499485b124163be42a982810221007e05280cb012619d403a80bf005e25fc4dd8a0301ce025c094868b21f2007c04080170259007e06580730cea142c05f84cb018a025c09490f920ce1be404085c70122005c066821b04ea007c136804105ea0bac48e8431050d00ee06184331f9900be03980a5019619d403a80bf018a31d4671808300c2435c7f385ef0102017428380e706ea005c066812d063a0eec48e8945139e010404b812904ea25f44c28cfd1222132c28580ef021d000e001802981ce03f400480b50129000e00180e7015203f4073802b0012024c06780a5019619d400180bf0e52024c094807101961e1c104832700c6079c04080ad008e041c280903c800700ac073803b044e03f400480cf019604a405f8873032a00bc0668351000601d405280930cea0cf40628073025a0384076802901020f240138e3f03ba2aec05985f113ce31d47b28a03008500a633a81070a0e19d409e86d519da02dc014907f1409033e07e80b501cd02a63e680fd10e6233c054838503320fe201dc33d01fa0024226849d0076054a05ac16f10e6057c3fe83f881331a1c0be408b8f7e29a2041c681260d01c63cf9381045e4ffc03681931dca20fc65a825e80d302fc1d7810101c6020400b80cc80c3142483b400980ee0022012c42902f20d62006c14b2629002600480fd021a00ac05f800d0033039c1d683af019a02040118016801b03f400c800d004a00be4678e370fe6060c030869d004601a2012c00d0056002407e810d0032089c01289bb140621cc0738071134626744b88a2300ea02fc0398959005e0332038c0bf044e107c039807100f311c484c407180ea02fc20f8357043a3d4c0668359025201cc0658fbf018a005c04080df03a60262012c00901fa043401580bf0032089c03a8873001a338c4c98a1f1ea603340128023005f029404b80cb025240bc05f80c50002005c0c2828d01021ba401e85d71d6a0492012c00901fa043401580750032089c05f841f19c60d5c10a821d001a01840398991001203f4086802b017e0064113841f014a029c237840101f600340658075044e051c0a6814b143e03140008037054e00bc1c987eb05fa009414386770b0d01a62d8805e80c321cc4678ca91c6e06e46f0401980c2003407e80a3014a00ac0bd807300ea02fc0b480eb00322124004810d10e601a429594b303b2004c07382551cd60c4419480f9036e3df47618289035e03541b08a3f146e1d7c44b8dc7052101a60738dcb1b921f9c3ca88bf0199019e06786ff0dfa19ec143815080c3002407e802b017e00fc006802b01fa05ec0398075017e002408688730146039c1a28a4d093a1cc439789d9259e0e547c486e9047a039406a812d043618ec39d897f1a8d010e37c86f50a16171c067403f821a0e5c07383ad01ca0c42019c5650ac6002a006c0090d52003407e81631992034462e80831cea019c3ef81930c6614742fd401787a601e2007c729149900363548e991992020c468800d18b2063c31990a2801b3a64354808318ba18cc0b586150a3a14643ef40098056018405f80c5002e000400686730d52075465e874701960af422e93770caa033404081d3007e01cc096831d0252037c37c80091406281c50689931c42245c32881e90f8e068c0ba845a801b00340078e5b0c66146430a809702d603da007ccc901f90036030800d01b219540218e5a801b032c00080bf018a005c04081d3007e01cc007841d089a089c0068223012e04a406f80a500d201d436a8033019a04b40708f99016a26fc4dc80db1eca0e4c0a580e9035900ce00b80bf0196020401f800f089a0034111819500c1003e01f8073019602fc04081d3000201840628017001e02944398069114601d404b812901be01c411386d50116033409680e1006602cc05a80db0f8e26f44df894f1eca0454074839281b711cc21083931f323d944df40b58dfa28bc6b0403381c20c7409688731146074c19e837503560dc43ef8235041647042bb851903de184c05a87c7137a26fc4c08f65006619ba05ac46d254a232c3f394370842181a045c061007e06540074071835e2ab424e85b4801f01cc0008061017e088c05a83ef001e228403a887701ba02f41138d3f14b2297c0668a13022d0036113841d07de11d480889bb1372264425a8d3f0d8e003201fc03f01f9018603080a680d31d1c30188731bd6))) (q (q (ReplayFast.packedGroup 6 0x13c0498085007e21ec113842b0282029433f888914a226841ac80c10102069c073404f80ee00be07e802b000a00a401f812b10f6089c039808500ea2b64066883f02da039a014c0fd014a00140158073010a00fc06580590cf21ccc0a08ebb14a2292c52a89e512e224440148093012a27a47f38129002a007c0ae85650876001c109804e805301dc02c402381a60622007c67f107a220a002c02f0052008c01780e7000a055c0078021a64603c4042400f81ce008c00288f3001e00840044023805e008c014c02b0051008e01780e7072e008c0ab802b007e021406583b3010203f405280110fe6124c0c886790002089c179842b107e210c44482bb14a20edc50987770f064cb403a402389f2008a017c02f01fa0294086802b00021fcc394878302e2039c008853301ca089c02e88db08fa124c0c0405d807e10ac06581290cf222245288a4b134225c41ab8359205e026a01dc7f311b606042ed809f04b61632007c8f303ca0f3c393805d00fe124407c800f09c2159c1978193027200ea02ec7830e5215e4009876f055e174c12a852d10664ca43ee80c90acd00be004805901fa00bc0c088db009a039a017c8db005e23cc01040598056032c01f80fd014a19e404280750276294452589a112e2032c01f80a50cf2031409480e7002a1944008822718c6051c0a6821d0269000e0018058802b000c00a40558006015202bc0030225014e0018052808b000c07f4043800603d2020c0030fc100fe00180a08077000c23440358006118a019c0030fb500be3c787f302560efc198883f10762c1404640218c661e342ed8021005e1aac17182dd107615e40ef8034805f23cc3c680210bb63fe435540218f1a18cc71a8fa9008e15e403d8ea70656004a008c00300210026001802b00ea028400480730f8a008404980cb0d12220c52889e5010a03f405290d7010200bc05f88e700660332017c0e7000600ac01080cb012601d4050800900e61f14344888314a2279404280fd014a435c0408c1d019a04b48624021800600840738009005601cc0428075014200bc07e811f092600446b18227019a069c4cd8080805f00ac004806901090086001802b00ea028400480730f8a024c04280fd014a19fc4418a5113ca2684017812d017a04ac05f8021010200ce00b80e6805f000c01580750142002403987c5012603f4052867f1106294450980851b021ce4203811d15aa21ec0958102804319fc06086170e6a17d2004c02b00420024014c0fd0fe60272004c00301ce0dd401580a1012600240658689010a031425980fd114e02940088001044e10ac4458a4b18f225c4094801504de0ed432885a9264a052c17b83b08043000c01580a1012600240658689010a01d401080bf0206352c52889e51ad2013c20380950bdd008601580930012025400180a101961a24042807501fa02942698001044e10ac85a888b0102294401089a115820332010c02100f9008e1e6810b02d9008619883e50089007621e8691018635a2004c00901fa006646d87f30f1a19042ed825b107620cc6d082dd027d002600180fd014a043404380f30056028404980810002089c33f80c1085631cc445400591e60cc41e6800f0289000e0018021003203f2001c0fd000a008400186af003a039a002c02b004602040108009000603f443988d30112415c07383cf092606c40ed8004804700ac0428075001203341d980fd001200ac066821b004201cc0018127083a38c4845402181fa000c073887309260e1200ec003011e00ac09381a10b2e282443988d3092623142df80090bae1ca473580568013000c07380fd10e604ac00440198056000c22b8126801f077c24884e48013000c1e68a09049e0672001c029003203f400180a50012003c51e8c49032e00740f1819f1ce9007607e800f0032312451e8cb105be40d2005c6750a16008c20f80c50076002a007c0fd014a0024015809301ce0174065867500e602fc062801900060434000800f044e107c011801d06360a8401789bb14060084260850b1f9a01e40e982fd0176020401983390426337c1ab4033814a00042b2803f0f6100be150831b083e31d44c88a1f12c23f9c200821308e200cc3d840238996003463c8a00803b03f4001810d005602fc0078227083e0294004809301ce0174065867500e6031400c801d1376280c01080790252010a010c0bf021a038c1d781570a9a0202005cfcd00f202ec22d8393099e002c0108066803b02940658675018a31d44c980831fce00bc238845b0252193a007c0fd014a00ac004809301ce0174065867506ea01cc05f80190e66000c08688a707ee017c00e89bb1406132c2858023001e0c6c26084b903a601bc17b8081053600043d6803f8a9a288406689a11611008e01f80be801f008c0f7800901fa0294001810d005602fc049807301ce01740658873003219d4399805f093a0d147e680c10102003c02080a309e20562020c0fd093a006400187290a9a1e1c0f54023801203f40528003021a00ac05f809300e6039c02e80cb07ee006400e8a2b1406132c33a850b0e66017c0208023017600fc7e64041819604a47814023800219d406280228043140c020401d8e66024c0528c7521ae020400e8ce316121534066401d814a19d463a85f10bde020c50f8993093a0d141fb8001018a) (ReplayFast.packedGroup 6 0x24c33f8df114aa24443c387290fce201483380cb01ce003e07e8a410c19003602980d700ca001401580fd001201dc049867f1be2294c710800d002e00bc43d8a6703ba003c05f8913019a04dc01f809f13b2144c057400f81fa00ac06b806500a621ec00480770126018409581430252003a00bc02b044e039c032805301fa000406b802b000a00340048077012619fc6f88a551222292c4b88a531c4229444f287290e66019c0669397063202fc00e80cb008a025400f400d8056035c00080fd001201dc04987870e521f9c3b6852b0a520174006887b14ce008ca5981dd015e015434d841a801b00ac11380e701ae03f4015805300ca001400487290f0e1f9c3b6852b1b261fb43f58077012619fc6f88a57122e294c710860d01ca09541fc819b00b20034138808100b602fc4ef89e9084a35847cc857d0b91002600080fd005203f400b80050056019402980d702ca006c03a8009012619fc09d8a53144644a42b18a51142604cc7108e0f058a315417481f31496360428391db0afa295c04b8227004e0ed2004c0fd002e01940028053005603f400d8227001202fc76f802501990026073800101fa00ac032805301ae01a42498037006a00740048119009e032c09481690a2217cc2ad8c648037000407e8029000a03f4015806500a6035c0b2801b012601d433f813b14a2284c52b87ed0fd61ef46c081330a0e025c073801100d2089c066808b0422055400780278c321b5c05c82fc804703f406b806500a621ec030848d0286232c360800e8037000407e802901fa00ac002805300ca006c05f87eb00ea039c0088069044e03343c08425004e0c745288a5314ae284c710891700663584040857d1f320ee40e68b1c803700143f6801b14a229545098911005a03f4000802b00a6035c002816500ea04cc10580e7006200446b2802300be089c06680cb0252037c04086d5011619e40e4402d800203f4014c12d004b01a4073401b800200ac002805301ae03f403a833b0196008c073400d8eda183429585290072018a005c02b00a602fc2128d9b12f10016039800180360034000803b01f90006029802b001a02fc005809301961a24000888314aa244400280e6801b006c3c180fd001a039a00dc0e700ae009406b80530056025c00d80bf0016024c33f888314aa2444097800580d603f4016800500510096015878d036a0034111401990ae029a005c07701ce00ac02980fd014a002c00c80bf0022089c0c68a551222009446d804d030100960158053019619e403540198fe6012c2ae803d009200d40df82552352013a005c0fd0016005e00880e6801703f400c8053005603f400080a50016005c5288a13004a039c019c02b00a600cc03a803100be00b4021820b02361ddc0994025804a002e00580e680af00ac02b406b805604a4065808101be3542013c05325c6468a002c02700090146028800480d30654002406780da0012024c0490009018e098800480c3307c002405f8ada001202ecded0009012e025800480b70484002405982920012027c6990009010e55d800480833904002403f9c02001201ec283000900de6498004806b0f14002403381b20012018c33d000900be19f8004805b0f240024029800a0cf40c383f905750026004800480431ca40104025818e0012011c11f1aca0072010c0050f1201aa00ec00511be0f142498049038e10fa00dc005049e0f1c00d4017805a3aec5d2400d800a0cf43f982f3078a0a0c2ae883f1eae06fc194874a8017001419e8027006100260248283000a036469d9240800b0014010802b010a01a4073802b036a088c052800500e600fc0108103017e021406280090022089c0b389bb00f2025c03b809322d219fc00e858b14a2292c1cf805b0102268463c89710176153400680cd063a3e7410784c100161bb40eb896705ea0c1c36985610c9d002e0158093010a00fc1138167140626ec0da8223014a00140398021017e032c0a080950015002601581b5044602940028073007e008405f8085018a01d43e288e7183603345288a531342288c04b8009002e00440408227007a35dc09287e70495002601581b504460044010802b017e00140398085007e01d460d8a51020626841ac8357043a0854105802b007e008405f800500e6021403a8c1b044e292c63c81b50446029401a8a5114261f1439b85010166294c5118059001200cc011830f0c66185435582e505321ec401b92a8804700ac01f8021020602fc0028073010a306c52b891700f2292c63c81b5044602940068a531c4229444d087c5018a3aac26088170fd600942be850480430014015802301ce00a407e811f1aca03340d380208053008c073802b005e13e401480fd01ce0044259802b010a0014039802f0e6603f4052810500ee0254049802301ce153406680970252032c01f8679018a089c021904d20c629445298a4b0b8e17144f2897115fa36648b28fe70ca2193c27583530296001c1d48481047e0a7449d402f8056032c00280e700e600fc03a80fd014a0cec5288a13005e0d246b2402f800a01cc03a808521160332014c0210199008e0158085007e001407e80a50052237c0958141107e21ec113842b005e013c049867f111229444d08c6306b2082c060808100ba1e240118751199e1664020405d8056001407e80290256)) (q (ReplayFast.packedGroup 3 0x19fc6f88a531c421e1c3948067008203340ee831d1026170c001800f0ffa1ffc1fc8013074a01640408047077205fc00580ab015e071429d400380a6000407e802b000a059406b8065044e005405f831d084a025c0048077012619fc6f88a551222292c4b88a5113ca295c39980cb008a025409480031a4a026400f826f0aca053400d8006802b000407e802b02ca001406b805300ca003405e8097001201dc049867f1be229544888a4b12e229444f28a570e66008409580cd0196011404a8129002a419c6928099003e09bc2b2880b029a001c216801b841a0b3a00bc001000a035c029802b001a02f404b800900ee) (ReplayFast.packedGroup 2 0x2980050056000406b80fd00121ca43c38077012619fc6f88a5113ca003405e8003005e004453381dd000e2b842958529296602bc4ec869b120d001e015805301ae01dc049867f007e0144280805b0bdd000e01580970032014c00080d7000a00ac03280fd044e005405f8017001a02f400480770126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476683 : (runProg 6 (evenMask 217) (s2476683,get4 s2476683 0) p2476683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h58 h59 h64 h100 h107 h115 h122
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u51 := (R u115 Z2594 115)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476683 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2856 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),Z3758,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1450 u25 25) u61 61),Z2150⟩,⟨⟨(R u71 Z313 71),Z3158,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z983,Z3911,Z983,Z983⟩,Z1547,Z2336⟩,⟨⟨(R Z525 u107 107),Z3319,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u71 Z1148 71),Z3990,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1693,Z2462⟩,⟨⟨(R u6 Z651 6),Z3510,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1353,Z4070,Z1353,Z1353⟩,(R u6 Z1921 6),(R (R Z2672 u36 36) u51 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2890,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3805,Z873,Z873⟩,Z1483,Z2226⟩,⟨⟨(R u65 Z399 65),(R Z3207 u122 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u53 Z1013 53),Z3933,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1576,Z2362⟩,⟨⟨Z557,Z3372,Z557,Z557⟩,⟨Z1190,Z4012,Z1190,Z1190⟩,Z1744,Z2484⟩,⟨⟨(R u7 Z697 7),Z3566,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1380,(R Z4092 u107 107),Z1380,Z1380⟩,(R u7 Z1962 7),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u121 Z2940 121),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z922 u51 51),Z3862,(R Z922 u51 51),(R Z922 u51 51)⟩,Z1508,(R u100 Z2267 100)⟩,⟨⟨Z437,Z3257,Z437,Z437⟩,⟨(R u6 Z1063 6),Z3952,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1613 u64 64),Z2382⟩,⟨⟨Z579,Z3417,Z579,Z579⟩,⟨(R u121 Z1251 121),Z4031,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u100 Z1836 100),Z2568⟩,⟨⟨(R u71 Z732 71),Z3618,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1398,(R Z4123 u107 107),Z1398,Z1398⟩,Z2005,(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3096,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z961,Z3885,Z961,Z961⟩,Z1528,Z2312⟩,⟨⟨Z472,Z3301,Z472,Z472⟩,⟨(R u70 Z1102 70),Z3974,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1636,Z2418⟩,⟨⟨Z619,Z3456,Z619,Z619⟩,⟨Z1301,Z4050,Z1301,Z1301⟩,Z1863,(R u115 Z2627 115)⟩,⟨⟨Z777,Z3707,Z777,Z777⟩,⟨Z1416,Z4145,Z1416,Z1416⟩,(R u121 Z2098 121),(R Z2803 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2871,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3762,Z840,Z840⟩,Z1460,Z2161⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3182 u61 61) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z990,Z3917,Z990,Z990⟩,Z1562,Z2341⟩,⟨⟨Z533,Z3324,Z533,Z533⟩,⟨(R u71 Z1155 71),(R Z3996 u107 107),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1710,Z2467⟩,⟨⟨(R u70 Z667 70),Z3517,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1362,Z4076,Z1362,Z1362⟩,(R u70 Z1935 70),(R u115 Z2677 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2896,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3826,Z880,Z880⟩,Z1487,Z2233⟩,⟨⟨(R u65 Z408 65),(R u59 Z3228 59),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u53 Z1022 53),Z3937,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1582,Z2367⟩,⟨⟨Z563,Z3378,Z563,Z563⟩,⟨Z1196,Z4016,Z1196,Z1196⟩,(R u115 (R u100 Z1775 100) 115),(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨(R u7 Z704 7),Z3581,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1384,Z4098,Z1384,Z1384⟩,(R u7 Z1974 7),(R u53 Z2703 53)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z2944 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u115 Z928 115),Z3868,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1512,Z2276⟩,⟨⟨Z448,(R Z3262 u123 123),Z448,Z448⟩,⟨(R u6 Z1074 6),Z3958,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1618,Z2386⟩,⟨⟨Z592,Z3427,Z592,Z592⟩,⟨(R u121 Z1258 121),Z4035,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u100 Z1840 100),Z2580⟩,⟨⟨Z746,Z3633,Z746,Z746⟩,⟨Z1404,(R Z4129 u107 107),Z1404,Z1404⟩,(R Z2033 u36 36),Z2768⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3100 u122 122) u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z970,Z3898,Z970,Z970⟩,Z1532,Z2324⟩,⟨⟨Z481,Z3305,Z481,Z481⟩,⟨(R u7 Z1113 7),Z3978,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1640,(R Z2433 u107 107)⟩,⟨⟨(R Z628 u69 69),Z3470,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,Z4055,Z1312,Z1312⟩,Z1880,(R u115 Z2636 115)⟩,⟨⟨Z787,Z3713,Z787,Z787⟩,⟨Z1420,Z4151,Z1420,Z1420⟩,(R Z2112 u107 107),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3776,Z849,Z849⟩,Z1475,(R Z2167 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3192,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,Z3921,Z1000,Z1000⟩,Z1566,Z2348⟩,⟨⟨Z545,Z3333,Z545,Z545⟩,⟨Z1168,Z4000,Z1168,Z1168⟩,(R u100 Z1721 100),Z2472⟩,⟨⟨(R u70 Z674 70),Z3528,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1372 u123 123),Z4081,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1944 70),(R u115 (R u100 Z2681 100) 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3830,Z889,Z889⟩,Z1492,Z2242⟩,⟨⟨Z417,Z3240,Z417,Z417⟩,⟨Z1035,Z3943,Z1035,Z1035⟩,Z1586,Z2372⟩,⟨⟨Z568,Z3385,Z568,Z568⟩,⟨Z1207,Z4021,Z1207,Z1207⟩,(R u100 Z1827 100),(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨(R u71 Z717 71),Z3596,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1388,(R Z4113 u107 107),Z1388,Z1388⟩,(R u71 Z1993 71),(R (R u53 (R Z2725 u49 49) 53) u61 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u59 (R u57 Z3003 57) 59),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z935,Z3876,Z935,Z935⟩,Z1517,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z454,Z3293,Z454,Z454⟩,⟨(R u70 Z1086 70),Z3962,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1623,Z2392⟩,⟨⟨(R Z602 u5 5),Z3436,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z4040,Z1269,Z1269⟩,(R u100 Z1847 100),(R Z2589 u122 122)⟩,⟨⟨Z755,Z3661,Z755,Z755⟩,⟨Z1408,Z4133,Z1408,Z1408⟩,(R u100 Z2043 100),Z2792⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3104 u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z975,Z3903,Z975,Z975⟩,Z1536,Z2328⟩,⟨⟨Z498,Z3309,Z498,Z498⟩,⟨(R u7 Z1122 7),Z3982,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1675 65),Z2442⟩,⟨⟨(R u6 Z635 6),Z3485,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1320 u122 122),Z4061,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R (R Z1902 u69 69) u117 117),(R (R u115 Z2644 115) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3719,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1424,Z4164,Z1424,Z1424⟩,(R (R Z2140 u41 41) u58 58),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3783,Z858,Z858⟩,Z1479,(R u59 Z2189 59)⟩,⟨⟨(R u1 Z370 1),Z3200,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z3925,Z1004,Z1004⟩,Z1571,Z2358⟩,⟨⟨Z552,Z3341,Z552,Z552⟩,⟨Z1176,Z4008,Z1176,Z1176⟩,(R u100 Z1730 100),Z2480⟩,⟨⟨Z682,Z3545,Z682,Z682⟩,⟨Z1376,Z4087,Z1376,Z1376⟩,(R u70 Z1950 70),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3858,Z896,Z896⟩,Z1497,(R u100 Z2263 100)⟩,⟨⟨Z428,Z3247,Z428,Z428⟩,⟨(R (R Z1055 u69 69) u117 117),Z3947,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R Z1609 u64 64),Z2378⟩,⟨⟨Z575,Z3405,Z575,Z575⟩,⟨Z1214,Z4025,Z1214,Z1214⟩,(R u100 Z1832 100),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u71 Z726 71),Z3614,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1392,Z4119,Z1392,Z1392⟩,(R u71 Z2000 71),(R u53 Z2757 53)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3052,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z945,Z3880,Z945,Z945⟩,Z1522,Z2305⟩,⟨⟨Z463,Z3297,Z463,Z463⟩,⟨(R u70 Z1095 70),Z3966,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1627,Z2410⟩,⟨⟨Z612,Z3443,Z612,Z612⟩,⟨(R (R Z1292 u25 25) u58 58),Z4046,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u100 Z1851 100),(R u115 Z2621 115)⟩,⟨⟨Z768,Z3674,Z768,Z768⟩,⟨Z1412,Z4139,Z1412,Z1412⟩,Z2051,Z2797⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u121 Z3143 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z979,Z3907,Z979,Z979⟩,Z1540,Z2332⟩,⟨⟨Z506,Z3315,Z506,Z506⟩,⟨(R u71 Z1139 71),Z3986,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1682 65),(R Z2458 u64 64)⟩,⟨⟨(R u6 Z644 6),Z3503,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u59 Z1332 59),Z4066,(R u59 Z1332 59),(R u59 Z1332 59)⟩,(R u6 Z1909 6),Z2658⟩,⟨⟨(R u65 Z824 65),Z3737,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1430,Z2144,Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z834 65),Z3759,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R Z1451 u25 25) u61 61),Z2152⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z984,Z3912,Z984,Z984⟩,Z1559,Z2337⟩,⟨⟨(R Z526 u107 107),Z3320,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u71 Z1150 71),Z3993,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1698,Z2464⟩,⟨⟨Z656,Z3512,Z656,Z656⟩,⟨Z1354,Z4073,Z1354,Z1354⟩,(R u6 Z1923 6),(R u115 Z2674 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2891,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3806,Z875,Z875⟩,Z1484,Z2227⟩,⟨⟨(R u65 Z402 65),(R Z3209 u122 122),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1015,Z3934,Z1015,Z1015⟩,Z1578,Z2363⟩,⟨⟨Z559,Z3373,Z559,Z559⟩,⟨Z1191,Z4013,Z1191,Z1191⟩,Z1746,Z2485⟩,⟨⟨(R u7 Z700 7),Z3568,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1381,Z4093,Z1381,Z1381⟩,(R u7 Z1967 7),Z2691⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u121 Z2941 121),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z924 u51 51),Z3863,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1509,Z2268⟩,⟨⟨Z440,(R Z3258 u123 123),Z440,Z440⟩,⟨(R u6 Z1067 6),Z3953,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1614,Z2383⟩,⟨⟨Z580,Z3422,Z580,Z580⟩,⟨(R u121 Z1252 121),Z4032,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1837 100),Z2570⟩,⟨⟨Z735,Z3619,Z735,Z735⟩,⟨Z1399,(R Z4124 u107 107),Z1399,Z1399⟩,Z2011,(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3097,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z962,Z3886,Z962,Z962⟩,Z1529,Z2315⟩,⟨⟨Z473,Z3302,Z473,Z473⟩,⟨(R u70 Z1103 70),Z3975,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1637,Z2422⟩,⟨⟨Z622,Z3460,Z622,Z622⟩,⟨Z1306,Z4052,Z1306,Z1306⟩,(R u53 Z1866 53),(R u115 Z2630 115)⟩,⟨⟨Z781,Z3708,Z781,Z781⟩,⟨Z1417,Z4146,Z1417,Z1417⟩,(R u121 Z2100 121),(R Z2804 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3763,Z845,Z845⟩,Z1462,(R Z2164 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z991,Z3918,Z991,Z991⟩,Z1563,Z2342⟩,⟨⟨Z534,Z3327,Z534,Z534⟩,⟨(R u71 Z1156 71),Z3997,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1715 u36 36),Z2468⟩,⟨⟨(R u70 Z668 70),Z3519,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1365,Z4077,Z1365,Z1365⟩,(R u70 Z1938 70),(R u115 Z2678 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2899,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3827,Z882,Z882⟩,Z1488,Z2235⟩,⟨⟨(R u65 Z409 65),(R u59 Z3230 59),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1025 u5 5),Z3938,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1583,Z2368⟩,⟨⟨Z564,Z3380,Z564,Z564⟩,⟨Z1198,Z4017,Z1198,Z1198⟩,(R u115 (R u100 Z1778 100) 115),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z706 7),Z3589,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1385,Z4099,Z1385,Z1385⟩,(R u7 Z1978 7),(R (R u53 (R Z2721 u49 49) 53) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z929,Z3873,Z929,Z929⟩,Z1513,Z2278⟩,⟨⟨Z450,(R Z3263 u123 123),Z450,Z450⟩,⟨(R u6 Z1076 6),(R Z3959 u107 107),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1619,Z2388⟩,⟨⟨Z596,Z3432,Z596,Z596⟩,⟨(R u121 Z1260 121),Z4037,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u100 Z1841 100),Z2583⟩,⟨⟨Z749,Z3641,Z749,Z749⟩,⟨Z1405,(R Z4130 u107 107),Z1405,Z1405⟩,(R Z2034 u36 36),Z2771⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3101 u122 122) u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z972,Z3899,Z972,Z972⟩,Z1533,Z2325⟩,⟨⟨Z484,Z3306,Z484,Z484⟩,⟨(R u7 Z1116 7),Z3979,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1647 1),(R Z2434 u107 107)⟩,⟨⟨(R Z630 u69 69),Z3472,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1317 u122 122),Z4056,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1883,(R u115 Z2639 115)⟩,⟨⟨Z789,Z3715,Z789,Z789⟩,⟨Z1421,Z4152,Z1421,Z1421⟩,Z2117,(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2883 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z850,Z3778,Z850,Z850⟩,Z1476,(R Z2168 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3193,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,Z3922,Z1001,Z1001⟩,Z1567,Z2351⟩,⟨⟨Z549,Z3335,Z549,Z549⟩,⟨Z1170,Z4001,Z1170,Z1170⟩,(R u100 Z1722 100),Z2473⟩,⟨⟨(R u70 Z676 70),Z3530,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1373 u123 123),Z4082,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1946 70),(R u115 Z2682 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3831,Z892,Z892⟩,Z1493,(R u100 Z2260 100)⟩,⟨⟨Z421,Z3241,Z421,Z421⟩,⟨Z1041,Z3944,Z1041,Z1041⟩,Z1587,Z2374⟩,⟨⟨Z569,Z3386,Z569,Z569⟩,⟨Z1210,(R Z4022 u107 107),Z1210,Z1210⟩,(R u100 Z1828 100),Z2541⟩,⟨⟨(R u71 Z720 71),Z3602,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1389,Z4114,Z1389,Z1389⟩,(R u71 Z1994 71),Z2753⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u59 (R u57 Z3011 57) 59),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u115 Z937 115),Z3877,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1518,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z457,Z3294,Z457,Z457⟩,⟨(R u70 Z1089 70),Z3963,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1624,Z2393⟩,⟨⟨Z607,Z3437,Z607,Z607⟩,⟨Z1283,Z4041,Z1283,Z1283⟩,(R u100 Z1848 100),(R Z2591 u122 122)⟩,⟨⟨Z758,Z3663,Z758,Z758⟩,⟨Z1409,Z4136,Z1409,Z1409⟩,Z2045,Z2793⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u121 Z3132 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z976,Z3904,Z976,Z976⟩,Z1537,Z2329⟩,⟨⟨Z500,Z3310,Z500,Z500⟩,⟨(R u7 Z1127 7),Z3983,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1676 65),Z2444⟩,⟨⟨(R u6 Z638 6),Z3491,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1321 u122 122),Z4062,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R (R Z1903 u69 69) u117 117),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3724,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1426,Z4165,Z1426,Z1426⟩,(R (R Z2141 u41 41) u58 58),(R u115 Z2837 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2887,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3793,Z860,Z860⟩,Z1480,(R Z2192 u41 41)⟩,⟨⟨(R u1 Z373 1),Z3204,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u53 Z1008 53),Z3926,(R u53 Z1008 53),(R u53 Z1008 53)⟩,Z1572,Z2359⟩,⟨⟨Z553,Z3351,Z553,Z553⟩,⟨Z1178,Z4009,Z1178,Z1178⟩,(R u100 Z1731 100),Z2481⟩,⟨⟨Z686,Z3546,Z686,Z686⟩,⟨Z1377,Z4088,Z1377,Z1377⟩,(R u70 Z1951 70),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3859,Z897,Z897⟩,Z1499,(R u100 Z2264 100)⟩,⟨⟨Z431,Z3251,Z431,Z431⟩,⟨(R (R Z1056 u69 69) u117 117),Z3948,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R Z1610 u64 64),Z2379⟩,⟨⟨Z576,Z3410,Z576,Z576⟩,⟨Z1215,Z4028,Z1215,Z1215⟩,(R u100 Z1833 100),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u71 Z727 71),Z3615,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1393,Z4120,Z1393,Z1393⟩,(R u71 Z2002 71),(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u59 Z3060 59),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z3881,Z951,Z951⟩,Z1523,Z2306⟩,⟨⟨Z466,Z3298,Z466,Z466⟩,⟨(R u70 Z1097 70),Z3971,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1630,Z2411⟩,⟨⟨Z613,Z3445,Z613,Z613⟩,⟨(R (R Z1293 u25 25) u58 58),Z4047,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1852,(R u115 Z2623 115)⟩,⟨⟨Z771,Z3689,Z771,Z771⟩,⟨Z1413,Z4140,Z1413,Z1413⟩,(R u100 Z2054 100),(R Z2800 u117 117)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u121 Z3144 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z980,Z3908,Z980,Z980⟩,Z1541,Z2333⟩,⟨⟨Z512,Z3316,Z512,Z512⟩,⟨(R u71 Z1142 71),Z3987,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1684 65),(R Z2459 u64 64)⟩,⟨⟨(R u6 Z647 6),Z3505,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1339,(R Z4067 u107 107),Z1339,Z1339⟩,(R u6 Z1912 6),Z2660⟩,⟨⟨(R u65 Z826 65),Z3739,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1431,Z2145,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2865,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3760,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R Z1453 u25 25) u61 61),Z2154⟩,⟨⟨Z315,(R (R (R Z3180 u58 58) u61 61) u64 64),Z315,Z315⟩,⟨Z985,Z3913,Z985,Z985⟩,Z1560,Z2339⟩,⟨⟨Z527,Z3321,Z527,Z527⟩,⟨(R u71 Z1152 71),Z3994,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1699,Z2465⟩,⟨⟨(R u70 Z661 70),Z3514,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1356,Z4074,Z1356,Z1356⟩,(R u6 Z1925 6),(R u115 Z2675 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2892,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3808,Z876,Z876⟩,Z1485,Z2229⟩,⟨⟨(R u65 Z403 65),(R Z3210 u122 122),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u53 Z1017 53),Z3935,(R u53 Z1017 53),(R u53 Z1017 53)⟩,Z1579,Z2365⟩,⟨⟨Z560,Z3375,Z560,Z560⟩,⟨Z1193,Z4014,Z1193,Z1193⟩,(R (R Z1769 u36 36) u51 51),Z2486⟩,⟨⟨(R u7 Z701 7),Z3569,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1382,Z4094,Z1382,Z1382⟩,(R u7 Z1968 7),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u121 Z2942 121),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z925,Z3864,Z925,Z925⟩,Z1510,(R u100 Z2269 100)⟩,⟨⟨Z442,(R Z3259 u123 123),Z442,Z442⟩,⟨(R u6 Z1069 6),Z3954,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1616,Z2384⟩,⟨⟨Z586,Z3424,Z586,Z586⟩,⟨(R u121 Z1255 121),Z4033,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z1838 100),Z2574⟩,⟨⟨Z739,Z3620,Z739,Z739⟩,⟨Z1402,(R Z4125 u107 107),Z1402,Z1402⟩,Z2019,Z2764⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3098,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z963,Z3895,Z963,Z963⟩,Z1530,Z2317⟩,⟨⟨Z474,Z3303,Z474,Z474⟩,⟨Z1105,Z3976,Z1105,Z1105⟩,Z1638,Z2424⟩,⟨⟨Z625,Z3462,Z625,Z625⟩,⟨Z1307,(R Z4053 u107 107),Z1307,Z1307⟩,(R u53 Z1869 53),(R u115 Z2632 115)⟩,⟨⟨Z784,Z3710,Z784,Z784⟩,⟨Z1418,Z4149,Z1418,Z1418⟩,(R u121 Z2107 121),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2880 u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z846,Z3764,Z846,Z846⟩,Z1466,Z2165⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,(R Z3919 u107 107),Z998,Z998⟩,Z1564,Z2343⟩,⟨⟨Z538,Z3328,Z538,Z538⟩,⟨Z1158,Z3998,Z1158,Z1158⟩,(R Z1716 u36 36),Z2469⟩,⟨⟨(R u70 Z670 70),Z3522,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1370 u123 123),Z4079,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1940 70),(R u115 (R u100 Z2679 100) 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2900,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3828,Z884,Z884⟩,Z1490,Z2236⟩,⟨⟨(R u65 Z411 65),(R (R Z3235 u61 61) u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1031,Z3940,Z1031,Z1031⟩,Z1584,Z2369⟩,⟨⟨Z566,Z3382,Z566,Z566⟩,⟨Z1200,Z4018,Z1200,Z1200⟩,(R u115 Z1784 115),(R u121 Z2523 121)⟩,⟨⟨Z709,Z3591,Z709,Z709⟩,⟨Z1386,Z4100,Z1386,Z1386⟩,(R u71 Z1988 71),(R (R u53 (R Z2722 u49 49) 53) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u59 (R u57 Z3000 57) 59),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u115 Z931 115),Z3874,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1514,Z2291⟩,⟨⟨Z451,Z3291,Z451,Z451⟩,⟨(R u6 Z1077 6),(R Z3960 u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1620,Z2389⟩,⟨⟨Z599,Z3433,Z599,Z599⟩,⟨(R u121 Z1261 121),(R Z4038 u107 107),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u100 Z1844 100),Z2586⟩,⟨⟨Z751,Z3642,Z751,Z751⟩,⟨Z1406,(R Z4131 u107 107),Z1406,Z1406⟩,(R u100 Z2038 100),Z2790⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3102 u122 122) u123 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z973,Z3900,Z973,Z973⟩,Z1534,Z2326⟩,⟨⟨Z487,Z3307,Z487,Z487⟩,⟨(R u7 Z1118 7),Z3980,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1670 65),Z2435⟩,⟨⟨(R Z631 u69 69),Z3477,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1318 u122 122),Z4059,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1889,(R (R u115 Z2641 115) u123 123)⟩,⟨⟨Z791,Z3716,Z791,Z791⟩,⟨Z1422,Z4162,Z1422,Z1422⟩,Z2135,(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2884 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3780,Z854,Z854⟩,Z1477,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3198,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,Z3923,Z1002,Z1002⟩,Z1569,Z2356⟩,⟨⟨Z550,Z3337,Z550,Z550⟩,⟨Z1172,Z4002,Z1172,Z1172⟩,Z1725,Z2475⟩,⟨⟨(R u70 Z677 70),Z3531,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1374 u123 123),Z4083,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1947 70),(R u115 (R u100 Z2683 100) 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3832,Z894,Z894⟩,Z1494,Z2261⟩,⟨⟨Z424,Z3245,Z424,Z424⟩,⟨(R (R Z1053 u69 69) u117 117),Z3945,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1595,Z2376⟩,⟨⟨Z570,Z3388,Z570,Z570⟩,⟨Z1212,Z4023,Z1212,Z1212⟩,(R u100 Z1829 100),Z2557⟩,⟨⟨(R u71 Z721 71),Z3611,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1390,Z4115,Z1390,Z1390⟩,(R u71 Z1997 71),(R u53 Z2754 53)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u59 (R u57 Z3012 57) 59),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u115 Z939 115),Z3878,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1519,Z2303⟩,⟨⟨Z459,Z3295,Z459,Z459⟩,⟨(R u70 Z1091 70),Z3964,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1625,Z2394⟩,⟨⟨Z609,Z3439,Z609,Z609⟩,⟨(R Z1290 u25 25),Z4044,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u100 Z1849 100),(R Z2592 u122 122)⟩,⟨⟨Z760,Z3670,Z760,Z760⟩,⟨Z1410,Z4137,Z1410,Z1410⟩,(R u100 Z2048 100),Z2794⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u121 Z3137 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z977,Z3905,Z977,Z977⟩,Z1538,Z2330⟩,⟨⟨Z501,Z3312,Z501,Z501⟩,⟨(R u7 Z1129 7),Z3984,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1679 65),(R Z2456 u64 64)⟩,⟨⟨(R u6 Z641 6),Z3500,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1322,Z4063,Z1322,Z1322⟩,(R (R Z1904 u69 69) u117 117),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3733,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1427,Z4166,Z1427,Z1427⟩,(R (R Z2142 u41 41) u58 58),(R u115 Z2838 115)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2888,Z35,Z35⟩,⟨Z863,Z3801,Z863,Z863⟩,Z1481,Z2223⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z3205 u122 122),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1009,Z3931,Z1009,Z1009⟩,Z1573,Z2360⟩,⟨⟨Z555,Z3352,Z555,Z555⟩,⟨Z1181,Z4010,Z1181,Z1181⟩,(R u100 Z1733 100),Z2482⟩,⟨⟨(R u7 Z688 7),Z3563,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1378,Z4089,Z1378,Z1378⟩,Z1952,Z2688⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2911,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3860,Z898,Z898⟩,Z1500,Z2265⟩,⟨⟨Z433,Z3252,Z433,Z433⟩,⟨Z1057,Z3949,Z1057,Z1057⟩,(R Z1611 u64 64),Z2380⟩,⟨⟨Z577,Z3412,Z577,Z577⟩,⟨(R u121 Z1246 121),Z4029,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1834 100),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u71 Z729 71),Z3616,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1394,Z4121,Z1394,Z1394⟩,(R u71 Z2003 71),(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3078 u58 58) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z958,Z3882,Z958,Z958⟩,Z1525,Z2309⟩,⟨⟨Z468,Z3299,Z468,Z468⟩,⟨(R u70 Z1099 70),Z3972,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1634,Z2412⟩,⟨⟨Z616,Z3446,Z616,Z616⟩,⟨(R (R Z1294 u25 25) u58 58),Z4048,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1854,(R u115 Z2624 115)⟩,⟨⟨Z772,Z3690,Z772,Z772⟩,⟨Z1414,Z4143,Z1414,Z1414⟩,Z2061,(R Z2801 u117 117)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z3150 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z981,Z3909,Z981,Z981⟩,Z1543,Z2334⟩,⟨⟨(R Z522 u107 107),Z3317,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u71 Z1144 71),Z3988,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1685 65),(R Z2460 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3508,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u59 Z1342 59),Z4068,(R u59 Z1342 59),(R u59 Z1342 59)⟩,(R u6 Z1918 6),Z2662⟩,⟨⟨(R u65 Z828 65),Z3746,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1436,Z2147,(R u115 Z2849 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2869,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3761,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1457,Z2156⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z988,Z3914,Z988,Z988⟩,Z1561,Z2340⟩,⟨⟨Z528,Z3322,Z528,Z528⟩,⟨(R u71 Z1153 71),(R Z3995 u107 107),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1701,Z2466⟩,⟨⟨(R u70 Z664 70),Z3515,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1360,Z4075,Z1360,Z1360⟩,Z1926,(R u115 (R u100 Z2676 100) 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2893,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3823,Z878,Z878⟩,Z1486,Z2230⟩,⟨⟨(R u65 Z405 65),Z3211,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u53 Z1019 53),Z3936,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1581,Z2366⟩,⟨⟨Z561,Z3376,Z561,Z561⟩,⟨Z1194,Z4015,Z1194,Z1194⟩,(R u100 Z1773 100),Z2487⟩,⟨⟨(R u7 Z703 7),Z3570,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1383,Z4095,Z1383,Z1383⟩,(R u7 Z1973 7),(R u100 Z2693 100)⟩⟩,⟨⟨⟨Z188,(R u121 Z2943 121),Z188,Z188⟩,⟨Z926,Z3866,Z926,Z926⟩,Z1511,(R Z2272 u107 107)⟩,⟨⟨Z443,(R Z3260 u123 123),Z443,Z443⟩,⟨(R u6 Z1073 6),Z3957,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1617,Z2385⟩,⟨⟨Z590,Z3425,Z590,Z590⟩,⟨(R u121 Z1257 121),Z4034,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u100 Z1839 100),Z2577⟩,⟨⟨Z745,Z3632,Z745,Z745⟩,⟨Z1403,(R Z4128 u107 107),Z1403,Z1403⟩,Z2025,Z2767⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3099 u122 122) u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z967,Z3896,Z967,Z967⟩,Z1531,Z2323⟩,⟨⟨Z478,Z3304,Z478,Z478⟩,⟨Z1110,Z3977,Z1110,Z1110⟩,Z1639,(R Z2430 u107 107)⟩,⟨⟨(R Z627 u69 69),Z3469,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1309,Z4054,Z1309,Z1309⟩,(R Z1874 u5 5),(R u115 Z2633 115)⟩,⟨⟨Z786,Z3712,Z786,Z786⟩,⟨Z1419,Z4150,Z1419,Z1419⟩,(R u121 Z2109 121),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2881 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3775,Z847,Z847⟩,Z1468,(R Z2166 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3186,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,(R Z3920 u107 107),Z999,Z999⟩,Z1565,Z2345⟩,⟨⟨Z540,Z3331,Z540,Z540⟩,⟨Z1163,Z3999,Z1163,Z1163⟩,(R u100 Z1720 100),Z2470⟩,⟨⟨(R u70 Z673 70),Z3524,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1371 u123 123),(R Z4080 u107 107),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1941 70),(R u115 Z2680 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3829,Z886,Z886⟩,Z1491,Z2239⟩,⟨⟨(R u65 Z412 65),Z3239,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1032,Z3942,Z1032,Z1032⟩,Z1585,Z2371⟩,⟨⟨Z567,Z3384,Z567,Z567⟩,⟨Z1204,Z4019,Z1204,Z1204⟩,(R u100 Z1826 100),(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨(R u71 Z714 71),Z3593,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1387,Z4101,Z1387,Z1387⟩,(R u71 Z1991 71),(R (R u53 Z2724 53) u61 61)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u59 (R u57 Z3002 57) 59),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u115 Z933 115),Z3875,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1516,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z453,Z3292,Z453,Z453⟩,⟨Z1079,Z3961,Z1079,Z1079⟩,Z1622,Z2390⟩,⟨⟨(R Z601 u5 5),Z3434,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1263,Z4039,Z1263,Z1263⟩,(R u100 Z1846 100),(R Z2588 u122 122)⟩,⟨⟨Z752,Z3644,Z752,Z752⟩,⟨Z1407,Z4132,Z1407,Z1407⟩,(R u100 Z2042 100),Z2791⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3103 u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z974,Z3902,Z974,Z974⟩,Z1535,Z2327⟩,⟨⟨Z495,Z3308,Z495,Z495⟩,⟨(R u7 Z1120 7),Z3981,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1673 65),Z2437⟩,⟨⟨Z633,Z3483,Z633,Z633⟩,⟨(R Z1319 u122 122),Z4060,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R (R Z1901 u69 69) u117 117),(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z792,Z3718,Z792,Z792⟩,⟨Z1423,Z4163,Z1423,Z1423⟩,(R (R Z2138 u41 41) u58 58),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2885 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3782,Z856,Z856⟩,Z1478,(R u59 Z2180 59)⟩,⟨⟨Z368,Z3199,Z368,Z368⟩,⟨Z1003,Z3924,Z1003,Z1003⟩,Z1570,Z2357⟩,⟨⟨Z551,Z3339,Z551,Z551⟩,⟨Z1174,Z4007,Z1174,Z1174⟩,Z1727,Z2476⟩,⟨⟨(R u70 Z679 70),Z3534,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1375,Z4086,Z1375,Z1375⟩,(R u70 Z1949 70),Z2684⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3854,Z895,Z895⟩,Z1496,Z2262⟩,⟨⟨Z425,Z3246,Z425,Z425⟩,⟨(R (R Z1054 u69 69) u117 117),Z3946,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1601,Z2377⟩,⟨⟨Z574,Z3390,Z574,Z574⟩,⟨Z1213,Z4024,Z1213,Z1213⟩,(R u100 Z1830 100),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u71 Z723 71),Z3613,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1391,Z4116,Z1391,Z1391⟩,(R u71 Z1999 71),(R u53 Z2755 53)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u59 (R u57 Z3015 57) 59),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u115 Z942 115),Z3879,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1520,Z2304⟩,⟨⟨Z460,Z3296,Z460,Z460⟩,⟨(R u70 Z1093 70),Z3965,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1626,Z2395⟩,⟨⟨Z610,Z3441,Z610,Z610⟩,⟨(R (R Z1291 u25 25) u58 58),Z4045,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u100 Z1850 100),(R Z2593 u122 122)⟩,⟨⟨Z761,Z3672,Z761,Z761⟩,⟨Z1411,Z4138,Z1411,Z1411⟩,(R u100 Z2049 100),Z2796⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u121 Z3138 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z978,Z3906,Z978,Z978⟩,Z1539,Z2331⟩,⟨⟨Z503,Z3314,Z503,Z503⟩,⟨(R u7 Z1130 7),Z3985,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1681 65),Z2457⟩,⟨⟨(R u6 Z642 6),Z3501,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u59 Z1329 59),Z4064,(R u59 Z1329 59),(R u59 Z1329 59)⟩,Z1905,Z2647⟩,⟨⟨(R u65 Z821 65),Z3735,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1428,Z4167,Z1428,Z1428⟩,(R Z2143 u58 58),(R u115 Z2839 115)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2889,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z3803,Z868,Z868⟩,Z1482,Z2224⟩,⟨⟨(R u65 Z396 65),(R Z3206 u122 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u53 Z1011 53),Z3932,(R u53 Z1011 53),(R u53 Z1011 53)⟩,Z1575,Z2361⟩,⟨⟨Z556,Z3353,Z556,Z556⟩,⟨Z1186,Z4011,Z1186,Z1186⟩,Z1736,Z2483⟩,⟨⟨(R u7 Z694 7),Z3564,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1379,Z4091,Z1379,Z1379⟩,Z1958,(R u100 Z2689 100)⟩⟩,⟨⟨⟨Z141,(R u121 Z2939 121),Z141,Z141⟩,⟨Z899,Z3861,Z899,Z899⟩,Z1506,(R u100 Z2266 100)⟩,⟨⟨Z434,Z3253,Z434,Z434⟩,⟨(R u6 Z1060 6),Z3950,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1612 u64 64),Z2381⟩,⟨⟨Z578,Z3415,Z578,Z578⟩,⟨(R u121 Z1249 121),Z4030,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1835 100),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3617,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1395,Z4122,Z1395,Z1395⟩,(R u71 Z2004 71),(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3095,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z960,Z3883,Z960,Z960⟩,Z1526,Z2311⟩,⟨⟨Z469,Z3300,Z469,Z469⟩,⟨(R u70 Z1100 70),Z3973,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1635,Z2416⟩,⟨⟨Z618,Z3454,Z618,Z618⟩,⟨(R Z1295 u58 58),Z4049,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u53 Z1860 53),(R u115 Z2626 115)⟩,⟨⟨Z775,Z3696,Z775,Z775⟩,⟨Z1415,Z4144,Z1415,Z1415⟩,(R u121 Z2096 121),(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3155 u117 117),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z982,Z3910,Z982,Z982⟩,Z1544,Z2335⟩,⟨⟨(R Z524 u107 107),Z3318,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u71 Z1146 71),Z3989,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1687,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z650 6),Z3509,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1350,Z4069,Z1350,Z1350⟩,(R u6 Z1920 6),Z2665⟩,⟨⟨(R u65 Z830 65),Z3756,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1442,Z2148,(R u115 Z2850 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476683 ok2476683)
