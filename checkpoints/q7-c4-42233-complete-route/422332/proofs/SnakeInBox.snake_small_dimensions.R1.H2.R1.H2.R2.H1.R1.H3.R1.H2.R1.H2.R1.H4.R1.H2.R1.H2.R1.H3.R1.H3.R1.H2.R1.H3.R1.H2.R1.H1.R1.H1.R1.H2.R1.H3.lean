import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2476951 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 101717040857256) (lf 1062975421309026468) (lf 3506497)) (node (lf 10537361557) (lf 1441187619047604256) (lf 139104396091597) (lf 3383707)) (node (lf 1368103) (lf 15906480325) (lf 8389615723) (lf 1368103)) (node (lf 11745452199) (lf 8389369933) (lf 3416479) (lf 11745452199))) (node (node (lf 1204243) (lf 4094074909) (lf 61030211084387) (lf 3375445)) (node (lf 6375596055) (lf 14161584323) (lf 132507192090799) (lf 131956697071716)) (node (lf 1333091880732508196) (lf 8781650092566125297862) (lf 2072701) (lf 1333091880732508196)) (node (lf 132503030849705) (lf 14967070879) (lf 3326223) (lf 132503030849705))) (node (node (lf 3557007381) (lf 864795044384964764) (lf 9224444022773874507946) (lf 3424613)) (node (lf 12953329823) (lf 1630403) (lf 62129856716849) (lf 12953329823)) (node (lf 10994736874783114616866) (lf 186923151409220) (lf 69826438225983) (lf 10994736874783114616866)) (node (lf 12148170899) (lf 1810593) (lf 3309863) (lf 12148170899))) (node (node (lf 6107144219) (lf 69823216672799) (lf 68726792429645) (lf 3391859)) (node (lf 55528357437477) (lf 129207314768067) (lf 974947) (lf 55528357437477)) (node (lf 11879686309) (lf 104576584825608357357961290) (lf 17249067261) (lf 11879686309)) (node (lf 11437512784544503578662) (lf 1859779) (lf 3473717) (lf 11437512784544503578662)))) (node (node (node (lf 13020446866) (lf 4094058539) (lf 16040648871) (lf 3227975)) (node (lf 12684894365) (lf 106115557171377) (lf 8855504637150434525356) (lf 3539327)) (node (lf 1324087980348203042) (lf 5436465227) (lf 8523833435) (lf 1324087980348203042)) (node (lf 16040452263) (lf 14832853149) (lf 3547567) (lf 16040452263))) (node (node (lf 10134659219) (lf 35738221977645) (lf 59930564976683) (lf 3490133)) (node (lf 12819112095) (lf 1613893) (lf 140203907735759) (lf 139653681234026)) (node (lf 128104447402149) (lf 1513271052884099148) (lf 1711436586065559612) (lf 128104447402149)) (node (lf 132504104607917) (lf 17114587343) (lf 3490073) (lf 132504104607917))) (node (node (lf 2080563219) (lf 4362592303) (lf 62129722712141) (lf 3359083)) (node (lf 2617548835) (lf 180325276221448) (lf 132507192107217) (lf 2617548835)) (node (lf 3020251173) (lf 1728711) (lf 14093884496544365527102) (lf 3020251173)) (node (lf 1482805) (lf 1859683) (lf 3457321) (lf 1482805))) (node (node (lf 120407194837147) (lf 140200686117039) (lf 132507057873125) (lf 3539315)) (node (lf 10773348927599370608674) (lf 1053962173263995074) (lf 811059) (lf 10773348927599370608674)) (node (lf 15906218149) (lf 9224371956933029675210) (lf 17249067201) (lf 15906218149)) (node (lf 101717107859607) (lf 59930162520133) (lf 3408183) (lf 101717107859607)))) (node (node (node (lf 1679517) (lf 11585104750432842235930) (lf 130857454583974) (lf 3490121)) (node (lf 14832607389) (lf 9445602264933595545760) (lf 69826572574827) (lf 119858981978166)) (node (lf 11745435815) (lf 7449862223) (lf 1007707) (lf 11745435815)) (node (lf 62126769446959) (lf 16980353181) (lf 3244301) (lf 62126769446959))) (node (node (lf 7748434236364146507923) (lf 68723570810909) (lf 109412288176132714901618730) (lf 3490139)) (node (lf 12819095703) (lf 827461) (lf 16040943791) (lf 139654889193596)) (node (lf 1044931881915957412) (lf 1728595) (lf 139105067180221) (lf 1044931881915957412)) (node (lf 1466419) (lf 140202699612367) (lf 3178785) (lf 1466419))) (node (node (lf 10671546515) (lf 69823350956079) (lf 59930565189677) (lf 3342701)) (node (lf 3422871587) (lf 58829979607107) (lf 132506789224625) (lf 3422871587)) (node (lf 4094009381) (lf 14967005335) (lf 141304358887615) (lf 4094009381)) (node (lf 103915996995749) (lf 7181459523) (lf 3195179) (lf 103915996995749))) (node (node (lf 119857371898002) (lf 864796144030826654) (lf 139104127639781) (lf 3219847)) (node (lf 125905692565667) (lf 7315497029) (lf 2056371) (lf 125905692565667)) (node (lf 7449485359) (lf 9224362949183415074970) (lf 17248952513) (lf 7449485359)) (node (lf 855785096552530070) (lf 1603336999258325028) (lf 3391803) (lf 855785096552530070)))) (node (node (node (lf 1433759) (lf 4362575917) (lf 16175145129) (lf 3342667)) (node (lf 4228128799) (lf 1597507) (lf 69826572574767) (lf 128657491050586)) (node (lf 12282355879) (lf 16040714443) (lf 17114816747) (lf 12282355879)) (node (lf 62126769446953) (lf 69825364451359) (lf 3211535) (lf 62126769446953))) (node (node (lf 3556941843) (lf 139101174472877) (lf 9224444023324234498218) (lf 3514795)) (node (lf 4362346527) (lf 15302492357) (lf 17114718383) (lf 4362346527)) (node (lf 1400875) (lf 1728707) (lf 1153060609606779068) (lf 1400875)) (node (lf 3691405347) (lf 17248805085) (lf 3178789) (lf 3691405347))) (node (node (lf 153933104447496) (lf 8523341879) (lf 62129722662989) (lf 3457393)) (node (lf 8338730055520019054755) (lf 129207314784459) (lf 9445818464107209818288) (lf 8338730055520019054755)) (node (lf 11879686315) (lf 1794139) (lf 1153061709118423230) (lf 11879686315)) (node (lf 828761849185206420) (lf 15772459235) (lf 3211569) (lf 828761849185206420))) (node (node (lf 4093911069) (lf 1144019320927797406) (lf 139104127639725) (lf 3441021)) (node (lf 125906229469349) (lf 15906480331) (lf 137454121795762) (lf 125906229469349)) (node (lf 7449600047) (lf 8389369947) (lf 3219847) (lf 7449600047)) (node (lf 106115288719541) (lf 128108474179749) (lf 3350935) (lf 106115288719541))))) (node (node (node (node (lf 1335443) (lf 105565532897448) (lf 1062977070777794724) (lf 3522881)) (node (lf 12684861595) (lf 106115691421857) (lf 139104396091565) (lf 3408255)) (node (lf 30239321546787) (lf 15906611405) (lf 8389615707) (lf 30239321546787)) (node (lf 12819226795) (lf 8389369885) (lf 3449251) (lf 12819226795))) (node (node (lf 1543675923) (lf 8389107765) (lf 61030211084331) (lf 3391829)) (node (lf 86441664369572614550798358) (lf 15235326147) (lf 17114734831) (lf 1867876)) (node (lf 1333091880732508168) (lf 1712209) (lf 68726792364093) (lf 1333091880732508168)) (node (lf 132504104607919) (lf 1827023) (lf 3375385) (lf 132504104607919))) (node (node (lf 99516339626131) (lf 1135012671898615964) (lf 1941613) (lf 3457381)) (node (lf 12953329821) (lf 1695943) (lf 1657386792662171728) (lf 12953329821)) (node (lf 95669055742114) (lf 186923151409172) (lf 14093884496544902529118) (lf 95669055742114)) (node (lf 12282388643) (lf 14832771233) (lf 3375401) (lf 12282388643))) (node (node (lf 6107160603) (lf 106115691372719) (lf 68726792429613) (lf 3424627)) (node (lf 55528894308389) (lf 981897982156300482) (lf 974931) (lf 55528894308389)) (node (lf 12685025453) (lf 104576584825608357357961242) (lf 141304359002305) (lf 12685025453)) (node (lf 11437512784544503578646) (lf 1859747) (lf 3506485) (lf 11437512784544503578646)))) (node (node (node (lf 335881) (lf 4228276267) (lf 130857454813382) (lf 3408201)) (node (lf 14832378013) (lf 106115557105825) (lf 9298240007368015970476) (lf 1376296)) (node (lf 96218610196643) (lf 5436465223) (lf 1040507) (lf 96218610196643)) (node (lf 16040583343) (lf 139103053766861) (lf 3383707) (lf 16040583343))) (node (node (lf 10403094675) (lf 68723839311925) (lf 58830516477995) (lf 3539285)) (node (lf 14966595743) (lf 565315) (lf 140203907735727) (lf 1966192)) (node (lf 128105521160359) (lf 16174948559) (lf 14020088513050138345532) (lf 128105521160359)) (node (lf 132504104607913) (lf 17114587295) (lf 3522841) (lf 132504104607913))) (node (node (lf 3691175955) (lf 4362592287) (lf 62129722712109) (lf 3391851)) (node (lf 2885984291) (lf 1663051) (lf 132507192107185) (lf 2885984291)) (node (lf 7315234859) (lf 1827015) (lf 14093884494345342271550) (lf 7315234859)) (node (lf 1387141674136125476) (lf 7181475939) (lf 3506473) (lf 1387141674136125476))) (node (node (lf 120407060603027) (lf 140200686117023) (lf 139104396091627) (lf 3252619)) (node (lf 99517145063587) (lf 1679437) (lf 13651140118577370775602) (lf 99517145063587)) (node (lf 15906349229) (lf 8191345281055680184474) (lf 17249050865) (lf 15906349229)) (node (lf 105015642841239) (lf 59930162520101) (lf 3424567) (lf 105015642841239)))) (node (node (node (lf 1679533) (lf 11585104751532353863706) (lf 130857051930790) (lf 3539273)) (node (lf 8117414157133615939732) (lf 9445602264933595480224) (lf 62129856929871) (lf 1490998)) (node (lf 12282306727) (lf 14027448519) (lf 17114833147) (lf 12282306727)) (node (lf 35737416605737) (lf 1135028616763637916) (lf 3260685) (lf 35737416605737))) (node (node (lf 1220629) (lf 106115557138605) (lf 131407546245323) (lf 3277151)) (node (lf 14966579351) (lf 6778626117) (lf 140203773485263) (lf 14966579351)) (node (lf 1044936279962468516) (lf 745555) (lf 139105067049149) (lf 1044936279962468516)) (node (lf 3691421747) (lf 17114587343) (lf 3211553) (lf 3691421747))) (node (node (lf 12282159251) (lf 69823350956063) (lf 68726792478797) (lf 3285391)) (node (lf 11208532131) (lf 12175256455500821782594) (lf 9445818464107210014928) (lf 11208532131)) (node (lf 7315234853) (lf 14161600663) (lf 141304358756543) (lf 7315234853)) (node (lf 101716973625493) (lf 7181459491) (lf 3309867) (lf 101716973625493))) (node (node (lf 1286173) (lf 1144019871287656622) (lf 130307900350669) (lf 3375485)) (node (lf 125906229436579) (lf 7315628109) (lf 1859795) (lf 125906229436579)) (node (lf 3154468903) (lf 9224371956382669815962) (lf 3162371) (lf 3154468903)) (node (lf 828762948696850582) (lf 13134568224772871192612) (lf 3440955) (lf 828762948696850582)))) (node (node (node (lf 1695903) (lf 4362575901) (lf 132506789388457) (lf 3178833)) (node (lf 6375612447) (lf 5570650179) (lf 69826438324303) (lf 1785946)) (node (lf 819750800968704162) (lf 14966972615) (lf 17114816731) (lf 819750800968704162)) (node (lf 11215908654132681343016) (lf 1576312102422429726) (lf 3244303) (lf 11215908654132681343016))) (node (node (lf 3557007381) (lf 139101174472861) (lf 8781713157805590528170) (lf 3309923)) (node (lf 4362346525) (lf 1630279) (lf 9372026984762365821102) (lf 4362346525)) (node (lf 7181017131) (lf 1728659) (lf 1139548160517701820) (lf 7181017131)) (node (lf 417811) (lf 14967087265) (lf 3227941) (lf 417811))) (node (node (lf 153933775552520) (lf 8523341871) (lf 62129722662957) (lf 3482023)) (node (lf 1351717) (lf 120410416439491) (lf 9445818464106941382832) (lf 1351717)) (node (lf 11611234469) (lf 52233044189259) (lf 1153061708313116862) (lf 11611234469)) (node (lf 846776247694688404) (lf 15369789635) (lf 3375413) (lf 846776247694688404))) (node (node (lf 6241394717) (lf 1581121) (lf 139104396091621) (lf 3473789)) (node (lf 125906229502117) (lf 14027432133) (lf 8523800631) (lf 125906229502117)) (node (lf 11879702695) (lf 6241869853) (lf 3227907) (lf 11879702695)) (node (lf 101717107974313) (lf 1062977070778040516) (lf 3375425) (lf 101717107974313))))) (node (node (node (node (lf 1597587) (lf 105565532881064) (lf 16040927399) (lf 3547567)) (node (lf 14832345243) (lf 106115691389089) (lf 139104127590605) (lf 3441023)) (node (lf 30239724216359) (lf 8707854109071898132676) (lf 1024123) (lf 30239724216359)) (node (lf 16040452267) (lf 14832853197) (lf 3482023) (lf 16040452267))) (node (node (lf 1812111379) (lf 8389107757) (lf 59930565173323) (lf 3424597)) (node (lf 10805829787) (lf 13624729795) (lf 16175194319) (lf 131957099724906)) (node (lf 1333091880732491784) (lf 7583965263) (lf 1711436586065690716) (lf 1333091880732491784)) (node (lf 106114751766697) (lf 2089183) (lf 3408153) (lf 106114751766697))) (node (node (lf 10470203538) (lf 1564735) (lf 62129722712165) (lf 3506533)) (node (lf 105563922088092) (lf 180325276237892) (lf 1657386792662171696) (lf 105563922088092)) (node (lf 128654538801323) (lf 186922480205844) (lf 14093884496544902529086) (lf 128654538801323)) (node (lf 12282388627) (lf 2105553) (lf 3408169) (lf 12282388627))) (node (node (lf 6107127827) (lf 106115691372703) (lf 110016382146554406048989228) (lf 3473779)) (node (lf 10773132750418941878306) (lf 1053955576194228418) (lf 974899) (lf 10773132750418941878306)) (node (lf 15906250925) (lf 104576584816600607743361050) (lf 17249067249) (lf 15906250925)) (node (lf 93696104730988573316399126) (lf 15772442819) (lf 3522869) (lf 93696104730988573316399126)))) (node (node (node (lf 147339658756124) (lf 11585104751533025017898) (lf 130857454813350) (lf 3424585)) (node (lf 12684861589) (lf 7121298999747529801888) (lf 9298240007367613317292) (lf 1474612)) (node (lf 100616656707747) (lf 6376005711) (lf 8255266907) (lf 100616656707747)) (node (lf 1450033) (lf 139103053766813) (lf 3178765) (lf 1450033))) (node (node (lf 12013707411) (lf 68723839311917) (lf 109412288176133265261609034) (lf 3359067)) (node (lf 10671579287) (lf 6778560579) (lf 17114718443) (lf 2064508)) (node (lf 128104984289445) (lf 16174948557) (lf 14020088513050138345532) (lf 128104984289445)) (node (lf 864788446912544936) (lf 14967070927) (lf 3277083) (lf 864788446912544936))) (node (node (lf 3691241495) (lf 8523358271) (lf 68726792478821) (lf 3441003)) (node (lf 6644080675) (lf 58829979623499) (lf 132507192074417) (lf 6644080675)) (node (lf 3288703013) (lf 1826967) (lf 115457101795695841518534718) (lf 3288703013)) (node (lf 1387141674136125460) (lf 6778806339) (lf 3522857) (lf 1387141674136125460))) (node (node (lf 120407194820755) (lf 140200551833775) (lf 132507057873101) (lf 3449251)) (node (lf 125905424130211) (lf 5167996997) (lf 2056419) (lf 125905424130211)) (node (lf 1433647) (lf 9224371956933029675162) (lf 141304224686273) (lf 1433647)) (node (lf 105015642742935) (lf 1603340847750594628) (lf 3522871) (lf 105015642742935)))) (node (node (node (lf 13691617436) (lf 1548349) (lf 16175145189) (lf 3162443)) (node (lf 1302559) (lf 9445602264933327044768) (lf 62129856929839) (lf 138550679928886)) (node (lf 11745419427) (lf 16040730831) (lf 16980599019) (lf 11745419427)) (node (lf 62125695672361) (lf 1826911) (lf 3326221) (lf 62125695672361))) (node (node (lf 172051) (lf 106115557138589) (lf 131407546245291) (lf 3318163)) (node (lf 14966841503) (lf 125907840311491) (lf 140203773485231) (lf 14966841503)) (node (lf 1044936280432255142) (lf 680003) (lf 1153060609606910172) (lf 1044936280432255142)) (node (lf 434227) (lf 17114587295) (lf 3244321) (lf 434227))) (node (node (lf 12282224791) (lf 4228309039) (lf 68726792478765) (lf 3375473)) (node (lf 11476967587) (lf 12175328513094859710530) (lf 9445818464107210014896) (lf 11476967587)) (node (lf 7315365933) (lf 14966907031) (lf 1153061709118554334) (lf 7315365933)) (node (lf 846777897163571364) (lf 13060772240729089523746) (lf 3440941) (lf 846777897163571364))) (node (node (lf 4093878299) (lf 1144019871287656606) (lf 130307900350637) (lf 3391869)) (node (lf 99517413531813) (lf 13758980293) (lf 1859763) (lf 99517413531813)) (node (lf 4228243495) (lf 1810525) (lf 3187075) (lf 4228243495)) (node (lf 855785096552431766) (lf 1603340847750348836) (lf 3506491) (lf 855785096552431766)))) (node (node (node (lf 1695919) (lf 8389140541) (lf 131957033566376) (lf 3211601)) (node (lf 4228112411) (lf 13356277955) (lf 69826438324271) (lf 138553095848026)) (node (lf 1384489) (lf 16040714439) (lf 16846250203) (lf 1384489)) (node (lf 132503030849709) (lf 1827035) (lf 3260687) (lf 132503030849709))) (node (node (lf 237589) (lf 139100905971885) (lf 9224444023324234301610) (lf 3375461)) (node (lf 1297071879269629980) (lf 179225630400578) (lf 1974385) (lf 1297071879269629980)) (node (lf 7181033515) (lf 14698569923) (lf 1153060608667254972) (lf 7181033515)) (node (lf 12282405043) (lf 1810641) (lf 3162407) (lf 12282405043))) (node (node (lf 153933775536136) (lf 8523341855) (lf 68727060930637) (lf 3539313)) (node (lf 29139809902627) (lf 129206509461699) (lf 9445818463007429755056) (lf 29139809902627)) (node (lf 12684992683) (lf 52233044189211) (lf 1148555359906676926) (lf 12684992683)) (node (lf 846777897163456660) (lf 15369789603) (lf 3391797) (lf 846777897163456660))) (node (node (lf 6241361941) (lf 1441187619047702576) (lf 132507057823949) (lf 3539325)) (node (lf 810742502202319010) (lf 15906513101) (lf 2056315) (lf 810742502202319010)) (node (lf 12819243183) (lf 68725718605901) (lf 3293443) (lf 12819243183)) (node (lf 106115288719529) (lf 1062977070778040484) (lf 3408193) (lf 106115288719529))))) (node (node (node (node (lf 1597603) (lf 4228358187) (lf 15637995687) (lf 3211591)) (node (lf 10805813397) (lf 141300197744801) (lf 139104127590573) (lf 3473791)) (node (lf 1324083581899038754) (lf 1695823) (lf 8523833451) (lf 1324083581899038754)) (node (lf 12819226791) (lf 16980353243) (lf 3514795) (lf 12819226791))) (node (node (lf 3422724115) (lf 8389107741) (lf 59930565173291) (lf 3473749)) (node (lf 10805829783) (lf 8338874188302428700867) (lf 16175194287) (lf 1917034)) (node (lf 97318121824421) (lf 7583965261) (lf 1711436586065690684) (lf 97318121824421)) (node (lf 132503030833321) (lf 1826975) (lf 3424537) (lf 132503030833321))) (node (node (lf 1237015) (lf 4362592311) (lf 68727060930667) (lf 3539301)) (node (lf 1335331) (lf 180324605132808) (lf 141303419363565) (lf 1335331)) (node (lf 1417261) (lf 1531274456344330260) (lf 14093884496544902398014) (lf 1417261)) (node (lf 819754100241744018) (lf 1153043565163184288) (lf 3424553) (lf 819754100241744018))) (node (node (lf 10404368998033204142098) (lf 140200686117047) (lf 110016824881924623227781164) (lf 3506547)) (node (lf 10773348923201055662114) (lf 1053962173398221003) (lf 811091) (lf 10773348923201055662114)) (node (lf 12684992677) (lf 104576584825607806998102042) (lf 141304358904001) (lf 12684992677)) (node (lf 105015777091735) (lf 1876069) (lf 3359031) (lf 105015777091735)))) (node (node (node (lf 1417373) (lf 11585104751533025017882) (lf 127558517047462) (lf 3457353)) (node (lf 14832345237) (lf 9445602264933595545776) (lf 1957999) (lf 105565330604086)) (node (lf 11342766243) (lf 7449747535) (lf 1007723) (lf 11342766243)) (node (lf 62125695688745) (lf 16980353229) (lf 3195149) (lf 62125695688745))) (node (node (lf 10403111059) (lf 68723570810925) (lf 109412288176133265261609002) (lf 3440987)) (node (lf 12819095707) (lf 630853) (lf 16040943823) (lf 2080894)) (node (lf 828759099802173604) (lf 131955422773452) (lf 139105067180253) (lf 828759099802173604)) (node (lf 1080961229026328744) (lf 17114587355) (lf 3522847) (lf 1080961229026328744))) (node (node (lf 30238650327059) (lf 69823350956087) (lf 59930565189709) (lf 3457387)) (node (lf 2886000675) (lf 58829979639883) (lf 132507057660081) (lf 2886000675)) (node (lf 7315267629) (lf 1630359) (lf 141304358985967) (lf 7315267629)) (node (lf 1387137825643986964) (lf 6778806307) (lf 3162411) (lf 1387137825643986964))) (node (node (lf 86871888846994) (lf 140200551833759) (lf 132507057873069) (lf 3187075)) (node (lf 99517413499043) (lf 6241755211) (lf 2056403) (lf 99517413499043)) (node (lf 3288719399) (lf 9224371956933029609626) (lf 17249050817) (lf 3288719399)) (node (lf 855785096552530086) (lf 1603340847750594596) (lf 3359035) (lf 855785096552530086)))) (node (node (node (lf 148439304618014) (lf 4362575925) (lf 15638241449) (lf 3195211)) (node (lf 2214846487) (lf 9445602263833815416992) (lf 69826572574799) (lf 1572928)) (node (lf 12282290339) (lf 13893198023) (lf 16980599003) (lf 12282290339)) (node (lf 62126769446957) (lf 69825364451407) (lf 3162383) (lf 62126769446957))) (node (node (lf 1946329107) (lf 139101174472885) (lf 9224444023324234498250) (lf 3342687)) (node (lf 8191210140627843104918) (lf 13691822274) (lf 17114718415) (lf 8191210140627843104918)) (node (lf 1044936280432255140) (lf 1794259) (lf 1153060609606910140) (lf 1044936280432255140)) (node (lf 450611) (lf 14967087313) (lf 3277089) (lf 450611))) (node (node (lf 100066162565266) (lf 4228309023) (lf 68727060930661) (lf 3408241)) (node (lf 11476983971) (lf 113813212455107) (lf 8892402629997261095088) (lf 11476983971)) (node (lf 90673421238059478307651620) (lf 122059885166742) (lf 1153061709118554302) (lf 90673421238059478307651620)) (node (lf 846777897163571348) (lf 1876195) (lf 3522861) (lf 846777897163571348))) (node (node (lf 6241361947) (lf 1144019871287591070) (lf 139104127639757) (lf 3416479)) (node (lf 125905692598437) (lf 14832738507) (lf 1728691) (lf 125905692598437)) (node (lf 7449468967) (lf 6241869901) (lf 3195139) (lf 7449468967)) (node (lf 855784546461073558) (lf 130307766132901) (lf 3522875) (lf 855784546461073558)))) (node (node (node (lf 13825851550) (lf 4094074925) (lf 1925227) (lf 3342673)) (node (lf 6375596059) (lf 13624713411) (lf 16175194347) (lf 128658162139236)) (node (lf 26940786663461) (lf 16040845519) (lf 1144052860663447770) (lf 26940786663461)) (node (lf 106114751783081) (lf 17114587355) (lf 3293455) (lf 106114751783081))) (node (node (lf 434197) (lf 139100905971869) (lf 9224435015574619766954) (lf 3391845)) (node (lf 10805829789) (lf 13893165251) (lf 62129856946225) (lf 10805829789)) (node (lf 7181000739) (lf 14698569875) (lf 2089087) (lf 7181000739)) (node (lf 12148170915) (lf 2105565) (lf 3227943) (lf 12148170915))) (node (node (lf 1269787) (lf 69823216672815) (lf 68727060930605) (lf 3359091)) (node (lf 29140078370853) (lf 129207314800843) (lf 1007735) (lf 29140078370853)) (node (lf 15906218155) (lf 52232909840411) (lf 141304359002353) (lf 15906218155)) (node (lf 1499191) (lf 1925347) (lf 3424565) (lf 1499191))) (node (node (lf 10805813403) (lf 1441187619047702560) (lf 132507057823917) (lf 3359103)) (node (lf 1026915284316102818) (lf 14832738501) (lf 8523849851) (lf 1026915284316102818)) (node (lf 16040468655) (lf 68725718605853) (lf 3350935) (lf 16040468655)) (node (lf 106115288703145) (lf 1044961022799544484) (lf 3440961) (lf 106115288703145))))))
set_option maxRecDepth 524288 in
private def p2476951 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x35431c465f81c61b82329c1d903ae059c07f463b848e09f20afc43702be110231cc15b01f918d61f0874a8c6315bc3a845f98a2e1d1a006c5f90019005e31a8016800318d400045938ca6164a2bec6530af915ee335857a8b7719ac2dd46178ce2185a2e8c6710ba1173e33785ce8b7b19bc2de45af8cda16ba316c6770cc117c633b85f08b3f1a042cf46058d0218b20abc60502ad028e30280a28bef18142fb45ab8c0a16aa2ebc6390c6113ae33484ea8bab199c27545af8cc613aa2cfc65f09d5167633284ea87ab18ec1ea41578bae055a2cac5d502ad028e2d780a2802f167c00b45938b3a005a006c595001916462c8800c8afb164c00640018afa00022bdc57b00011d8e28787628dbb0f2c36e471b8a0e1c6a3a3c56d0e8d1d7e285875e8f77070c3dd47d18a321e7a39ec5670e791d5e1f187568d87142c36147cf8a321b323e6c4ff0d811ece17a87b28f970b0c209465b89aa0c5426e464f8cb6193a2efc66d0bbd192e33b864a8e070cb41e3446f8a6e1c0c29c446d88da11bc00a432185860c822cbc597002d1f261d285588a0314043e3c4470a4d176606182928af313fc29345778aee00020cdc19b001a15e42ec467f8cfe131216ec2dd054d1f1626285270f871bf432b471f88fe1c7a3e0c51d08711efe08981ee8f7b06dc12c820e8d1f1b0c2a2824d0d1d1eee08b81f684eb0044007848884e709d400c82728f231e44361477787c61dda3dcc38f072200523dbc011002609023dac1d903aa023402246618cc213aa305c60b058d12a628983b309511b7615886dd07da1b3c33241c7800a001c0e345978cde165a3d9c29f05c91ec60da81ca8f5f13fc29247ad88ae0ac429287110681189633686248c8319b432045a78cda169a3d5c25903c51836336860c8bdb18142f647a9808e0d5a3d3c5070a891e9628585448f470f5c3d0c1bd09f11e7e25685548f3b157c25186ee838f071c27c479b821e1032377c5130aa9196632d86588c5318a437781cc8f3309342a24775888a1dd23cbc41707f5166e2cd80168f2b10541fd47298a02111c29246758e5219d23c9c5050a511da628287688b9314142e44791898619fe33f86810ca91e3e39585288f1b06cc0e5478b87ae13e23bdc5070ef51e2601f81ce8bd719b42f5478781c6072c37683f08f0b0f7c21b478380660d1a3c0c24d0a8d1dfe0cc84c48efb0ac41a0477b8922150a38dc3cb088a124438d83ee8ef3045c2094777822e103a2c5c67f0b1618f41f7477587960fba3b9c5130abe14da3b8c5130abe14d2301c5130a6915d62ba82b10c8516262c486028d731ae4320476f85820a9a2f3c5e70d02168a2c1c1e10bd6160c34285448aef19c42bb45998b32005a01dc03b03991db60da821703951dae22285748b1b16340064769844614a23aac1130ea915d615883ec8ae715d42b94767845614a23b2c03f03991aee1f686bb0c811d8e09d813f06c60d843b0c06100ca0b4416686c68ebf09342a446158cde18523aec3cb093e1a9a38bc32d0e2d04d608981348deb08ec37a475b85fa0bec1fd4759866e0e4a3abc4a7022a10323aac1fd03dd1d463a88753871e121429a47518dfe14d429b83910de91cde16187368e9f0bfc15b474b86720b043a5840b06ae129c252874d80aa007a3a5c0070582102c20784a702351b2e3a18485090e1b2a3a4c3d707fd1d1e3a1848309021b2e36580150e8b08ec29c47438a6a14dc11c86ca8e83002c02e473f814e02c414946cb871a1b2a39ec2690956156a39dc23703ad1ce620c84dc8e07022c18187028c1f196c3074737894a102a39ac44307f51cce08b81f28e63059c00a472f87be102a396c5250e571bac33947298cee1712187c4fb049e151a186c30d061d1bde0ff86f68b4309642a3457f802e15fc2d047278446083a38dc71b0a851c960df83e309f11c8e0cc81248e430b2c1b2471f88fa005238ec2370a7117362c485cc8b8f19b42e3471b8dd618f238cc64307e11c5e23e84dc8e2b120438147138d72177a388c6b90c491c3e089840c8e1b0ecc385c4b70aa91bce08986f28e1317742d24707830e007a382c5dd0bf90c3e18785428bbb19dc2ee463f8cee18fa381c483002916a631c85a88e03151c18885448b93087429445858b0a172237fc487002907d60fe81f48dfb19dc33a46d38da619fa37dc1bd03f207c237cc1b703c11bde0d582968bcb16242f246f584720052379c1bd03f607ca2c3c5870c51190e1a286430cb6189a378c6290ddf18e42f1460b8c16188e33b86228ddb1b3c2f046eb8d0219fa374c3af06ad16fe33585be8dcf08342f7c58b0bdd18462c386108dcb11c428a85368c1319ac30446e3846e14da370c1b50446072a36fc2ff00290fc615883f08dbb143419984ea8da30bdc36846db87fe0ff4180847f00291b661ff83fd06020ada36ac31d0da91b5e1e58445085d192634086488dab062c00f46d38d02170a368c2f90a6912a6254855f0aa91afe35f80008d9f161432146cd87be13e22c0c5810c460d0a365c38b002916662cc858f801a15e62bc858e8d9315d401c85738ae60002363c001001a15cc337858c8d8b1a042f3447988f211dc00a46c389f609642a246c18456149a35fc0170aee19c42cc46bd8b32005a35dc5250d73160c33c46b785460a7c21b46b5821e103a359c113081d) (q (ReplayFast.packedGroup 6 0xfc2414c32b09a51f461d285650fa1209e289855f0ab1208e08981f28133026404d8546865307b41ab41758dfa17f20b7c17502dd034606880c9039505be0b7827c86170b1c1858328901f0aac363450386f2140c294422986660de41a1414d8452072c0a6827c900708ac13e47f989221e9a3fac5470e0215fa3f3c8170a4d126e24d859684c313ec13081e30142151a117c22f10451f7e27d8261009a078a3eec3810a49175619985d48fb713bc2aa45d5807e17523ebc23703b51f560bf81ae85030ccc1a14079850201e413e47998ac21bba187c50b061d1dd628585468ed315bc29c4747874a155238dc24f03c11806285879887d31bf429286230c5a0fa41a042078c2218020e7c0e305620fc40e784e7040d16b62d681ce8e13066431d46ff815e09c2373c47508e6005236fc23d047e005236bc5370a6a08f411f86de8d9714dc29a83fd01221cc22f6c5ed09d518a631483448d0303e41fe465f85620ccc0bbc17707d918ce1ef87da8bab088c1bc85d1839a1bc41a145b1876612dc2ae4593815a015a2c2c2b708050df624f840c86bb0a7415b40dd83521362033c0670d1501de06581490281019e06e80770d56019c1be8223036a12fc1ae406786fa088c0da80670bb61d921bec223036a0df425fc67906ff177c3b2437d849a0974111850b036a1da4293882508ba0e0c2be85b7017a00fc3b287090e810d761cc83970446142c0da8769104a0d741be837f041e163c2fb86bd0d12096a033c2230a1606d42f786eb041e096c380809f00cd01de06e86ab00ee088c0da876486c319cc3028360873717dc33e40778446142c0da85db0bca17bc375867d0a8e150c3bd87690a4e209424784970d4e110c22e865f07b21d1c1bf80770fea1a6a1c6c5870ba906460c8827c86270c4c1974367872214e2108c0e30ee9081e378834481bb037434541218d020e4436540df874e0e8c00f40dd81ba0e6c35586ad0a1606d431980df0d46107407181210d4e12441e583f10f0e18f432486eb0dae081c2a24121856206d4285838d0d360e641998121072e0d9c2f085db0d9e17bc375859f0b261f7c12d8545079e116c35e87470ba2088403086e704210d9e07181b50f110486071850b091e0c4424c83df081a040435e83670bc21b3c2c287df097e04821b3c0e3036a1f5401d81cf0b1e00e42c9863702ef1b3c2ce40df8a1606d411d83670d4e1a6c248839707320ccc0bb86850d061a1c34485df066a16bc2f8865901be00ec1e988030e8e163c2c8857b0d7a019409e821282ef0ccc1cc8397092209ec12d85970b6200fc0bb85e30b0e16a41a1874106f602f20bbc6bd0faa00ec40981770fce200a334c03f0e81096e285825b0932151231cc4850dfd18ce3eb86a301c61c6c3eb86a301c61a9c15886390d0a19042ef85930c660fc231cc50b036a150c334848f0c72002c01f82bb039e0b1c30885e28faf09ec11d86a70ef6124434286870b4e177c32c88030076002c01f88130e8201642d98751812e02f2319c3cd079e18ca365c6810d6e1b2611c87b88d6f14543ee43678a2e1b2a10fc36706c2019403083770d8d037e10f80df032a04ec22581568c6706d43ea803b039e1b242c64593856611643ef423b8a2a1b9411d86308737209c06ec0dd0d6d05de2c986bd0c660e6c199858f055e0ddc1a040dd8d56142c0da8697049a085c0cc800b0fae17fc2fe85fb0b8e177c2f886eb024a048c3ea820f041a1c042a280dd02ee027c3fc46b78d561d4434b463987be1454209840b0232045c20e8471087218e40a1840100261adc15b47518a16093440787510a8d209e2b786ac8faf1a5c10b87d6904b0894411c45f0a4d20860b881770245207e0dd820e903b0ccc1a0481b87ae10023fec5150ff91fe635e84910ff11c4e389876890331da440bc713039920562ef81cc902700ec3ea858e90230934407c2170e95203618b82e4901711a41fd4809880218e421f4807882a0f5c23d83fc900b1a9c1e586a290070c9c22484c28f531ea40f1480180160b1a3ffc11908251ff6238853a8ff70bcc2c747f98ba205023fbc3df08e210023fac2110fe704e43e047f184ba096c35e47ab836e1eaa373c427028116b62f185a900b1019e0da82230b26165c2d680670ed2149c1c083830b1a1f540a586e70bb5019e0da86790ce6177c2f7820f036a00ec0e6803900cd1fbe01e805c8c6f0f3c1e685768aff15fc31b839a8fdb0b0436c474381ae050a1c6c38d08f21d0a3f5c2c3003d1fa602f836c8e87145c3a1474585620fd21c6c517071a1d1219ac33507a216ba3f3c6590c4d00ee0da8221007502ae05582928fcb0f6423a84008593002c16447e387ae10541fe47e18582104a3efc0e307e91f7623c85368fb7127c20547d989221b0a3eac1b50fa91f5e345874b0d551f5610f80df039504260928123019204223e9c345039e0aa406d87488ea31624344474b833209f23a3c25d04b61662352c0650d8d1a860da862c8d3f18143248763085d1a0628a85350a7208ec23c46778b4218b4341467187660ed400f466f848e087413e466d80160492335c1850312036208ac115082519a634985a10d5d199e23684368ccb0f2c1f646618cc21a9422686a08b4313ec2d0466387c2102a330c44708ae1a7a32fc68b0d1a1a8c111850508ae197c38985268c73) (ReplayFast.packedGroup 6 0x82634182090f8d24b646081f082e7004c0b9492b8c9e1a1a3e2c38307021632050c21d0f89016e050805a813702f402e405b8136016a48ec91d0d5d1cb639685448f8f1bf43e3492991860f6a493c2db003d0f6e1ed83dd0011249634b822b0d19248e1e1829292430c7c25d491f835607f4146491d8d26093c34b491b823207ba48cc337073a0da248bc447098916ee0ae80d881cb16ec0724915836e1a4a489c437030a10fa085c10b01b124460368008906f071441b436f894e068c1b7490f8162007a47dc1fb11f518c60a6863091df06f4477490d816202bc00481c5006123160c588c4921707e40eb48f7835223da484c2ff0571047e068811e920f23d4357490585ea0a7c15b40678d5e019c34649038d4e111c3554901829a076a163c1bd10be07ca103c207058d23fe0da8217041d23f600e827091f706f40ec48f9837a1cea47bc56d09b11aa6285850f0d511986330852684870044009824291eb13ec34948f38316060c21c436f8ae213621b5c36b09de0dba478c26f04da007a393c1b50e4d23be0a6889383f2075221ec2fb056d10ee27d889284af10f4276843a84ab095412b86bc8c6303e40ff81dc86cf15bc1b3863091db08f4241853691bf12b446f48eb89f223a60df81c10011233e1eb810f119d239e1eb840b0826105c08d48e581a60ff2471c0ed0db1238607a81dc91bf14642ae48d7882610441eb841c91ab0f5c20b840c8d4b0184352479d8006015a0c3c18702351df6271877c87670e943ce43558ab623640fb81490f6904561da83b311be046408a84f50386235208ac11903ee235c1aa811491bf071400f811911510e6e1cd820e906f070c00447998a2612ac41b43a987521e6246ec35503ed236e160800891b301540e548d791a622a40e5827f11ab1f8400448d384de20aa468c11901bd1ace1eb86b2919f105c20748cd81be0d5a465c26504c61faa463c11303fa106446347518ea20162464c05304fd231e3e18754918b05f426c47ef87f2217a05dc0bb0fdd230e029833b06ad23061328263003d20fe25884af003d16ee2dd859082930ed402a826f00321eec204814906ae0cec00447fb8946159c2ad47e9837a07ec3df47c583321f123edc11707c6007c25b87ca8f9b022406247678fb61d9a3dac1190ecf1fac1ab45b98b92083c1ba87e88937023c022427f87c60f8400440ff8f6a011400780fe846b05840d74233823209b40f741cb896e12e400f417381f6023420041498ce20ce41ab40e7819205cc0a480e682df05ec0d7414f893a126a0a6c2350466005208fc22b02de09f40e5814d023e039e08385b901cd01ee11584ff0bfe19e4342880304fe1f343b3814f107e01ec3fd470584fa1c140e548bf8a2622f62b087c8828b05740a248bb84da046445384f103dd22e629c853509021b7a104c6850d06192c2d78209085d22de11e81da916b0b342cc485d82aa21720dcc1b902061c6a459c0f90d020ffc458c301011922260b5816903b920ce0ba8862898f131c41947c383e6103c444840c89871f0c26148af8312046a0a1c43f086e06140a148ad8306050a455c84d0a690b8e18b82a505c522a602981f68cd703b433548a789721572452c32f078d00be056802e9147105420648a186f21eba44fc57110b516e62de85b881d316ec074489d87760a4a44dc1a9052d226605a83c6912f135426981a9065a1ee437a853c80a3014400448958d061b0a449c259036e07920acc1590359182e005860a9123138426f86ba8e5718043958862911f0464206488d84b218b631686830a991e06431872b0f01222e17b82e480df0dcc1b4808500dd00be017806e911302c436a48598312007a10fc511043d019e29f8066843f0ccc10f40678392019a2eac1b50ba91a3e285868e90930f2c42c47818a161e0238dc4fb0e35209628288248ed70f2c3b547bd894e212208ac3e30229168628585a08e87142c3de415b83021d0a06ac0d502b5164e0178592816702cc0fb488782261a2a442c0fd0801220e2d5862a910307e413381ee90ff096437c487d800603cc3da487b85420ada43cc41b0d011f9e28282230fcd1c2610e870890ef03e40ff81d48dd30cdc3744875821a07ba439c5130ac61c72438c04d00b51e3e3c7854490df034c07f486d88b61632435c46b0a6921a6001806e855f0e04157834090cf0de42e4486581e6076a391c00b0e451cd634286830c4a1bf41a0852505521cd2388c7110451218e282821d0a4d218627b833b008a076a359c4170d6504ae209840b0256107242fc1d900521ed242ec14f04f91aee22b86ba90b706ac26a48398a3220e242cc4450859215e047874f10ab0014022408d83b20754046816b0029214e292852908ba089c2c6485187ba1002427c30301220052426c51508f208fc29c484b827a10c2424c419108f044420648458ac6144c421c4b9108309a42ab469f8a1a1a7a41fc5450e0202640b886bc88cb0034328846483c306cc0f0415b82b6050a142c237050a022c0438539107b13c40eb483b87be12b420946038ac2180a090c56f0241190e01f86428e271c4c3704839895a155a41bc55f0aad20d630e830b80160c2c164483389920f1a360c5050d8120c620c870e905f15b429b46438562190c0e740a380c6092c051482d877e0db2415c05503ed073e07181cf09d2))) (q (q (ReplayFast.packedGroup 6 0x1bda014c56f046e07fc0e0833b0e760754021802902d211e438a801505fa0c0c439871d09da032c055801d0032067c4b0828e815704b418d8921003e103409380aa825b0d5c36a87ea8197145c48380f9046e07fc08e812d051e09140e486a30d261a9c34d83cb036e032a19ec33f067a0022016c275005a122236ac56f0182226414846cb89221aaa253c8c10fd10a8e08984190545073e01f80e303661e2437681ce86fb129c252801e85470f7c1be41438546001c0098301028515662b283a50ab503162788087018911d623d88788237034c08d40cb89e213f419986dd0e320ac42ce85af089e114410a838d0d9e17cc106837b07e2032c07244739186070c08986b30daa02c40f982c1106d110628c806d088210e421b88ad00260b8a220c51900da11cc23a82e3115a11020bcc54302f2151a2a5c3d908e2145429a83fb05fe1b2a2a4c5150a720e4435b431f91fa155c18f855889bf152c26f854889730e9425c47718a260d9a385c5610c060e7c29b46ff88e20f644044243849e06cc12146e988f61dc217dc2fb05fe0f1a373c1bd116519be01e83428cd720cc33741c5915e103a0e1c6b30582044c20b83d7063a230c0e2800903861eec335874c8ca708dc23d882e8b7314643c2452b827a083210cc21b043103fe329802901fd149e196817e8a370874295405d9106017222cc45910d912d607d8014848708ac12144b3854a0b964ac82e4834b069400a4447829a238400a43b189e213b43df81130f850e7e1c786de862f17ac03d40cd8fce1a32056c3d90dce100407d80f302860bdc00a406d873e146c03680ad09660b7c1d88554815b01b41cf851b0f3e01b41cf80ad019a15a4036839f0a36237c37f83371059033634985610ad21a5c35685650d5601b40db8247096a0c5c2fe87090d160e7c28d855d00321c1c0b6821d0a0a107c1ef88d511e61a8c45184430736149c19b805f0cf219cc1b686410c4a17bc1ba83f507da083406684e7079a01dc1a385d3004a00021d8c51b12310c5e28285b909e61fca056c8df04da259a037c4170d0101b603683b100da15a4037406d8e160e7c28d801f00da0c5c3e4406d8e16007c353839f0aca15a42b086ab0d2e1ab4223896d062e017c056806d0dd2236c1cd87bb0d2516e61cf851b0b7125be213820c8fbb11743ee470b873e146c38584b989721552385c39f0a3615942b485610d4e1ab43558697088e25b402f839b0e161a4a4b6c337073e146c416496b87ae23aa4b4c4ab126d234e2ef878c82930524469447f88fe135a037c01b066e01ba429c3d7082a102a18bc3370a3602c405783170dd11f1641287c510a5035e06b811a92cf237c493c26f003d131625185670aa9065e0cb844b0989230e08988d491470ac4351470b89721c2a2dcc6fd0be208742dc488b87ae228a428c6db01ee005210cc2190b1d0c5e1b98317054a222a423c0f310a11f9607d87e4875f069c07a813680df0ebc28d801d0586211c461806e9113164c1ab444d8d4e1a8c22686ac8223044446a4847896e2222037c06f124e258c0044705842e06d4382470b84da15721d8c51b07621c2a258c4b1108d03fe07f86528eaf1d5c00f431b86360c7c205496583020614206496386320c5c3bc496190b21c1c36a840c92bf062c25d492b8a0e24aa4aec4910a0e11141e5892b885a24ac3d3495b881e102c0c484ba90b3103c42c840a92b30c6418b840a863b103418e840e8f1f13fc3c749578bb61e32396c4ff0e5925560d98764891b0044007848c82ff1374269817f0359222e1b9888b06d9254e07b83fc902f0c0415c4529902e14a2245c011001e122a497c00f01f61b6a405c5050a161ac233bc50b036e19da21dc3d91015033e067843a894315c40d184690942135247bc64f0b3923b62c685730072073245cc24b11fd22ae02083428413111c1044853904a214a08ac26d022922a628a88aa838b071445443b58aaa0ed447b47538ad623b43dc88b886cf15bc1b387530de923de3838413003e060c22088f305f20b8a104c50f0411214e28288528143141405047918a161e4208ac4b90229225e2b888968fcf06d43f341a5834a24ba435c48311ed1c9e28287268f571454435477987c61de2335c3dd0cd50a1e27d87aa850b0a1c142495182321faa498c56d1261250e1ee894291f307e447c423b8ade08ea427c16b109d244e1ec847107f6244c1fe494f85fe0fea40ac24d102925360b084dc927f03cc36c4913920a244c06a843e911323f42ae4815843a06d401f8243902a01ea0ecc02b03ae0764121893e805700ac0408044871b0e341a0402d82d222240ea802d0089252e181848c90fb06fc43e44c38986149238cc2b103ae075401980db0e31015e0028056929305840b3829292330efc48c494784d22516135801e873706dc282821d10c6091c1cd4943890e03c4200494186320b9247ec01b11f924fe0b3893d8106005249dc31d06320a9c004493983fe03ac0ee47f3843a141437e85f110c6083422187f29267143c499493784da155a49ac0c3078d1a8628586a0810f021c04481d6815702d40554933836a167a498c483047214f2001c003008924be0ff80f5025d21d60e188748f8f06ac0ff8571029a0a3a112c463044a15e2159c6df0a7508b6231822d0af10296159846107d901fe052807f0189) (ReplayFast.packedGroup 6 0xd5a22cc4ad0f9e237c38e8274859b0964396423389ce1e1a105c1e30bce01620ddc50b085a10bc16782d1059a04f409f813b0376167c310820b0b1e0dec337420b8a161fc435e83990c5906ee28581bb041615dc2a683990d7906de16882cd02761b1a082c6210bb61f4a05cc3330f9500d601a857281470ccc00583db09f606dc082823308b20e6412980b9009a028c344423389f60e5c24b8325046605e41f58790820b1264082835088b30ccc35e85970b361164304865f079a18dc15e8035030111f6006861e8303182c1a240d78302035a0dfc1bf10c90b7623e894e811f00540a6808f1079041e0008106857f0afc16e4563846e00a429d410b8932042a0f0c4fb03c104b62898563108a04b21cfc8a9073e1ada365c41504ad1a7637a86d68d33120429e42af855e04222fcc13d02761a622dfc0eb11f5160611b876883cb011c0f2447f801e11fc0b086da8a97128c44544b5896a23ba292c6a50425141639b837d111e007a08ac1150ce113fe36586a686c71154229858c855f16fc2cd42978d0a168204ec379066613fc22b82af0a4a19cc37586050ef602741b14165852e059419f450383561064281433b8a0a144434e42f7893e11ac28a85810d160bdc2b686e30d1a17e434d83330c850bde28a846b0ada1b8c35185350dca152c37a841b05ee0cea3e0c25906a11cee27988e504e911ce0fe84728d9b07ec23946b9890a1bb2319c1bd046e224a30bc1bd11010b8e4a480fc84af11a421d83df093e1f0412b82f505c618ca0aec15d0f7117d60de890a8bbb088c0da85dd0ec9155e1be84da8a8f14642b484ad0a8e155a2aac3ab0ce9151e13485548a870c6c39d42ed8832216a16ac1bd0d9905e62fa8600814b118435c80a4813b115c3d786730dd619e431285430a8e05e424b809d0d7a185c3ed82ed055a0b523edc6bb068e009431b47cb807e15d20e5c70902ea072a35cc6b90f5d1f2611189548f7f0ac43324043808600c23dac507092221220acc96502b2135a3cfc3a511491e66009848511091d6e0c5890e8e67115c431428d8a260ea41468937003d09be136826f096e007a197c75b065d04a61bc81288cff148422645558ce215521d5c3ab0cfd1bbe3bc800903da0f8420944118ef21aa40048411023208d235ac4f110550176005805c8ceb15c41be88290ce919fe13587fa8cef15c41d183a70ceb0df400f81a309a9170627986b504e916e60de892c82f715c40a68291051e030c0d480148237222c0bd811a8b071f0c0f745818832227a129c39904a6151a069c0d301f914ae1a2888300b1146e18881710b2d116e22d80e10e89140e38b847b0dea1f8c29e80f70f7112a628984a884a312641288544820f17040834255836e15ec2bb859b04aa14aa02ec05d06850f6e01e8580848713ec121435189f6160a11ac275119908ce27d867683af001c37741cb8a0a146a038c1bf0469014e25685b88013014c004402180420022002c00500e1021e0de8087046619c2043c1bd010e072c0f880551176007a0e5c26f0e0d021e00d887d037a0d44036873300a6217c00483db01b603e415f87a10a26072c42980870cfe00cc0eb82150d361a2c34b86ab0d5a140c33a87228cff1a5c356821d0cfd1cce00d83510f6919fe34d86ad0e22140a1a8c4f70e6601541a884ef0cfe072c2ae467f84ea09b43ed423581e603620c7c297046a0a42085c25b031e19fa035c06b001103b6076810a8f2b233c4734785846e00a429b423582fa08d218bc3d7082e00a434041e1862e07823a4c1b301c6167c4ab47338e6609d2045c8cb04ca103c04581ed0f691cee05a8960838313d40df81c08d530b043314189831201b4354458181760dec2c085a48e270de4389471d91e20b0c3bc46ef87ba238a0e0c1bd0382236c0e24699859e22d2254c4a905ae25a449340318062002216bc7990ce2209a146c557016a1bba0c4c50f0a221a620bdc18902f613520b9c843025b1c344a287c8810f015402981bd03da046408b8951003e09d4004812d0816214c3f78173054e05bc16b814d002a021c146412d84ea002400f837d080a24ec09682b5046a03ec0a6801501860a32133c2670e3a19c43fd471d874a1cf237fc5130ea51be63dc8239113507160e2840a8673084c19c83648ddb08dc36bc56f0a791b56160896a8da7001c1ee893e8c070ad400a45f58da61c8a2f6c5151225175e0b081ac89370f5c3ca4489891208f411f863907951226289856106c1111e2b587b902fe14f419686de87971ee430140ad8a2a11c445486e50dae024405643618a6e14e424387b88087010c004433f85220a5c0be81ae86770bfc37f43398bae17d2181c11308321efc41188c90f850bf613a878a814f02a405381f6855f0d842924283836e17b437c427f895e1f2a13ac33b067200220cfc01b003a09da0b4c711114104b61eb874911620ff2094c33304520d04157803d006a203a065c571126902ae14187cc81170c6c42c4045881604a4209402d881a0c7425d402983fe00a40de81130de61fa447c88cb094e014c239827f008a104c25788c704e900a62b7823703fe00a40458419082e152401682750606011441e871c811715bc11b81ff01560c0c24d81dd03ae24e422384f511b6022c2078127052d02ae11b81ff109a1c7427684f1107a22cc0228275010e)) (q (ReplayFast.packedGroup 6 0x1e4221832912061ab41b384ed09e200e437687b9071e03ec4808857080100e634980790652240c35687710d5e09641b385170666241c2b786a70d561124225891503121a3401d85db007100ee2f7893307a20f4c213852480730964224844b088600ec22c8039042a14f41ba80e70d0a1f62073c333066a16bc1e98427084a1a9419c40398666073401c80d1066a149c2d740d18be61a140ec4079922a062434986a708861a5c12380790d1a085c073832912061aac356844b0892049c08d86af09fe1fe41a886850bbe0cd401d80d111d9049e483811b8a2615841e583d706c2004c0b3881b038e0ada073c0790d1a1a4c34b82470886039c22686ad07ce17742fe81530aca128c1eb84150a96214c26a87ed024e046a0a9c6ad0d2e1a4c357890700f6177c08f40e7888615ac0738517070e14d2073c203023a0ccc34b80790d1a085c3498247122a062435383b30d5e241c2aa86a1126616bc14186830bb617cc3c6820d02a6039c22781d88aab1a5c03c868d042e1a4c123891503121a9c4028427100e083406d88d30be5080e199856b0d2e01e434682170d26091c48a81890d4e110c10188070236036c483878d0bb617bc4b7893284071a2c1998697042e062434986a3100a1d241d9890680f31a4c34b8247122a0624353844300f211343518805065215ac37f84f50ea6113c22886af120e0ccc27885af0b3e17cc342863d0c42076410a853d06ea1ee42aa820301b60fc2101c4f1040607522aac0f503b6228c3c141d9841e08340318061084604f42c6854d03730e5c2cb4079888607643f186930d2e091c48a81890d4e110c48186ab0d5a112c22484890d5e241c3fc86850d1217ac19a858900de1a4c34b82470d1606640dc807883b31a4c34b8247122a0624353844301f203ec34581d912061aac356844b089206641e586af120e13fc3fc83510d0a1a2408185eb066a162403cc28700f21634025857283b303e4079855511d209d40ec4555882a14220ecc44301f2105428481d88a4f0f4c2b941d982d2080c0ec849b120a105415b874f0a4e15943c58359073a0daa1afc4150aa90a86286835f1095052621e8148838f0a840e3457d8a1218d41d085048aef0ad43cc435385fa1e2c3bb83530f75158e089802c8abf06ac098455386b214722a8c3d7082e254a2a7c4430fc512de28b8467866e1e2a22cc44b08921632222c00d0ca2119a220c7e90de61064089819f00aa1d6c3ab84a900110ea61d083ad003d0e2e28b85370a6a0e2c37a435589e214d2136c68d037a0ea413684ef0a2610f41aa854f087a156448186ac887b23c425b81150b350ca635386ab088a1a8a136c68d037a09b40a4870d11e109b621e8551088209b447882c30e3a0ca2220c5510aa623c427982c30aed10f634681bd029304542d8855d114e052400f43a98d1a06f422c43298652104a088c3a9022223540878440875310f42be406d895a15841d4806d1071122e289848a8a3f0f8c08b858289eb145c3a94137882a04da0d2c1e70349044608884f486b30d6428f439386b20e4a002c35900090ba61ac82e885cf0d64173436986d21a6a1b6c36d0d351476488869a80d701ac34d42db85b61a6a034c0690d350e2e1c5869a87430e8434d439d873a1a6a1c4c3890d350e1e1c3869a870b0e1434d42df85be1a6a1d6c3ad0d350b86170869a85b30b6434d433d867a1a6a19bc3370d35145e28b869a8a1f147434d422b84561e4a284c3e1000e0b040e242558a1e0952262c50d098904de234813687b70ccc1ed444187b2110227dc6710ecd0d5608a83548837106c42841a583d6069222cc11508b1094e284825289eb230c3ca44b18ade1be21f2c8f50d1d0afe1f282be89530f843f043dd89f621fa17ac1f90b7103b61ee80ec82870bd40a1443d87be12c2146c561051901c61ee8070876b157c254406f87ae01ba055c29d087902a605480aa86070df4181436b86d61a6a1b9c3730d350c0e20c870f09ea0c0a013c4f507c6046401343298ce209d4194855c80db146403683df07690cee2b1833a812700cc049457d8ce2237a2b1c06d1015132e3b086a6899301b434d44c5885e17e4216427f8bba17a2013c3e1001207da011c027004507d61ef811304fe23043aa81f5106e015441f87e08957053c361448b8ace131433884ab108111d60fc81bd03dd07863a984ed08e9047e11581e10366047a240c4c9099615c424087150dea0e44061829309160f1a268c5710e061a72267c4f109de0d5c0fb848b8316037a223c415112d0ffe2b883ff0dea0e3c1968481078e0a2c26c43ff8ae2032c1ff8715099e17621ffc32d0ae2225c34e84d11245032e2b881e30a7a032c38a4371835607fc147430188c2163a0b9c56902e50a7e00a87b90d71096e2be85b68267096c099417182e215fa12bc27506ad06960f687c2805707fc015416988f6201c20a80fb088d046e20a87e30946046a0acc32b065a15c43e3814d0dee02a40618707034904de1eb8257093e0562099c5970f8900ae07c86810dce22cc1ff8443060213dc0d884f111d218c442a829f053a00cc0158857026604dc1b885630cc604040d5833b0916123c25681690d2a1f0435841698d5e05a43e0869082f707e4196832b118205ea0f1c86b0f71008e01181e28a4f004c293459b8e3a0b0c13a85778dde) (ReplayFast.packedGroup 6 0x9c22680a700d203c413a8027089a01a40098443001e0d7424d400f804e113405383d7082a110c00880750166006406f8443002201d40078027089a105405383d7016601a449786ad0036126c3d9868d01b602d43898368816b110c0088075001e009c2268415014e0f5c0598069125e214c25186970d5a006c24d87b30d5e1a3406d833b06b20934370836b0bb6017c2f788fe80d301a41a48443004e11341eb84150e76103a034c443002201d4013844d07ae105405380b3003602d4251849b0f66003c07686b3081e1ddc06987a306b20e841b580690c061472076c01b0f66102414e883709f20d641d0836b00d200bc05781f6817f01541d3887b06ba0d5a05ac3d7082a02cc00c8831035a13541e284d681670df4418888f003e0cac2eb84d6814f009c2a7844c80ff0df41ae8852804f003c221856b0a7a01d401383310666145c1ce836d00fe0f1c1968152804f003c221856b0a7a0854008802702ce08f40b188070d1a1a8c40280a70d16221c20c8130814f06d43c340278886003c2b580750a7a1a9c0088215004e0cb436f868d036a0ed43578697049a0cb400a80730a0e148425e803f0eca17442ed85e305e617bc2c3820d068a052c1588444804f110c007856b06aa004401384d909ba0df420280a7078e02d40594027888601d42b5800f0a7a03b400880270342007c06f8055078e1bcc05f8240804f110c03a856b001e14f4008817f035a133400c88c50232049c01384a90ffe20dc46e41278f9a0f1a076c01d0656129426c84d302c610640d6400f80ea0044221800f0656049c2b583870f720e3c1c884a501da136435181a702c605843458333003a037c19082c312c60ba413a84a906ae21540f4864303ba1a32093c00f065601d40088443089a03b600e84a507ae105446184d708fe06b2073c415129a1f8a007c00f076e0ee422180df074e039c3dc819d06fa1362073c01101221132007c0110886003c2268387071e0b9c1c383330f7215ac1ba88a3121202a441b80ed01ce007c1be8341033a189c26c84d50c1e0c8c20c82c90d1503b627984ef04ea14dc08b81670b75039e02a837506ae0ef415d83410c4e183c400868b034e1ce2054c00707c20b0413a82a6801f110c00787b9082a126c2a886350e9d003e008800f012101c603880ed0409003e0088055012a110c03a800f01ba1ab419d83750d2e1a9c0548073017e02141b180b7048a10f4357821d0b92053c3c7867b0ce61384272864f0dd617bc26f820f054206e2054c41507ae003c06e82dd0725003e009800f0eb2024402a8357077e0ef420a82c109ba1d3c0b0840281230f5c20a850480eb01d42b88011088602a4048853d0d5a039c1e3817b065a0cac34688c1052606a40d18015003e01542ea8069016d039e05484430ae2024429e844d01820182048c0a900ea039c04880c107860df4065409181ce1ee40d48011015215c41498091118103462b884dd0cb60f0c06840e7815201d42b880110886113404884150cea2304060891f052207e406084150ae2015431a87bb0e9e0b8c20140dd870a0e2400a40a981521b24226844307ae01e2054c01100ea15c422180a901ba0f5c2828265018201540e183c70df61eec31a832d05c6161206ec415015301d4221844d09a20304054837d07fd02461958571088612940f184d3082a113203cc091082a1f8c16e873080eb0044221807500f21132068c8c1052501e62b880df04c6068c03c889d0a7901e637a832d06dd00ee1b384f10ae2037c13181a300f21a7429e834d007501e61dd8533052501d620a84430ced00ee2b881f1051200ea030c4150ce900ee20a871680730ccc2954011888601e401c803b089a0d7c353803b0d5a114c22a891503121a4c357890704b200441bc80e70d0a034411386c30b421c041b1849d0732165a008c9070d5e00ec356844d007201e448a81890d261a9c2218011082a19d403083d107a6108421383d7082a096436184430d0a1a0c31285f10426083403a852307f60d8c1548573004a0d1a030c09509d616bc2fb868500c20964109820d00ea12ac1b140118076113403c803908860e7400884ed01ba15c420a849b0cea030417d841b0a120ada06ec39d0076113403c803908860e2420a849b0cea241402bc06906d5004634986af120e00ec356844d007201e448a844303b20e74198857100220dcc1b683850712005409381a906ae1cfc1de805712820372008c39d06621a4c0e3801107120da4101c1271111071e12c81c683b30e7419882590d5a076404181c7805e0d5c0e386d50d1907661ce82590d5a0dcc1b68385029a049c34685dd0bd21ea20e3c05f0e4e17cc2ef87c882a70e741b4836d010600bc1ab8127854a203201dc079007215c448a81890d261a9c221803b0d4620140aa838b02a60ccc09341558916241a0a9c24504b20b5c35741278b5e1a1427585f708a2113c22181270426083403a8063042a16343b984ab0d5d049e030848b0d5d01862d7868500c100ee34980790ee21abc12c8907088600e42b8852107160f9c25e891503121a9c093803b028e05540a587b9041a1bb42f9868d0bbe2552093c44300f200e409386930ee21abc2b8838b06660bcc17886c30d0a18941a04127891e111a030c4230d8500ee199844506f6018407385f30c5e084c21483648073)))) (q (q (q (ReplayFast.packedGroup 6 0x2182046c1450d5e142c1ef86970a2a241c48a8693011a14ec10a823d01521a2c0cc863b014604642fd40a98666142c08e80a3091e0d441f286850d1218942f585af0b120d141e783cd0246008c08340a387be10e409c815b041a104c2f985f1057618342fe8683058a09f42608544811b0ccc28a83750f720d041c68621079e0f3437586050a8a1c041288253091e1afc0af80650e410116034814507be145423c8477102e08fc02282d5037a09d40468117083a0d24207404586661abc28586a311461aac34b89150d260114051868a808b0f7c04688e9058202a42198045082604ac08081dd00660d1431185e90e3502361ef84f904ea043c07580d9011a10d41a4812a828b14541c38337024e0e740a2872506da0b840358478829723a442382fc828b14541c3812705b20aca013c7b90ffa0bf401381d101f901a635386af028a1aac0c484910296138447a8697000a0544126868b0efe195c32a865d0be2192c3758589085a10bc3af8811027604fc34681bd096e0e6416880688297051435584910d2e180412686850d0e177c2f58659000a1dfc345814b02a30f5c20b88c30386062c2b1414b922a1a4c0a580db01f21db4346414b87ae105c00987ed12b505160c486ab0d2e001435788a30d46093427f86650c7a191437586490b0e1fe43af884905961df41ad812f8a2e049e1ce8387066e0da2031c51100c622e2091c2490321000600083d4822b052408a843d106e157416088d906ad0466375848f07c904360fd83b081e706f407580f2821306f40a440f3821a21d40f9812f016205f413b40f18a261c2a076c50d083e001421681b7085d03a6199850d083e00142ce85af0c5a193c317825d085e13141bd876281cf1a4c29f8907122a2232072c3331146107c351800501c9032620f800506ea0e1c19980c90d46228c072c7bf0c8a161c1a040c98f72120c2b583bd01cd03162cf863d0f7d02d607d840110ae076a049c5170a6a14e40b5836906da1b4449e40698d4e0014217813d085a131416784cb0436207c35f403987c61e6a01ac5dd1129009e1eb879680230f7c257801080330fb41fa83cf02a20392009c2c3063a0c6c2e0810103ca0d5a008c2df086d003e06e833d05be0eb41b4400785b20da2002c00f0652004400982c30d661a2c3538011001e0ca448186ad00260b0c1d1801d00361aac2248443000e22fc35784ff0032009c1548905006a00143468039008e002c01f852a80730e8c034400592520014034403586620ccc28b8368800b1a2c0058047055222fc35784ff0d5606f43768697000a217c0f480350a76076c28b8033007100d60de86df028a0ad406c8008800b06f400580470552036c1fc80f301f605e41a9802d0012138c28b81e9056a14ac00280c5002a1b7c0494027917e1abc283868b12521aac221881b01b601a4023800b004e1a340de86ed01e61a5c13a800905fa1c8c0bc8299054e145c2e285cb09c20b2c1ed864b0b5210c422c8059027e00d2034c7bb04ad006634583a30f72006440d894301b603ec13a868d06ae011c0058027807e06d42d64019870e0ccc1c787b906ea0c1c15482b70532215c1a086270c56183c2f28801057a181c409868d037a03ec45b40078d16003c19480130746004448186ad058624a42218019000e09d41ab804703d6079c00584f90a26145c0cf83330ade009c1c78391078214cc25a818f0d1a100401f82a90a55009e00386ed0aee1a7200cc2450d16003c355832900260e8c00886a712061ab41618929003a110c21e80270d5e0c6418a8019080a01a402381e7001221f4005868d007e01642d285a30c461bac05380b5055214ac27187f8816b0c1434e819e814f0dd4140838680d3133c1b3819e80331ddc0d282348027003c355832912061ab400884430032004c03482c1080e20dc1a781f680d30aec1eb81c305820ff41fd868b106e036c15483530a2e200419980310c2606042e6803f0e461a340fc86968063246c01840138032003c00889030d5a004c35783290d56110c359868b014e1a5c03481b1037a1a34038c811042e0dfc2ff406988860044007832912061ab400c86a70d56004c35784ff0d66029c34b868b001601a417e81170ef207bc25d818500e101a60cc80130d5e077c277851700d20f6c02a8459003e16f40b681090b86172c37585a90ebe016c0dc40a78d1615bc1b3838b09de13c4199800b00d2011c02a801f023211d4346803f036a14ac2d682a901b6206a034c35711a207da018c74d03e10066007801112061ab400986af09fe1a9c194895f0032009e1eb86ef0ef21ffc11a40198d561124225844311821a5c12286ab07ae230c160868b106e066400c805503da079c004801f10fa060c34680d9042e036c0134019848a230400986ab0d5e0aec46182c100321a2c34b8199106e0f9c01882a900d2101c0f9868b0d2e081400588010392184c2d585cd017619b40918591019203a2034c83711861a2c1eb840d0e76258408b878b121a145c0198333030100c6355868b03320aec160883707ae141c40d83fb01b6101c0f98027042a085c10d853b0d1a164427780f303a60084018872302f2017c2e285cb09ca17c43088213100204fc155857a804f09f42ff85c70cd9006635586970d1606643dc874f1036036c07d87050d19004e47888be801f) (ReplayFast.packedGroup 6 0xf5c4038415012213bc069808b0d6900860138003007608dc1b384f109da00843dc852f01690086009803d0d16000c013877104761a9c2b7803b06ce13f401689150a2e1a4c357800b04b213fc277827b0dda121431c807301860084019820b008e01340258059072a0d5c18983c680b303a42a683d107a61a142bd85a70b6a026a01ec003007608dc013836709e213b423d86ed016a1ee201dc03b0d1a00f4355803f00261a2c3dc81470006009c1b3852f06ea145c19981b509da09ec02e800b014e174404986270c56088406d860f0b56100402c82a9012e0b2405e832704b500f601d868d00da1aac01380130006080401e86390186000c01383670ade004c298816480db000c01386ab007a18e4061856f0026121c1b38531067e13c42778069052605bc3ea81f7069e235a034c26303ce232c466403d807e004c3458003004e0d9c28b83330ade06d411d86a7000a13b413d853d0d3a085417587650bc6177c2c385a900161d0431480d900b2025c05e82a90b6610042c780db032a04ec2ca403b8076004c100803d004e11ec001856f0ee21b243dc84b1035203041e1828f118a09e201ec003004e11ec34e832d0ade14f420a836f09ba037c14584d08077009c001847b00761b243dc81a9082a034201dc027000611ec01d84d101820242013c06d000615bc013807f015a1abc27f80690d4e143440280050d460ccc03a891501ce167c2d78177007a0e641cb86210c9a0ab409f813d098a1afc1bd8037068501d60138069066601b405680030ade01fc35784ff100a1a9c00286a30c66036c1f7858b0c7a19240dd406d804e01a4001856f00fe1a9c2868805000a1a8c036891506660312036c003005301b401484810dd900a60018237005205ec13180df019501b6001802902f6230425281e2804f01d4047806d004d024e01f87890de2029a047c0750d461a3440280bf0d56004c34586a7042218f432487b50596023c199812e811f004c3458211126618f203ac00302421a8c40280a30d1a1a9c19980130d16038c499863d07e1019623d80fb0a7a023c17f849a8053000c0fc8633046e15b40098475051e06a4437402780ce004e01480270026000c096890703ea0542014c013000606ac0aa841900e9009e00986a309c61384001812d120e07d401480050125004e009802700ca000c2b68502804f000c2b6823703fe0dc437b828508de1c5427880270a7902fe05686ae81730304132829480cb000c00981ab083201d405c86a311462014032407583fa04d2032c003025a1abc00980b90d4e141c06480750d1a15b434981b304b202fc198833300c902fe20c859d05061b3c08083f301b6157a05cc0030ada127c23582ec8027004c014c0030ade07fc11b80290f0a1bb42788026802702e400183670a2e13b411d80ad0d1a05443498417036a1a9c357811d03ae0ccc01f8013020902e60018121100a1a9c00286a3015a1abc34686ab0ed602e431e8517024e192416587b4815b04b40014031918200c204ac33705c21dba044c59306e500b6001836709e201e4001823710ed008600186ed011201e411b836709e213b42b787d7037e0fdc0e282c306960cbc1e3401384b21b1449983dd00260f441e9810112b600b4160802102da041a044c317000501e6001856f046e18cc0fc80fb031e030c14f40698006145c1c38580807b23dc2174003812a0f5c00185130ac20d8401e86e908f601e201ec0030a26158404a803d06c21edc034831f023618e442780890f3d02a608a84f702910256001806d100a001401e800309920ccc35180938f961a3201ec0030912000c28981090006144c04987530ac220143538747091e03c422186ab097222fc35184c9066609c404a876b0aea18f401e86490989024e2b0807e811b07ec07c8087058d014e1ec84ad00a601bc21c80d710760a94482814a80ff0e7c1c888a880d30a34289826f1179018e080888a808b241c48e87a68007000c05480030d4e0324031856b01260ccc03481c9011a0114351847b093602fc03f40458d2e085c0da82b1008901a604986a7000a1a5c0318003097a1a3403487530d4602b434580e511460dec1bb87bf0c8a191c308830b0c3a163c10c813b01c2064c0ab409380061a9c064856b01250366199837b115502b620c810c814715ac1c38093866e01961ce809280c7000c0548693123a1abc48380030d4e028c48a856b08f6032429a8517066614f410a85070d2e201c03480db0d1a1ec42ed85ef0c0a24cc0318743041a0f4c1e88065027610ac12a8397043d028e4838003122a028c35386a3000a1b72054c51508d6127c1ef84390ad61eac0ae8548814715ac28b84f5070e0cdc1ce812706da080c046c7b70d3101a60f08168804f075407a87b8800701a400186ab0d5e1a5c2f684170d16066401380718d1a06d403840278a160f6423880ad004e241404683bf0ff9023628a8437087e04e4247824d042a09f42fe85fb0be21bac10684e50a89009e23885150fee211c3f2802680071abc34b824d11461abc34b80690a16000c34681b5042e023410b81b50a2a0e1c19b839d06da017c47f837f0be502363468333008b00fc31440038d46228c355869700d21454022808d05aa09d40518215047e000c2df841d0d161ddc0cc800b0576081c13e40a384ea14ec3dc839101de)) (q (ReplayFast.packedGroup 6 0x10e2034c06501a21a2c00586a300361a4c45184c9120e1abc25e80850d4e001440287bf007a18f432286eb0b52184404782c9061601a4061861a810b0cdc1ce83df093e143c04282e101bf037c27c40d1873a15c420c805f0356039406884dd09b603741be80c1098d03a603283810706163a055c0650d4600fc112858c811b00b41eb8415093e04dc21d80ab0815006e053801a80530234014402d8d9a00a200cc02d0031039e016826c81cb056401440e38bea00a2070c1c10051037e474802881b31b4c014406f80de00a206ac4a70051034e4b5802881a30ebc01440cd8de600a2065c14d005103263f48028817b21f401440b990be00a205bc7a3005102ce37b8028814f07e40144095837a00a2049c1dd0051022607d8028810f03e4014405f83fe00a2008c02900620e8c0de83370129003e008850f05be021c05e80a700be003a043c4af0a1e0b7c0af4043808600a2010c4410051006e01481bd004200c400d84a505860e8c048877904ea024a018c029037a00c2042c50f06e60da4042866680b700a43a682f480af00a40fd81130de612a407980088027002c02d8821002500560c38558800700a420a86d30936241420a807101ba1f8c24d833d07ae011c05983a100ae0dac00a82b5000500ae01483d7082e00aa035c0290a1e0cdc1ce84670daa23a41ab82e10111014e014851900a50186057841507ae0e74284808700c20dac035871e80c310541eb83fb00e215c403083a10182015c17d8014815f00a420a83d70055028e251843d0ab1007e0b984ed0756099c2b384a3074a156439e84fb003e1e7416181870825025620e851f012703fc045c02903f206f40f986fb06ae09944a840878ae21424172832d05f20f1c060867480fb0f7c03e8029066e143c1ef88ea80fb143c04a81430571014619b807a807309cc20c849f0a1e0f7c19b872f0d521ef401c87eb0752014428e80b707820db203dc0290a1e0b52008c02903f206f4018850f002101c601483d7125d015e06e83a100ad018e01481f9010e185a02fc01b075a21a41b540478f4200a201fc383044e1e4a01dc38908d900d61888170805b0724014c02900be1aba014c53f005a1aac01a86970d1a019401d88f50d26247401481b3048601ec1f385df0bd6011c2fe85fb0dfa1bac360822b011602e403a809308ba01f42cc403b805200ec345802d0d5600d4038869680770f5c01680350a7e1a5c34680650226230c35984170386054441f82450a8602bc2ee85fd10060634098834901ee018c28780dd06d900d601680350d1a151c0da80650446240c2648379097e012a01ac035120e00a4239868b09ca00b4355868d00ca09ec2ee85a5007600fc06480cd0702117c2c785b300161d44334406788ba0c9c0514035805200b4357868d00ce01942398693006a019424788d5020209fc1ee40c9836a088c40c40c584ba0312047c08f10e1001e19b8006805b00b402fc0c9099100b6014805f09c61394032868d0d5e00b434b892500ca0f9c25e85dd049a00fc2fe803b0fce18a400282f110ba107c232402d80be00a448380c90059017e02f80c980ca018e2ea868c80bf1abc3468029082a017c1c4871f01ba01941df83bd102a13740d4869680bf018c35783a100ca1a342ee85e9044606d4014841507ae0cdc01f8815039a1a5c2ed8571018e00b406085ef078e1a4c3a1832d04b2017c3d484b306d5018e1be80650d1a17742f486af0052018c048869280c7018c1ee402d882a0f5c39b839d00420244460857d018201543dd802c818f10543658469094203543f140c587321dd2061c14f0b2e097c3d240038006154a05fc00306b102f6001848c8027004c3fa40b98026094205ac0130fb902b6001844c814f000c4a540a580260e32051c0130985026e00986608133004c35d409780261cd2049c01304c1023e00980988117004c117407f80260fa203cc013066901d6009870080e7004c2d7406d80261eb2034c0130619019600186ac80bb004c1094059802610ba025c0130a5901262318300808f093c08f40418832110c33f849f113d00b628e80b68053000c351868d005a1aac3568457005100f61c080a48077004c1188383008214a2016c003002600b4264868d0fa21ab40028379007e088c388852c805b000c35686a30d1a1abc01f802d093e00ec3498243039e1a5c345857105da110c066403b80061a3435186ad05461a2c32181b5044608ca016c003000a1a343568029807e0332013c10107b900862b881ab03fa02e418140138676000e0098021004e00a4056890700f2008401480ad000608dc48381f90d4613840de84e30e3100a605680210d5e1a3401f8029004e139427184e100060d9c11d8517000a1a9c27f802d00760dd405385d10c420884324869f07321312016c01300421a2c00585170d1a00fc27284e309c2000c10a8239005a1d942e880fd01b617841bd80c70b5a193c0768049098900ee001836709e213bc01089070ade0f5c01380130a7a121c31c80c302ca01a414981af02de1f540fb834f0ffd00b6010868d007e00a427284e3042a14c431482a9103500a6010868d00261a2c35184e30c85009e01080030ada055401382370c6607e401480650ca500a6010800302aa00a4013c0210d1a000c17b86a702aa004c34584e3019224c432186a306ce) (ReplayFast.packedGroup 5 0x19400986af0d46115c003868b083e228c03e833306f2228400d88910cf219cc27483cd079e027408586410c4a17bc1cb839908b61d141a38597002e1afc01280370b1a174c03380770a820172003c007095a003c20b8110801f019400986a3000e1324199837900d9001e0328007005a00ac34b8907010e105c357802707be1cac24787ed0e5d001e03280070d460ccc1bc801300da0192003c01300ca1abc013800f0d26241c48a88a30032126424b80070d2e1e041cd809f0afd006603282590d46009c08e872d0d860e041c186850d06190437e80190af1001e009806500be1a8c451850f004e126424b839d006a1904312874507da036c273806d068a0dd401980070196024a01ac01300ca09643518027023a107c2f986790d0a02d4055803f044a15e409985a10b9e0064026809f0c7a017436280cf0281003e06680c9016220fc02b800307be003c06a402780260194221845700de1a8a010c275008d007e009874b0d2d006e03280130d46228c1bc8098802b002402d8275057d004e355800380260f5c20a80030946152c42980d90fda021c00a80a30007019400d86af002610541eb80d904ea000c483891d003e0ccc1bc80970f4a123c44588530d521fb4069808701ae1b2c05f401f8d26006c34b801300d600d2001c013082a036413a801b012a00b4046809100aa02dc1d380bf0c6a000c28e80430e3d006e00980af082a007c07080d905fa006c05f80c70025006e009841501b2006c03880dd00d60182009c06500421a5c00983791146207431286790b910086032803900260de4451881d0c4a19e402582150076007c03286a300260de4451881d0c4e1b3c01c86250cf2012c10a803b0d160fb43ae83c90c1e188436280210d261abc40082bb004e104a01dc571083206ac05980c101ca155a01cc0650d4602b4020868b114600843e889070d5e1184349801306f20ccc48a800b103a029403f862507d617142f486830cf20a5c09287df0d86146c055402180ca004c01088a306f2028c35787af0cf2189440e402180361a5c05682a30d16228c03286a308c2004c1bc84bd001620741ed86270092183c41a4013899201a434b86af0d4600843498907123a00e4345803b0d4e00143df863d0c8a191c37585a90b9a0114009830e80770cdc1ef850f00760b0406f403980d2008426489070d261a5c01c8035800a019426486af073619ac3c0872b013e00d201cc4c90071008603288a3066e132403486970d5e1a8c25e807b0d4e001440280210d16002c3df803d0c8a1b3c2d486110cf602ec185822d08f900ee287849f07be0cdc1ce83570826164c06b836d0076))) (q (q (ReplayFast.packedGroup 4 0x403280050026001c00188050d46002448386930d5e13fc3ec82590d060824396895d0dfa0a6c177809b044a089c006861905a60c243c8400980ca004c00386af001e00b43458009014e1a5c126821d003e05d428040098002003c1eb8009017e02f4010400f800e0014032801300121a8c3578011114100260008013000a019400186af09fe003c016868b002a003c0538095066e00c41d6808b017a02e4004808905b603741b5802f0102020c071401581421a5a007c065000e004c351800f0d2e1ccc008c6790c821daa007c001000a000c0328013000e029c13d88050d461abc27f88a30ed600f404c863d0d9e18fc1c186490cf6195c02c8011044a245c09e811d0335001e00086a6800b0014000c01300ca001c34580150d2e066400780010a3202a43358692801f003c000844301ce014a00ac54700031abc00a8693120e005c12c8333122a0064039806504b200642f5862506f20ccc00783e7000e1a2c20f822906820f7401182ab0206000200cc01300ca19e43428075018a04ca00bc01500d6003a00ac0650d5e001c34580150d2e093410e805110ce19f42c4801e802b029c04a800f006202f400e84af07460b0c13a808b082200541fc80b8801f004c032800f0a321a8c003868b0a8e1a5c399867d0b121c240548692801f) (ReplayFast.packedGroup 3 0x1ca400083d7091e124c24a800b0d26000c34b81cb0d16105c04386a90db1000e0018001074a15a42ad894704d609a416184fb0f3a239a005c00300ca004c33e85890cf2171c00081df00c600a434b868b043a066400f800b04960aba006c06506f20022000c0090002201400d40098992000e0008003000a019435784ff00121a4c483800d06f20b32006c003000200140328009120e1abc27f800d0e561a5a006c003000201940098005000e003400489070d261abc27f89150fb2096434286830e5a17ac37e88250a02089c074807907021f142c8861500561a2c3c8810b064a0b4c35e892b07a615ec0278286801b)) (q (ReplayFast.packedGroup 1 0x19ec31286590c9e000c48b800500021a5c0cb8128800301940048013000200ac09481950d150016003800507a604fc02c4003800e01940028013001a) (ReplayFast.packedGroup 0 0x9800700ca002400687290cf2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476951 : (runProg 6 (evenMask 217) (s2476951,get4 s2476951 0) p2476951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h52 h58 h64 h107 h108 h112 h115 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u112 (R u108 (R u107 Z2250 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2254 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2255 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2256 107) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u12 := (R (R (R Z4029 u60 60) u76 76) u124 124)
  have u36 := (R (R (R Z4110 u60 60) u100 100) u124 124)
  have u42 := (R (R (R Z4120 u60 60) u106 106) u124 124)
  have u68 := (R (R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76) u100 100)
  have good : Claims4 f s2476951 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1425 u76 76) u124 124),(R Z2592 u122 122),Z3618⟩,⟨(R u70 Z664 70),(R (R Z1612 u28 28) u64 64),Z2793,Z3881⟩,⟨Z898,(R u70 Z1950 70),(R u57 Z3110 57),Z898⟩,⟨(R u71 Z1148 71),(R u42 Z2346 42),Z3331,(R u71 Z1148 71)⟩⟩,⟨⟨Z368,(R u29 Z1487 29),Z2701,Z3707⟩,⟨(R u7 Z704 7),(R u65 Z1675 65),Z2836,Z4149⟩,⟨(R (R Z973 u28 28) u52 52),Z2005,Z3158,(R (R Z973 u28 28) u52 52)⟩,⟨Z1196,(R u112 Z2412 112),Z3390,Z1196⟩⟩,⟨⟨(R u42 Z440 42),(R Z1528 u93 93),Z2752,Z3778⟩,⟨(R u112 Z775 112),(R u115 (R u107 Z1786 107) 115),Z2869,(R u112 Z775 112)⟩,⟨(R Z1027 u5 5),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3231,(R Z1027 u5 5)⟩,⟨(R u121 Z1252 121),(R u112 (R u108 Z2474 108) 112),Z3505,(R u121 Z1252 121)⟩⟩,⟨⟨(R u29 Z590 29),Z1553,Z2770,Z3835⟩,⟨Z858,Z1895,(R u57 Z2920 57),Z858⟩,⟨(R u70 Z1095 70),Z2297,(R u112 Z3293 112),(R u70 Z1095 70)⟩,⟨(R Z1344 u28 28),(R u121 (R u115 Z2528 115) 121),Z3568,(R Z1344 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u29 Z1433 29),(R u115 Z2639 115),Z3645⟩,⟨(R u70 Z673 70),Z1624,Z2802,Z3886⟩,⟨(R (R Z924 u3 3) u51 51),(R u7 Z1962 7),(R u57 Z3117 57),(R (R Z924 u3 3) u51 51)⟩,⟨(R u71 Z1155 71),(R u112 Z2359 112),Z3339,(R u71 Z1155 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1492,Z2710,Z3713⟩,⟨(R u71 Z720 71),Z1693,Z2840,Z4161⟩,⟨Z981,(R (R Z2035 u8 8) u48 48),(R (R Z3181 u58 58) u64 64),Z981⟩,⟨Z1204,(R u112 Z2416 112),Z3437,Z1204⟩⟩,⟨⟨(R u12 Z475 12),(R u29 Z1536 29),Z2756,Z3801⟩,⟨(R u1 Z795 1),(R (R (R u36 Z1825 36) u44 44) u52 52),Z2888,(R u1 Z795 1)⟩,⟨(R u6 Z1063 6),(R u108 (R u107 Z2198 107) 108),(R Z3235 u64 64),(R u6 Z1063 6)⟩,⟨Z1269,Z2488,Z3512,Z1269⟩⟩,⟨⟨Z610,Z1569,Z2780,Z3841⟩,⟨(R Z870 u2 2),(R Z1903 u69 69),(R u57 Z2927 57),(R Z870 u2 2)⟩,⟨(R u70 Z1102 70),Z2323,(R u112 Z3300 112),(R u70 Z1102 70)⟩,⟨Z1356,Z2547,Z3574,Z1356⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u29 Z1453 29),(R (R u115 Z2645 115) u123 123),Z3658⟩,⟨(R u70 Z679 70),Z1636,Z2808,Z4068⟩,⟨(R u115 Z931 115),(R u7 Z1978 7),(R u57 (R u29 Z3124 29) 57),(R u115 Z931 115)⟩,⟨Z1172,(R u112 Z2371 112),Z3375,Z1172⟩⟩,⟨⟨Z417,Z1500,Z2726,Z3739⟩,⟨(R u71 Z729 71),(R u42 (R u36 Z1707 36) 42),(R u115 Z2845 115),Z4167⟩,⟨(R Z1000 u68 68),Z2064,Z3193,(R Z1000 u68 68)⟩,⟨Z1216,Z2422,Z3469,Z1216⟩⟩,⟨⟨(R u107 Z513 107),Z1543,Z2760,Z3817⟩,⟨(R u1 Z806 1),Z1869,Z2904,(R u1 Z806 1)⟩,⟨(R u6 Z1074 6),(R u107 Z2209 107),Z3246,(R u6 Z1074 6)⟩,⟨Z1300,(R u57 Z2505 57),Z3519,Z1300⟩⟩,⟨⟨(R (R Z632 u69 69) u93 93),(R Z1581 u93 93),Z2784,Z3868⟩,⟨Z878,(R u6 Z1924 6),(R u121 Z2941 121),Z878⟩,⟨(R u7 Z1120 7),Z2327,(R u112 Z3310 112),(R u7 Z1120 7)⟩,⟨(R Z1371 u123 123),(R (R Z2565 u52 52) u58 58),Z3591,(R Z1371 u123 123)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u29 Z1483 29),(R u115 Z2680 115),Z3670⟩,⟨(R u7 Z694 7),Z1640,Z2815,Z4135⟩,⟨(R u115 Z942 115),(R u71 Z2000 71),(R u121 Z3142 121),(R u115 Z942 115)⟩,⟨Z1181,Z2398,Z3384,Z1181⟩⟩,⟨⟨(R u42 Z431 42),Z1522,Z2748,Z3763⟩,⟨(R u12 Z745 12),(R (R (R Z1745 u66 66) u100 100) u106 106),(R u115 Z2850 115),(R u12 Z745 12)⟩,⟨Z1004,(R u121 (R u107 Z2104 107) 121),(R Z3207 u122 122),Z1004⟩,⟨(R u57 Z1231 57),(R u112 Z2464 112),Z3488,(R u57 Z1231 57)⟩⟩,⟨⟨(R (R (R u12 Z551 12) u28 28) u44 44),(R u29 Z1547 29),Z2765,Z3829⟩,⟨Z840,Z1886,Z2909,Z840⟩,⟨(R u70 Z1086 70),Z2276,(R Z3260 u123 123),(R u70 Z1086 70)⟩,⟨(R Z1319 u122 122),(R u121 Z2519 121),Z3546,(R Z1319 u122 122)⟩⟩,⟨⟨(R u6 Z647 6),(R Z1586 u93 93),Z2788,Z3876⟩,⟨Z886,(R u70 Z1941 70),(R (R (R u121 Z2945 121) u122 122) u123 123),Z886⟩,⟨(R u7 Z1130 7),(R u42 Z2335 42),Z3320,(R u7 Z1130 7)⟩,⟨Z1402,Z2583,Z3613,Z1402⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1426 u76 76) u124 124),(R Z2593 u122 122),Z3619⟩,⟨(R u70 Z667 70),Z1616,Z2794,Z3882⟩,⟨Z900,(R u70 Z1951 70),(R u57 Z3111 57),Z900⟩,⟨(R u71 Z1150 71),(R u42 Z2348 42),Z3333,(R u71 Z1150 71)⟩⟩,⟨⟨(R u1 Z370 1),(R u29 Z1488 29),Z2704,Z3708⟩,⟨Z709,(R u65 Z1676 65),(R u115 Z2837 115),(R (R Z4150 u60 60) u124 124)⟩,⟨(R (R Z976 u28 28) u52 52),Z2011,Z3178,(R (R Z976 u28 28) u52 52)⟩,⟨Z1198,(R u112 (R u107 Z2413 107) 112),Z3432,Z1198⟩⟩,⟨⟨Z453,(R Z1531 u93 93),Z2753,Z3780⟩,⟨(R u112 Z781 112),(R u115 (R u107 Z1789 107) 115),(R (R Z2880 u52 52) u64 64),(R u112 Z781 112)⟩,⟨(R (R Z1051 u69 69) u93 93),(R (R (R u42 Z2140 42) u44 44) u58 58),(R Z3232 u64 64),(R (R Z1051 u69 69) u93 93)⟩,⟨(R u121 Z1257 121),(R u112 Z2476 112),Z3508,(R u121 Z1257 121)⟩⟩,⟨⟨(R u29 Z596 29),Z1565,Z2771,Z3837⟩,⟨Z860,(R Z1900 u69 69),(R u57 Z2921 57),Z860⟩,⟨(R u70 Z1097 70),Z2299,Z3294,(R u70 Z1097 70)⟩,⟨(R Z1345 u28 28),(R u121 (R u115 Z2529 115) 121),Z3569,(R Z1345 u28 28)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R u29 Z1439 29),(R (R u115 Z2641 115) u123 123),Z3653⟩,⟨(R u70 Z674 70),Z1627,Z2803,(R (R Z4045 u60 60) u124 124)⟩,⟨Z925,(R u7 Z1965 7),(R u57 (R u29 Z3118 29) 57),Z925⟩,⟨(R u71 Z1156 71),Z2363,Z3341,(R u71 Z1156 71)⟩⟩,⟨⟨(R u65 Z399 65),Z1494,Z2719,Z3715⟩,⟨(R u71 Z721 71),(R u42 (R u36 Z1695 36) 42),Z2841,(R (R Z4162 u60 60) u124 124)⟩,⟨Z986,(R u112 Z2045 112),(R Z3182 u64 64),Z986⟩,⟨Z1207,(R u112 Z2418 112),Z3439,Z1207⟩⟩,⟨⟨(R u12 Z477 12),(R u29 Z1537 29),Z2757,Z3803⟩,⟨(R u1 Z798 1),Z1852,Z2889,(R u1 Z798 1)⟩,⟨(R u6 Z1067 6),(R u108 (R u107 Z2201 107) 108),(R Z3236 u64 64),(R u6 Z1067 6)⟩,⟨(R (R Z1291 u28 28) u58 58),(R u57 Z2493 57),Z3514,(R (R Z1291 u28 28) u58 58)⟩⟩,⟨⟨Z613,Z1570,Z2781,Z3854⟩,⟨Z873,Z1905,(R (R u57 Z2929 57) u58 58),Z873⟩,⟨(R u70 Z1103 70),Z2324,(R u112 Z3304 112),(R u70 Z1103 70)⟩,⟨Z1360,Z2548,Z3575,Z1360⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u29 Z1454 29),(R (R u115 Z2646 115) u123 123),Z3660⟩,⟨Z682,Z1637,Z2809,(R (R Z4074 u60 60) u124 124)⟩,⟨(R u115 Z933 115),(R u71 Z1991 71),(R u121 Z3132 121),(R u115 Z933 115)⟩,⟨Z1174,(R Z2380 u106 106),Z3376,Z1174⟩⟩,⟨⟨Z421,Z1518,Z2729,Z3754⟩,⟨(R u71 Z730 71),(R u42 Z1710 42),Z2846,(R u71 Z730 71)⟩,⟨(R Z1001 u68 68),(R u57 (R u42 Z2070 42) 57),Z3194,(R Z1001 u68 68)⟩,⟨(R u57 Z1220 57),(R u107 Z2425 107),Z3470,(R u57 Z1220 57)⟩⟩,⟨⟨(R u107 Z516 107),Z1544,Z2761,Z3823⟩,⟨(R u65 Z821 65),(R Z1874 u5 5),Z2906,(R u65 Z821 65)⟩,⟨(R u6 Z1076 6),(R u107 Z2211 107),Z3247,(R u6 Z1076 6)⟩,⟨Z1309,(R u57 Z2506 57),Z3524,Z1309⟩⟩,⟨⟨Z633,(R Z1582 u93 93),Z2785,Z3873⟩,⟨Z880,(R u6 Z1925 6),(R u121 Z2942 121),Z880⟩,⟨(R u7 Z1122 7),Z2328,Z3317,(R u7 Z1122 7)⟩,⟨(R Z1372 u123 123),(R Z2566 u58 58),Z3593,(R Z1372 u123 123)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u29 Z1484 29),Z2686,Z3689⟩,⟨(R u7 Z695 7),(R u1 Z1658 1),Z2820,(R (R Z4137 u60 60) u124 124)⟩,⟨(R Z945 u67 67),(R u71 Z2002 71),(R u121 Z3143 121),(R Z945 u67 67)⟩,⟨(R Z1184 u8 8),(R (R Z2404 u43 43) u48 48),Z3385,(R Z1184 u8 8)⟩⟩,⟨⟨(R u12 Z433 12),Z1523,Z2749,Z3773⟩,⟨(R u12 Z751 12),Z1746,Z2856,(R u12 Z751 12)⟩,⟨(R u29 Z1013 29),(R u121 (R u107 Z2106 107) 121),(R Z3209 u122 122),(R u29 Z1013 29)⟩,⟨(R u57 (R u29 Z1235 29) 57),(R u112 Z2465 112),Z3491,(R u57 (R u29 Z1235 29) 57)⟩⟩,⟨⟨(R (R (R u12 Z552 12) u28 28) u44 44),(R u29 Z1549 29),Z2766,Z3830⟩,⟨Z845,Z1889,Z2910,Z845⟩,⟨(R u70 Z1089 70),Z2278,(R Z3262 u123 123),(R u70 Z1089 70)⟩,⟨(R Z1320 u122 122),(R u121 Z2522 121),Z3563,(R Z1320 u122 122)⟩⟩,⟨⟨(R u6 Z648 6),Z1587,Z2790,Z3877⟩,⟨Z889,(R u70 Z1944 70),(R u57 Z3012 57),Z889⟩,⟨(R u71 Z1142 71),(R u42 Z2336 42),Z3321,(R u71 Z1142 71)⟩,⟨Z1403,(R Z2588 u122 122),Z3614,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z1427 u76 76) u124 124),(R u115 Z2627 115),Z3620⟩,⟨(R u70 Z668 70),Z1619,Z2796,Z3883⟩,⟨Z903,Z1952,(R u57 (R u29 Z3112 29) 57),Z903⟩,⟨(R u71 Z1152 71),(R u112 Z2357 112),Z3335,(R u71 Z1152 71)⟩⟩,⟨⟨(R u1 Z373 1),(R u29 Z1490 29),Z2706,Z3710⟩,⟨(R u71 Z714 71),(R u65 Z1679 65),(R u115 Z2838 115),Z4158⟩,⟨(R (R Z977 u28 28) u52 52),(R u36 Z2017 36),(R (R Z3179 u58 58) u64 64),(R (R Z977 u28 28) u52 52)⟩,⟨Z1200,(R u112 (R u107 Z2414 107) 112),Z3433,Z1200⟩⟩,⟨⟨(R (R (R Z469 u66 66) u76 76) u106 106),Z1534,Z2754,Z3782⟩,⟨(R (R Z786 u72 72) u76 76),(R (R (R u36 Z1820 36) u44 44) u52 52),(R (R Z2881 u52 52) u64 64),(R (R Z786 u72 72) u76 76)⟩,⟨(R (R Z1054 u69 69) u93 93),(R (R (R u42 Z2141 42) u44 44) u58 58),(R Z3233 u64 64),(R (R Z1054 u69 69) u93 93)⟩,⟨(R u121 Z1258 121),(R u112 (R u108 Z2478 108) 112),Z3509,(R u121 Z1258 121)⟩⟩,⟨⟨(R u29 Z599 29),Z1566,Z2776,Z3839⟩,⟨(R Z866 u2 2),(R Z1901 u69 69),(R u57 Z2922 57),(R Z866 u2 2)⟩,⟨(R u70 Z1099 70),Z2301,(R u112 Z3298 112),(R u70 Z1099 70)⟩,⟨Z1348,(R u121 Z2531 121),Z3570,Z1348⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u29 Z1450 29),(R (R u115 Z2642 115) u123 123),Z3654⟩,⟨(R u70 Z676 70),Z1634,Z2805,(R (R Z4060 u60 60) u124 124)⟩,⟨Z926,(R u7 Z1967 7),(R u57 Z3122 57),Z926⟩,⟨Z1163,Z2365,Z3372,Z1163⟩⟩,⟨⟨(R u65 Z402 65),Z1496,Z2721,Z3733⟩,⟨(R u71 Z723 71),(R u42 Z1701 42),(R u115 Z2843 115),(R (R Z4165 u60 60) u124 124)⟩,⟨Z990,(R u112 Z2051 112),(R Z3183 u58 58),Z990⟩,⟨(R Z1210 u72 72),(R u107 Z2419 107),Z3446,(R Z1210 u72 72)⟩⟩,⟨⟨(R u12 Z480 12),(R u29 Z1538 29),Z2758,Z3805⟩,⟨(R u1 Z802 1),Z1860,Z2892,(R u1 Z802 1)⟩,⟨(R u6 Z1069 6),(R u108 (R u107 Z2203 107) 108),Z3237,(R u6 Z1069 6)⟩,⟨(R (R Z1292 u28 28) u58 58),(R u57 Z2496 57),Z3515,(R (R Z1292 u28 28) u58 58)⟩⟩,⟨⟨Z619,Z1578,Z2782,Z3861⟩,⟨Z875,(R u6 Z1912 6),(R u121 Z2939 121),Z875⟩,⟨Z1110,Z2325,Z3305,Z1110⟩,⟨Z1365,(R (R Z2562 u52 52) u58 58),Z3579,Z1365⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1481,(R u115 Z2674 115),Z3661⟩,⟨Z686,Z1638,Z2810,Z4075⟩,⟨(R u115 Z937 115),(R u71 Z1994 71),(R u121 Z3136 121),(R u115 Z937 115)⟩,⟨Z1176,Z2382,Z3380,Z1176⟩⟩,⟨⟨(R u42 (R u12 Z425 12) 42),Z1519,Z2730,Z3756⟩,⟨(R u71 Z732 71),Z1725,Z2847,(R u71 Z732 71)⟩,⟨(R Z1002 u68 68),(R u57 (R u42 Z2072 42) 57),(R Z3205 u122 122),(R Z1002 u68 68)⟩,⟨(R u57 (R u29 Z1223 29) 57),(R u107 Z2427 107),Z3471,(R u57 (R u29 Z1223 29) 57)⟩⟩,⟨⟨(R u107 Z519 107),(R u29 Z1545 29),Z2762,Z3826⟩,⟨(R u65 Z824 65),(R Z1875 u5 5),Z2907,(R u65 Z824 65)⟩,⟨(R u6 Z1077 6),(R u107 Z2214 107),(R Z3258 u123 123),(R u6 Z1077 6)⟩,⟨(R Z1317 u122 122),(R Z2511 u51 51),Z3530,(R Z1317 u122 122)⟩⟩,⟨⟨(R u6 Z641 6),(R Z1583 u93 93),Z2786,Z3874⟩,⟨Z882,(R u70 Z1938 70),(R u121 Z2943 121),Z882⟩,⟨(R u7 Z1127 7),Z2329,Z3318,(R u7 Z1127 7)⟩,⟨(R Z1373 u123 123),(R (R Z2567 u52 52) u58 58),Z3595,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u29 Z1485 29),(R (R Z2699 u100 100) u124 124),Z3690⟩,⟨(R u7 Z700 7),(R u65 Z1670 65),Z2821,Z4138⟩,⟨Z951,(R u71 Z2003 71),(R u121 Z3148 121),Z951⟩,⟨Z1193,(R u112 (R u107 Z2409 107) 112),Z3386,Z1193⟩⟩,⟨⟨(R u42 (R u12 Z434 12) 42),Z1525,Z2750,Z3775⟩,⟨(R (R Z763 u8 8) u48 48),(R (R (R Z1772 u3 3) u43 43) u51 51),Z2859,(R (R Z763 u8 8) u48 48)⟩,⟨(R u29 Z1019 29),(R u121 Z2107 121),(R Z3210 u122 122),(R u29 Z1019 29)⟩,⟨(R u121 Z1246 121),(R u112 (R u108 Z2472 108) 112),Z3498,(R u121 Z1246 121)⟩⟩,⟨⟨(R (R (R u12 Z553 12) u28 28) u44 44),(R u29 Z1550 29),Z2767,Z3832⟩,⟨Z847,Z1890,Z2911,Z847⟩,⟨(R u70 Z1091 70),Z2280,(R Z3263 u123 123),(R u70 Z1091 70)⟩,⟨(R Z1321 u122 122),(R u121 Z2523 121),Z3564,(R Z1321 u122 122)⟩⟩,⟨⟨(R u6 Z651 6),(R (R Z1609 u28 28) u64 64),Z2791,Z3879⟩,⟨(R Z892 u66 66),(R u70 Z1947 70),Z3105,(R Z892 u66 66)⟩,⟨(R u71 Z1144 71),Z2337,Z3325,(R u71 Z1144 71)⟩,⟨Z1406,(R Z2589 u122 122),Z3615,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u29 Z1430 29),(R u115 Z2630 115),Z3644⟩,⟨(R u70 Z670 70),Z1623,Z2797,Z3884⟩,⟨(R (R Z921 u3 3) u51 51),Z1958,(R u57 Z3116 57),(R (R Z921 u3 3) u51 51)⟩,⟨(R u71 Z1153 71),(R u112 Z2358 112),Z3337,(R u71 Z1153 71)⟩⟩,⟨⟨(R u1 Z376 1),(R u29 Z1491 29),Z2707,Z3712⟩,⟨(R u71 Z717 71),Z1687,(R u115 Z2839 115),(R (R Z4159 u60 60) u124 124)⟩,⟨Z978,(R u36 Z2023 36),(R (R Z3180 u58 58) u64 64),Z978⟩,⟨Z1202,(R u112 (R u107 Z2415 107) 112),Z3434,Z1202⟩⟩,⟨⟨Z474,(R u29 Z1535 29),Z2755,Z3783⟩,⟨Z792,(R (R (R u36 Z1823 36) u44 44) u52 52),Z2887,Z792⟩,⟨Z1057,(R (R u42 Z2142 42) u58 58),(R Z3234 u64 64),Z1057⟩,⟨(R Z1263 u93 93),(R u112 Z2485 112),Z3510,(R Z1263 u93 93)⟩⟩,⟨⟨(R Z602 u5 5),Z1567,Z2779,Z3840⟩,⟨(R Z868 u2 2),(R Z1902 u69 69),(R u57 Z2926 57),(R Z868 u2 2)⟩,⟨(R u70 Z1100 70),Z2302,Z3299,(R u70 Z1100 70)⟩,⟨Z1354,Z2541,Z3572,Z1354⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u29 Z1451 29),(R (R u115 Z2644 115) u123 123),Z3656⟩,⟨(R u70 Z677 70),Z1635,Z2806,Z4064⟩,⟨(R u115 Z928 115),(R u7 Z1968 7),(R u57 (R u29 Z3123 29) 57),(R u115 Z928 115)⟩,⟨Z1170,(R u112 Z2369 112),Z3373,Z1170⟩⟩,⟨⟨(R u65 Z405 65),Z1499,Z2722,Z3737⟩,⟨(R u71 Z726 71),(R u42 (R u36 Z1704 36) 42),(R u115 Z2844 115),(R (R Z4166 u60 60) u124 124)⟩,⟨(R Z998 u68 68),(R (R Z2060 u72 72) u100 100),Z3192,(R Z998 u68 68)⟩,⟨(R Z1212 u72 72),(R u107 Z2420 107),Z3467,(R Z1212 u72 72)⟩⟩,⟨⟨Z486,Z1541,Z2759,Z3806⟩,⟨(R u1 Z804 1),Z1866,Z2901,(R u1 Z804 1)⟩,⟨(R u6 Z1073 6),(R u108 (R u107 Z2205 107) 108),Z3239,(R u6 Z1073 6)⟩,⟨(R (R Z1293 u28 28) u58 58),(R u57 Z2497 57),Z3517,(R (R Z1293 u28 28) u58 58)⟩⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z1579,Z2783,Z3866⟩,⟨Z876,(R u6 Z1914 6),(R u121 Z2940 121),Z876⟩,⟨(R u7 Z1116 7),Z2326,(R u112 Z3306 112),(R u7 Z1116 7)⟩,⟨(R Z1370 u123 123),(R (R Z2563 u52 52) u58 58),Z3589,(R Z1370 u123 123)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u29 Z1482 29),(R u115 Z2677 115),Z3663⟩,⟨(R u7 Z691 7),Z1639,Z2814,(R (R Z4099 u60 60) u124 124)⟩,⟨(R u115 Z939 115),(R u71 Z1997 71),(R u121 Z3137 121),(R u115 Z939 115)⟩,⟨Z1178,Z2396,Z3382,Z1178⟩⟩,⟨⟨(R u42 Z428 42),Z1520,Z2747,Z3757⟩,⟨Z735,(R (R (R Z1741 u66 66) u100 100) u106 106),(R u115 Z2849 115),Z735⟩,⟨(R Z1003 u68 68),(R u121 (R u107 Z2102 107) 121),(R Z3206 u122 122),(R Z1003 u68 68)⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u112 Z2463 112),Z3472,(R u57 (R u29 Z1229 29) 57)⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),(R u29 Z1546 29),Z2764,Z3827⟩,⟨(R u65 Z830 65),Z1879,Z2908,(R u65 Z830 65)⟩,⟨Z1079,(R (R u107 Z2222 107) u123 123),(R Z3259 u123 123),Z1079⟩,⟨(R Z1318 u122 122),(R u121 (R u115 Z2516 115) 121),Z3534,(R Z1318 u122 122)⟩⟩,⟨⟨(R u6 Z642 6),(R Z1584 u93 93),Z2787,Z3875⟩,⟨Z884,(R u70 Z1940 70),(R u121 Z2944 121),Z884⟩,⟨(R u7 Z1129 7),(R u42 Z2334 42),Z3319,(R u7 Z1129 7)⟩,⟨(R Z1374 u123 123),Z2580,Z3596,(R Z1374 u123 123)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u29 Z1486 29),Z2700,Z3696⟩,⟨(R u7 Z701 7),(R u65 Z1673 65),(R u115 Z2833 115),Z4148⟩,⟨Z952,(R u71 Z2004 71),(R Z3155 u93 93),Z952⟩,⟨Z1194,(R u112 Z2411 112),Z3388,Z1194⟩⟩,⟨⟨(R u42 (R u12 Z437 12) 42),Z1526,Z2751,Z3776⟩,⟨(R u112 Z769 112),(R u107 Z1783 107),Z2863,(R u112 Z769 112)⟩,⟨(R u29 Z1022 29),(R u121 Z2109 121),Z3211,(R u29 Z1022 29)⟩,⟨(R u121 Z1251 121),(R u112 (R u108 Z2473 108) 112),Z3501,(R u121 Z1251 121)⟩⟩,⟨⟨Z580,Z1552,Z2768,Z3833⟩,⟨Z856,Z1892,(R u57 Z2919 57),Z856⟩,⟨(R u70 Z1093 70),Z2291,Z3292,(R u70 Z1093 70)⟩,⟨Z1322,(R u121 (R u115 Z2525 115) 121),Z3566,Z1322⟩⟩,⟨⟨(R u70 Z661 70),(R (R Z1610 u28 28) u64 64),Z2792,Z3880⟩,⟨(R Z894 u66 66),(R u70 Z1949 70),(R u57 Z3106 57),(R Z894 u66 66)⟩,⟨(R u71 Z1146 71),Z2339,Z3328,(R u71 Z1146 71)⟩,⟨Z1412,(R Z2591 u122 122),Z3616,Z1412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476951 ok2476951)
