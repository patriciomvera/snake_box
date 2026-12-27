import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 286739) (lf 13624729795) (lf 131407411962027) (lf 15033573472)) (node (lf 10134659219) (lf 14966989007) (lf 1153054011597390000) (lf 17046683702)) (node (lf 10671579287) (lf 15101272279) (lf 1157563659344281824) (lf 138555109113976)) (node (lf 1387141674337476644) (lf 12986944728738600517712) (lf 1089576) (lf 1387141674337476644))) (node (node (lf 1613957) (lf 56630687948871) (lf 139104127639781) (lf 98966247473176)) (node (lf 6641530511650192507012) (lf 8855378520966094717072) (lf 140754200477912) (lf 126457259802696)) (node (lf 124256223805603) (lf 122610379350219) (lf 3178801) (lf 124256223805603)) (node (lf 66524279136297) (lf 15772475619) (lf 16644087928) (lf 66524279136297))) (node (node (lf 9887797121271134814212) (lf 119311039013061) (lf 9298240007367613317292) (lf 14362001448)) (node (lf 88520954912905) (lf 14832836757) (lf 141304224653533) (lf 125358956118106)) (node (lf 102816082649251) (lf 139103053766813) (lf 3424599) (lf 102816082649251)) (node (lf 105015911211163) (lf 131407143297191) (lf 14362001415) (lf 105015911211163))) (node (node (lf 1433745) (lf 1053955576194228418) (lf 140203773485263) (lf 126455917625396)) (node (lf 837756402579759250) (lf 122609976533143) (lf 1153061708850118846) (lf 131956697071716)) (node (lf 7449600047) (lf 123710025195679) (lf 3449251) (lf 7449600047)) (node (lf 8523341879) (lf 6912811049) (lf 16912449543) (lf 8523341879)))) (node (node (node (lf 1597573) (lf 13490495683) (lf 1071986469458493610) (lf 15436226662)) (node (lf 945840594210685075) (lf 14966972615) (lf 16510632146) (lf 123157785346106)) (node (lf 14966579351) (lf 136904298930391) (lf 3449251) (lf 14966579351)) (node (lf 12349513876) (lf 141302345490653) (lf 13422862408) (lf 12349513876))) (node (node (lf 581639) (lf 118211393167559) (lf 139104127639725) (lf 119856968712216)) (node (lf 47832447049751) (lf 1728707) (lf 1040509) (lf 138551887888456)) (node (lf 56628540203047) (lf 122610245001371) (lf 3359031) (lf 56628540203047)) (node (lf 8120639541) (lf 15772442787) (lf 1187975) (lf 8120639541))) (node (node (lf 1286277) (lf 972888033719779464) (lf 132507192090855) (lf 15435874344)) (node (lf 7969822190145161576596) (lf 120960776290452) (lf 16980476124) (lf 136354072559706)) (node (lf 837765199746654370) (lf 16980353181) (lf 3318163) (lf 837765199746654370)) (node (lf 12550750362) (lf 1108012517094375590) (lf 15033171975) (lf 12550750362))) (node (node (lf 1695879) (lf 14832738507) (lf 8855513644349823500462) (lf 138550545711156)) (node (lf 10805813403) (lf 9076770979996205891734) (lf 141304359002361) (lf 128658296356966)) (node (lf 11745452199) (lf 140202833862863) (lf 3219847) (lf 11745452199)) (node (lf 140200551866527) (lf 8121000009) (lf 10201735192) (lf 140200551866527)))) (node (node (node (lf 1335443) (lf 15369576645) (lf 62129722712165) (lf 16107315312)) (node (lf 10182728842672787832836) (lf 53331750412361) (lf 17114783975) (lf 131953878499386)) (node (lf 6509830173) (lf 16711950553) (lf 3211535) (lf 6509830173)) (node (lf 1396146674501730326) (lf 9445746397716005191888) (lf 15033475168) (lf 1396146674501730326))) (node (node (lf 1630343) (lf 127008023044291) (lf 139104396091597) (lf 131951596797976)) (node (lf 711652314142883974) (lf 14430134419) (lf 1040491) (lf 125358687682646)) (node (lf 126455515504774) (lf 999919527894007962) (lf 3506487) (lf 126455515504774)) (node (lf 8120639529) (lf 15839568098) (lf 1105960) (lf 8120639529))) (node (node (lf 1679517) (lf 129206509478091) (lf 140203907735783) (lf 16912449576)) (node (lf 120407194837147) (lf 1761367) (lf 141304358953183) (lf 126458870415456)) (node (lf 3288703013) (lf 69825498701915) (lf 3514795) (lf 3288703013)) (node (lf 4094074925) (lf 8121016421) (lf 15435874311) (lf 4094074925))) (node (node (lf 927837191354318982) (lf 14832738501) (lf 1974385) (lf 14630469686)) (node (lf 14832378013) (lf 53332287348809) (lf 141304358969569) (lf 139653412798566)) (node (lf 16040452263) (lf 140202699612367) (lf 3539325) (lf 16040452263)) (node (lf 1441185969646010416) (lf 8121098281) (lf 1187894) (lf 1441185969646010416)))) (node (node (node (lf 1089541) (lf 47833655337027) (lf 132507057873125) (lf 16912621692)) (node (lf 12147925139) (lf 132505178595529) (lf 206716306915384) (lf 117661166649416)) (node (lf 1008894837821505680) (lf 16711884953) (lf 3375385) (lf 1008894837821505680)) (node (lf 31339772813337) (lf 15504023779) (lf 15436128358) (lf 31339772813337))) (node (node (lf 237585) (lf 8486466157489772093574) (lf 9298240007368016167116) (lf 12080021544)) (node (lf 84628054252196339615170568) (lf 14564352149) (lf 876603) (lf 136353804124246)) (node (lf 129204361732267) (lf 14832853197) (lf 3440961) (lf 129204361732267)) (node (lf 12416614552) (lf 1892455) (lf 1105974) (lf 12416614552))) (node (node (lf 385041) (lf 129206509461699) (lf 140203907735727) (lf 117659824472116)) (node (lf 102815008776339) (lf 1540279456911376406) (lf 140204310388927) (lf 138553498501216)) (node (lf 15906250925) (lf 69825364451415) (lf 3252619) (lf 15906250925)) (node (lf 1564735) (lf 7584145481) (lf 16107044871) (lf 1564735))) (node (node (lf 1187977) (lf 6376005711) (lf 1153054011731837104) (lf 15704342582)) (node (lf 10805829787) (lf 48934106505241) (lf 141304224686305) (lf 139653681234026)) (node (lf 132503030849709) (lf 8265145767599913156766) (lf 1089543) (lf 132503030849709)) (node (lf 13356277955) (lf 131407546245291) (lf 13422960712) (lf 13356277955))))) (node (node (node (node (lf 9518817198302440767492) (lf 15235342531) (lf 129207851638955) (lf 15301640209)) (node (lf 10403094675) (lf 13893198023) (lf 2023651) (lf 109963645616186)) (node (lf 12819095707) (lf 14564384969) (lf 3195139) (lf 139654620758136)) (node (lf 1387141674337476628) (lf 12986944728738600517664) (lf 12080685108) (lf 1387141674337476628))) (node (node (lf 73735) (lf 113812943986883) (lf 130307900350669) (lf 10200989720)) (node (lf 1237015) (lf 8855446076609906966672) (lf 140754200477880) (lf 128656283091016)) (node (lf 55528894308389) (lf 122610379350171) (lf 3375413) (lf 55528894308389)) (node (lf 66524279136281) (lf 15504007363) (lf 16912449541) (lf 66524279136281))) (node (node (lf 1286289) (lf 972891882211819716) (lf 69826572574823) (lf 14630469672)) (node (lf 101715094446217) (lf 14832672917) (lf 140754468831452) (lf 126458467762266)) (node (lf 129204361715875) (lf 16980386013) (lf 3473751) (lf 129204361715875)) (node (lf 12752216234) (lf 1108016365720846534) (lf 14362402902) (lf 12752216234))) (node (node (lf 1695889) (lf 7315529805) (lf 140203773485231) (lf 128654940913716)) (node (lf 981871590655615122) (lf 9076798002144061571270) (lf 1153061708849987774) (lf 136354743648356)) (node (lf 11879702699) (lf 123710025162959) (lf 3506553) (lf 11879702699)) (node (lf 69823216705591) (lf 8121098341) (lf 16912539772) (lf 69823216705591)))) (node (node (node (lf 1204359) (lf 125907840311491) (lf 1062978719843958954) (lf 15704342545)) (node (lf 1220629) (lf 16040714439) (lf 17114800375) (lf 125356808634426)) (node (lf 14966841503) (lf 136903762043081) (lf 3547567) (lf 14966841503)) (node (lf 1482900) (lf 141302345490649) (lf 14362386518) (lf 1482900))) (node (node (lf 1122439) (lf 127007486189767) (lf 139104396091621) (lf 123155503644696)) (node (lf 118207768879251) (lf 1728659) (lf 1024107) (lf 139651399532616)) (node (lf 88859811084653856798556166) (lf 999920078253867210) (lf 3408183) (lf 88859811084653856798556166)) (node (lf 66524279119913) (lf 1876069) (lf 10200743943) (lf 66524279119913))) (node (node (lf 1417349) (lf 972891882211819656) (lf 140203907735787) (lf 15704342568)) (node (lf 7969822190145161576584) (lf 118761350267028) (lf 140754468831452) (lf 138553095848026)) (node (lf 1053937981860438178) (lf 9298167940976811278492) (lf 3375457) (lf 1053937981860438178)) (node (lf 104466155389082) (lf 1108016365720617126) (lf 15033491552) (lf 104466155389082))) (node (node (lf 1433759) (lf 15906480331) (lf 9372026984762365821102) (lf 139650057355316)) (node (lf 10537361557) (lf 9076798002144061472918) (lf 141304359002353) (lf 131956831289446)) (node (lf 12819226795) (lf 140202833862815) (lf 3391869) (lf 12819226795)) (node (lf 105015844126878) (lf 8120999977) (lf 327697) (lf 105015844126878)))) (node (node (node (lf 1597587) (lf 15369609413) (lf 68727060930667) (lf 16643981329)) (node (lf 86321931657363) (lf 53331750395977) (lf 17114783959) (lf 136351925076026)) (node (lf 6509830169) (lf 15101272217) (lf 3244303) (lf 6509830169)) (node (lf 11437260579666835849238) (lf 8302034753247350751392) (lf 15301640197) (lf 11437260579666835849238))) (node (node (lf 40134926082057) (lf 127008023109831) (lf 139104396091565) (lf 136349643374616)) (node (lf 963857191877664902) (lf 14698569923) (lf 1040475) (lf 126458199326806)) (node (lf 26940786663461) (lf 1810525) (lf 3522871) (lf 26940786663461)) (node (lf 8120639513) (lf 15369781444) (lf 12080021511) (lf 8120639513))) (node (node (lf 1679533) (lf 129206375243971) (lf 132507192058063) (lf 17046683688)) (node (lf 102814874558611) (lf 1540282755513507910) (lf 141304358953151) (lf 128657893703776)) (node (lf 4094009381) (lf 53332690001999) (lf 3457383) (lf 4094009381)) (node (lf 4094074909) (lf 6913040457) (lf 15436144742) (lf 4094074909))) (node (node (lf 270353) (lf 15906480325) (lf 141303419363537) (lf 15033172022)) (node (lf 14832345237) (lf 66526963769431) (lf 141304358904033) (lf 131957099724906)) (node (lf 16040583343) (lf 140202699612319) (lf 3359103) (lf 16040583343)) (node (lf 1441185969646010400) (lf 7583899689) (lf 12482723857) (lf 1441185969646010400)))) (node (node (node (lf 172037) (lf 47834058006599) (lf 139104396091627) (lf 17046683665)) (node (lf 10537345173) (lf 132505178579145) (lf 141303956299993) (lf 119860189937736)) (node (lf 1008894837821472912) (lf 136904298930377) (lf 3490073) (lf 1008894837821472912)) (node (lf 3825655849) (lf 15772459235) (lf 15704342533) (lf 3825655849))) (node (node (lf 368657) (lf 8486466157489704943750) (lf 9298240007368016167084) (lf 442408)) (node (lf 84628054252200188107210760) (lf 14832787653) (lf 745531) (lf 138552827412566)) (node (lf 102815948431523) (lf 16980353243) (lf 3522881) (lf 102815948431523)) (node (lf 16644513972) (lf 61029808136231) (lf 12483354682) (lf 16644513972))) (node (node (lf 647185) (lf 129207314800843) (lf 140203773485287) (lf 119858847760436)) (node (lf 120407194820755) (lf 12617996333166656798742) (lf 140204310257855) (lf 139653010145376)) (node (lf 129754184655018) (lf 123710025195735) (lf 3375481) (lf 129754184655018)) (node (lf 4228341815) (lf 7584145449) (lf 16107233392) (lf 4228341815))) (node (node (lf 1319057) (lf 7449731143) (lf 1085498367919390896) (lf 16107044918)) (node (lf 10805829783) (lf 66526426882073) (lf 141303956250849) (lf 136355548954736)) (node (lf 97318457409680) (lf 9371954918371161129118) (lf 1089553) (lf 97318457409680)) (node (lf 13624713411) (lf 130307900334251) (lf 14362484822) (lf 13624713411))))) (node (node (node (node (lf 1204357) (lf 15235375299) (lf 1071986469458690250) (lf 15302008932)) (node (lf 10403111059) (lf 14966972619) (lf 2023635) (lf 117660227125306)) (node (lf 14966579355) (lf 16711885015) (lf 3219847) (lf 139654889193596)) (node (lf 1507509) (lf 12986944728738332016672) (lf 1089590) (lf 1507509))) (node (node (lf 188423) (lf 118210990497987) (lf 130307900350637) (lf 102264782405656)) (node (lf 47832447000599) (lf 1761491) (lf 136905708208312) (lf 131954818023496)) (node (lf 56628540153895) (lf 121510733439131) (lf 3391797) (lf 56628540153895)) (node (lf 3825639465) (lf 15504007331) (lf 16912523388) (lf 3825639465))) (node (node (lf 1417361) (lf 7969930299079227113608) (lf 69826438324327) (lf 15033172008)) (node (lf 6789122479188201341064) (lf 120960776290500) (lf 17181941996) (lf 128657491050586)) (node (lf 129205167055019) (lf 15101304989) (lf 3490135) (lf 129205167055019)) (node (lf 12752216218) (lf 1108016365720846502) (lf 14630469639) (lf 12752216218))) (node (node (lf 1302663) (lf 14027432139) (lf 140203773452495) (lf 131953475846196)) (node (lf 981886983818403986) (lf 8191327264458147414166) (lf 1153061708313116862) (lf 138553766936676)) (node (lf 11879702695) (lf 140202833862871) (lf 3539321) (lf 11879702695)) (node (lf 69823216672815) (lf 7584129097) (lf 17046683655) (lf 69823216672815)))) (node (node (node (lf 1335431) (lf 15369543875) (lf 1071985919098699946) (lf 15704662122)) (node (lf 29138736029715) (lf 16040845519) (lf 16712130791) (lf 126456320278586)) (node (lf 1318945) (lf 136903762043033) (lf 3195149) (lf 1318945)) (node (lf 1396149973103861798) (lf 141302345474265) (lf 14630469637) (lf 1396149973103861798))) (node (node (lf 1237127) (lf 127008023060679) (lf 132507057823949) (lf 125354526933016)) (node (lf 118208171548823) (lf 14698602707) (lf 1024091) (lf 119861129461846)) (node (lf 127005338427555) (lf 999920078253867162) (lf 3424567) (lf 127005338427555)) (node (lf 66524279119897) (lf 130307497681093) (lf 10201653272) (lf 66524279119897))) (node (node (lf 1679493) (lf 972891882211803272) (lf 132507192090831) (lf 16107044904)) (node (lf 7969822190145161560200) (lf 120960373522580) (lf 2089087) (lf 139652607492186)) (node (lf 1053944579064430763) (lf 1826911) (lf 3440993) (lf 1053944579064430763)) (node (lf 4094124085) (lf 9076870067985174806694) (lf 15301640199) (lf 4094124085))) (node (node (lf 1695903) (lf 14027432133) (lf 9372026984762097385646) (lf 12482723894)) (node (lf 14832345243) (lf 9076798001593970114710) (lf 141304359002337) (lf 136354877866086)) (node (lf 16040452267) (lf 140202699612375) (lf 3416479) (lf 16040452267)) (node (lf 139650795946142) (lf 6778593321) (lf 1187880) (lf 139650795946142)))) (node (node (node (lf 1597603) (lf 8412634141899923931268) (lf 68726792478821) (lf 16644186232)) (node (lf 10268876947) (lf 62128917192777) (lf 16577781975) (lf 138550948364346)) (node (lf 123705863938201) (lf 16711885001) (lf 3293455) (lf 123705863938201)) (node (lf 1515577) (lf 9445746397716005126304) (lf 15301910628) (lf 1515577))) (node (node (lf 684626317392527492) (lf 7896134315035445444742) (lf 139104127590605) (lf 138548666662936)) (node (lf 963857191810515078) (lf 14698569875) (lf 1040443) (lf 128657222615126)) (node (lf 3288670247) (lf 68725987057755) (lf 3375425) (lf 3288670247)) (node (lf 66524279021593) (lf 129757741859012) (lf 12080701492) (lf 66524279021593))) (node (node (lf 918828892453732484) (lf 129207314784459) (lf 132507192058031) (lf 12080037940)) (node (lf 120407060603027) (lf 12617996333166656798742) (lf 141304358887647) (lf 131956428636256)) (node (lf 11879686315) (lf 69825498701911) (lf 3309935) (lf 11879686315)) (node (lf 8389107765) (lf 6913040425) (lf 15704342535) (lf 8389107765))) (node (node (lf 401425) (lf 15906611405) (lf 141303419347121) (lf 15301640246)) (node (lf 990879889489084564) (lf 53332287348761) (lf 141304224751857) (lf 136355146301546)) (node (lf 7583703081) (lf 140202699579599) (lf 3383707) (lf 7583703081)) (node (lf 1441185969377509408) (lf 8120770601) (lf 12483436602) (lf 1441185969377509408)))) (node (node (node (lf 1122437) (lf 56630687899719) (lf 132507057873101) (lf 17046839422)) (node (lf 12147957909) (lf 132506252353737) (lf 141303956299961) (lf 123158724870216)) (node (lf 2617548835) (lf 136903761928345) (lf 3522841) (lf 2617548835)) (node (lf 3825655833) (lf 15369789635) (lf 15704563818) (lf 3825655833))) (node (node (lf 630801) (lf 1646665) (lf 9298240007368015970476) (lf 12482723880)) (node (lf 101715094462613) (lf 14832787605) (lf 2072701) (lf 139652339056726)) (node (lf 129204227498147) (lf 14832853149) (lf 3547567) (lf 129204227498147)) (node (lf 16644513944) (lf 1612349146650951718) (lf 13422362631) (lf 16644513944))) (node (node (lf 9961593105864873607174) (lf 129207314768067) (lf 131407411994831) (lf 123157382692916)) (node (lf 120409073901723) (lf 1540282755446259734) (lf 140203773386943) (lf 126459138850916)) (node (lf 1433647) (lf 123710025195727) (lf 3408249) (lf 1433647)) (node (lf 4228309039) (lf 8121016393) (lf 16643981319) (lf 4228309039))) (node (node (lf 1450129) (lf 14027448523) (lf 9445818464107209818288) (lf 16643981366)) (node (lf 12819112095) (lf 66526963769417) (lf 1157564759124345056) (lf 138554572243056)) (node (lf 131953275027600) (lf 9371954918370892693662) (lf 1187973) (lf 131953275027600)) (node (lf 14161584323) (lf 130307900137643) (lf 14630920282) (lf 14161584323))))) (node (node (node (node (lf 1335429) (lf 8338874188302428700867) (lf 1071986469458690218) (lf 15435874321)) (node (lf 14161240211) (lf 16040714443) (lf 1859795) (lf 119859250413626)) (node (lf 12819095703) (lf 14564384921) (lf 3416479) (lf 12819095703)) (node (lf 12349513876) (lf 12986944727638820388896) (lf 12483338298) (lf 12349513876))) (node (node (lf 319495) (lf 127007083520195) (lf 139104127639757) (lf 117657945423896)) (node (lf 47832446984211) (lf 1794259) (lf 140754200232120) (lf 136352864600136)) (node (lf 56628540137507) (lf 121510733373595) (lf 3424565) (lf 56628540137507)) (node (lf 3825639449) (lf 15772442819) (lf 17046741118) (lf 3825639449))) (node (node (lf 1679505) (lf 936859236700815496) (lf 110620845065368920025317422) (lf 15301640232)) (node (lf 7969714099905612644488) (lf 990910679371776148) (lf 17181941980) (lf 131956025983066)) (node (lf 129205167022243) (lf 16980353229) (lf 3539287) (lf 129205167022243)) (node (lf 104466155389082) (lf 1071983720075411622) (lf 14630838362) (lf 104466155389082))) (node (node (lf 1433735) (lf 13758980293) (lf 140203773452463) (lf 136351522422836)) (node (lf 6241361941) (lf 9076798002144061571222) (lf 1148553160883421374) (lf 139653278580836)) (node (lf 12819243183) (lf 123710025162911) (lf 3187075) (lf 12819243183)) (node (lf 140200551866543) (lf 7584129065) (lf 17046757502) (lf 140200551866543)))) (node (node (node (lf 1597575) (lf 13758963909) (lf 1941613) (lf 16107044881)) (node (lf 29139004497941) (lf 1712209) (lf 16712130775) (lf 128655343566906)) (node (lf 6509830175) (lf 15101272265) (lf 3162383) (lf 6509830175)) (node (lf 1396149973103861782) (lf 141302345474257) (lf 14630821978) (lf 1396149973103861782))) (node (node (lf 1368199) (lf 127007486173379) (lf 132507057823917) (lf 126454038577176)) (node (lf 118208171532435) (lf 14430134467) (lf 1024059) (lf 123159664394326)) (node (lf 95668720124038) (lf 990912328639266970) (lf 3473719) (lf 95668720124038)) (node (lf 3825541145) (lf 129757741859012) (lf 327687) (lf 3825541145))) (node (node (lf 1417373) (lf 113813212455107) (lf 132507192090799) (lf 16643981352)) (node (lf 102815008792731) (lf 120960776175764) (lf 1720444884026638398) (lf 125359358771296)) (node (lf 1417261) (lf 53332690034775) (lf 3490145) (lf 1417261)) (node (lf 8389107771) (lf 7584145509) (lf 15301927012) (lf 8389107771))) (node (node (lf 1695919) (lf 15906513101) (lf 9372022478413690945710) (lf 13422362678)) (node (lf 10805813397) (lf 1777753) (lf 141304358969585) (lf 138553901154406)) (node (lf 12819226791) (lf 122610245099679) (lf 3441021) (lf 12819226791)) (node (lf 4228358177) (lf 8121098313) (lf 12080783412) (lf 4228358177)))) (node (node (node (lf 873787397950718084) (lf 1630279) (lf 68727060930661) (lf 16912449553)) (node (lf 10537312403) (lf 123709085573321) (lf 2039929) (lf 139650460008506)) (node (lf 725166411895472272) (lf 14564270233) (lf 3195157) (lf 725166411895472272)) (node (lf 3825655861) (lf 9445746396616225063072) (lf 15435874309) (lf 3825655861))) (node (node (lf 900799099506311300) (lf 8486430125394151096454) (lf 139104127590573) (lf 139648178307096)) (node (lf 84628054252200188107210772) (lf 14564352197) (lf 876635) (lf 131955757547606)) (node (lf 102816082665643) (lf 15101305051) (lf 3408193) (lf 102816082665643)) (node (lf 136901614280857) (lf 15839568068) (lf 442375) (lf 136901614280857))) (node (node (lf 253969) (lf 120410416439491) (lf 140203907735759) (lf 102266661453876)) (node (lf 120409073885339) (lf 1540282755513507862) (lf 141304358756543) (lf 136354475212896)) (node (lf 15906218155) (lf 53332690001951) (lf 3482023) (lf 15906218155)) (node (lf 68723570810909) (lf 8121098343) (lf 15704580202) (lf 68723570810909))) (node (node (lf 663569) (lf 8707854109071898132676) (lf 1153054011731837136) (lf 15435874358)) (node (lf 6375858207) (lf 66526426882121) (lf 141304224751841) (lf 138554169589866)) (node (lf 91882494582086001678942224) (lf 140202699579551) (lf 3441023) (lf 91882494582086001678942224)) (node (lf 1441184869865881632) (lf 131407546245323) (lf 13422362641) (lf 1441184869865881632)))) (node (node (node (lf 1220741) (lf 56630687883331) (lf 132507057873069) (lf 10200875032)) (node (lf 12147990677) (lf 8265082710607389065360) (lf 141303956054201) (lf 125357748158536)) (node (lf 11476983971) (lf 9150593986187843141784) (lf 3227943) (lf 11476983971)) (node (lf 8120639543) (lf 15369789603) (lf 16107217008) (lf 8120639543))) (node (node (lf 368669) (lf 119311039013063) (lf 9298226494919463764140) (lf 13422362664)) (node (lf 101715631349911) (lf 14832836805) (lf 1711436585126035516) (lf 123159932829786)) (node (lf 129205167038635) (lf 139103053766861) (lf 3359063) (lf 129205167038635)) (node (lf 1531963) (lf 131407143526599) (lf 13422878792) (lf 1531963))) (node (node (lf 1302673) (lf 981897982156300482) (lf 131407411994799) (lf 125356405981236)) (node (lf 120409073868947) (lf 122610110881991) (lf 1153061708850118878) (lf 128658162139236)) (node (lf 7449468967) (lf 140202833862875) (lf 3424633) (lf 7449468967)) (node (lf 4228309023) (lf 8121016361) (lf 16644104312) (lf 4228309023))) (node (node (lf 1712273) (lf 14027448519) (lf 1153054011731607728) (lf 16912449590)) (node (lf 14966595743) (lf 66526963769369) (lf 1157564758855909600) (lf 139654083887216)) (node (lf 1482805) (lf 1843297) (lf 10201636888) (lf 1482805)) (node (lf 15235326147) (lf 131407411962059) (lf 15033171985) (lf 15235326147))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfbc2fc83650fee010c023836d069606f430a807f00f20c0c126824b042208b438347fd875212223fac29505fa0e020dec4e90fe906260de81888fef010c023836506da0d2c3fb853a8a130bfc28447f78086011c1b2836d069610ac30287f70c2a1d343fdc3d10c111fe60dd809d03791fde021804706ca0db41a584eb0feb124c3f9c30509411fc603f807d08fe130423d47ef80fe01f427a847e8fdb07142fa47eb845a18223f4c11307051f9e14a83808a5b158429647e5883611ba3f1c3a108091f862a285510a611b4e2d4857d07461b4a3efc47f0902114421587dd8c12157e1e886048a1306cc0898499070614242af47db849a17e2043c05f0086021c07147d9814a0b5a3ebc33b098d1f563e786108f931f2416b47b180fe01e41f687b08fa70fa42fc47d184c20cc229dc4eb0989142e285853a8f9f0f9c2f647cd833e17c2099c18d026607c23e2c7c50f9718541f585ec8f9302942f847c58f8a17b2294c5290aea14623e3c3050bf51f1618a83ed0bf1140e2b485028a0b141402e47c380fe01f4023804508a21d340a9c43f08f505460a9815103ed1f0608983848f7f07340f947bd8582062a3ddc1a9039a06023a6c07f00fa13ac3a647b988f618423dbc3010bf51ed61fa85ec8f670f8c30847b1848e17e23d7c2a706591eb626384c5069210c23d5c26f04da0eba3d4c4550f4f04b41e244538466114a3d2c01504620f0c1e48455025d1e7e3cf87a50c7e0f9c34f47a587e60f9432347a38d560fb4373479f8f3e1b823d0c3050d791e7e35283ed0c991e763ce86a107da19223cec3d307aa18fa388c3410e211e6e11583c28f33121c165445388a60f0a3cbc39907651e5604e818a8f270844167479187321daa3c7c1b709451e3622587268e9f1d3c169478b8ac215023c4c5750a7d1e1e18c84a48f0b0d0c2634783873612223c0c2c303151dce15687728eff07e411b477d885a01523bdc41908f51dc610883ae886310c43b847198e32149a3bcc3750eef119426f477582de01c2284c5090a9915b629b85258ada14923b9c35b05cd1dc621980548edf158c28dc5510a351db617784a08ed708441d94445888a0ef23b4c20f058914d629485750a691d9e2af85610a711d2e247874a8ecb0d0c27684c68ec710dc02a476188a213823afc56d0ad51d7618284a48eb70c2c25045238e52148a3acc36f05d91d5615387548eaf09741984755866e0cb22b9c21106860b122acc5750ae5147e2ac851e8ea708441264751862a12823a7c5410ac215da3a6c45108fd154e2a98524830f02740db81868e970a9418282e68e930ecc1d88273085e0152397c28b0e5d1d1e233828b00e11d160a3840c8e8711242064741891a1222397c17300e11c9e24584ef09bd1b4e1d280168aaf0e74397433f867e1b4c2ab84ab0e4e1b6239cc1e703891cbe1cf80168e3b04dc0e34557867e1b4c25586d9096e0cec35f45538ada1572094c5570aa5049e09381290e3a000a288c49303d20ddc273433f8e5e1b6419f8511027e18042c8873904d20d2402a47398e5e1b64288833f07fa1322397c33f0a2205140a386010b96164425484ad0db61afc12e825b002e01c406f873a8a1b0714085832c867f14440a385cb0b220cfc15482ab002d136e052818e867f14440a2813f0c02172c2c884db0a1a1b6c25484b30db21afc06e80df01ae01c4396872500aa101419f828d0655143626d8511028a04fc30085cb0b221cbc36c84ad0d7e037406f80d70e721434396805506561cf613a84048e5f1cbc26484c70e6a108420d84e90e111cbe26d8511027e18042c880ed0e7d136e300851109b60cc435f84b30db612b436c872f0b221cf41a487248e7b1cf426d83310d7e12cc36d84ad0db2101426283a109d613a436886d507ae1b5a39fc34700a91cf62e5860109b60cc435f84b30db6143439dc1e903891cbe0e284c709a613241fd848889b714440a28147027e1cbc35f84b3095a1b6c36c84db07f6131426b81c489b7071426d84888e5f18042e58591065e1ce436d84a90db21cbc1a080548e730dcc1b880708e6b1244398c3a109111cbe19f832f056a0acc00b4711867e0152288c1c90c02164428880df01a61afc25984ad0db61b6439287110989144630085cb0b221cb439880dd01ae070c2888407081a1c9412d86d900e212a439747318e621b5c2c885cb0e5a1afc25686d903861444203841b08421b541f186ce8e6316442e5872d0c02070c0818511081a1cc400b873504b601c439bc16f02411cd635f80e3096612b407686db0db21cce27484c68e6318042e5825d04b21afc03884b30e5f079c36d4511820618042e5859102e601c423082870db6144425484b30db21afc06b87248a2318042e58591081610241d383a9002e037c06c86bf09661b6c286c46308c201c2282c51100830104282850c8e5b0e9c1d480168e57156c394c5750a511c9e25886db098e1c4627584e90daa1c4436b47258852109c02a472384b60dc41954721845a0b8a111c2230e3f095c103471d80ba140c2b485108e37144402e47198a1215ba38bc19f09311c5604c818a8e270264165471187e21912387c09d05951c3617782c504221a7634e86af05fa1a6234ec2f305ee1a72385c19f03521952384c7070dc61bb41e786fa8e0f1c1c36e83d70dc11c1e1e883e30dd5) (ReplayFast.packedGroup 6 0x13bc250440188de11ea021c04305a2021c200843f8c120f6424085f888070ecc3024401810e182418a846c87ff051c0e4432580fe01f4224877a857f0c5439041e388b6137a043c08707420aec2468400810f18341dc84ab0c31010e15d833b00860afc3e3861480870aec15f8615037a17ec24782ad05ce078c171807f00fa018402f8045008615f42d48063008e0ffc055848908061b4c396820301c208dc390843f010e11bc19287b8810f17ec15f8615091e021c25044038fa612221ffc48f06f706e425241e385760cdc30082bf0c2a06f42fd848f055a0b9c030805f0b52018c023837b0bd202c404281e30c3a12242a0833107fe139c2b5808703d5078e24782ad05ce02142f88063008e1f740ec81e3080617d23eec48f055a0b9c04280a30c3217c4266806100be018c02381ed0226067420185f5039e07cc29a818e8807103c0e5848908060cc23e9c72d04061f4215fc5fb07720afa2abc3030aad0afe30c82bf10011f0e1cc84888a6714f42994541802602143e842bf89260afc308807f00fa1504304845108f61f0c1d083c3083208b43e986048f871f0c1cc87dc8a830f441ee86050bf20c0c2a047dd85761f6e24987b7855a122215fc7ff057d1db624a8013046202c417643b986760aea15fc3ef0eda17e215dc2bb0c0a0afc30a83b90f65155e24a85568e9b13ac228849109bd0ee63db85fd0fb61d341dc47db857e185415d87dc890301fc03c85a900c6092c126820904750afe15f87db0902187424584a089031edc26687db05760afc3f486110fce01fc03e806100c61fc43f284808fd318143f383cf0c111f9e24684a08fb71edc27487db0c391f8617887e68fb712cc2fe47cd891e12923dbc7b70bf915061ee8540857717f415d87b7895a18622a0c7210bf10aee15d85410fe218423b6c07f00f20f5c3f5824a8a8315042fc82bf0e4115062a0875387de1852390c07f00f21d4a2a0c76d0f6e184415f85fd037a0ccc25084c10a821c843e4c39907611c8639086088a83128427b86010f6e01fc03c857d0b52018c1d7824d090e0e641ce839f0bf20b2c11b801705c602542fd85e905e215023b6c7b70c220afc03f8079091a1824390824d08d91c86108846d87b217e215dc2bf0eda11b415d86150762018403184c1084211ac234849109410aee3b6846d057e01fc03c806100c60aec210846b0f921c843ed47c984221f32236c06100c60e6c1cc8468857717f415d83b98966187215dc3af0772182424882bb09110ee6031876d00c20ee42368611057e17f40de85a906660d0c30087c90ee217e41da877f05761f7c2fd834f043a1fd42a5c54b05a51f7e24982e28f930bcc2fd84930f6b0a94244476d88561db4224839b0c121edc3da86148f6f10ac03f807d09ea12023dac3dd075e08442fc476d885601fc03e876d07320ebc24084f50c2a08443cac7b50bf11db60308063071a11ba29dc2a505c50e36215853a857f0afc1c687b68ad7124c26f438d857e0e3418886148a7f02940ce87d903c21f840c745138a2601721c6c5fd0a7e0d6430e82bf071a0c3c2fc807f00fa1db42b5847e8edb1e542fc457587360ed22b5c45107ba182229fc2bf0a7e0c4c404453f85de1264177855b0aea14fc15f83130f9217a215fc5fd0086011c1a582bf062e0c642fc861509661c8430e42bf8c020ccc15f8615060a17ec1a7856a8a830d3c3088295070215342b085410f9115ae18285fb05de15ac2f8472b80fe01f43ef42bf896618742f482bf0c020bbc19987cd060617ec1a7872b0ac21db23e6c7210bf11e561f786108edb15343f4472b80fe01e42a082d3042e091a0d6c1ad09311c861ee83ef0c121d34308455f831e1cac24c454f8aa2153a043c619010e12b42fe4557854a1c82043c08709a60a9c2448619100a0a9c0de85a90afa1cb406f833108060722192c2a7037a018c0238325081f004c06f87d0864b16a42be86d30c120f3c2ab8604810f06f40238043010e13a4277848b09e2139c1a5832503891006153848886cb070c2008488810f06f402380430c2a021c27584f30c320d2c402844b09ce120c24881c50c120c9c20284190abd021e30a8611010e12441eb8608810f06f4030805f008a010c27381c3038a0c94071808700220d942444325864a037c244806300c216a42be86d30e5a11a20dec1bd0be10d96200814a837b200c1b281bd00c6017c207838909ae0de4191876c86f701ec03c81b706320dea3b6c7ed0c31103e0de85fb06ca103c30a848b069a0ccc3b6856b09411db6207861506ca122c3b6456b86320c442f486010a0f044c3ec854b0705103e207856b0a0e15740de85fb100e18443e6849907c60bdc302880b0bf1103e1b28333100618644038611069a12ac256860d0bfa0d7c30083ef0a1217e42f4840f097e07543ca85ee881f103c20b860507361dc2403c8030c320d940de806300be201c1c484d706f20c8c3f6c4af0fd9202e03f8079042209341778317093220260d985e8900f0d94401807f00fa11fc2258619100b12ac306454b8f12152a401c1bd00c6017c19d834306f12006254861c8fff0c0c1f785f88fe7123c3f941bd837a0d9630e83650fef12a430c470780fe01e41f5824d042218121bdc09d01990d96031805f06760d0c1bd41bd86ca1fdc3088043008e0db41a581bd0c2a)) (q (ReplayFast.packedGroup 6 0x2216006800f0059220e22483c49103007c01082ce90ff0ba4144877e90fb13e4263487b87c6191a436c0bb10bf14742a34837854e0cdc1644763886a1d8a412c01f00420d0c16747bb86860a94164479987ea1a92398c30f066e0a9c4274133826612d43354537891a12920d7c1af022607d217ec1fb04ce0852099c4af026506fe2468730834b08443cc83b2826712d40df87050266194c27a86ff02ea07340d286e705fa174a0d2c65309ea1bfc0ba81cd034a0bf62928537106d069632984f50dfe06940e6818301161eec17e833b10490bf642f82fc8f77108436dc4b90df10bf616681ab84220fcc3554133896a194c38181ab0e0a1b6c43681cd07d61b9c21582fd0aba14943dd868103b604ca17ec49905fa0f7c355885d0de121e61528303058921de153833b05911c6638c818290eb123433b47cd860a1f32439c31d094921c624685c6905b0734416486f862a213a434c869065521b627f81be90d707340d34869820a0cba433c0eb01060282432c4210991211621083b4837f06fc3f8884481eb025c07a426384c61412431c265053d17be0e7811303e5161e2f7800b001e00342c348618f221bc242fc487076121761cc877090b70a9416540f781ee0d4c38d4859801a151242bc00d0b410a46148838490ab095414f485384220eda428c21107ea17da427c2110589213610682c48aa7154c24c4711898e131421b871090970e6c1d841338ab61594394850b0265212618587e6908f0ea409e8406908b209425a87d70e091556007800b005d111e2aa8471088d210e1cc884188320ec241fc39b084a0ed241ec2850be920ee22483c28c0f181c2e885049073044c05d48378b9e1a02418c399106120d61cd8421076120ce1488504906310ac1d8482f89060eca416c175034a07c2415c399091a0f0a414c2a9041a081a413c55d0e16126203bc725098901ce03b8073070917f62fe800f0016003403845bf82ea16fa412c4b509761b322e9c1cd0ba5208e25a84b30d0d208641088230d7e0d64357482386a20d5435648218db61af41a786cc903f04e4204481d85020a241254623901a080c174461f8c8a0bcc3204241848211ea16dc4ab0b2906d605282da8343068431d81b50c4506860d181a10c3d206e08280e290330fac329421384260ed240bc16d02e2048240ac12d0799204e2818404902312bc255868e901f0a241428206901b00c401682e8901704240594809851208ea403c4ad100712ac36248018f8a18123ffc4ab0df1104e20986f3082a1b823fac06900ca0df23f8c4af09521a5a3f6c2a9074e1222313c20f0489179e31385e68fd7042405a47e987460f0a20bc3e707e21b8a01bc079006d066e0cd863b033a187a0cdc1af0336188a209c413082e1b7a313c6270d5e0bec31547a9859603cc16245db855612220dec1bd0672176a3d2c4ad095e1a1a313c2f305fe189a3b6c5ad05e616d23b0c071066a16b22f3c6d70d720bd431945e3806200bc1e645df880a170c22045db86420cf42e180548baf0a9c12e82550642085416245d3834a048c0c045cf83b6066c0f845cb84ba081a2e3c3150949170e2028157081916fe0ed819b024a063429a81f08b770e8c3b645b9855e1d8200bc59f002d16d62c585c28b6316142dc45a58b4a173a2d6c5910b9516862d085c68b3b169c2df45958b3a16ea2c7c5890b69161e2c185b08ad315fc2d645518b3215a22a4c5950aa115162c085488a7b161c2a240718b1e14f2015c01d005500de00e8036806b007401a400f801e01c2006c00d00e1002e0058070802f176c00b45c38b86005a2dcc5b9002d173e2f180168b97172c00b45c78bbe005a2dfc5e7002d16ee2eb80168b6b16fc00b45b18b6a005a2d6c5ad002d15a62e980168aa3173c00b45498b62005a2a2c5bb002d14f62e3801680cf019c00b406580ca005a018c031002d00be0178016805700ac00b406980d2005a016c02d002d01762a4805c8a2f15a428b451d8a7a147228ac5510a89017628a805c8e8b0ea43a2476d801e1e92093c027024d150615a85408ec3003c3b6440f856a103a3a3c4910ec11cae275872a8e870e943d4417780621d1a048c3a10e8501d603a81768037006c048412b804e04aa3e3c07f0f8d1dfe018877e847700c411d4235806208d211cc031047108de0188236806f00ac01b429f80fe0a7a151c07f05450a8603f82a08143007c050417b80fa05ea0bec07d02f9045e03d8116823701ec08d4035805600d2397c0310e5d02c601680b0816700b40594131805e04c2097c02f025d02d601680b4823301ec08c4215804208522fac2670be9158617d87d8834f044c0d381f288a7125422945278ac2149a3f2c1050389140e20e841f00a90eee09f81c283af055c0a54161877606320afc16102be0632047c08f03ae060a001c50300051f7619983828fa7051c0e142e5890a0b923bec36d09cd148628c80ba887710bc3be44398872014c21d450f80ba143c290473f86921cfa3e3c26f053d1ee60cd81db03191dd601787748ef711643adc1e709c11cb600f802105951b4e247875a8c1b0a9418282c88acf177c038450f8ace143a2fac1fb04c116a636483150d3515f600f802105990aee28084de810f18143e5804385760cec043860900860c542fc848187c217b2021c0430c221fdc30e846f8916) (ReplayFast.packedGroup 6 0x2c00785b085af0a9c45287ae852b17a4006800f001615a2148c6390cc2195433285bf0cad09e639587b280030004442426780021d8a10dc001114101de00080768433000438841f780021552033c00100cd07be00087f483bb000440941bd800206f2032c00100c900b6000802c80d30004034402f800200ba0e9c001101900c6000803083a300042f141c78002188a0bfc0010e7d0546000843a826b0004281412b80021eb208ec00108610436000874880ab000402a40ff80021c9207cc0ed038d03de139821481430c5c05040e784ce097a047c4f90985023607680e280eb0e8424883cc80e3027c0c5404d83aa12fa025c001005e00c41e88551074211241e34049814a02da020c3a108be229a01fc45b09c100861b782e6803f0f3c00b401d869e0b5a00dc32b00330a34202400988c20dc4273400787362112002c4190ae9000e27a87e6800300042c1801f0315000600085a70012001c00284a90b4a12cc458807080030004001857f06320132000c0050012001c07f853d0b0a08642c580210b22000c2bf81970092007c00e85a105e612642ad85650e52142c000801903b2006c07c80c6803700140048007004216442d085850432162c17981970932156c394808e8033161401080030afe065c024801f003a063c051804b018d00062c282190b1600842c88009000e00142d082f3032e12642ad8729034e1e24001857f0af615e418b8589021a077408e80190002029c0c882d705b20d4c10e812b0a25006617984990aca142c2b1854f0ab61e242ae85250af615e400c80f70e36086c16940198af615e428b801b011a143c00c401b822207bc00d81828033145c2bd8009000e0064002803f0036060c0ea81d10b4a0104458829300e20d3c1c2403f807e074c0c181f701ce22a403a411d82fe06ec08681d9023a00140048007021a07642c282190b1600842c885a105e6065c24c855b0f121ca40c881250b32124416b834d069e138c273807108a222c4280411d80420014004800701fe14f4001857f0092007c00e80a3018a03e608c80f9038904362c282190b1600842c88009000e00142d082f3032e12642b2850b0ab61ca4001857f02fe012400f801d031e028c0dd80c50097043408c80fd01f2012a07fc585000615fc0cb8009000e00140ed81cd01fe0bbc18c85a10932156c2b287290a16063409a81f081ff001400480070432162c0108591009a1684179811c809b086401080030afe012400f801d000a122c02684e901fe031c05a87eb020e138a08ec1cd0b0a076c10c858b000615fc0cb801f003a12640a8855b021a1ca404780c6809716140048007000a04740254263860e216a10cc0030afe0c1c440412b8a3e04aa0f9c17303d9077e0a281e70395069e0cb81df0152063a09ac1350b01054624c876703e504760cb81db0f7d023e2c282d1032e00240038005014602d4080818f020e076c025c1c50a790086001857f0012001c0028313104a22ca001c0030b22002400380050042007c0258071054e0cdc166404b8966169c00185910012001c0028765095a1692001c009000e001400185a10b0a065c17f8113035a156c2b287290f12142c02585a5023a06340fa854502ea04942cf85991162023c03883330a120d341a8874d0b4d047600280070012012c2d280030b420bfc2c281ad0ac6153c08981d903c2169c08e8509070e0d344588071069e16d415284930e5a138c18184eb0b120a5400b411d800a001c004804b0b4a161400185a105fe06b42ad87890666023e0048007000a22c42be8071054a162c1a785608097002400380050006168417f8585035a159428585630a9e1574292875f02260dfc0cb81d5011e06040d3815103ba077c08e811305fe15ec2bc80190a1212fc1c3827904c5000e2c2881b03c2169c2c2881b03be077400280070012012c2d281d5115616440898197009a1f7417783150b161624001854d023a0e1c1c184ab052a0d342ca878d0b3d04760048007000a228c3b0408d86a60a42001c0a50af615e400c85270a5a1e2c04681810322086408e800301ee1c6c10d81b4903700140038009009616940ea88ab0b22044c2c2819703e614e43ee852d09b6162a025c009000e001402585b50fbb0c14440404b915616440898585032e012c0248009000e001416882f5014a22c4038834f0a7e0b5c2d385470f16122c27485330a9a063c0ec81db09c6138429e828d10360de40e5806b02960fe43ee84c2915722ac1888005000e0024459c5a5003e20dc25680709103008400f885a809b0124010801f009a0b2c44082a7069502e605c8529032122c6010801f115f0cec456c2a705992096189882491570c4441248a3854e228a454c295070d229e0a2840691470ccc2be47e1821604140e340ff81fe228c08c445587860f2422a812e8b9f05d42e7454b8a961f82452c285065d228e07e84e281ff03fc08c48a1884a108c02a489f81ae0cba44ac48d0de2225435583e10ca5225644f86e70422225244fc48d112d227614e824a913707e411d4899853a0e5a44bc6f107aa194a44ac48d0de2120c32983b307aa1b9a449c0a50c6d22460ab81c8911f073c2df41d7838a07240b581d6911b03fc08b488b895e0cfe19f868891131804006800b0b5920ee1d0883a910f0404058421984320b62046c08d0305))) (q (q (ReplayFast.packedGroup 6 0x1c123ddc0eb01c11ece34e86a70d720bc436b47b180de01b40f547ad8dca0f8c37e479b8c921a3441686608f2b12a425886f68ef31b9437783d50ca11dde1d287408eeb0f6437747678d561bfc1ec86f0826304c4090476389521ffa3afc64d0dc20fac37d474d8e9a199a3a9c4910eed1d3633283e30cbd0ba6303884e831b12541744127824e06323a4c1ed03891cfe02a825503b91cde0808085016901fe159807e82f700340bd455d854e0b5c2fa832e8aa70b34162808b05de154c0c1416388fa058c2ae472f88b6139a396c16f025d1cae05580888e4b19141f886d48af30c0c2bc472187160e2416245ed88ca17b238dc25d08091c46118803088ef0f1c1e4417b8016003c2ce415988fe11dc0ac817a8b6b003c005800d0b690bae28084e285cb0b94175417d82fa10e40ad41f1854e1ebc19580d704aa01520c0c1f10ada0602383c48f060a14ea1c8c397111a0e4234cc4b9096e1a1a320c31508dd18e6211882b078a160408f840c835f05d40d7414382860032311c6b107d6190230ec8170789186623384e08c2b099c26446118392040c07144eb89d604aa304c1850ff2062a303c2a5090e19041f583f50d621dac34c460581c60154081813b0385180604a84808bf717e432383df0db917e61e883eb0c910dbe37283eb0ca1010e021836e84cf010c133421b8086086a03bc04300ed0866021821883bb010c0ee400d80860032005c0430015003e021800e82ff010c0bf41518086054209ac043026904ae021812a823b010c08e4177808605da086c043021917c6021872e80ab010c02a40ff808603fa046c1c90386040c04645ed845601ea2f4c043008e002c007800d006201ea2f1c043067a0ce402a45cf8086003c42b456780860dc41b985668b77121c1398275059916c6241876a8b4f010c00788588b3f03b428b4599810202c22cbc10b0fc905c60b8812e8b2b0ce4197459183c2133a29fc3550a7d162e2c58705095a1b322c5c4a909661b2a2c4c6fd09521bfa2c2c043001a002c007853c89b3120c26c84048293010c22581dd081213841d4816b0291160e02184c7069201da2c0c2830402097a2bfc01504b2052a2bec46709cd145e08085168af7035c0e4457984520b8a2bac06d00de07b22b4c70b0ccd158622b84de806b010c01a455d82aa05ea1c3c25d01be0e1c033455584d20982148c68b0c7a0f5434641cf8cae073c1484551820e07aa28fc331065603b40704517810a0382289c6550c42195c287c19d03b617ba000c04300160002281c1410385099613e8265054512fe0a281c2893705cc234443f80860034007800b0b490f1e0b880478086011a105c3a70415054e0ce81528333066426d41c78906071a127c04301d6015203dc07b078d082e127820a885b165c3034213885a084a0e3c487038d10f624a85ba8863124c3bc4403891a21ca200c3a510290eb61d4843080eb116c03a42bf86021eea15bc48b112908f61ce8828846f0a0c11b40cb875a032a11dc085110d07de021800d0016003c2a840638f360186021800b001e00340e8405f80861dd2023c00d03ed010e2008605008617e4108805f0765010e2008605008612fc023404388021814021804780be0ec2022c2a70e69010e3088753057e01840318045008e10f402184e908d61844201823d08021814106823b054a0adc11a882b087d08ee021861104761234247849b087d010e0218045008e0afc263843c8807017c2008402857f10043028421057d12fe200860508560afe15f8618864b073c2e742bf880218142f684bf0c120afc30a83f10649130e2488488857f17b425f86090802181415f85f907e60c963088325100912fe200860507be0f8430a82bf0bf11006200861d0f9612fc27787d4897f100430e87cb09161f142504481862e0b22236c147080d117e08f812e8837124422883c4880317b41ea860908020fac30a44018fee17b41f683e70bf2184418a8002877f106c2644237840208da1dcc2b3091109e615a80df065908ee02f848882a7078426d407f84ba0caa03ec72909b501e6101823a80bf1004023807d077207fc0a986150c0a01fc03c805f0bf6092c11687fa80bf10040a9861500fa18141df861900be09e2200c07d100109e613c861c87730efc30c807d0772121c30287c5058901f61cc860907360efc30c81530c2a01fc03e806100c60f5c308872b085610021e9c0df03910f2e24382c8877f0efc1cd8804877f18140a987ca875707540c14153890e010c0a98605075621bc2fc43ab82a618141cc84810c11054e1d583cb008e0c542fc81ff07a618243e7861107560e840a983bf0f6217b20a9c07f00fa011402387ef02a50f2e1e5861108be1f3c302445f879618442438043073221bc236860887970f2c277861d09ea1fda21dc0df065d0f2e24184a083ff07fc10a40cb83fe03da02fc05f05ee17e438385ec810f0aa4426407b89060f2a02fc7950e42021c03d82d100fe01e4125821700be12642ad878905a501ee03f807b069a0d541c9860080bf01ec03c805f032a06cc06540cd813a0b22065c5e9019a032c04a80b48517092c44d824c8417108c10584050516081a01fc491007d10c60a3840a870f0ea439b81c286df06dc01a4351854a0d421a9c2b506de036c1964351860a0b1217fc29d061e0e4216cc5f1001a) (ReplayFast.packedGroup 6 0x207e1ea864c8f7f13bc22c84e08f0b002c007800d0b1d18e613782a28c03123431c40e5802203922b5c4f70f090f3619d881e824f0e9c30040a988b615ac1d0803f0862124c26f837700c205ac20687bf04d6017c2c083cc814f063c05480a7024d152e178854a8c730e9431c4605805623c2072c60501c9211619d88de903f21141ab47dd874a130a1c3c3fd070d088e3ee8222902b0b0c4534601890e205229fc2f50a7d120619e84808a77013c40f4301860214ea076c0ed00fd165615586008aff0a9c2ca457d892215f21abc33b11d90b7e14482de842701bc2bf41fb8732084a073c1fb01cd043e1ab810f070521ae43585350331240e15687828d4b1a941f083d90c991a9635283db0c7d14e62968539035e194247ec7b109cd229648182608f7314d43cdc19d11f919961f086468adb1e6c2b688a48ba7193434886eb0dc219942e987b8922b004c15a89090661244e33485bf8b7e1a522e9c5230ba524460058548921f122c45b84df0f62126a451c8a30d1523c6018806911e1223e153833706220b12322c645111e19ca46bc00b11ad08de2478305055a0b9c17182370b3d2436354890b87c219422cfc32b0b3e0cc239ec73d0bbd24261438260920f1cfc30a49058dd61ee633d87b90c99240e1ce848892030cec26c48ff8d1219b434285530c49237e46f88ec91fb076c26d48d980da01ac2344541810a15041988269065920fe41f85e28e7b095439e4579892615e214fc1e9119601920b1c42f11b205420a4c39b089610640a4829f02c523ee13483308fff1ebc45681030f75136626c87ae8e37159c22c81e70e3622fc3ff45c384b6170a3bec4930ef9226e29586930dda226c32748d7801a003c2a448d1823a132a42bc6cf0d6219d42a9862c8fa31b6433f86bb0aa618d232ec65d001e1f422a9c113009106a60e681a90aa51f3e3e786e490ab079c3e98066902710742578812883b107434545a78016215c2d3453d865a1eec16644e58016003c29e44d98f7622b214fc4d906e20a7a0a4c05100a6052226cc44b09be139424184d911a2215200dc3a704ba006a39fc04f11ad14f629e85a48ad70db42b541498e7e052402a45cb8566172a29ec4af0a7923a647486a88bdf1abc35d85ef0d0923e6055802c8293120c12a81488903026c240434181fe0d0426348f7859223b4433855c91eb037c03448f3862e0b12240c2a7090123c615182448b87170c0f8472b854e037c39548638c4a12bc31a447d88fa218c20440cd862e0332477c1350285227e0b581c49113003c444481f826a113c40f471b8fa60a9c38d85a1083e04d412e85e3113d1cae04a872a91db0a9c162414387522344006844f028523ae1d3825d0b8523a6257868291cf15ec12a840a8af715ec02a471b8fa616841d3871a83e3178c0f8441d87d618f213bc41d04aa0a6c107833904ed239600585a691c707140e180d711c10cfe25a833e8b970e9c2e548e1827e0152467c2a7061e233a46fc8ad062e219a17fc33705fd237604c88ac8e1f0c5c38748db85de179c387c2a70e1d235e153809f11ad22e645c870291b3035c3f2c5e30f5d173e0f481e70016079c0f485ce84af095c3f245cf83ee173c1ef85a68ac30dc42b048d78bc60b3246ac2a70bc60b3405082c48447088c03448d38016173a17bc00d001e002c2da82f70b1d234612d844d0809233e19b82c4919b0b14166809d063d232e06f81c484af095c03448c984ae003a463c1c5039205ac0a548c58566003c06e8330918704dc0e142e5806200b417248c186e20dcc30c800e917f0c8c0e248bd82f2056a30cc4910c3122ee0ed868a9173078433e401b856621a400d8881001d22de24584e28ef7122c277877a83df074c0f747ff86e6037c0ef87fe916b078433c48b3827604c2458c0dd03950ca619481c49157005c1f385449153051c0e547cb874a003409687cb00191cfe225873e914f0a9c416855d0bea01b43dd48a58dba19242e986609147191c44786749143005c44782d8913719f43dcc1250f7122560998696911b0c4c0664887896a1a423acc2ad0eb1058e0b184068bff12d425486948037096c00d401984b60062039c0730bfd2216030840103a10206040802c910310140b6840a90e7050c033472f89221cba29dc35b0a75216e33a83cf0cf5216614385f482870ea40a18406909b034406d884d00a920b6195882d065d215e1f58548909b211c03248458aba21dc416c1050f751dce180877290530bf410a82710655197600580e08a27144c32e4825892a0b8a40dc06703d920561d48814902f1aec334867f033218d20e7c1cf0cd103b6159801304ba03b2079c0f3031516fe0e685be902b022403248138dde1c04406c3df0ca120160b5816702b516fe34a867f0dde1bf42df865090031b6417986ba81db0cc4076810301c11fde13c87f706551ffe005828508770ad421d47fb8d2612bc38047f9896a1c123fbc5f503f601a23fac1f904691fbe345869307c61a423f5c1a9032e19f23f2c37106561f7615982b500d11b6e36d84b509621a3a36dc6db0d2d1eee04187ba8fab204434a84b90ded1f3e34a86690ba6194216fc2df0469104e08581030f5d104620984110dc91f2e0a081208f8b079c0f4800c88231bdc20886fc8f2b1b9c1f186fe8ec71d8c3ca47bf82e605ac20347958f2a)) (q (ReplayFast.packedGroup 6 0x7561d18488830301ec1d182de82eb114439340b3854e004c06f829f016609e41608088809b075402641238ca21b9434a866902ea048c0e68180843b0a9c16282cb067206f404a83a70c09073e1b88373001d02f63ba86a8801302f400484ef09160a9c0e7836d060a1d2c383860b046e08741148579044a1cac00082e503ce140a11bc48b054e21543fe816b0001073e05e800909de13c415381cf043a0c54108876b09c60dc43ce80df06620994499404d8e3201320b5c2a702d5073e00484ef02fb05f423483cf124105f6375881f0dc105ae1b8846104b6170c19883a711e9049e005800f005503c608c80ef01e20b2205ec00909de13a4245817d024e0c640c384a5039e16fc0b5874b046e02f41318211052105ae093800909de13a40c381cf0b7e0a4414586a4824f05f400484ef09d213c4245816b060a1d2c11b84a5014608a40ca8149024e1a5437e86d90cfe18d40ed8539031d05261cd876a824f049c0a484698c920f9c36e416b843a05ac145c31502fa002427784f109160a9c437821109c61dac19c82cb00da1ec41cd879d0f762454273416b801213bc27484f102d5087600484ef0d4905f600484ef09d213c4245836d06e20a2c0be8187122505f60c3817d043a138c148c5d3052211a40ed81490ad911a633b867507aa18ea0bec6d102fa1b5210ec2a70faa1e0c18c834d054e175c25786850d1a1a44341821d08d1143e04a82ca88d3152c199882d05910a2e1b8836d001213bc278828b08d1138e153831510de08443b5833900f20a8c1214469801213c427484ef06da05aa192c6950cfe076c092428b806a1a94153831510de0a2c19c82a283eb1ee4287416b82d61efc377416b824e05240b5417d8c8a1a220b5c62f0c921acc34686770f720c920a4c3cf1145049e318867b0daa1a4448285350a1d049634a86d90cfe18d4334886b0d75007e234856f0ae2149c28583ab0a250026245816b091605f415381270ffa215448881490fda1e0c3c7812500122464005801f11d9049642a891103ea137c1af812483eb118449b412583b20db41b882d9052a16d40fb800b111223940cd8113014a005c0ba8125123607d211cc3110941049e245812702d7128425183190371049e3eb81490fe605f424582a70ffa049c27184e100120dcc231843f03ee002c472800f11421612093c48b0ea21ec4153817d091608e43c1817d09160a9c250816b09be03b4231882903d615443ff848902060b04093416b854e122c3fe837309ba07ac0b587bd08fa032e17e80cb081111f62e588dd00cd0526245817d0f1a0dcc320856102921dec4a6441f911e07da0a4c17d0f1a0d7c32081490916112c27087f30ac204ac15387c702d6059c23e841f0bc6032c16282cd05de022c18c892312a212bc31e83e10d0511a6257804d0cad032e17e80cb081905f624582a708d201bc1b88561116e137c143832b0662178c2c7893503821f5c0be47bf8dfa0f3c372458f88d20dc42458561121d11a624587bf12aa11a426f8373091607dc007800b001a005c1ec87510b1d255e18c846e92ab1efc320848b054e25341b988b702060cc42aa8205091125360fb8785111f0f8447247c789161c9c270837303d51efe447848b129a190422c87bf02ce1f1a4a9c6cf0c5a19d434585290d61254631786d10d661a342948676911f0a9c19b888f06be17d4195494f862a24aa4a6c48b0ea21a924a5c3710ea5252611a83c6928f13dc25049458d061a4449dc3f30c7911ae49c8201078d00be018802f00ce24ec03d83a108d5250e22885e888030054006823508ce1002201c1b70805047e1d2800d0f8a119c08f494188ce019c11387e88e87079c2be422f88ca08bc1e142898e8600320b6c289051a0f0a0b4c16902da0f1249fc65f127b1ac433a81990c59221637f88850ca523ee09f841f080d103e06f840f04f117c609d81c8881f23ec207405f878e017c2f883c4927700bc01883c8922f0cac19680dd078e0804018471f845e1c7a458c3a3074a24b2442c3e70dcd11de23b8884823f0f14096811f116217a23a7c3550e9e245a1e3c3c9078e0f0a49cc28705060f0a49bc1e903ce1f1400788d70016007c0fb49358662037c3ce848892670a0c121492992521b92498c6ef0dfa0f6c328492f801e003400582da91bf0e741cf80668f3b0e741cf80688ccb1e7434f86650db9230e461805491b30e6c09f821b081522a6035806d11bd182e036851103d222a446c459b80a2013c22045058b36175430585048b27164c2e686030a0924b6018802d05d9227e44f81c892472434377423b87c21aa2114c2ad05c60b9c4918229047524ae125824904da0a8a482c9050d211a9635286eb0c920fcc350423b847615561988555065924a637e892787ce1942492c6a307da192a491c2ad05c60b9c100823b06610d061a084c492430f6c323491f90aa00343e288a8923b013c08648c780aa035c463491b8a6a064a2bdc4230af5246642a8009115207da48bc3550b2124461b981e909c523c60f488a891db23c445488d710ab215406f81de9153037445488ec91e3079c3e281e9001e2442476c06b06e60a7c46fc25d11892156231814510aa0e9c12e840c897f079c25f43b9874e0ee23fcc4af0ff114a6089819d0f3614a402448a7856e128244cc31b11311f1e23f87c708f1) (ReplayFast.packedGroup 6 0x4c609e83a90261089638a8064841b0f440fb40d180fe0cac196825501a204d442641eb873621020bbc4830b9e139a0b5c46104b61d140b54165854e0cb443388ac82c70f5c00b415d81fe1322090c33b0852132200fc009003e04840ae83dd07be18fa0aec01f0d420fd432441558dde12bc346414f8812055423d414d8b0a06a42c3414189ae0cec47184270991048e21783b682431a9c37683e10c9d047e06f840f122a0cc413e847b02aa0f4a087c163076d036e00680da820f0f4446b40ed89561ba2042c00d02821f140e1401f8922007c0428903003e021408783a1054e0db4397810701da116c2488829023e0cf42f18135108e176c496411f8ffe1cba087c01f010a0db408783370185043e39783a109220a9c391832d0206017a083c45b07420db43a185c30a2217a2062c491024502162488123003e0db4062808509d6124400482a7020e1f6c1d188b109460b9c38a82ef03d5041e1b681018922098a062c085003e11441b68491054e1d0c28885e904660bb417183070b7202c40088410810b007c1b68491054e047c062846508ce040419e83390cba02140818107122a15543ac80150e210216080833b0012007c042836d09220baa080c0c508ce047c00f836d09220a9c195832d05fa13641a9810111621d64118803107822424029814d0241031608f801f010a0db41538165018a08bc414890102b90316153836d02ca021400485e9018a0cec087411f803e02141b6849100120a9c3a182df041a119420788b1023e0cec0a78465092210540bb8476823f1244196891701ba047a106c36d0e86124400482a70a220aec2f4833b087102161b68491054e1dcc3aa8301010a0404119823102ee00c425187c50ef9053e2808910803f011400f40c388b6124426f80090185007e24882a70f86007a030c1a10931007e0a7833b003e01842288009064a20443d641b187de1a7a030c061003e0a9c0b2849109ce098c0d883a300bd07ae20e84d5104d06c624884e703d6098c0b7823500f50596248806d0515057624884df001214020a7c061003e1244153832b05fa1ffc27384510f3d044635d879b0cfd043e153832b00de01ac2fa84d8818b124423382ba80e713b43eb406180c20834275845100120d7c3d9837306e20d3400f85e902ba031419985e3029e01cc20e829f093206c432340c5841a0dcc1b884510bd200241af84910802007c062823500f60594112821501ee09b423d40c5806e0a9c00983a308d61fa4416832f03f20b1c0708737119a06ec18f80e9018901ce2b1854f11d2204403985a30bc21b6435d83830702043c08882931065135629288110f9d107635386e307da193a172c4af083908363cf806189220e643cb820d05c9007e248801f0742116c42a84690b861cbc0f4806088d312441b8837300c110561d1871f001d07fe0f388be81870cec280401f89220a9c00f87c305fa0b7c1b8837301860a243fa8451078e17a43f481ff00ce037c2bf42df8e8620a417e822f1189030e00f849100120dc41b9883d023e1fd41e383a307320b7c21d80170a920f8c2d0401f8922030c3a1801f08a2139c0f485e9045e105221cc32b04f2095a20ac5e9054e10441d28488882301a406f8331050604bc03d422f89220e8c117401f81861244091801f0e86002415383370eaa0cac13c80dd04ae1e1446983e911ad095e248825682470a9c3e1401f81861d0c24882a702460cec196832b04f20374464801f04af24e41d28256803f124408f801e8247030c09143258d4e1bec148c3e50dc5048e153800909220aec232840f0e861404488811f001e036a061c49100120dc41b9835f023e1e5c0618451052217a426b8123044b0a9c45682c5063e025411242db8dea1b8c20a8700853f0fa41f5863e83b71bd40c0c4ab0e01048e2f183230e39030e09180c306ad048e004849106e20dcc08f835f0a020a4423381cf0016036e16d843e818700241af831f01860cec248837106e6047c15382cd012a036c14884dd053d036e24884d5044a17a2061c49106e20dcc08f835f0a020a4423381cf0016007e45588d6801300240c0801f06da155a00fc009054e1cd423480090916030c13180c30302002415383150f22122c25084e90c82104423484f110e2007c10488150aaa0b242f1812301b6002c2be84391009048e18a82a70eee140a061c18100120a9c18a8791091612842748641082211a4278887106e20dcc26a85e9003e0824061877700cd030e18a82a710e21e44208801f102a0b24191879110e20654044880b0806204437e867f0d2a076c091401f832a0c5415382c505960ccc19c808b0546093402180c3003e0c92234c48b03020c5400484a109e21904153877708d2138c3a18513025e17b2289c2a7081e140e2818209005600c44954503854e0b1419c86050546089c12144e388d20a9c00487770916060418a84a106e20dcc26b84d50bd2250406f88bf0aba0b12251c59f04c21554028851688d3011400441818012122c15387c303010b961b8837312910b7e19c81ff078d0606004848b05be1e7c277845108de252c26f84e106e607ac0b7818100bd0b7e004848b0f3e13bc2b0845112220a4214fc8c111561522148c75b0bd10a2e27381030aaa0cc410087e8835f076c3dc81ae84c7119447e4237891613bc251422580ce)))) (q (q (q (ReplayFast.packedGroup 6 0x91c14d805502460dc41b981f70012041c2b341a188a201ea050c0730e7e011400f80a111be04f60a88770814301cc00f870f00120d3402284eb01420ccc0ff80eb81d6204438040eb90c6204428486d8814301cc456801f0e1e0db400488db008a13ac15380a0818303a403081a10ac6146c3e884af11fd0286045827d03b601840d085630a3617e442b407386e60dc4022801f001201cc10880a10ace235c1e8894303ed0286039801f0412019c02284eb0faa0dcc1b8808480e70dcc1b8836d069a011400f8009054e01cc2b381cf111200342c3876d0062049c1248247062e0a3c14d829504c206b42b1854f07020ccc19780a101d622b2039c01f047a0a9c00f804500e60c840608009027a068e37186ed07aa193a09ec0c10bf5045e0dd80c8818309b4103841b025a019a039c04506e20db4275801f00120a9c16280a1058e22b418b808b01d60cbc1308205113e130c3fd804983520b1417783d112a50116022835f003e1d541878049010620da024c0c1054e01141af83370012007c39880730eaa01fc391804908261cbc38440498092235c469800d051501260358463022e019c1d4813c808b0304024801f00120114108870882830c1c32f412182420152098c37306e20ea400684630379044624883a108b611a414f81d08203044434a40c582d623c400540c3862e143a024c0c500920304061801f001205243844049818a030400f82a70e4601fc195832d04aa0404066873f11ba0b1443c88ad00aa0bbc0458117009213643ff80650e5e04c2024c00901ba0124469411780d62154070410182ca031608b8141018a0dc408b8339054604041b680c1003e068c23181bd074201e416f42178fd615a20d1c37306e2109a0a0c3390182007c1538317059602541e98463037a0ea410e413d80a2013c2ef844104ba21ca08bc36d022e040415388ad105a089c132801f054e0b1418b82de822f0114060410186e60dc4060800910aa247c2b381cf008e002c018801700ea0f5c0fb40c586da030400f82a706760d5c4578317018a20b439a82e281d31b5c349867d0d7214a431940c582820d02060c01f054e031419b835f061e1d5419581010bea01b414b82830726092c0748117018220da080c0c5119e007a062c1a30012031400f821704220a4a062c217003e00240808211018a0c92080c01f042e08440048709042e0a9c09e833b065617d4062810084030a0c1008554842f085c19d80c50fa9085e09e8165803e0a9c47981648347002430440c58012182406241818df61bb41ed864e818b04f40c080c5003e084411a85e3054e088c16581a3042e037c04a833104ca0a0c01a8244844704f40c080c5003e084411a85e30166085c0d140b3803e0c0c18b80110165085e037801f04221e7445982228347007c09e8181042208d4004833b018a20bc15d849b05d5060609e8009042e1bd40d18180846b0a9c196827901ae02820c0c0090301068e004801f054e0cec19681a31089085e10b84ab0de60f8c36f4217842e0cec1b741378bc604dc0f381c2842f04f400482a7003e09e419680d70142068e18087f6827b04f40d180090dea12e434941a3801204f437a801f046a08440d18217082a06020d1c009027a159c0f388bf080104f600f823504220dcc1b881a307661c541ce839f0732237c09e421786460ce400f818b0e2a227c16083d28347085c00481a306760c8c00f823506e60dc41b682a70652179c213823d0e16018421485630116146c40887d08853202c0444427887e107625785848653068c19c801f046a084415383170596025419483d386e60dc40e7800d0c090ca610883170596025411ec8df0ed5085e0d1833b06e60dc40ff892f087d068e11a83d3082a068c3ea41b5901a1bba0d1c2a7046a0f4c20e836d0e1a007c427831704222374456808b06e60dc41a6804903ce0ca40da4049911216d414a82d90346044c38b876f009106d60d080610ab6158c3c4851b036a1b5435b86310aa619ea0dac08500ce08f410b83d70d6618bc0da8676883b0e642614415803e084448343d387a61f54200c235054e007c10888ad109e0c5c433832f08020dcc1b8801f039e002c16382608803007c10888ad054e213c18b88670e710f4e1538235003e0844456884f062e219c1978371043213441e088a4835319840d4868c878310d426442e384ca0b8a18fc5290cf908d6004823505271b8c37d83e70c9d08d611a833b06e20dcc149831f00150a4e1b983710782073c14943c1846a0cec18fc1ff0fa90a7e248826d0f4d08d61b98371053e08d438a831e86a720540c5431f80121c24153827c85c70b7c113c2011011081e1138206846b08d41b6801f00120b8c2ca85e7063d0c963d684af0fdd0c7e1b6800900c21d342ad8729060e0f8c3af43078cea22ec49e42e3803e002415382e30412019c180c7dd0e110b8e1b8801f058e0a8c11a82a7058a22b418b882d04c2080416fc035048d0b1e028820f014108d61b98371046a0a7e0e7800b0527003446b828b87c6005a11ac37306e2079c11a828b010a070c09b88c685170024153801f041e2374384827d898609b61d183a500cd098e04a8317058d08d60f3801f046a071406b88c281430a9c16280a1115908d60288053041e071406f88d4845f23ec0f8416387ae1bba09ec16303ed) (ReplayFast.packedGroup 6 0x1f2c40d406f80de01ce3d6870080df002427f87d680c712440f1404b8922119c26f404981ba1552022c3ef07e218fa01fc75f082e21ec327401f803e0a44353401f87c606c2009c399078d002600f804500120d7c27982fe801301bc2f180450026112c19e8135108e23ac004822500e9002603785e3008a004c225833d026a211c4758049007e002400f84eb054e01cc03a8065013a1fec0258493060602bc173404b813e139c0ec80fd0aa21c2c05085e7024a01842b280630a16218c2f780a50095028618b8095022d027e2418771102502761d0812f083501d6009801f008a00fc024806f00e613ac22585e3067a04d403a884709c901d614c825b029d01ce022844b001205ac11788f10bd205da037c2a700261c8c024803f008a112c06884eb087e107415380130e460024024803f008a112c06885e902ee08ba024c0450026012419e85e3026a04e445e40638ab61ca40c7867f009712bc3364049807e004c42a806b054e0cb43dd818b0026215403582a7007e0cb43dd801f0096012418182c88097004c022885509d600243fd4049803e0124004804509d600fc009807f00962154108806b00e6179c030855b0e5205041e88154809701ac03784910e5e0e8402f40498026215403582a70a7a00fe1b9837106da0d34004801f008a004c22582a7007e01242b381cf0bd2002c0008889001a049c404876d00960a5404e831701e2031a025c00d024e17a40fb81b3022612642b1854f070a0a3c1238211020d012600980450096004c01f8009003e011413b844b054e03340248075013e0622024c373054e00fc00f80cd0236004c0228277089613443fe80490412019c04c82c9018204d402a81790481012615387fd10aa0db400f82cd11ba11f44168941044d00fe0098045007e0124025c5e3064214ea01fc01f007e08241088009008a0dcc1b880130ace002c006804b11ad0126022801f002609dc225806300ea120402280130896007c13b800900c601d42758049007e082410883730236030408880eb034501d609a805502f211e2031c0450092007c01f820904220dcc1b680130012018c03985e7023601d436b86930d72028406081110345028600f8045041201cc004863308960a9c09a82410592022c18f407586e6007c0228013007e0824039811b09d601240318211001201d40608111102501d600f8045002609dc06140738b2a1204477806680c709dc23a817902860154033848102360302024c01f007e08441b9837100120114009844b0e36215447685e9041900fe1b9837100120114009844b007e178c098883f064223ac29d85a70acd00fe031800906e60dc415380b500e60114031836d0012007c009844b054e028401f816f02ce11fc23c8419059a0b14045823f00ea02ca01fc5e7007e001402482cc80e7018c004837306e20a9c03980b5829a159a039c04506e6007c009827700e602d4061c13500aa04e40ad40498116012407440c181aa03d205ac0130142018c1b68009008a112c1538005059a022c416809704ba019c14f80b38092068a050c01f054e23ca039c2a708ea05e40a1801b00aa019c04b82cc80c70dcc1b8836d069a002400f804500261c6c42a891f018a073c16c8889024e1db4018819f0932091c1248563051e0c5c2a787c10529013601a824c80270024304804d003e004c1048073008a13ac153806310b2116422b8331081e037406d4063803e004c10782090422002402284eb00e6028419e85e30586032405a80e10246179c06081d903ce018c05981da80c7007c153849100c617a41d284108183002400f821109ce124406040b5808a007c15380c303ce00042bc8737016a224408f40c391961df405a40a180e6007c00982110012011427582a7065609e42fa8257014102ce030855b0e5224fc40b83d101d902862fd81da8027004c026c04509d61f52009c0730026043c02240138012007c02280730142013400984eb0192030a050c045003e0a9c05980a08187030c14c8035048e08ac060c5fb03450136039801f008a0a9c18b80a101920132050c40f01be0284198404d80e6011400f800900260c5c060833d066613ac153804c8193037439d404d862e04640618299048608ac02685790376022c05a80c8809b17ec02640c3801e036a060c2a706560cb413c80dd1192028400682610062049c14d862681430a644994013801201142758073003e0a9c037806b01420cf406080c3002615042aa87bb01c2048c2f381010ff5048e00f8493060608a2070c119062e045a061c0c101420ce4035806f00e60a9c28f8261040a0ecc004804508b201bc050833900d601cc15380c10a3e098419e80e10402048c27580c2820301842ad872910c62044080412389221fa2060c13701410136333870105b61fac02640a182ca01ce022837106e601cc005801f0182028400484eb04221fec075c2e506dd030e26a85fb11350306022837106e601cc00580c103fe0ccc1a684eb003e002415380c301d503061b8807306e6002c050800906da0a9c00f807304c6179c02284eb115a022c06040a181be1ce2039c37306e2011400f80090142084410480730ace011c00688d700620f44042c1a103ed01ce00f80a1041201cc1b9837100ce02141a940a180e60dcc1b88045003e1cfc05081cf008e003401881270342)) (q (ReplayFast.packedGroup 6 0xda40834109851a0272083c36b001503d61cd884b0766106437f81ab0ca5039e0a3839b075e03d407383ac82031134227800a81eb121c2038287081503ce203840d04d6097a074c2b1055e0192070c1c90386040c0f640cd886222dc30c80c986ee002a04bc09700c901fe03f827900c903061598756814b18c417d86b681430e94046c12d0c3902161d1823100ef20941b18071831a02944124069874209ac2c0807080cf0ad4159806580ca01a4033800a80e30fdc1e1404d8742220a023c6c107ce190a018c9270dc900be0128027032216da015c0e1042216c43a88043049a0e3c0504017899a13c445340138e2a005c264801300e2099a009c013002e1324015802f0192061c139826f009900be01784f50f3d00ae017849f0309004e00b84c9005e13d4274804f02ae10dc0c281c30392004c24e80dd054e07b4244826d02f9005e01784f509d213dc0c384c1067602340bf8349068e04ec01a818503161e0400b849f093a0af401583b7091201b410183a305460914332402f898e00c419d802e80631314263801101e601dc0eb8083031500be26284c7011a055c0bf402b81c6030200bc06900ce019400040138c22070a006c305045a155c40e892a801700bc0bd800d0016003c0158013002d00ae023802f02f60034007800b006200ac042402f81d2239400088d3001e003400583eb07ea235c06687848057000446983df11c9004e00088d3001a003c0058031008e0f8c1eb88d703ee0e6424883c88003004c4448311001e00340058545001a002c0078001002e00ac1ed81f680570004017401380261e141bf8001001a003c00580310056253a009c00d0016003c000801700260f640fb4013801a003c0058031091a004c006800b001e000400b83e50a910006005800d001e000407a85a501fb13d409540f5895205ea074c4a9087d0006007800d001613bc000812b0b49000600485fd00160034007848b01d216d416c800108de0c4418c88890ec20a54075c34f0a0d03a618282a503a503862d885c680f70d0c1644001801a003c005807b000207dc2a483d50a8901ee03d878505de0034007800b006200ac074407b883e0006177800d001e002c018802b0002011c03d80eb0b6a03842d0848d094200bc27d84731112092c1788784805f1234007800b001a00c425080130a9200ac00b802f07ca13c4495878481c3002c023800d0002003c01882ef01d600ac17b80e10492005c1f1821111ad03ae0e38495079103a6108824881c30034007800b006200ac17b889d0ed903361088031005603341878248819b0844066842b076d03360348211006200ac070834701990386108803100d200ac1e080cd8546091a055c30f0ae502a636c8033054a03340708537015602a416440e189fa1fca066c6d900660c14247837b0db200cc3bc8305054a248c3b5839d073e084438985a481571b64019848f060a129415280a9037210f416580cd04e20854116883b0ec502a60548099037102a60ca80ab01520024320846f05de0c14188801c81570e8c1d285a48153123406d86d90f6a00ce01986ba805b02b405582890059029624a82e102120f1a04fc48d073220ac0b883c880eb0c4441b400381b6222c2548185036e0654001834d02ea18dc340809f02260bd40528074813f12a405440038952000c04f80a98d7a0a9425581bf0df1027e001800909de12b435680a9100501f627787f28007000c0c281b7095218dc00484ad0c51000e17a82d10952000c06d848d02260e0c257807d0d0219b427784510ef6027c270407d8a9a1e2c17a87d8806718d433f853f0e09000e19980db019a03840018009046e13bc23784510c8206540db87f305de007401986730c561abc03e85470a661e6c344877b0e8e027e393815903d20a0404e407d8fb20d340ba40338012125c19a85a90d820fb4321401d8c6a194436c867f0d961aa435d8113003a00cc052886c80070ccc070848d00fa14dc0db800301d218d433f809f0e0a14fc35d40e9866601f40018335091a036c07582a705920b1407a809901d206fc0f787f7102903a61d180e881eb0a9c3bb40ed8f46194a075c4a90d99027e21e860d054a02643bb81d280fb036c19980e105de0c64182831500fa027c38a818b05721d043bb83a30b59027e18c82ef09521a043d08637013e066c089807580ea062a03ec6350ca21b6433f87050d761aa40f08113033a00cc052807d0a4103a60fc845481c313d426580710239036e24680d589f608e2068c1e10ce103361cc891d03f603260388054818b13ec18484a08007123425084fb0006222c36c40c382d2117a057c0af0b31030644f8748816f227c0f640b5896212cc36240b3860a0a94247887f0e9502be03681090efe1c1a00ec0a505ea0072050c86f090e0eca04fc31911261e8204ec37900120df203ac08b00ea02dc42f801c80eb1b3415380990e821ddc1d1859c80e71fc4037c0090d0d007e00f818100e601d4039801f00de058a039c709003f007c039807580de1bf2039c01f00e61c041cc83ef0ed61aa2039c01f00df00241538219067613fc1c58721079a157406b8614803f007c0398009079a1f5c1c584fe803f002400f86ff09621bca00fc06f00e60cdc263836106ba0cdc15380090e420e2c41e855d106e10ec00f8209041e093c26481570386) (ReplayFast.packedGroup 6 0x9401487cd032a16dc0f081930a5e04a422287830ba900b6017802d0bca16bc1ed83e10bb219042de402d805a05da067c5cd07aa16ba05cc359069e001400b85c880eb033c3b5402d805a00be2ee83df0b5d00b615380f506220cdc01685d9079e0f642e6884f0b7900b603a808b066e0a9c07e802d0bc2065405c888d0b6600bc29183aa817316dc016819500ea022c0138023004a16ac07785bd05f202e2077c4fb066e01d4188829d113203bc1c840f58012179407a8543025205840bcc5d901fa05a625485e082c3009c0148443077903d600485e50b9203861aa802500520b7206cc487019f0e7c1ce80f481231e9425d86ca80b7051c09f80d9019e094c02a405980d6038202bc6c701fa1b2201cc0390bd500f60b084ce8077034c02a403980ae016401d805b007200f4048842d02d20f7c309416980ae016401d805b007200f4048842d02d20f6c307416980ae016401d805b007200f4048842d07c20f542fb8603062a11bc30d805700b200ec02d8039007a07ac25885048187082416240918122184c1f586030122184c4288796812302d402d805900ae00f401c803b0122183c06183e70b25030e06180910c1e12341f886128187030c0bd83a102d20ec422d80c10b1505a61d083b1018201a420640c3874205a4061845f0789030e1d083f90761024604888430c05024604881790742030c0264091889205ec30b83a1095e17cc0e48091080e04d40be80d70922162a0bec13501ae01a20bcc48d02f105ee0bd88350c0505ee0bd83e70c1d05ee07e817987d6184a0bbc4b30b8905d606b80be82e312a4002416d895205c202fc16d00bd05c6004800482cf001438141558dfe0554355870302ce0f8c37341678f220f5c37841558e0605061f786fe82770e6c09d40f5812a0b2a002c0f1028203d41088005016905063738897016a03c407e81bf054e162a09dc0c1076103d6355865307da03d405a413982720b2207ac0f50dcd004608180108263101c205828704bd048e2548778822f12a415b40f18dfe03c437f8653110a0f6c430406580ca06e2078c6ab07e6194a075c6a907e61942063c31901e2025406340bf817e227c196832f050a002a05fc0dd0a1902b61088315049a092413f817481430e843db406f816201b4037877e80ef1e7c1528309091e1284352839900ee021411980c9017e0e2417380ad014223e205fc48f061212941cc8085054a01dc119860d017e02541b380a18142002a05fc309091e0b9c05f815a81931eac150407388ae04c445b402d89f60c44253402b86ea0322006c23104661254016400382e2059c0158689001a000c188806f837214da015c691001a00d431e816700de0dfc015812280df1a2c006800302ce06e4438811680570c541088249049a08ac0ba400d82d6059c015800d008704dc18c814080570c64015869509521a5c2378944805703f44a2400d8c7a03f40064003830e059c00180db0622010c0158944808718f4006c1770d21000e0c280430cda059c006869101fa000c34a400d8c4a1a24039816708e201bc342800d128901be29f80eb00dd01ce039813b09ee13c40aa417787ce1a2a09dc16700e60c443f340738d1204ec34880fd0d2a0cd4039413b82ee04ec34b41778d120ccc0048687066a1ccc34a413b899a11c40b3848d12761a0c18a84a109fa04ec344862508e2059c01a800d0d0a14fc336413b8276208a0bac2110c720eda0b3c63d0d1a059c0b8c0fd02d505be2d88750802f0c4400b416787b61a42088c167022105ae34a815700121e920acc4b502b101be037869682cf002436d41658132122200ec19b00390536153814c810b0abc04240e388b61f8a04cc2a901c5019604c806481a7034c03240d981b20192049c09300c9025604a806481bf037c03240e385560192041c08300c9004600880e281630044058416381360d143c941498292106435240eb85ea03aa0afc3db0c85056e1c9849f0729056644383f10c79055e3fc81558fe21a52060c019001210842ff80f48033086c06b842502aa0ffc1fe80190662030415a80648033086c06b889f0b2e00640054155873615ec47340198736002400c84230aea238a0a7c1e502be133a0a6c09b067a0b220a1c6fd095a162400486c68283217410884c104ce026c167413b863202d419d88770273026c0ae412d86321f9a095c8350169027e00a8231013d017e085805e806700cc36c4021855a0c34056802082470fcc34140b5816a00243b180fd02560c6418a8123025a12c43b3412d8de61ba41ec86a2825702d400487630db60cec15380fd058a157406b861502561bcc36f83e70c9504ae2588884824b198c258866a824702d400486db054e1d8c19d801311ee02d400486db054e1d8c3bb848d0fae13dc19d8305024607540324123854e002406f827905ae14341be40b5816a046c07e8123025a046c25b80b509d2049409586df124a04de18a87e6809722dc3a9804b026307a4005412d8c8604ac1f386c0825713a4093411b900e046c37b4125824a1ba407e812307b6192a092c0b5091603f427481230ea20492093c4c702fe10dc26240b5816a1be425b86cc824b12dc34d83f30c85048e363811f896e1bca08dc4b70d95046623084630015045e31e83ed0d050226044806482231a6434784bb0d89043e1a1808e820f))) (q (q (ReplayFast.packedGroup 6 0x60f481e70001001602d8037000a0194035c4ad001901962748582800b016c01b84b30009017608c81f280b7007c00480b680af000c349403382fe00ca026c4bf0015012e1d4846c808f0d2405340338132030c0194037806e190a021c8e1026101060b9810b051a002a01dc145027e016c0058251042600ea01bc0430d920fac1ef83f50d821b0c3c8869a8067026416282c9041e025c02a40318592026c30a402987e21922010c397022a234200ec30305d1003600e800d00420c5402e401d8d52007448586ee803b003406d8021003a01741828032801b00344944021801a1944372802107aa1bba010c0130f0e06dc18c801d0e0a128401086fd09f604cc34a84b30d9605341538777016a013409a8041025d0086018800d801a01ac37e804701d50036006801d0066007438280210dde0e6409684fd09661b2c18c814d02190086023890c801b012c032804b0052011c00e8705001a12cc02b400d813e0c341cc8453006e004c06282ad004201c4144800d018d00a6328804700510196182805c80970c1400e8013009613f4250404b80ca1bf4023807700fa004c3ae830500961d2c38380b100da03ec064815b07661e04037404b8fe6004c1c4836306ce012c046800a80cb011c03b87f300261d74182808107121834043806481031d2c182801d0142021404088370b15028637e8047017901f602386a907321dd2023c01d00fa1b4c185804709fa0a94108876b05961c841ce839f01021d2a023c07d06160174152804680fb1e4400e870500fa0c7449884b30d9605340a880a080fb007401987310b15007600e807d09de24c2054c25f0811007600e80a909de1e4449440a9826e007203ec01d00261d4200ec0a909de004c250831900fa1aec00b86d90d520bc400e407d80fa02a632886a907e61bf2052c39b0026116c39783c50e5a18043e4409582da12b40214075896a0012017c02f07c60292039c07305e61c9424b861f00e60bcc34e85e705de02540508074812b0254154869d04120bbc3d4861f00e60bcc05640958c3e125c03982f30bce1a741778095015202b60a880748153026c0d28074814f0d1c0bf833b01ca17c2050c21101b21dc204ac61f00e60bcc34e82ef012a028416584870ee201d204ac4970c3e01cc17985e70d3a026c04a80a707d604f436740a7873e0e942fd40a1842201d61f586ce80e7125c2f3869d05de188c3038047842201d2021c043008e1b1c02b86430d820fb4320869a80af001424b80a100ae01ca050c043008d012e1a880a90c19010e0258043000a13a401280b50736004c3c180990552039c0a3814900d2029c22d80f280bf1f4c04c4043899a162c02f86c3009613dc07e849700ae190c1f9869b015a010c01a404b817202843148671009600143f387f30d5a14fc18886be814302cc09686c280e712a4365405f8c86125c1ed80568097012c3f986ac8097012c07e86cb00be01cc00b86bf014218a40fa867080e7004c001877b00e6137a050c957009702bc096805f0ce2012c00187e7002e1afc363862901420c1435640a1835e190a02fc01301720e6402f87470d8e02e4009839900be005c35f84e1019a0424356812d020a18a43388643035e028205cc6c3016705bc34d83e10c8502be361815f0d8d02a605780b280f30844124824d04fe01e43b5401d80120072053c45d0819024632a80910cb101ae00980d480bb004c25084fb08de02a202cc487076900e61d4840a805f18b417d86b0803f016401c80dd00ba12f419d80b50f5e007c017843309910176024805980720a9c454825d10d2178c09f87e0809300243b1403981ba002402480390fca04fc02c4039821600e2024c2a700da165c024403981ba0712017c01500d6052c3f0402d80ce037c19740138916004c017858a802703f4245848f005e0174410802d000a123419f88230966004c36186ad0cb61b1c01c82f10d3616c41e786c08073110c2c680d1032e16443a78577043e0884296803881430714001405d805e122c2b5858a807300e40534023804600e402e40918a7e1882017c48d01220c5405c80b50b62122c0028123014200bc09040b9890a0ce43b440a1896a000a048c0b502761234332402f890a0cec0ba402d822e19fc07e867b10ea216c2d883d90cdd00a611d86ee804f103414280f2804b02440b540238b5e008c2ee802d0ba20fac2e683f5004d008e0118789014217040128029005e179400485c501720b72017c0cf0b92008c3c480a101c21702013c7910b79008e28c802f0b7a02842e0802d0ba2009c01280290b6e033c2e480230b56100c2d98197032214c428a8137017617941aa82dc8177002427485c5095a1782011c023004a044c0ce82f50175033e01685d1005e16f424680170636251c0b485e4805f00bc05085c1005a174401180250052176406d85c905e205e42f2800909de08dc2e2812d032a02e42d582d50a8e147441c40a1814200b42e888490b7a033c2e683ed0b5d028601685d1091a03bc2e280a1016903be07a85e101de176427784a90bc903be2d780cf07ce1732067c7f301de178406785c501eb13a425985e481df033c25685c4819f00242f2812b02d100be1f985ae805b00bc067802d0fe61702067c02f019e16bc07785e509de0f6c2ec40ef805a170425985c5055a00b42e0848f004e) (ReplayFast.packedGroup 6 0x16a008c0051062002a006c8310009002e0008005004a049a002c00509d600b2002c00500160034000889480170034005800500ae0004099400b89660014025801d02210016002803f0132011c00580f1096e0efc37c400b801600160028001002212cc00d4011802612cc00a8001001a012c00d8011003e0c0c43c802b0591007e00080150036007c011802080230c5c0084023801a000438580730932156c3c487290ab212c435a8679116a0b4c0d3814f099e019401e827b0046111a010c02100960034048831702720492010c001067d007e025834d00a20134033401d877e056200ac0ed096603b4000801b002a004a00dc04b0b060efc012401589621a8c1f486de80230b2404d806680031d941a180010626004400a84f9053a008200ac011000200b405582110072099c02c40118022000400a842b021d00561898343002a0b24167806b011d005604d8068802300440b38071002712c400f401180020c4c1a1879f0022050435540118062002e259803e80030d0c43e8027001a0004005801b02ce004402980148023004c008830f0686054c2958525096212cc00f803f00f6022c01980630305002e013800d0686002c021801d00c1002e0138035001602ac108842100b1002e002802f0ab612cc005403390ce05741ff804f0065002e3948035004e0c3c1a1800d007e01ec433803700a20104024800b113e05640374035804e0c3c006805500c200d401d406189661e52017c02f00c101561a1803f058a01ec015c86700d9009e1a1887d001a01140158167004e014e2598042804f0034009801b00220d0c00a81990a5612cc29284b1003e21940068013068605742c1802700a6015c04581cd00a901c61a188650f3d009e01f8027009a0bf43908050808700fc1a182bf0086219c028406f8c6e1a0434b879b0d7901b601b883d00a1019e2638067099101ae0fe80f680a713b40b38343096600fc03d82cd07160bf40294069823a043a033c11d00490196259804b099a00942634027809a00da00cc01907b6009a031c1cd00ad017e013801907e6005a02ec02707c2003a02dc04b0991015600980010305011602287990c9900de197803680a70cac01b4051865a00da026c0d7006d012e19d803680930d8401b404386b600da020c25b006d00fe153803680771e4403c401d85a2007201cc31702c500060008216805b000401f402b800222e2013c0010c9d009600084fe803f000437a401b800219f200cc0010df5005e00086a6802b000435c40138002199a008c0010c65003e00086ec80130024024811a801300040048037095a162c007845b0dde1c0422583d70285003e0008009006e12b400a86e500261c042c5800f0012162c0128011002e077c0158107050a165c04e40178022041400480250b1601340008009006e12b400880150dca004c380858b050a003e071800e802300040048037095a1c0400883a10369004600480250026101c0088405007607140008009006e12b42c580150dca1c0400b8491001d005e0008009002610140128407028a162c0f4800b04a209640218037095a19fc380819f05060764008803b002a1b9426f80170d7600642ad8729031e136c0518635012602640444019800200dc25687010b160f8c24c814309e6200200bc0e90fbe0bb417780a30abd00560008009006e12b4380858b002a12440da4015802202643c14013801200dc25680150832050c00080130e0100560008009006e12b41b78700802300040048037095a009438087d30e8a00540a383a9004e012c00884190286004e1f8865080230004004858b006e12b438086e50022134c034800e802300040048037095a1c042c58063001f0f4437740098012055c00980dd001e037c0a383a9002210340e1804b070e07b2008c00902ae004c06e800f01be01743e9400f802e0004004800f02ae004c06b8323003604d40aa400f895200240ab80130022005403f800f00a623ac02088e2802f000400481570026037400788eb02020974159832b002212a40aa400f8012055c0f8800902ae004c06b80dd06460e9c12e82b300aa006c139880f001e051420680410385004e004815703920ffc09f80670bc602fa008c00902ae035c193801301be0e9c008801703ba1cf200bc0010012055c00980df00221c0406e81010f59004e00083270012055c06e8701028e1d1401c810101821eb2008c0dd01ae0acc12e83a70032236444080550416002a006c0010c110016373881902cd000e0048036800302d40008003000a160c2748074800b02540064001816a000402f80050002004c1b24005800a004c00087d3002200dc09f801702fe01aa00bc01300021f4c0b2800507f6004401b84c900d500460a2813f003e07c42f1800b050a0ee4016400580021f4c00980050fda020c0e540058022001413a826908110016000801101f20012008c0010fa6026400982c9059a0c543c180ca800b00041dd80548003004c00281c102061fb4008809901be020c0b280d30f060174028800100ca03fc1a385750151000600281c10022026400987ed010605943c1810300ba014406980df000215d400b834b04a216ec204405187960b3418a80ca800300340008170802300140e080130ffa0a9c3f683a900220144098810300ba03cc01385750f1a01942cd80a50291)) (q (ReplayFast.packedGroup 2 0xe3400387910032003a003c0050002000c1c6805e800300140038001024e00942158852800f000c00b8001000a049c012800d00ba000e00280110422001c002800b09d600443c8800300260f5c08f401380521baa008c00b09d60112005c005001610ac429801100261aac1ee86f0802712cc002800b0856) (ReplayFast.packedGroup 0 0x2400280030002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h52 h59 h61 h64 h82 h84 h89 h91 h94 h96 h106 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u65 Z1679 65),Z2739,Z4000⟩,⟨(R u65 Z396 65),(R u71 Z1993 71),(R Z2911 u116 116),(R Z4076 u91 91)⟩,⟨(R u71 Z723 71),(R u106 Z2250 106),(R Z3316 u96 96),Z4165⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z2456 u64 64),(R Z3906 u84 84),(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1763,Z2784,Z4016⟩,⟨Z468,Z2060,(R (R Z3099 u116 116) u122 122),Z4107⟩,⟨(R (R Z840 u82 82) u89 89),Z2304,Z3545,(R (R Z840 u82 82) u89 89)⟩,⟨Z1384,(R u121 Z2525 121),Z3934,Z1384⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1836,Z2805,(R Z4038 u84 84)⟩,⟨Z564,(R u106 Z2156 106),Z3198,Z4133⟩,⟨Z1041,Z2365,Z3719,Z1041⟩,⟨Z1468,Z2639,Z3959,Z1468⟩⟩,⟨⟨(R u71 Z302 71),(R Z1901 u69 69),Z2846,Z4057⟩,⟨(R Z627 u69 69),Z2214,(R Z3259 u125 125),Z4149⟩,⟨(R u7 Z1130 7),Z2412,Z3861,(R u7 Z1130 7)⟩,⟨(R u32 Z1541 32),(R u52 Z2657 52),Z3975,(R u32 Z1541 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u106 Z1721 106),(R Z2750 u125 125),Z4004⟩,⟨(R Z417 u89 89),(R u71 Z2002 71),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z4082⟩,⟨(R u71 Z730 71),Z2255,Z3333,(R u71 Z730 71)⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),Z2464,Z3916,(R (R (R Z1319 u82 82) u89 89) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1777,Z2788,Z4023⟩,⟨Z493,(R u121 (R u106 Z2098 106) 121),(R u61 (R u57 Z3106 57) 61),Z4111⟩,⟨Z916,Z2317,Z3572,Z916⟩,⟨(R u32 Z1388 32),(R u121 Z2532 121),Z3942,(R u32 Z1388 32)⟩⟩,⟨⟨(R u70 Z274 70),(R Z1849 u116 116),Z2833,(R Z4042 u84 84)⟩,⟨Z576,(R (R u106 Z2166 106) u122 122),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4137⟩,⟨(R Z1051 u69 69),(R u106 Z2374 106),Z3756,(R Z1051 u69 69)⟩,⟨(R (R (R Z1479 u89 89) u94 94) u125 125),(R Z2644 u116 116),Z3963,(R (R (R Z1479 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z310 71),(R u70 Z1940 70),Z2855,Z4061⟩,⟨(R u70 Z661 70),Z2220,Z3291,Z4153⟩,⟨(R u71 Z1148 71),Z2416,Z3868,(R u71 Z1148 71)⟩,⟨Z1576,(R u52 Z2661 52),Z3980,Z1576⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u106 Z1733 106),Z2754,Z4008⟩,⟨(R Z443 u42 42),Z2016,(R u121 Z3036 121),Z4086⟩,⟨(R u32 Z755 32),(R u106 Z2261 106),Z3384,(R u32 Z755 32)⟩,⟨(R (R Z1346 u25 25) u59 59),Z2482,Z3924,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1786,Z2793,Z4028⟩,⟨(R Z521 u91 91),(R u121 Z2106 121),(R u61 (R u57 Z3116 57) 61),Z4125⟩,⟨(R (R Z949 u84 84) u91 91),(R Z2328 u125 125),Z3578,(R (R Z949 u84 84) u91 91)⟩,⟨(R u32 Z1393 32),(R (R (R Z2589 u82 82) u116 116) u122 122),(R Z3946 u84 84),(R u32 Z1393 32)⟩⟩,⟨⟨(R u70 Z278 70),Z1881,Z2837,(R Z4046 u84 84)⟩,⟨Z610,Z2170,Z3243,Z4141⟩,⟨(R u6 Z1069 6),Z2385,Z3763,(R u6 Z1069 6)⟩,⟨(R u32 Z1492 32),(R u52 Z2649 52),Z3967,(R u32 Z1492 32)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u70 Z1949 70),Z2859,(R Z4068 u91 91)⟩,⟨(R u70 Z674 70),Z2228,Z3296,Z4157⟩,⟨(R u71 Z1155 71),Z2422,Z3879,(R u71 Z1155 71)⟩,⟨(R (R u32 Z1609 32) u64 64),(R u52 Z2665 52),(R Z3986 u91 91),(R (R u32 Z1609 32) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z1748,Z2780,Z4012⟩,⟨(R u106 Z457 106),Z2043,(R (R (R Z3075 u58 58) u59 59) u64 64),Z4103⟩,⟨(R Z789 u96 96),(R u106 Z2265 106),Z3432,(R Z789 u96 96)⟩,⟨Z1378,(R u121 Z2516 121),Z3928,Z1378⟩⟩,⟨⟨(R u6 Z255 6),Z1797,Z2800,(R Z4032 u84 84)⟩,⟨Z551,(R u106 Z2147 106),(R u61 (R u57 Z3123 57) 61),Z4129⟩,⟨Z1034,(R u106 Z2360 106),Z3616,Z1034⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),Z2594,(R Z3950 u91 91),(R (R (R Z1422 u84 84) u91 91) u96 96)⟩⟩,⟨⟨(R u7 Z286 7),Z1890,Z2841,Z4053⟩,⟨Z618,(R (R Z2194 u41 41) u59 59),Z3255,Z4145⟩,⟨(R u70 Z1099 70),Z2394,Z3854,(R u70 Z1099 70)⟩,⟨Z1534,(R u52 Z2653 52),Z3971,Z1534⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u7 Z1967 7),(R Z2907 u116 116),(R Z4072 u91 91)⟩,⟨(R u71 Z714 71),Z2232,Z3304,Z4161⟩,⟨Z1193,Z2430,Z3897,Z1193⟩,⟨(R u65 Z1670 65),Z2730,Z3992,(R u65 Z1670 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u65 Z1682 65),Z2745,Z4001⟩,⟨(R u65 Z399 65),(R u71 Z1997 71),(R u121 Z2936 121),Z4078⟩,⟨(R u71 Z726 71),(R u106 Z2251 106),Z3319,Z4166⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z2458 u64 64),Z3908,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1773,Z2785,(R Z4017 u91 91)⟩,⟨Z474,Z2061,(R (R Z3100 u116 116) u122 122),Z4108⟩,⟨Z860,Z2306,Z3563,Z860⟩,⟨Z1385,(R u121 Z2528 121),Z3935,Z1385⟩⟩,⟨⟨(R u70 Z271 70),(R Z1846 u116 116),Z2811,(R Z4039 u84 84)⟩,⟨Z567,(R u106 Z2161 106),(R (R Z3205 u122 122) u125 125),Z4134⟩,⟨Z1043,(R u106 Z2367 106),Z3721,Z1043⟩,⟨(R (R (R Z1476 u89 89) u94 94) u125 125),(R Z2641 u116 116),Z3960,(R (R (R Z1476 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z303 71),(R u6 Z1921 6),Z2847,Z4058⟩,⟨(R Z628 u69 69),Z2217,(R Z3260 u125 125),Z4150⟩,⟨(R u71 Z1139 71),Z2413,Z3863,(R u71 Z1139 71)⟩,⟨Z1547,(R u52 Z2658 52),Z3976,Z1547⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1725,(R Z2751 u125 125),Z4005⟩,⟨Z421,(R u71 Z2003 71),(R u121 Z3026 121),Z4083⟩,⟨(R u71 Z732 71),Z2257,Z3339,(R u71 Z732 71)⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2467,Z3920,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1778,Z2790,Z4024⟩,⟨Z504,(R u121 (R u106 Z2100 106) 121),(R u61 (R u57 Z3110 57) 61),Z4112⟩,⟨Z921,(R Z2323 u125 125),Z3574,Z921⟩,⟨Z1390,Z2541,Z3943,Z1390⟩⟩,⟨⟨(R u70 Z275 70),(R Z1850 u116 116),Z2834,(R Z4043 u84 84)⟩,⟨Z578,(R (R u106 Z2167 106) u122 122),(R (R Z3210 u94 94) u122 122),Z4138⟩,⟨(R Z1053 u69 69),Z2379,Z3758,(R Z1053 u69 69)⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z2645 u116 116),Z3964,(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z311 71),(R u70 Z1941 70),Z2856,Z4062⟩,⟨(R u70 Z664 70),Z2221,Z3292,Z4154⟩,⟨(R u71 Z1150 71),Z2418,Z3874,(R u71 Z1150 71)⟩,⟨(R (R Z1581 u91 91) u96 96),(R u52 Z2662 52),(R Z3981 u84 84),(R (R Z1581 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u106 Z1736 106),Z2755,Z4009⟩,⟨Z448,Z2022,(R u121 Z3037 121),Z4087⟩,⟨(R u32 Z758 32),(R u106 Z2262 106),Z3385,(R u32 Z758 32)⟩,⟨(R Z1347 u59 59),Z2483,Z3925,(R Z1347 u59 59)⟩⟩,⟨⟨Z161,Z1789,Z2794,Z4029⟩,⟨(R Z525 u91 91),(R u121 Z2107 121),(R u61 (R u57 Z3117 57) 61),Z4126⟩,⟨Z952,Z2329,Z3579,Z952⟩,⟨(R u32 Z1394 32),(R (R (R Z2591 u82 82) u116 116) u122 122),Z3947,(R u32 Z1394 32)⟩⟩,⟨⟨(R u70 Z279 70),Z1884,Z2838,(R Z4047 u84 84)⟩,⟨Z612,(R (R Z2191 u41 41) u59 59),Z3244,Z4142⟩,⟨(R u6 Z1074 6),Z2387,Z3789,(R u6 Z1074 6)⟩,⟨(R u32 Z1493 32),(R u52 Z2650 52),Z3968,(R u32 Z1493 32)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u70 Z1950 70),Z2893,(R Z4069 u91 91)⟩,⟨(R u70 Z677 70),Z2229,Z3298,Z4158⟩,⟨(R u71 Z1156 71),Z2424,Z3880,(R u71 Z1156 71)⟩,⟨(R (R u32 Z1610 32) u64 64),(R u52 Z2666 52),Z3987,(R (R u32 Z1610 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1751,Z2781,Z4013⟩,⟨(R u106 Z460 106),Z2049,Z3084,Z4104⟩,⟨(R Z790 u96 96),Z2266,Z3437,(R Z790 u96 96)⟩,⟨(R u32 Z1380 32),(R u121 Z2519 121),Z3929,(R u32 Z1380 32)⟩⟩,⟨⟨(R u6 Z256 6),Z1798,Z2801,(R (R Z4033 u84 84) u91 91)⟩,⟨Z552,(R u106 Z2148 106),(R u61 (R u57 Z3124 57) 61),Z4130⟩,⟨Z1035,(R u106 Z2361 106),Z3619,Z1035⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),Z2613,Z3952,(R (R (R Z1423 u84 84) u91 91) u96 96)⟩⟩,⟨⟨(R u7 Z287 7),Z1892,Z2843,Z4054⟩,⟨Z619,(R Z2195 u59 59),Z3256,Z4146⟩,⟨(R (R Z1105 u82 82) u94 94),Z2409,Z3858,(R (R Z1105 u82 82) u94 94)⟩,⟨(R u32 Z1535 32),(R u52 Z2654 52),Z3972,(R u32 Z1535 32)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u7 Z1977 7),(R Z2908 u116 116),(R Z4073 u91 91)⟩,⟨(R u71 Z717 71),Z2233,Z3307,Z4162⟩,⟨(R (R Z1210 u84 84) u96 96),Z2432,Z3901,(R (R Z1210 u84 84) u96 96)⟩,⟨(R u65 Z1673 65),Z2733,Z3996,(R u65 Z1673 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u65 Z1685 65),(R Z2747 u125 125),Z4002⟩,⟨(R u65 Z405 65),(R u71 Z1999 71),(R u121 Z2937 121),Z4080⟩,⟨(R u71 Z727 71),(R u106 Z2252 106),Z3320,Z4167⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R Z2460 u64 64),(R Z3910 u91 91),(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1774,Z2786,Z4018⟩,⟨Z484,(R u121 (R u106 Z2093 106) 121),(R (R Z3102 u116 116) u122 122),Z4109⟩,⟨Z907,Z2309,Z3564,Z907⟩,⟨(R u32 Z1386 32),(R u121 Z2529 121),Z3936,(R u32 Z1386 32)⟩⟩,⟨⟨(R u70 Z272 70),Z1847,Z2817,(R Z4040 u84 84)⟩,⟨Z574,(R (R u106 Z2164 106) u122 122),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4135⟩,⟨Z1045,(R u106 Z2368 106),Z3722,Z1045⟩,⟨(R (R (R Z1477 u89 89) u94 94) u125 125),(R Z2642 u116 116),Z3961,(R (R (R Z1477 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z308 71),(R u70 Z1935 70),Z2849,Z4059⟩,⟨(R Z631 u69 69),Z2218,(R Z3261 u125 125),Z4151⟩,⟨(R u71 Z1142 71),Z2414,Z3864,(R u71 Z1142 71)⟩,⟨Z1552,(R u52 Z2659 52),Z3977,Z1552⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u106 Z1727 106),(R Z2752 u125 125),Z4006⟩,⟨Z424,(R u71 Z2004 71),(R u121 Z3027 121),Z4084⟩,⟨Z739,Z2259,Z3373,Z739⟩,⟨(R (R Z1344 u25 25) u59 59),Z2473,Z3921,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1780,Z2791,Z4025⟩,⟨Z507,(R u121 Z2102 121),(R u61 (R u57 Z3111 57) 61),Z4123⟩,⟨Z937,(R Z2325 u125 125),Z3575,Z937⟩,⟨Z1391,Z2573,Z3944,Z1391⟩⟩,⟨⟨(R u70 Z276 70),(R Z1851 u116 116),Z2835,(R Z4044 u84 84)⟩,⟨Z579,(R (R u106 Z2168 106) u122 122),Z3211,Z4139⟩,⟨(R Z1054 u69 69),Z2382,Z3760,(R Z1054 u69 69)⟩,⟨(R u32 Z1482 32),Z2646,Z3965,(R u32 Z1482 32)⟩⟩,⟨⟨(R u71 Z312 71),(R u70 Z1944 70),Z2857,(R Z4063 u91 91)⟩,⟨(R u70 Z668 70),Z2222,Z3293,Z4155⟩,⟨(R u71 Z1152 71),Z2420,Z3875,(R u71 Z1152 71)⟩,⟨(R (R Z1585 u91 91) u96 96),(R u52 Z2663 52),(R Z3982 u84 84),(R (R Z1585 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1742,Z2758,Z4010⟩,⟨(R u106 Z451 106),Z2028,(R u121 Z3039 121),Z4088⟩,⟨Z778,(R u106 Z2263 106),Z3388,Z778⟩,⟨Z1375,Z2485,Z3926,Z1375⟩⟩,⟨⟨(R Z188 u84 84),Z1794,Z2796,Z4030⟩,⟨(R Z526 u91 91),(R u121 Z2109 121),(R u61 (R u57 Z3118 57) 61),Z4127⟩,⟨(R u52 Z958 52),Z2332,Z3614,(R u52 Z958 52)⟩,⟨Z1395,(R (R Z2592 u82 82) u122 122),Z3948,Z1395⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1886,Z2839,(R Z4048 u91 91)⟩,⟨Z613,(R Z2192 u41 41),Z3245,Z4143⟩,⟨(R u70 Z1086 70),Z2388,Z3824,(R u70 Z1086 70)⟩,⟨(R u32 Z1494 32),(R u52 Z2651 52),Z3969,(R u32 Z1494 32)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u70 Z1951 70),Z2900,(R Z4070 u91 91)⟩,⟨(R Z682 u94 94),Z2230,Z3301,Z4159⟩,⟨(R u32 Z1181 32),Z2425,Z3881,(R u32 Z1181 32)⟩,⟨(R (R u32 Z1612 32) u64 64),(R u52 Z2667 52),Z3988,(R (R u32 Z1612 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1754,Z2782,Z4014⟩,⟨(R u106 Z463 106),Z2054,Z3085,Z4105⟩,⟨(R u1 Z795 1),Z2269,Z3439,(R u1 Z795 1)⟩,⟨(R u32 Z1381 32),(R u121 Z2522 121),Z3930,(R u32 Z1381 32)⟩⟩,⟨⟨(R u6 Z257 6),Z1799,Z2803,(R Z4034 u84 84)⟩,⟨Z556,(R u106 Z2150 106),Z3158,Z4131⟩,⟨Z1037,(R u106 Z2362 106),Z3620,Z1037⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),(R (R Z2620 u49 49) u59 59),Z3955,(R (R (R Z1426 u84 84) u91 91) u96 96)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1895,Z2844,Z4055⟩,⟨Z622,(R (R Z2196 u41 41) u59 59),Z3257,Z4147⟩,⟨Z1110,Z2410,Z3859,Z1110⟩,⟨(R u32 Z1539 32),(R u52 Z2655 52),Z3973,(R u32 Z1539 32)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u71 Z1988 71),Z2909,(R Z4074 u91 91)⟩,⟨(R u71 Z720 71),Z2240,(R Z3314 u96 96),Z4163⟩,⟨(R (R Z1214 u84 84) u96 96),Z2433,Z3902,(R (R Z1214 u84 84) u96 96)⟩,⟨(R u65 Z1675 65),Z2736,Z3998,(R u65 Z1675 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1687,(R Z2748 u125 125),Z4003⟩,⟨(R u65 Z412 65),(R u71 Z2000 71),(R u121 Z2942 121),Z4081⟩,⟨(R u71 Z729 71),(R u106 Z2253 106),Z3331,(R u71 Z729 71)⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),(R Z2461 u64 64),Z3912,(R (R (R Z1318 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1775,Z2787,Z4022⟩,⟨Z490,(R u121 (R u106 Z2096 106) 121),(R (R Z3104 u116 116) u122 122),Z4110⟩,⟨Z913,Z2311,Z3566,Z913⟩,⟨(R u32 Z1387 32),(R u121 Z2531 121),Z3938,(R u32 Z1387 32)⟩⟩,⟨⟨(R u70 Z273 70),(R Z1848 u116 116),Z2829,(R Z4041 u84 84)⟩,⟨Z575,(R u106 Z2165 106),(R (R (R Z3207 u94 94) u122 122) u125 125),Z4136⟩,⟨Z1048,(R u106 Z2372 106),Z3724,Z1048⟩,⟨(R (R Z1478 u94 94) u125 125),(R Z2643 u116 116),Z3962,(R (R Z1478 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z309 71),(R u70 Z1938 70),Z2850,Z4060⟩,⟨(R u6 Z651 6),Z2219,(R Z3263 u125 125),Z4152⟩,⟨(R u71 Z1144 71),Z2415,Z3866,(R u71 Z1144 71)⟩,⟨Z1575,(R u52 Z2660 52),Z3978,Z1575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u106 Z1730 106),Z2753,Z4007⟩,⟨Z433,Z2011,(R u121 Z3028 121),Z4085⟩,⟨(R u32 Z749 32),(R u106 Z2260 106),Z3382,(R u32 Z749 32)⟩,⟨(R (R Z1345 u25 25) u59 59),Z2475,Z3922,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1784,Z2792,Z4026⟩,⟨Z513,(R u121 Z2104 121),(R u61 (R u57 Z3112 57) 61),Z4124⟩,⟨(R (R Z945 u84 84) u91 91),(R Z2327 u125 125),Z3577,(R (R Z945 u84 84) u91 91)⟩,⟨(R u32 Z1392 32),(R (R Z2588 u116 116) u122 122),(R Z3945 u84 84),(R u32 Z1392 32)⟩⟩,⟨⟨(R u70 Z277 70),Z1879,Z2836,(R Z4045 u84 84)⟩,⟨Z609,(R (R u106 Z2169 106) u122 122),(R (R Z3236 u59 59) u64 64),Z4140⟩,⟨Z1057,Z2383,Z3762,Z1057⟩,⟨(R u32 Z1485 32),(R u52 Z2648 52),Z3966,(R u32 Z1485 32)⟩⟩,⟨⟨(R u71 Z313 71),(R u70 Z1947 70),Z2858,(R Z4065 u91 91)⟩,⟨(R u70 Z670 70),Z2223,Z3295,Z4156⟩,⟨(R u71 Z1153 71),Z2421,Z3876,(R u71 Z1153 71)⟩,⟨(R u32 Z1590 32),(R u52 Z2664 52),Z3984,(R u32 Z1590 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1746,Z2764,Z4011⟩,⟨(R u106 Z454 106),Z2042,Z3052,Z4089⟩,⟨(R Z786 u96 96),(R u106 Z2264 106),Z3413,(R Z786 u96 96)⟩,⟨(R u32 Z1376 32),Z2487,Z3927,(R u32 Z1376 32)⟩⟩,⟨⟨(R Z190 u84 84),Z1795,Z2797,Z4031⟩,⟨Z550,(R u106 Z2145 106),(R u61 (R u57 Z3122 57) 61),Z4128⟩,⟨Z1032,(R u106 Z2356 106),Z3615,Z1032⟩,⟨Z1417,(R (R (R Z2593 u82 82) u116 116) u122 122),(R Z3949 u91 91),Z1417⟩⟩,⟨⟨(R u7 Z285 7),Z1889,Z2840,Z4049⟩,⟨Z616,(R (R Z2193 u41 41) u59 59),Z3247,Z4144⟩,⟨(R u70 Z1093 70),Z2389,Z3830,(R u70 Z1093 70)⟩,⟨Z1500,(R u52 Z2652 52),Z3970,Z1500⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1952,(R Z2906 u116 116),(R Z4071 u91 91)⟩,⟨(R u7 Z706 7),Z2231,Z3302,Z4160⟩,⟨Z1186,Z2427,Z3883,Z1186⟩,⟨(R (R u32 Z1613 32) u64 64),Z2729,Z3991,(R (R u32 Z1613 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1760,Z2783,(R Z4015 u84 84)⟩,⟨(R u106 Z466 106),Z2059,Z3097,Z4106⟩,⟨(R u65 Z830 65),Z2274,Z3501,(R u65 Z830 65)⟩,⟨(R u32 Z1382 32),(R u121 Z2523 121),Z3932,(R u32 Z1382 32)⟩⟩,⟨⟨(R u6 Z261 6),Z1830,Z2804,(R Z4036 u84 84)⟩,⟨Z559,(R u106 Z2154 106),(R (R Z3184 u58 58) u64 64),Z4132⟩,⟨Z1039,Z2363,Z3716,Z1039⟩,⟨Z1428,Z2632,Z3956,Z1428⟩⟩,⟨⟨(R u71 Z301 71),(R Z1900 u69 69),Z2845,Z4056⟩,⟨Z625,Z2201,(R Z3258 u125 125),Z4148⟩,⟨(R u7 Z1129 7),Z2411,Z3860,(R u7 Z1129 7)⟩,⟨(R u32 Z1540 32),(R u52 Z2656 52),Z3974,(R u32 Z1540 32)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u71 Z1991 71),(R Z2910 u116 116),(R Z4075 u91 91)⟩,⟨(R u71 Z721 71),Z2242,(R Z3315 u96 96),Z4164⟩,⟨Z1269,Z2435,Z3904,Z1269⟩,⟨(R u65 Z1676 65),Z2738,Z3999,(R u65 Z1676 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
