import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1648386740299874350) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 3506553) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187757) (lf 14564352151)) (node (node (lf 1433759) (lf 140754468700348) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 12885426183) (lf 3288703019) (lf 3288703019)) (lf 11806208975238511067168) (lf 999920078253801626)) (node (node (lf 1253401) (lf 3326221) (lf 1253401) (lf 1253401)) (node (lf 12550856883) (lf 15704719384) (lf 12550856883) (lf 12550856883)) (lf 13893165251) (lf 140202699612319)) (node (node (lf 1302559) (lf 3547567) (lf 1302559) (lf 1302559)) (node (lf 66524816023577) (lf 139650862661696) (lf 66524816023577) (lf 66524816023577)) (lf 7449862223) (lf 1974473))) (node (node (node (lf 303109) (lf 17114718383) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 3539327) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9298023808194401697964) (lf 53332287332377)) (node (node (lf 1812127763) (lf 1153061708313116862) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 16643981319) (lf 15906250925) (lf 15906250925)) (lf 9445602263833815416992) (lf 68725987057693)) (node (node (lf 119309428007061) (lf 3490073) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973740181) (lf 136350717116456) (lf 101716973740181) (lf 101716973740181)) (lf 14564270277) (lf 123710025179345)) (node (node (lf 14966841503) (lf 3539279) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280873) (lf 138552693194836) (lf 136901614280873) (lf 136901614280873)) (lf 53331750395977) (lf 131407546245323))) (node (node (node (lf 40134926082057) (lf 16175177905) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 12885991488) (lf 26940786647049) (lf 26940786647049)) (lf 69823216705583) (lf 14564270233)) (node (node (lf 29139004497941) (lf 141304224686273) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 12885426193) (lf 11745452199) (lf 11745452199)) (lf 46734412128323) (lf 123709890928797)) (node (node (lf 102814874558611) (lf 3457321) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107957927) (lf 102266795671606) (lf 101717107957927) (lf 101717107957927)) (lf 981897982156300482) (lf 15369789603)) (node (node (lf 106113677893785) (lf 3318163) (lf 106113677893785) (lf 106113677893785)) (node (lf 105016045559979) (lf 131956697071716) (lf 105016045559979) (lf 105016045559979)) (lf 8855446076609772716176) (lf 62129722662957))) (node (node (node (lf 1417373) (lf 16711884985) (lf 1417373) (lf 1417373)) (node (lf 96218878664867) (lf 16912523388) (lf 96218878664867) (lf 96218878664867)) (lf 140200551866543) (lf 1558297154291458122)) (node (node (lf 7822122132367603810436) (lf 3227907) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91880723694654925561987088) (lf 16643981329) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 125908377215173) (lf 69825498701855)) (node (node (lf 4093911069) (lf 3408183) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813337) (lf 123157785346106) (lf 31339772813337) (lf 31339772813337)) (lf 14027432133) (lf 15369543845)) (node (node (lf 11476983971) (lf 3211631) (lf 11476983971) (lf 11476983971)) (lf 35738222026781) (lf 1531274456545656852) (lf 139104396091621)))) (node (node (node (node (lf 1335429) (lf 132507192090799) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 3375485) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665309) (lf 14967005383)) (node (node (lf 1187857) (lf 8523735135) (lf 1187857) (lf 1187857)) (node (lf 4094042157) (lf 14227767303) (lf 4094042157) (lf 4094042157)) (lf 106115691389089) (lf 53332555817045)) (node (node (lf 84628054252200188107210772) (lf 3260687) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12550824083) (lf 139648178307096) (lf 12550824083) (lf 12550824083)) (lf 44535120437257) (lf 1843297)) (node (node (lf 2080595991) (lf 3211591) (lf 2080595991) (lf 2080595991)) (node (lf 101717107974297) (lf 125357748158536) (lf 101717107974297) (lf 101717107974297)) (lf 14966989007) (lf 1646761))) (node (node (node (lf 1351813) (lf 62129856946225) (lf 1351813) (lf 1351813)) (node (lf 11342766243) (lf 1187845) (lf 11342766243) (lf 11342766243)) (lf 9298023808193998979228) (lf 66526963769417)) (node (node (lf 12013707411) (lf 141304359002337) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 17046683655) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5033746499) (lf 105181121517887267174711324)) (node (node (lf 7969822186296669536392) (lf 3178785) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973625493) (lf 102266661453876) (lf 101716973625493) (lf 101716973625493)) (lf 1486230763086635074) (lf 141302345474265)) (node (node (lf 53328528793625) (lf 3375445) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184537) (lf 15705260122) (lf 136902151184537) (lf 136902151184537)) (lf 101553310987325458780586000) (lf 131407411962059))) (node (node (node (lf 7379382255801213173892) (lf 1859795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606218129416) (lf 14228168788) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691405495) (lf 123709622493337)) (node (node (lf 83418980732527781374738436) (lf 141303956119745) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 14227767313) (lf 16040452263) (lf 16040452263)) (lf 55530505183301) (lf 139103053717661)) (node (node (lf 120407194820755) (lf 3195179) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107859607) (lf 119858981978166) (lf 101717107859607) (lf 101717107859607)) (lf 5436448843) (lf 15772442819)) (node (node (lf 8264866511433774596240) (lf 3440993) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 105015911276715) (lf 16108044400) (lf 105015911276715) (lf 105015911276715)) (lf 14295916691) (lf 68726792429613))) (node (node (node (lf 253969) (lf 208915598770268) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 1105937) (lf 129204227498147) (lf 129204227498147)) (lf 7084410014100092207262) (lf 122610379350227)) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 17046683665) (lf 106114751783081) (lf 106114751783081)) (lf 8412670170696942895236) (lf 123710025195727)) (node (node (lf 6241624093) (lf 3440955) (lf 6241624093) (lf 6241624093)) (node (lf 66524816023607) (lf 136351925076026) (lf 66524816023607) (lf 66524816023607)) (lf 15906480325) (lf 1859751)) (node (node (lf 8338730055520019054755) (lf 3408241) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860085) (lf 117112149942421) (lf 139104127590605)))) (node (node (node (node (lf 1597575) (lf 140203907735759) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 3473789) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557138605) (lf 122060287918278)) (node (node (lf 663569) (lf 1720444884026638398) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 15033171975) (lf 7315365933) (lf 7315365933)) (lf 106115557171361) (lf 51133398294605)) (node (node (lf 88520954929301) (lf 3227925) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638464533) (lf 105564391079976) (lf 31339638464533) (lf 31339638464533)) (lf 12101460469257547055112) (lf 53332555735073)) (node (node (lf 10805829783) (lf 3424585) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184567) (lf 138551887888456) (lf 136902151184567) (lf 136902151184567)) (lf 16040714443) (lf 16711983273))) (node (node (node (lf 188423) (lf 1657386792662171696) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 11274616837) (lf 100617059360931) (lf 100617059360931)) (lf 35738356244511) (lf 15101272277)) (node (node (lf 14161207443) (lf 141304358969537) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 11274616849) (lf 4228243499) (lf 4228243499)) (lf 13624729795) (lf 123709890977949)) (node (node (lf 50029859676187) (lf 3227941) (lf 50029859676187) (lf 50029859676187)) (node (lf 846777897163571348) (lf 119858847760436) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206509478091) (lf 8302034753247350751392)) (node (node (lf 53330676293661) (lf 3490133) (lf 53330676293661) (lf 53330676293661)) (node (lf 9150449853405433495704) (lf 139652607492186) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132506252353743) (lf 1071986469458690250))) (node (node (node (lf 630801) (lf 1040505) (lf 630801) (lf 630801)) (node (lf 11879653541) (lf 15301640197) (lf 11879653541) (lf 11879653541)) (lf 106115691372719) (lf 136904298930377)) (node (node (lf 99516339626131) (lf 9482770506747171569856) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695688749) (lf 15033171985) (lf 62125695688749) (lf 62125695688749)) (lf 97926681115943859833552900) (lf 9298167940976811278492)) (node (node (lf 981871590655615122) (lf 3211569) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855785096552530086) (lf 131953610063926) (lf 855785096552530086) (lf 855785096552530086)) (lf 6241755205) (lf 195720318328900)) (node (node (lf 2617548835) (lf 3539297) (lf 2617548835) (lf 2617548835)) (node (lf 855787295844221098) (lf 136355548954736) (lf 855787295844221098) (lf 855787295844221098)) (lf 14698569923) (lf 139104396091627))) (node (node (node (lf 647199) (lf 1711436585126035516) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 11274616839) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588483047582) (lf 121510733439131)) (node (node (lf 10268893331) (lf 3547567) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607913) (lf 100065759117336) (lf 132504104607913) (lf 132504104607913)) (lf 1468213065706651654) (lf 17114603743)) (node (node (lf 14832345243) (lf 3309887) (lf 14832345243) (lf 14832345243)) (node (lf 35737953542185) (lf 116561118134336) (lf 35737953542185) (lf 35737953542185)) (lf 5436465227) (lf 15235342503)) (node (node (lf 29140078338083) (lf 3506545) (lf 29140078338083) (lf 29140078338083)) (lf 35738221977629) (lf 990910679573217476) (lf 8855504637150434525356)))) (node (node (node (node (lf 873787397950718084) (lf 16040943791) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113757855876) (lf 3383707) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472861) (lf 122059885166742)) (node (node (lf 1712273) (lf 140203773386943) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 1916935) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595545776) (lf 53332555767885)) (node (node (lf 101715631349911) (lf 3227927) (lf 101715631349911) (lf 101715631349911)) (node (lf 1387139475112755220) (lf 123156577386536) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 13490512069) (lf 12986944728738332016672)) (node (node (lf 12819095707) (lf 3162443) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703145) (lf 125358553464916) (lf 106115288703145) (lf 106115288703145)) (lf 8781650092566125297862) (lf 16174882985))) (node (node (node (lf 1237127) (lf 1657386792527724592) (lf 1237127) (lf 1237127)) (node (lf 6715398561535624495238) (lf 12214255621) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823350956087) (lf 15101272265)) (node (node (lf 1220629) (lf 141304224751857) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 12214255633) (lf 11879702699) (lf 11879702699)) (lf 8338874188302428700867) (lf 139103053766861)) (node (node (lf 10404224882845128286226) (lf 3227943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (lf 120410416439491) (lf 9445746396616225063072)) (node (node (lf 87046201075363972919820304) (lf 3440987) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1414164371881811994) (lf 136354475212896) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8265082710607389065360) (lf 1071985919098699946))) (node (node (node (lf 1679505) (lf 206716306915384) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 16107044869) (lf 1400875) (lf 1400875)) (lf 140200686117023) (lf 9150593986187708924056)) (node (node (lf 117108525703317) (lf 3162371) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416605737) (lf 1916945) (lf 35737416605737) (lf 35737416605737)) (lf 125907840311491) (lf 53332690034767)) (node (node (lf 1946378261) (lf 3473717) (lf 1946378261) (lf 1946378261)) (node (lf 855784546461073558) (lf 105565599039546) (lf 855784546461073558) (lf 855784546461073558)) (lf 14027432139) (lf 15369789637)) (node (node (lf 11208532131) (lf 3506533) (lf 11208532131) (lf 11208532131)) (node (lf 855786745484361882) (lf 139654620758136) (lf 855786745484361882) (lf 855786745484361882)) (lf 51132995510293) (lf 130307900350669))) (node (node (node (lf 1695889) (lf 141304224522429) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 12214255623) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 96716463925156082222497824) (lf 122610245001371)) (node (node (lf 10671546515) (lf 3195149) (lf 10671546515) (lf 10671546515)) (node (lf 12282405043) (lf 116558433779736) (lf 12282405043) (lf 12282405043)) (lf 13893181639) (lf 14967070927)) (node (node (lf 12684861589) (lf 3440961) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119913) (lf 15705047104) (lf 66524279119913) (lf 66524279119913)) (lf 5302214727) (lf 2040037)) (node (node (lf 55528894308389) (lf 3408249) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810925) (lf 990909030104334484) (lf 1957999))))) (node (node (node (node (node (lf 548883) (lf 16175194347) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 3539321) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187741) (lf 14967054535)) (node (node (lf 1695903) (lf 139104060407996) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 12886007872) (lf 3020251173) (lf 3020251173)) (lf 11806208974138999439392) (lf 990912328639266970)) (node (node (lf 18143619768341) (lf 3162383) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388643) (lf 131951596797976) (lf 12282388643) (lf 12282388643)) (lf 1630403) (lf 17114587343)) (node (node (lf 2214846491) (lf 3178821) (lf 2214846491) (lf 2214846491)) (node (lf 66524279021593) (lf 116561655005256) (lf 66524279021593) (lf 66524279021593)) (lf 100949364644900102929465414) (lf 1974441))) (node (node (node (lf 565253) (lf 9372026984762365821102) (lf 565253) (lf 565253)) (node (lf 10846928735012546469894) (lf 1105925) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 9298023808194401697948) (lf 66526426865737)) (node (node (lf 1234000593027235859) (lf 140203706269886) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12684992677) (lf 16644104312) (lf 12684992677) (lf 12684992677)) (lf 1597507) (lf 68725718556749)) (node (node (lf 6789122479188201341064) (lf 3522841) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996995749) (lf 138549740404776) (lf 103915996995749) (lf 103915996995749)) (lf 13490495625) (lf 141302345490649)) (node (node (lf 8191210140627843104918) (lf 3178833) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614280857) (lf 139652204838996) (lf 136901614280857) (lf 136901614280857)) (lf 62127843418185) (lf 131407546245291))) (node (node (node (lf 79790579942186610048679940) (lf 17248952529) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724719606218145828) (lf 13422362629) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 69823216705567) (lf 16711884953)) (node (node (lf 46731190542357) (lf 141304224555201) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 12886089792) (lf 12819226795) (lf 12819226795)) (lf 55530505150531) (lf 139103322218701)) (node (node (lf 120407060603027) (lf 3506473) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957911) (lf 105565330604086) (lf 101717107957911) (lf 101717107957911)) (lf 1053955576194228418) (lf 1925347)) (node (node (lf 123708011454621) (lf 3342687) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399648939) (lf 136354743648356) (lf 103916399648939) (lf 103916399648939)) (lf 1745107) (lf 68727060930637))) (node (node (node (lf 1679517) (lf 140754200232120) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 17046683653) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866527) (lf 1558297154291458074)) (node (node (lf 7822230218758660702340) (lf 3260675) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91882494582086001678942224) (lf 16644186232) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 125908377247941) (lf 69825364451407)) (node (node (lf 6241394717) (lf 3424567) (lf 6241394717) (lf 6241394717)) (node (lf 66524279136309) (lf 125356808634426) (lf 66524279136309) (lf 66524279136309)) (lf 14832771277) (lf 130307497435301)) (node (node (lf 12013854883) (lf 3285391) (lf 12013854883) (lf 12013854883)) (lf 68723839311931) (lf 12544200349672429617172) (lf 132507057823949)))) (node (node (node (node (lf 1597573) (lf 17114734831) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 3391869) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021045) (lf 14967005335)) (node (node (lf 139273) (lf 8523735103) (lf 139273) (lf 139273)) (node (lf 7315267629) (lf 14228185172) (lf 7315267629) (lf 7315267629)) (lf 141300197744825) (lf 53332555817037)) (node (node (lf 84628054252196339615170568) (lf 3293455) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 6863008549520194945170) (lf 98967321215016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 48933166948361) (lf 53332690051153)) (node (node (lf 6375596055) (lf 3227975) (lf 6375596055) (lf 6375596055)) (node (lf 136901614297269) (lf 15705112648) (lf 136901614297269) (lf 136901614297269)) (lf 16040730831) (lf 16712081637))) (node (node (node (lf 1613957) (lf 62129856716849) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 1089553) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 53332287234073)) (node (node (lf 14161191059) (lf 141304359002305) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 17046757502) (lf 1433647) (lf 1433647)) (lf 13356277955) (lf 123709890978005)) (node (node (lf 7969822190145161576584) (lf 3211553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996881045) (lf 105565196386356) (lf 103915996881045) (lf 103915996881045)) (lf 1486237360156401730) (lf 141302345474257)) (node (node (lf 53330676293663) (lf 3391829) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614182553) (lf 131956025983066) (lf 136901614182553) (lf 136901614182553)) (lf 101553901350691461298487312) (lf 131407411962027))) (node (node (node (lf 7379454313395251101828) (lf 1859763) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11342766245) (lf 14630469637) (lf 11342766245) (lf 11342766245)) (lf 106115691405487) (lf 136903762026697)) (node (node (lf 83418980840616371454885892) (lf 141303419248833) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040583343) (lf 14228267092) (lf 16040583343) (lf 16040583343)) (lf 55531042054213) (lf 9298167940976811344076)) (node (node (lf 120409073901723) (lf 3309867) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841239) (lf 123157516910646) (lf 105015642841239) (lf 105015642841239)) (lf 5436448837) (lf 15772442787)) (node (node (lf 8265006124671624773776) (lf 3473761) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105015911276699) (lf 16644915320) (lf 105015911276699) (lf 105015911276699)) (lf 1794259) (lf 13429734148748914294828))) (node (node (node (lf 385041) (lf 208915598770236) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 1187975) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751548590) (lf 122610379350219)) (node (node (lf 30238247673875) (lf 3449251) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607919) (lf 17046839422) (lf 132504104607919) (lf 132504104607919)) (lf 8412670172895966150788) (lf 140202833862875)) (node (node (lf 10805813403) (lf 3522875) (lf 10805813403) (lf 10805813403)) (node (lf 31339772715033) (lf 138550948364346) (lf 31339772715033) (lf 31339772715033)) (lf 15906611405) (lf 1958087)) (node (node (lf 1351717) (lf 3441009) (lf 1351717) (lf 1351717)) (lf 68723570860077) (lf 121510599237829) (lf 139104127590573)))) (node (node (node (node (lf 1335443) (lf 140203907735727) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 3506557) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138589) (lf 122060287918230)) (node (node (lf 1187977) (lf 141304358887647) (lf 1187977) (lf 1187977)) (node (lf 90673421238059478307651620) (lf 15033491552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 141300197728441) (lf 68725718605909)) (node (node (lf 84122774184073) (lf 3277077) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661720085) (lf 109962437656616) (lf 33538661720085) (lf 33538661720085)) (lf 12101460473106039095304) (lf 12986944728738600517712)) (node (node (lf 12819112095) (lf 3457353) (lf 12819112095) (lf 12819112095)) (node (lf 101717107875993) (lf 139651399532616) (lf 101717107875993) (lf 101717107875993)) (lf 14966972615) (lf 15369576617))) (node (node (node (lf 319495) (lf 13577312605488510795824) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 11275378728) (lf 11745419427) (lf 11745419427)) (lf 69823350956091) (lf 14564368585)) (node (node (lf 12013756563) (lf 141304358904033) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 11275477032) (lf 4228243495) (lf 4228243495)) (lf 15235342531) (lf 121510733455565)) (node (node (lf 50029725442067) (lf 3309861) (lf 50029725442067) (lf 50029725442067)) (node (lf 828761849185206420) (lf 123157382692916) (lf 828761849185206420) (lf 828761849185206420)) (lf 120410282221763) (lf 9445746397716005191840)) (node (node (lf 53330676293657) (lf 3539285) (lf 53330676293657) (lf 53330676293657)) (node (lf 9150449853405299277976) (lf 125359358771296) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 123709085556937) (lf 1071986469458690218))) (node (node (node (lf 9887797121271134814212) (lf 991287) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12416524453) (lf 15301910628) (lf 12416524453) (lf 12416524453)) (lf 106115691372703) (lf 123709622395033)) (node (node (lf 117108525670547) (lf 9482770506746634698944) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622121) (lf 15033573472) (lf 35737416622121) (lf 35737416622121)) (lf 117111478853827) (lf 9298154428528259072156)) (node (node (lf 981886983952629915) (lf 3375413) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855785096552530070) (lf 136351656640566) (lf 855785096552530070) (lf 855785096552530070)) (lf 7315497029) (lf 195720318328868)) (node (node (lf 2885984291) (lf 3391845) (lf 2885984291) (lf 2885984291)) (node (lf 855787295844221082) (lf 138554572243056) (lf 855787295844221082) (lf 855787295844221082)) (lf 14698569875) (lf 132507057873101))) (node (node (node (lf 9961593105864873607174) (lf 1711436585126035516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 11275395112) (lf 129205167022243) (lf 129205167022243)) (lf 9371806279240076607646) (lf 121510733373595)) (node (node (lf 100615985504407) (lf 3383707) (lf 100615985504407) (lf 100615985504407)) (node (lf 7084346957107568115856) (lf 102264782405656) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1468216364241534982) (lf 15101321375)) (node (node (lf 10805813397) (lf 3350935) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542169) (lf 119859653066816) (lf 35737953542169) (lf 35737953542169)) (lf 5436465223) (lf 16040648871)) (node (node (lf 55528894275619) (lf 3539313) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311925) (lf 8117540287063797563540) (lf 9298240007368015970476)))) (node (node (node (node (lf 1089541) (lf 140203773485263) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 3408255) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 1777753)) (node (node (lf 1204243) (lf 140754603065566) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 1917063) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595545760) (lf 68725987057749)) (node (node (lf 101715094462601) (lf 3408153) (lf 101715094462601) (lf 101715094462601)) (node (lf 1387141674136010772) (lf 125355600674856) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14564270279) (lf 12986944727638820388896)) (node (node (lf 14966579355) (lf 3195211) (lf 14966579355) (lf 14966579355)) (node (lf 106115288703129) (lf 15705210964) (lf 106115288703129) (lf 106115288703129)) (lf 1712209) (lf 16711753897))) (node (node (node (lf 1368199) (lf 17248952559) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 12214902838) (lf 1384489) (lf 1384489)) (lf 69823350956079) (lf 16711950553)) (node (node (lf 29138736029715) (lf 141304224751841) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 12215001142) (lf 11879702695) (lf 11879702695)) (lf 1613893) (lf 139103053766813)) (node (node (lf 10404368998033204142098) (lf 3309863) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638307581975) (lf 136351522422836) (lf 34638307581975) (lf 34638307581975)) (lf 129206509461699) (lf 1876195)) (node (node (lf 106113677910169) (lf 3473755) (lf 106113677910169) (lf 106113677910169)) (node (lf 1414163272302936090) (lf 138553498501216) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 8855378520966094717072) (lf 1941613))) (node (node (node (lf 1286277) (lf 17249018073) (lf 1286277) (lf 1286277)) (node (lf 25841543503907) (lf 16107217008) (lf 25841543503907) (lf 25841543503907)) (lf 105015911309487) (lf 1794139)) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695672361) (lf 1917073) (lf 62125695672361) (lf 62125695672361)) (lf 125908377182403) (lf 69825498701915)) (node (node (lf 4093878299) (lf 3506485) (lf 4093878299) (lf 4093878299)) (node (lf 1515577) (lf 109963645616186) (lf 1515577) (lf 1515577)) (lf 13758980293) (lf 130307497681093)) (node (node (lf 11476967587) (lf 3539301) (lf 11476967587) (lf 11476967587)) (node (lf 1548349) (lf 139654889193596) (lf 1548349) (lf 1548349)) (lf 1531274456747122756) (lf 130307900350637))) (node (node (node (lf 1302663) (lf 139104127525053) (lf 1302663) (lf 1302663)) (node (lf 1053944578930204834) (lf 12214919222) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11806208975238779568176) (lf 120410684874907)) (node (node (lf 12282159251) (lf 3244301) (lf 12282159251) (lf 12282159251)) (node (lf 12550840499) (lf 119856968712216) (lf 12550840499) (lf 12550840499)) (lf 13893181639) (lf 17114587355)) (node (node (lf 14832345237) (lf 3473729) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119897) (lf 131954281152576) (lf 66524279119897) (lf 66524279119897)) (lf 7449731147) (lf 1876169)) (node (node (lf 55528894341157) (lf 3424633) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 990910679573102740) (lf 69826572574799))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140203907735787) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 3187075) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472891) (lf 14967054487)) (node (node (lf 1695919) (lf 1153060608667254972) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 13422362631) (lf 7315234859) (lf 7315234859)) (lf 141300197744829) (lf 999919527894007962)) (node (node (lf 48929945329673) (lf 3211535) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282388627) (lf 136349643374616) (lf 12282388627) (lf 12282388627)) (lf 1695943) (lf 17114587295)) (node (node (lf 2214846487) (lf 3227973) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719541) (lf 119860189937736) (lf 106115288719541) (lf 106115288719541)) (lf 14027448523) (lf 2040009))) (node (node (node (lf 1122437) (lf 1974385) (lf 1122437) (lf 1122437)) (node (lf 10846928735012479320070) (lf 1089543) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9298023808194401632412) (lf 48933972287513)) (node (node (lf 10134659219) (lf 141304359002361) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 16912449543) (lf 15906218149) (lf 15906218149)) (lf 4765294659) (lf 68725718556701)) (node (node (lf 7969714099905612644488) (lf 3162395) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996995733) (lf 139649252048936) (lf 103915996995733) (lf 103915996995733)) (lf 7969930299079227113608) (lf 123710025113761)) (node (node (lf 1318945) (lf 3211601) (lf 1318945) (lf 1318945)) (node (lf 106115288604825) (lf 123159932829786) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192781) (lf 130307900334251))) (node (node (node (lf 110512261243017) (lf 17248952497) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724715757726105608) (lf 13422862408) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 96114251527134608588390430) (lf 123709622493385)) (node (node (lf 46732801155093) (lf 141303956250849) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 13422362641) (lf 16040452267) (lf 16040452267)) (lf 55531042021443) (lf 139103322218653)) (node (node (lf 120409073885339) (lf 3522857) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091751) (lf 109963377180726) (lf 105015777091751) (lf 105015777091751)) (lf 1053962173398221003) (lf 1859779)) (node (node (lf 123708011454617) (lf 3375457) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399648923) (lf 138553766936676) (lf 103916399648923) (lf 103916399648923)) (lf 14698586323) (lf 68727060930605))) (node (node (node (lf 1679533) (lf 2072701) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 17046741118) (lf 129204361732267) (lf 129204361732267)) (lf 140200551833775) (lf 12765570287955624935450)) (node (node (lf 7822230220957683957892) (lf 3326211) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91882494649641645491191824) (lf 16912449553) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7822338331541218279556) (lf 12913288357382577569822)) (node (node (lf 4093878293) (lf 3359035) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558569) (lf 15704997946) (lf 35737953558569) (lf 35737953558569)) (lf 15906513101) (lf 1062975421309026468)) (node (node (lf 12013887651) (lf 3342703) (lf 12013887651) (lf 12013887651)) (lf 33539064504365) (lf 119311307530437) (lf 139104396091597)))) (node (node (node (node (lf 1204359) (lf 16175194319) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 3416479) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 14161600663)) (node (node (lf 270353) (lf 8523604031) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 14630469639) (lf 4094009381) (lf 4094009381)) (lf 141300197744817) (lf 68725987057755)) (node (node (lf 84628054252200188107210760) (lf 3326223) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1482805) (lf 100066832859176) (lf 1482805) (lf 1482805)) (lf 48933703852041) (lf 53332689952801)) (node (node (lf 6375858207) (lf 3342663) (lf 6375858207) (lf 6375858207)) (node (lf 106115288719529) (lf 131954818023496) (lf 106115288719529) (lf 106115288719529)) (lf 13893198023) (lf 16175112361))) (node (node (node (lf 1105927) (lf 62129722499121) (lf 1105927) (lf 1105927)) (node (lf 11745435815) (lf 1187973) (lf 11745435815) (lf 11745435815)) (lf 35738356244535) (lf 66526963769369)) (node (node (lf 10403111059) (lf 141304358969585) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 10200743953) (lf 3288719399) (lf 3288719399)) (lf 13624713411) (lf 123709890977997)) (node (node (lf 7969822190145161560200) (lf 3277089) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 6936804533563976614036) (lf 109963242962996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 113813212455107) (lf 141302345474209)) (node (node (lf 35736342732825) (lf 3424597) (lf 35736342732825) (lf 35736342732825)) (node (lf 7084382990303170461848) (lf 136354072559706) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 123709085573325) (lf 131407411765419))) (node (node (node (lf 237585) (lf 1728691) (lf 237585) (lf 237585)) (node (lf 12416524455) (lf 14630821978) (lf 12416524455) (lf 12416524455)) (lf 106115691405471) (lf 119311307448473)) (node (node (lf 99516071190675) (lf 9482770506747171700960) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 14630469649) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55531042086981) (lf 8265136760400524181660)) (node (node (lf 120409073868947) (lf 3457325) (lf 120409073868947) (lf 120409073868947)) (node (lf 100617327796375) (lf 125356540198966) (lf 100617327796375) (lf 100617327796375)) (lf 6241787981) (lf 1876069)) (node (node (lf 8265006124671624741008) (lf 3490145) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105015911211163) (lf 16913350780) (lf 105015911211163) (lf 105015911211163)) (lf 1728707) (lf 13429788191944442740780))) (node (node (node (lf 647185) (lf 208915598639164) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 10200743943) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751548574) (lf 122610379350171)) (node (node (lf 10256632915856606773254) (lf 3482023) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106114751766697) (lf 92369177608216) (lf 106114751766697) (lf 106114751766697)) (lf 8412670172896167501956) (lf 123710025195679)) (node (node (lf 10537361557) (lf 3277117) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136297) (lf 139650460008506) (lf 66524279136297) (lf 66524279136297)) (lf 8707854109071898132676) (lf 1958055)) (node (node (lf 29139809902627) (lf 3457393) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860061) (lf 119311307415701) (lf 9298240007368016167116)))) (node (node (node (node (lf 1597587) (lf 17114718443) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 3539325) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472885) (lf 118761350283414)) (node (node (lf 1319057) (lf 141304358887615) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 15301640199) (lf 11879686315) (lf 11879686315)) (lf 141300197728417) (lf 51133398294557)) (node (node (lf 101715094462613) (lf 3162391) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387141674337476644) (lf 116559507521576) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 12101460473106039078920) (lf 12986944728738600517664)) (node (node (lf 14966595743) (lf 3490121) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297257) (lf 119860995244116) (lf 136901614297257) (lf 136901614297257)) (lf 16040714439) (lf 16712081609))) (node (node (node (lf 581639) (lf 13577312605488510795824) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 12080021509) (lf 12282290339) (lf 12282290339)) (lf 35738356211759) (lf 16711885013)) (node (node (lf 14161240211) (lf 141304358904001) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 12080021521) (lf 7449468967) (lf 7449468967)) (lf 14161633475) (lf 139103053766869)) (node (node (lf 50031738724379) (lf 3162407) (lf 50031738724379) (lf 50031738724379)) (node (lf 846776247694688404) (lf 125356405981236) (lf 846776247694688404) (lf 846776247694688404)) (lf 129206375243971) (lf 9445746397716005126304)) (node (node (lf 87045020344130017658339344) (lf 3359067) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1531963) (lf 15705309280) (lf 1531963) (lf 1531963)) (lf 132506252353741) (lf 1071986469458493610))) (node (node (node (lf 1286289) (lf 1040439) (lf 1286289) (lf 1286289)) (node (lf 12416589993) (lf 1916933) (lf 12416589993) (lf 12416589993)) (lf 140200686117047) (lf 136904298930329)) (node (node (lf 117110136283283) (lf 9482770504547611443392) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695688745) (lf 15301640209) (lf 62125695688745) (lf 62125695688745)) (lf 125907571876035) (lf 9298167940976408625308)) (node (node (lf 1286173) (lf 3391797) (lf 1286173) (lf 1286173)) (node (lf 828762948696850582) (lf 138550679928886) (lf 828762948696850582) (lf 828762948696850582)) (lf 7315628109) (lf 195719848296484)) (node (node (lf 2886000675) (lf 3424613) (lf 2886000675) (lf 2886000675)) (node (lf 855787295844155546) (lf 139654083887216) (lf 855787295844155546) (lf 855787295844155546)) (lf 1744981) (lf 132507057873069))) (node (node (node (lf 1302673) (lf 141304224653533) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 12080021511) (lf 837765199746654370) (lf 837765199746654370)) (lf 1581121) (lf 122610245066955)) (node (node (lf 10671562903) (lf 3227913) (lf 10671562903) (lf 10671562903)) (node (lf 8855234388183685070992) (lf 105563317338136) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13490512067) (lf 140202833862863)) (node (node (lf 12684894365) (lf 3375425) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023605) (lf 123158187999296) (lf 66524816023605) (lf 66524816023605)) (lf 6376005711) (lf 130857051930790)) (node (node (lf 29140078370853) (lf 3252619) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311917) (lf 990910679573217428) (lf 9298226494919463764140)))) (node (node (node (node (lf 73733) (lf 140203773485231) (lf 73733) (lf 73733)) (node (lf 30239321546787) (lf 3441023) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971869) (lf 53332287332425)) (node (node (lf 1543675923) (lf 140754603065534) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 16107044871) (lf 11879686309) (lf 11879686309)) (lf 9445602264933595480224) (lf 53332555767837)) (node (node (lf 119309428007063) (lf 3424537) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464596172608667668) (lf 15704850472) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13490512009) (lf 123710025212121)) (node (node (lf 12819095703) (lf 3342667) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184565) (lf 131955623329876) (lf 136902151184565) (lf 136902151184565)) (lf 53331750412361) (lf 1117024664285675688))) (node (node (node (lf 1630343) (lf 16175194321) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 12482723845) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956063) (lf 15101272217)) (node (node (lf 46730922074131) (lf 141304224751809) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 12482723857) (lf 12819243183) (lf 12819243183)) (lf 46734143692867) (lf 123709890928845)) (node (node (lf 102815008792731) (lf 3408169) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835849238) (lf 138550545711156) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314800843) (lf 15772459235)) (node (node (lf 123705863954585) (lf 3539291) (lf 123705863954585) (lf 123705863954585)) (node (lf 1414164371814563866) (lf 139653010145376) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8855446076609906966672) (lf 68727060930661))) (node (node (node (lf 1417349) (lf 17249018041) (lf 1417349) (lf 1417349)) (node (lf 32438747504683) (lf 16643981317) (lf 32438747504683) (lf 32438747504683)) (lf 105015911309471) (lf 52233044189211)) (node (node (lf 117110136348821) (lf 3195139) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446957) (lf 16107044881) (lf 62126769446957) (lf 62126769446957)) (lf 117111747322053) (lf 53332690034719)) (node (node (lf 6241361947) (lf 3522869) (lf 6241361947) (lf 6241361947)) (node (lf 35737953558581) (lf 116560715481146) (lf 35737953558581) (lf 35737953558581)) (lf 14832738507) (lf 15906676933)) (node (node (lf 12013838499) (lf 3309933) (lf 12013838499) (lf 12013838499)) (lf 35738222026805) (lf 1531274456747122708) (lf 139104127639757))) (node (node (node (lf 1433735) (lf 140754468831452) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 12482723847) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11806208975238779568160) (lf 999920078253867210)) (node (node (lf 12282224791) (lf 3260685) (lf 12282224791) (lf 12282224791)) (node (lf 12148170915) (lf 123155503644696) (lf 12148170915) (lf 12148170915)) (lf 1646791) (lf 14967070879)) (node (node (lf 14832607389) (lf 3506497) (lf 14832607389) (lf 14832607389)) (node (lf 35737953443865) (lf 136352327729216) (lf 35737953443865) (lf 35737953443865)) (lf 6375989319) (lf 1876137)) (node (node (lf 88255274378863047984037892) (lf 3449251) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 95509714816837451367415836) (lf 14967054547) (lf 69826572574767))))) (node (node (node (node (node (lf 1204357) (lf 132507192090831) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 3219847) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665325) (lf 14564253847)) (node (node (lf 927837191354318982) (lf 2089087) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 13422878792) (lf 3288703013) (lf 3288703013)) (lf 106115691389105) (lf 1810525)) (node (node (lf 31338296188937) (lf 3244303) (lf 31338296188937) (lf 31338296188937)) (node (lf 12550824099) (lf 138548666662936) (lf 12550824099) (lf 12550824099)) (lf 1646665) (lf 9371954918371161129118)) (node (node (lf 6375612447) (lf 3342661) (lf 6375612447) (lf 6375612447)) (node (lf 101717107974313) (lf 123158724870216) (lf 101717107974313) (lf 101717107974313)) (lf 14027448519) (lf 2039977))) (node (node (node (lf 1220741) (lf 62129856946257) (lf 1220741) (lf 1220741)) (node (lf 100616656707747) (lf 1106053) (lf 100616656707747) (lf 100616656707747)) (lf 9298010295745849426076) (lf 66526426865689)) (node (node (lf 10403094675) (lf 141304359002353) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 16912539772) (lf 15906349229) (lf 15906349229)) (lf 5033730115) (lf 105180088500219139439820828)) (node (node (lf 7969822190145161576596) (lf 3277083) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447573) (lf 100067638165556) (lf 103916265447573) (lf 103916265447573)) (lf 1663051) (lf 141302345490593)) (node (node (lf 35736342749209) (lf 3342673) (lf 35736342749209) (lf 35736342749209)) (node (lf 136902151184553) (lf 125358956118106) (lf 136902151184553) (lf 136902151184553)) (lf 62128917192777) (lf 130307900137643))) (node (node (node (lf 6198790635083801870468) (lf 9445818464107209818288) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724719606218145800) (lf 14227767301) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 96114251522628260181950494) (lf 136904298930389)) (node (node (lf 46732801187861) (lf 141303956250817) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 13422960712) (lf 12819226791) (lf 12819226791)) (lf 46734412161093) (lf 139103053717709)) (node (node (lf 102815008776339) (lf 3162411) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 116560447045686) (lf 105015777091735) (lf 105015777091735)) (lf 1679437) (lf 1859747)) (node (node (lf 7084274890716363292816) (lf 3408225) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103916399583387) (lf 139653278580836) (lf 103916399583387) (lf 103916399583387)) (lf 14295916739) (lf 68726792429645))) (node (node (node (lf 918828892453732484) (lf 68726792364093) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 1187847) (lf 102815948431523) (lf 102815948431523)) (lf 140200551833759) (lf 1558297154224209946)) (node (node (lf 7822230220957885309060) (lf 3350935) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 16912621692) (lf 106114751783085) (lf 106114751783085)) (lf 8412634141899923931268) (lf 15101321435)) (node (node (lf 6241361941) (lf 3391803) (lf 6241361941) (lf 6241361941)) (node (lf 35737953558553) (lf 131953878499386) (lf 35737953558553) (lf 35737953558553)) (lf 14832738501) (lf 1859783)) (node (node (lf 15235113123) (lf 3375473) (lf 15235113123) (lf 15235113123)) (lf 33539064504349) (lf 121510330785941) (lf 139104396091565)))) (node (node (node (node (lf 1335431) (lf 16175194287) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 3441021) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021021) (lf 14966907031)) (node (node (lf 401425) (lf 69826438225983) (lf 401425) (lf 401425)) (node (lf 7315234853) (lf 14630838362) (lf 7315234853) (lf 7315234853)) (lf 141300197744801) (lf 53332555816989)) (node (node (lf 84628054252200188107194376) (lf 3391763) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33538930286613) (lf 102265856147496) (lf 33538930286613) (lf 33538930286613)) (lf 12101460473106039095364) (lf 53332555800609)) (node (node (lf 10805829787) (lf 3408201) (lf 10805829787) (lf 10805829787)) (node (lf 106115288719513) (lf 136352864600136) (lf 106115288719513) (lf 106115288719513)) (lf 14966972619) (lf 16711983305))) (node (node (node (lf 73735) (lf 1657386792662171728) (lf 73735) (lf 73735)) (node (lf 12282306727) (lf 10201636888) (lf 12282306727) (lf 12282306727)) (lf 35738356244527) (lf 66526426767385)) (node (node (lf 12013723795) (lf 141304358969569) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 10201735192) (lf 7449485359) (lf 7449485359)) (lf 15235326147) (lf 139103322218715)) (node (node (lf 1269787) (lf 3391779) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 116560312827956) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410416455883) (lf 9445746397716005191888)) (node (node (lf 53328528777241) (lf 3473749) (lf 53328528777241) (lf 53328528777241)) (node (lf 9150449853405433594024) (lf 138553095848026) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 123709085573321) (lf 129207851638955))) (node (node (node (lf 368657) (lf 15168323762) (lf 368657) (lf 368657)) (node (lf 11342766217) (lf 15033475168) (lf 11342766217) (lf 11342766217)) (lf 140200686117051) (lf 136903762026649)) (node (node (lf 117108257235091) (lf 9482770506747171700928) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 14630920282) (lf 1450033) (lf 1450033)) (lf 97926681079912863791333380) (lf 9298167940976811344028)) (node (node (lf 837756402579759250) (lf 3178801) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642742935) (lf 15704965174) (lf 105015642742935) (lf 105015642742935)) (lf 7315529805) (lf 59930162274341)) (node (node (lf 1335331) (lf 3514795) (lf 1335331) (lf 1335331)) (node (lf 102816351084699) (lf 17047568510) (lf 102816351084699) (lf 102816351084699)) (lf 1728659) (lf 132507057873125))) (node (node (node (lf 385055) (lf 1711436585126035516) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 10201653272) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751483038) (lf 121510733439179)) (node (node (lf 100615582834835) (lf 3514795) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607917) (lf 98966247473176) (lf 132504104607917) (lf 132504104607917)) (lf 1630279) (lf 15101321423)) (node (node (lf 12684861595) (lf 3244351) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136281) (lf 109964048269376) (lf 66524279136281) (lf 66524279136281)) (lf 1695823) (lf 1630375)) (node (node (lf 55528088969251) (lf 3482023) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977645) (lf 121510330671253) (lf 9298240007368016167084)))) (node (node (node (node (lf 1597603) (lf 16040943823) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 3359103) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472877) (lf 122060287819926)) (node (node (lf 1450129) (lf 141304358756543) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 15301927012) (lf 11611234469) (lf 11611234469)) (lf 7121298999747529801888) (lf 68725718605853)) (node (node (lf 119307280507029) (lf 3211543) (lf 119307280507029) (lf 119307280507029)) (node (lf 1387141674337476628) (lf 119858042454056) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 114912455614661) (lf 12986944728738600452128)) (node (node (lf 10671579287) (lf 3539273) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297241) (lf 123159530176596) (lf 136901614297241) (lf 136901614297241)) (lf 16040845519) (lf 16712081577))) (node (node (node (lf 1122439) (lf 1657386792661942320) (lf 1122439) (lf 1122439)) (node (lf 12282355879) (lf 12080685108) (lf 12282355879) (lf 12282355879)) (lf 35738356211743) (lf 14564368537)) (node (node (lf 7748434236364146507923) (lf 141304358772929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 12080783412) (lf 7449600047) (lf 7449600047)) (lf 15235375299) (lf 121510733455517)) (node (node (lf 50031738707987) (lf 3211559) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 15704948788) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314784459) (lf 9445746397715736690848)) (node (node (lf 87046200935750735069642768) (lf 3391835) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1414164371881812010) (lf 131956428636256) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132506252353737) (lf 1062978719843958954))) (node (node (node (lf 1417361) (lf 2039929) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 1917061) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117039) (lf 136903761928345)) (node (node (lf 99516339658901) (lf 9482761497348356702400) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446959) (lf 15302008932) (lf 62126769446959) (lf 62126769446959)) (lf 117111747289283) (lf 1826911)) (node (node (lf 2214830107) (lf 3424565) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552431766) (lf 139650191573046) (lf 855785096552431766) (lf 855785096552431766)) (lf 100344827939109294114947140) (lf 1603340847750348836)) (node (node (lf 1306066984232058915) (lf 3457381) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 846779546229620890) (lf 138555109113976) (lf 846779546229620890) (lf 846779546229620890)) (lf 48933972254741) (lf 139104127639781))) (node (node (node (lf 1433745) (lf 141304224653501) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 12080701492) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738356260913) (lf 122610245066907)) (node (node (lf 12282175639) (lf 3178765) (lf 12282175639) (lf 12282175639)) (node (lf 8855301943827497320592) (lf 109961363914776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13490512067) (lf 140202833862815)) (node (node (lf 14832378013) (lf 3408193) (lf 14832378013) (lf 14832378013)) (node (lf 31339638497305) (lf 125357211287616) (lf 31339638497305) (lf 31339638497305)) (lf 7449747535) (lf 1974501)) (node (node (lf 55528357437477) (lf 3375481) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311901) (lf 972894631594852500) (lf 9298240007367613317292)))) (node (node (node (node (lf 172037) (lf 17114718415) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 3506559) (lf 30239724216359) (lf 30239724216359)) (lf 7084401006900703232156) (lf 66526963769429)) (node (node (lf 1812111379) (lf 140754602934462) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 16107233392) (lf 12685025453) (lf 12685025453)) (lf 9445602264933327044768) (lf 68725987057741)) (node (node (lf 101715631349909) (lf 3473689) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916265447603) (lf 131952670539816) (lf 103916265447603) (lf 103916265447603)) (lf 14027399365) (lf 141302345490653)) (node (node (lf 14966579351) (lf 3440973) (lf 14966579351) (lf 14966579351)) (node (lf 101716973658265) (lf 136353669906516) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192783) (lf 131407546245347))) (node (node (node (lf 1122313) (lf 17248952557) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 12483338298) (lf 31339370061861) (lf 31339370061861)) (lf 69823216705591) (lf 16711885001)) (node (node (lf 46732801122323) (lf 141304224686305) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 12483436602) (lf 16040468655) (lf 16040468655)) (lf 55530236715075) (lf 139103322218709)) (node (node (lf 120407194837147) (lf 3424553) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091763) (lf 139650057355316) (lf 105015777091763) (lf 105015777091763)) (lf 129207314768067) (lf 15369789635)) (node (node (lf 123708011454623) (lf 3277149) (lf 123708011454623) (lf 123708011454623)) (node (lf 105016045559987) (lf 15705342052) (lf 105016045559987) (lf 105016045559987)) (lf 8855446076609906933904) (lf 62129722662989))) (node (node (node (lf 1679493) (lf 141303956054201) (lf 1679493) (lf 1679493)) (node (lf 1342097980676988962) (lf 16644087928) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 140200551866551) (lf 51133398212635)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446953) (lf 16107315312) (lf 62126769446953) (lf 62126769446953)) (lf 125907840344261) (lf 69825498701903)) (node (node (lf 2214830101) (lf 3359031) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813353) (lf 119859250413626) (lf 31339772813353) (lf 31339772813353)) (lf 15906480331) (lf 15906676901)) (node (node (lf 15235063971) (lf 3162479) (lf 15235063971) (lf 15235063971)) (lf 35738222026797) (lf 1531272257522401300) (lf 139104127639725))) (node (node (node (lf 1695879) (lf 140754468831420) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 12483354682) (lf 1417261) (lf 1417261)) (lf 11806208975238779502624) (lf 999920078253867162)) (node (node (lf 6715326495144419672198) (lf 3293453) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 125354526933016) (lf 12148170899) (lf 12148170899)) (lf 13893165251) (lf 140202699612367)) (node (node (lf 8117414157133615939732) (lf 3522881) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023593) (lf 138551351017536) (lf 66524816023593) (lf 66524816023593)) (lf 7449731143) (lf 2040049)) (node (node (lf 88255274414894044026257412) (lf 3473785) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557187765) (lf 14564352199) (lf 1648379043718479918))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6cc38a4ddb80ea01546ecc0b502a135ee03c807700ae227444d887f10fa37641e0827503ca079c6bd87b09bb301e402c87b50f6619ac25b85409baf026404b88050fa2211a6eac2df1061374e26585da9ba30f6c18a4dcf8d0e1cd26e6c5d3029d372e1ca83549b930f6c4414dc783521c626e2c2350ee9370e63f85e29b831abc4404dbf8a8619f26dec5430d0936ee453887e9b73229c43e48f191e225fa5f7cbef13a936de1c582f9065d36d62d3882e9b67169c41c4db190aa2aea6d7c85315760d6c1bf8ab3012e024c11782569b5b08f423d4dab89921d426d4c687097617e26d3c7bb1105369602a8a2d065e0cdc17f80e09b4702e41994c6d98da24726d0c63f0c6a2b1c2658aca9b3f06b406081089b3b001449b88dd940e2372482c90500e5366e1468287090536660d584370901361604b809506ea0d8c6c28ac29b2f030418b4d95818a177a6c9c3dd08f936461ba83dd0629363e11783589b1b23dc0294d8b889e12726c4c0c50bb9361e265875091b732043a848d991b623626c2cabb1b07115424f4d8187e621b26bfc0c5062d35f63a88c7f0bb532de2e58cb69af7213c25a8d630cde21f26bcc1f91ae635de63987529aeb10cc4484d73818a07e41bb83189ae328144cc4423895a156c2754421884601842104d6f8b8a19fa6b6c88110fe1b2466a4d6b815e03fa645c419191535a61c683509acb35946b3c6c30fd221f26b2ccb310fa21fc3628c8a9ac730dc2a04d619136227c22c8c3e8feb15ac03386c50fe9357e2b384e49abb18ec5d94d5b8c7e18ec5c34d598ace13aa6abc09501322b4c31d87369aab35443f487eb182e019c6a9c4191101354643e887f082e305a6a7c3770082043a6a6c5cb0d0a19f430c80ad0d76053a60bc6bb182d352e22b88131141352622a889e9a8f10541984ca38c6e328a6a2c6ef0e5d350e47489c70e2935061138354932727bc4c94d3f8dde13e430b4d3d846a0d5269dc4ef0ee934e630c8d378ee2213a69acc7513f134ce4eb88ed12b20c62698c3a310c534be39e884e9a5b25544748d2b93f22162694c80b1135349e47489ab0bbd32c6011801f1961349617d83ff065d0e661cc82f1092d243619d848091cf01cc473890c9a470fa41dc4d218b4e1c6268fc84b0f6533662e58cd89a3b0d6c4314ce799ce178a68dc9ab141a271a68cc76f0c29345e37886170ed6226a68ac2f91839344e16f82489a2313f430a4d0f8816220a686c14d07b1342e20a88809a13280c122894591e22512683c9fd127d34160d08d03858e11ba680ccfb10d933fe6408c4899ab1f9466a4cfd88aa327a67dcbef12ad33e618083d299ef2fbc4d64cc18892330267ac30108be0f4a679c75519ae24f2678c70319df207c44d4921924223bc500885899db0fa46344ceb845e3222674c2c7010d339e4d68ce58e36338e47589c899c30e2c4314cdf99b625da66ec39d10c5336e506895499b31b9c3094cd7941a274a66ac7e700cd334e5008cd1939e2482667c4fd0c2d333647589fa924b28144924ccb85f60f4a664c301080a0f4a663cc5b0a29331620a83850935330e20583d299830c041a94941928211ec476897a997f138c0334cbd85f20e2c1a94cbb87c621b265cc8ed128132de37c853d0d0932d626b85f099671fac0334cb18d36178a657c38d06ad32b6405889c9957140c30c4ca993f2329e5068a0a994b18d44314ca38b861852650c6d70c25327664e8954993f0be41c28352993b23a464dc93d048932661c6845506ad325e2e186310de2184a64ac6fd0c31324e3188612992317146464c8f8a7e1a12646c6ab0cfd2576478895c9917105c0334c8985f20e1c1aa4c8791de26c2642c8bd10c5320e45d88629903177c63fc9d713de26ba63ec31918f726c463cc9cf12b531de4c78c75941a26aa639cc2112b131c650c8a1698df27ec636c9fd13d531ae37d861898d31a344364c6793fe2162632c30518c70c0c00c493993ea24e24b2cc61146923ce479896498c3008400f831898bf0e444314c5d89fa315262dc995128531665008511132b23bc4ca4c578fae21fa4c5c9f5131531562e186330c2930ae615895498a710542504c5185f20e2c1aa4c4f882a21fa626c3e90629312e2b380669893132c3aa4c4782fa1b442ae856b0f6d3116457865510c530de2ae8c369887170c31a8612987f165461f4c4184e61ee261fc2cb010d30f6456889a98771d1c00c4c398abe1a0a61bc55f10f930d642683c50cfd30ce13183d498631d044274c2f902230b6453889a985728344fc4c2981721772613c1eb0ec9309623187051145308e0a6867e984323b44eb4c1f8f4a213a60ec743109d306e47489ab0bb930663b287910421301600281fb1809305e35c8066982b103c6014c13860e0c2400c4c118f661ee4153855f00cd303e16381e8981b07ac0f44905920a23e602988df91be23e246cc8d90009302e3a4853f0f6d30263a4874b0031301e0028c0580a6236450288f692bf28644af4c038fbe1f740334c018a7a1bfc33e4bff85f60ffc1e94bfd8f7a2fee1f9886a97f313f43084bf789962e1a5fac53909712fce482807297e304bc05c80b697df23ac5074bed895e12b43d84beb81ee18525f4c20106652f9e06d85f697cb0dd45a14be396862f861bf8b0c97bf2f745a18375164d2f761b183691655) (q (ReplayFast.packedGroup 6 0x2b1c5618abf155e18bc65d8c19995221624fdce1f00aa016460c86d113f61b4a739c2fb1a5d27ee4fd8aeb10a2399a4fdc50b0b86184c3088099012a1cdc5738687115e22dc4748ae315862afc4298e1119762aec50780f709fa27f45578ac713f6397e317885899f310ac21c843319f1306660c8ae31cbe387c2858099012a015402c885110a62bac55d8e5b11461cec36685c31ce3184c1a5884e9833397c60c8ada9cdf27bc4f64e6d91761cda735c5a70a1d306603b8057145a01e402c87d70e7a1ecc3d88541002e12b425a8275183239a617d884e9cbf397c733c77915c5399660982749cc71dec5634e5f9cbe37d2730cd350bb5397e70f805900aa025404c850b1cb61b343b58e589cbb1dac3084e5b91521cda72cc5c30c21387e2858e1f0e121ca46ab8ae30e52142c72b4c798bba26c64d88c79062d395e4288e559caa2baa629c097012a0e746294907920e01ca47bc05311ee266650289990a51387e02a80590d9a1b4431b8e1f0c6a2b8a72ace3f1135390e3f08dba9c3f21445758aaf15a6142c3438e5515be390c30d89fb13fa27243198ac70b4e1c6c0d98e1e9cab2144575850b114e394e716889a9c87186c604885899cb06cc6724e1f9586273c7234ce383661c5467188589813387c7088abb1586273e4558d48939b273c4e648e99c86117c55d805900aa23a460486d09c8b170c5fc48e99c86117c55d88e9181322bc71d48e99c86142c535805900aa28b436a85c511d2213c60983cb1c8923a6721845f1576113c44a842b0a1623a461e8e3a91d3212c02a80590daa17145698ae71586142c3438a6b00ae28b456f88d715b6302439e814d15ae1a143de87af07ae0f6c21488731c6e282c55788e906ce06cc4bb847c9ca300540a68dbc9c9f255c18b4e4d9876213a725c84d0a7e302c1e786849c930c04723c85315753916342853f15b5390e2858e41914638fe40a8ada9c7b2aec71dc85315c538e60fc8ab29c6f025404983a30c9e1c7271ac8b1012e025422a8391093d38ce1f4886c9c631eec71688469c5f23a450588689c5b201456d4e2b8f76211a714c07514d6045405280fe9c4f28544ae8314942f285c50c89e69c4b380c55d4e238f0a2b1a70fc09501260d6c1b1836f156e2abc631c6370e3b036c096450b8a16318c5738aeb0e3a1b5c343885110aa2b8c55d86350f0a2b1c70b8aaf1c3e1c7c6708863156e0d6c1c883950efe1de45618ab315be2b5c16f804117fa07e450a89450491387e569862b0efe387a710cca7138d387e5738ad315be169c38989c711d2282c43487bd1bc5385e04a809301ee383e1cb812a98c71c7403c80750d6a1afc383450b8e3a170c3438095012629ac02c8055145a1bc437d86d11c1e387c55d850b155e18dc07b8125019e1854475cc3b0a06318c427450b9c3e2aec56f86f115a61b5c2858ae30c5a385c5638dfd139223ac4fd885906b60e046c18ac28a17229431a8863072a142c5594e1f90a62b8c2858e1d8f0e2aca6c1c097012a22ac6c14e178c66170c04c809314d628b427e8c5d0a4a03ec2698e09803230ec181884e9bfb169c31487129bdb0c041e849d387b61eec43f450b914a18d4431835b15be1bc456985c30dae015451687850ef22b1c56b85a70a162b0c66e83a9156e2abc0fc862b0082274c4aa88e9131e145428984bb09de17dc30a80a501bd274e04b809500b2015c516831506320f6c05c887f093a17dc3f8889909ce12b460e80171bd923b605c8e0a8a172b1c2d388a510c60b7c70b89e913d627b447488eb11da25544e9893f13961c5c389850b036637f2285c2df15ae2b1c11d886306b638245578d31156e07e418a824907b6142c43f87bb0ead382623a8ac70b4e04040d9862b075a1c6c70489cb10fe23b43dd89ed1b6523be47789cc9c3710ac70a88309c3303a430a4e17914a20e441b87bb0ff235ec56d4e158ff22272709c0d50669384604a809306b60da41c08abb155e03dc31b812a9c1f015402c86f10df61b446ebc8a71bad383607b8ca29c1712ec2fb4e0980b228b418f8327109e17dc25784e69bdf07e43a9471d80b2015438e86f10df61b3238ecaeb0e3a37bc56f47ab8f560f62702c6431a6133e655f8cf9157537be428877f15c51c765758def0e3a2b4c02c80550d9a172c33586871c062aec36b8acb1c0a2b1c3c28e0790a22b8a702c61d13ae271c47489ab15b638146e98ad69c0b01dc02b87d70e7a1edc4278301060609d2701c85515d538063dd87509bbb18846ee4dff818a0c624ebc61d0b4e1c4a38ecaeb1bde2b2c343871d0e3e37d44eb8ae29bfb0e5c557496393fa258a4ebc8630f0a2b1c3bf8adf0f0e2acc3bc8ad713ae1eec43f83db06b637f46e1c1f9062a31cc62449d786b6370c56182df13ae07e46fecab719c236c24ebc4cb0eae274c4eb88e911da24f44f489af0492143641c850d0bb5370e265839d07522adc55781f9018a18946e187568baf0c642eb87549bf702540498df981ee0e3c0954df78e861ec26fac85115d537ce07b8aae9be303dc0954def80b2015436a86e70da537b6425807700ae22743dc83c904e923be6d988ef13e137ae60e8ada9a87350c4d54dd79bae2b6a6f4cc0915b530ee5358a2d0e8a30ea6f3c2f91bcb1cec4274ce399c627ea6f1c77915ad378602081f91a25377e16f82469bbb) (ReplayFast.packedGroup 6 0x12e275bc3011d593ad64188eb390d63ac665389e88fdf0f641e8816f18211fb63f680650fdd3abe0bd8883110220fc7544ead845e0d42755c23506b13aa603180610fe13a9e2e286b5110235bc752c67d054e05bc61b806688db06740d08c4288d711b4040846a9d47283c4e486a110da058438a4ea185be10cc23d4dd98602213c1e883d708ba376274fc45d187d3a7636486c700cd3a6e36186c500cd3a66249848506a13a5e0318065083d3a560d0846e9d270ccc197817901c13a4622980f306a53a3e5b283e316f135f630e8d7c935728344d585da9d1b31dc2884ce9807633a2745c81308c22272744c027005617da743c61d1ba53a164d885da9d07170c31a85f49d032a8c0434e7d833a186225ac67f0d0212d42a14e5d82de1a0a481ca05120538be0fc875118e60c52712c4ad0a853846013817919a9380e013802b0bf136f6451889b089e235a4efca0513bd36862ed8c7f0ea9353622f83589a7331dc2ed4ce5914a226a654c2df107130ee3de84cb10d2304e67b85da935b27f44d649d5879e213a4c8c82f11d738bc4f448e997de1d4a3d4c9fd13a91b4e08287a919522b8c36986430b9623a44278a6b0a1623ac30c80751ad628b46a648e98a1604142e588eb0c3201e402c88e9187523ae73681050b96142c5168a6b109e23ac3428dbd1ca923ae28581050b961ea46548ae3109e23ac55d84ef0da618fc5638643155e186c3578ad3012e025403b807500ae28b4535807900b21a1c2588543182634e456f85a71c06384443d88750fae38a456b84731b4212742878ac319ca2642701c079096201642a188151c051b4e3d48ca915c61b4c45281050a16172c6abce5d11351b4e08285cb0a1618443098a2d14d6389407d88eb0da524764fe891c91d7395c63284b10d091ea63d48ca915c6015402c86350c761b523d4c8eb19522b8c08285cb0a1601dc03a805500f2016430987a91aae02bc73e814f06161a1400b85431b622bac7148815116211a44514e7f9162218a73ec1050a16172c3088a2d14d636f62818c129aaf0414475850b0b96184c5168a6b1aae03c43694d578b96184c03a8a6b00f2016407f85cb0c26213c474c7431b791ea60828d5719522b8c28585cb0c2623ac03b807514d601e402c8e3701fe35ac0568db115d6213c6de86850f52228c44d88b111d211a2726c7af0d09355e2858ca915c623ac55d8099012a015402c86d50e6e22bc70148eb99522b8c08285cb0a161a1c47587090d5618ec6ab8acb0c26385c46480fb155e2b0c5738e7d156e0be47264e7d87e603141b98e659b02393e50789fd1c9d23ae6548ae3020a172c285805500b21b5431a8c430c2203ec2e588ea9ca7144c5078e4593fa2642654cca91be938b63198e449c23213c3d887b30a7e07947324d39820a172c285807700ae28b4535807900b2140c3b3884f1826395434285430fa2200c3d981e504e932a669c8adf1bae32a469c8adf0a1622cc7294ca99a722b7c7168ca89b7b00540568dbc9953142c69c8adf15ce2b4c02a80590daa38444fc8a0d14161a1c44d88b5158632ec6544e1190a62aec40588a308aa2b0c70888590c3618a47228ac69cf703dc55d4d3995b637d40828d390d6a1aac41288570a16205471488a311ae39e622a8e469a7334e47234e778f5e0f62736c74315b5395603a80551bd302cc0a74d39820a2b2c6f485cb0a1601e402c8e550c8203dc56386190a06319469c884f0d0a1d0c2a14c65945a29ac6324d3981ee172c72b884f1a7230ec39d8355029a2b5c1ad838f07120e4c55f8ac3156e2acc72dc3dd1b85395e03a805506020c140a74d4d9a9a2b6a72ac50b020a172c6f488571caa1abc32c84fd0c3203ec61d8075145a29ac56d884f1a9b172c30c80fb06020c0c6a6853f003139566f4850b00aa016436a87291cad38e600a850301fe1862714c8151135387e17c884e9c130c044274de99c8e142c08285cb0c2603ec30888eb945a29ac4754d298ff220ba67cc4cb0bc532a64748abe98130e9424b49fb815a0f4a369cde9109d04162858099012a015402c8e1f020a1b343698e5b1cda25567038aea820b32a42858e1f13f62b5c35f8ad3020a2b8c4288aeb012e024c5168a6b00b2170c60486110c2639142818ac709ce18a42fb8859017202944fc8c3b00322834427895503c60c0c17e81dd1c522adc12b8e390631307e0fc831892ff229c69441058a1638240828e54927f39bc4bd410599521afc5698e0913f6387c3438105063b1dfc56f4105820a2b0c43183911b61041656786db15ae307c1ed8db119c2218c55b835b072e0e545578ab303660b7c0fc848312f225fc4fe8981127e255c4e88249063a041438a4c1f904a015c02c887f0f761fc473b842b087210cc67c8abb157e376c1808c1f07a139de431835b0f0a1e1c5638ab305be36cc4f689ef12f621542408abb0366385c5574e099952387c28588a51c1132a670f850b0132025402a80590da21cdc6548ae3115e382657585c31c12310a654c50b0132387c04a805500b21b4439b8ca91c222b0c45b8df49ceb333442c4ca98b86142c04c8e1f012a015402c86d10e6e32a457188af18862bac704c6110b8628b453588551576140c07d8e089953142c04c8e1f012a015402c86d10e6e2b9c343885110a618443098aeb157613f445b88e901ee))) (q (q (ReplayFast.packedGroup 6 0x3dc65dc868d17593dbe3818705002112ce7a584b30c293db621683e308f53dae13987ee9ed316942cf89049ecf037420983309ecb3d94586838315e13d961b7836d15d93d8e4298b569ec3066c0a84f5f870601041244f5d977a1a345d84f5b832a07227acc4e30ec93d5e16282c903d13d5611987749ea709cc77a87b29ea302142c78f4f8f7229dc13a4f4d8b26163c25c4f4b807a00e430a4f498b1216fa7a3c1b30e2d3d165da868d17513d0e219843f16853d0642a8b4e9e7f066c0a74f3d90aa2d02793cf2717913cee014802706653ce63a58f3785fa213a79ac83b107e1ec2799c5c70e92213a798cf311e6618a43178afc9e672e1c3168af69e632ee4582862b171d3cbe26985249e5b0bf442781df065d3cae198833705fa084a025c09300953ca67948b0d06ce2bb2794c37d06ca2bc2793c7bd177d3c96003800906153c8e5a68a97164d3c8600b81e50a821ee278fc5f702f617c278ec2ff0b92213a549c50b0d662a4a78dc0fb06a53c664b9868d13e93c5e25684d7153d2a3e00982ff151d3c4e71988690f7a2cd2769c7750a361e7271cc3e90f7a2a5c6b2ccfb10d53326185803900760d5a555c063029d2a9e0148027066d2a8e01e803b0ee92a7e3d88a770fed2a6e5a989ef03c20d42537c1db14dd2a5e0fc8c4c952719ac35b8a7700cd2a3e06a8a8b86660cc41518212950f139c2f84a8386e207e418a4a7f885a0d9423d4a7b8a7e12e253bc7b105361ee2539c1b306fa120a537c297042129ae0fb875294c3230c6b24a4d8b9a38e200cca5b003128665248a18941b29045064a079476281a502ca61140927d652789f493df297c4f749e394ca278a4e0ca57138126de52289b6936b28dc4da49a1945e26824cfca53133d266e519899a930328fc4c04973949a25ca534c4491991021e516808692d728b44b549679456259a01bc025006d00b6512802c929b006c4a64a2780523b4a511c2b91e25012e012804a808f00940234049804a0122021c08b005e010a043ca27010d00460088086801f003c043400d801a021a00cca9f003128665458018941b2a0c00c4a0794f60062502caa7003127d6549801893df2a8c00c49e3955600624e0ca9b003126de5438018936b29dc00c49a194de00624cfca970031266e5398018930329fc00c4973951e00624b5ca6b0031259e534801880fb01f400c407b80f6006201ec03d003100ee01d8018806f00dc00c402d805a00624a6ca23003101fe03f8018807300e400c405392e6014a002c973000901ce4e0807291fb278c47e48e593c62392471c9e311c523864fa88e0926327d4498491993ea2462488c9f5122123d64fa88f49293281c4cd4947940e252249aca05128d24be5028934922b281448a41d7941a075a051ca0d0145248e50689b6921f28344b3490b943226d2484c98112d524064c08922852727bc14945839342160a2abc99f0aad0a4e4a6829283af24bc0eb40a3921e028a039c90b00e523f6484807280a7240402948fb91f6014a472c8fd00a50016472800491c7238c00248e191c20012620c74b188138e60088e389ca3174c7284d61807a3582757c1791d5d367e1b98d9e9af722946bd4e9f807a3a7a755c3031d553a461c78e9099870bec6614d4b916a352a6c2c35b1b090b9604782e485c7023c17141b5811a06d20dcc08d037106de04681b68193007c06440cb803e032a170c08f05c107fe01081fe83fb00840fe40ed806203b2110c0330441088e0198222844b00cc11244f3806a13ca278c03509e1133e01184ce89a3008c26845a9812216a2021c01d008516ae04885aa9da70a5c7694ed7917a3b5a78ac39d1a493c4e04b8f1298a722f46294e178c86385a6afc02b1abd35660158d589ad700e46b545bf813216fa274c02b09d1012e01b804a8b8302642e045b9813216e22dec0990b7916ee04c85ba81bf009c06f40e3804e038a070c02701c1039601380e485eb025c17a42f3812e0bca0e3c095038d073604a81cc808f00dc0234049806e01220e4c095039130fe01e8c3e81ff00e407f4239807608e2272c02b09c9039e01380e685ef025c17b4219805208620e5c095039513ae01584ea89cf00ac27344ed805613b210bc029042d084e0148212842b00a410a421180520842760c0951d813b560138ed49c4b156c71244238056108a789c29505ed3c460d9837308f93c3e0be86d51e1b01942144f0b8a7a19f2784c53d0f6d3c1e28287749e0b14f43d84f038a7a1d0c40b87b09e031d0c3ba4eff808a04b277ece2710d527f63d3868292af27f44ab4efb82d6126a77cc855168d282e50589f89def066c1e94ef58fa61f540334ef3980621fa778c26b07a1240e48180729ddf0a6c13b4eed8de2227a775c1a50e353ba62898515094a1342773c6a107f621b2772c0c107f60c5a47fc053138223fa771c7bb0ec93b863468b9493db27b44f789ca9dbf18ec4314edd8c86218a759ceb3105d237646e800491bf0b8402988df12a1347e68f83d0930b27d44c24edb84e20f4276cc0b9062d3b5e202887e9dab029c0b680e49da7076c10b4ed18d1a21a2505ca0d141621aa767c29707a13b3640a88a29d971fe44514ec984e60f424fdc30913f53b1e27a86109d8b1bec4514ec38b96213a760c18f02d6072275fc7bd10d53af61c68eac9d771ef475a4eb98a76) (ReplayFast.packedGroup 6 0x22c28a8ac4a1f707141c7812ca1f3029406f4c2b98560c5a87bc8c91f0d43d63de8838a1e7232462f50f18f7a20ba3e5c8ff0f953f2e0e28fcaa1df282448586609213242450a4fcb871e3f2a876c2d708f543ae0e287329aff0dcc6bf50e991761afc2fd87390e6616242b0851f0b75439e153841ea1cb3a0c2fb86bd21c71464870c4ab09cd437e2e286ab0be943763628880a18b3e1436290c4a1b71bcc3778fe4a1b339bc41750d7805e00cc54a81f904894356048808f106d434e04a80990da61cd2659c7e91965434680681f915a9433e0c281b888331064865c73d0fae00a40158764a187432c86150cd804e00ac52486bf0bf5432e04a80990a161ce2864c6bf218f170c2fa4df9838a18f46fc50c59f0a3bcc20b8e9aa187025404c873685cb092412282ad05c9430602989a68d23199c3308137026a1a44603441998ae106453050bf86f20dc45be50bd87ba3ed285dc6450d5617148154bf98c722fe283ec6a107da21b27dbc5a70c563f347db87190d4241f2268c4d1130a23ea85cc9c91d463edc6c643eb87d642de3e2886aa16b1c4c7108868a1670abc15a8246a1631a1c6e450af86fa06cc24050ad8be242ae25690a98ab6139a535ca6b11f1411e2199046a14f388438d50a5a07238ca47ac8f511f5428e47889d0a143167c2d281ab085e241284fc5a50aa620ba802c1eb200942760d881670e29426e05c85f8a133170c31985f0a12f23ec4c28ee8a12b18dc2fa50938b8a1ad42fa50918f8620ba847c7650f1e1392846ccfb1c65422e1bb8d7ea11313842fb50879c663884389508581223da23e5c9dd0f95406e1b9901aa10701048414e0f81ee190c70750839fc2144c25e84f2a103242c4e2507f88663e7e1ee8f9ea0fb06a4482507b9e7e1a0a830d0610cf941e63b28a6f0f6d130681284c0a0ef174c182884ea0eb169c7f050678d1e419a839c43320e30f74788506f8b261c1a836c30320d71d2c4275069860630c2833c1350cc541960208510a0c74164341506183361a0a82fc1b511fa24b282ec7190a9a1c5282dc2370ee941660b680a701bd415e48789769f1f00d40178f8f150941563eb8882a0a707b418c4d978fae1d921f3c3e71b2d414612c87b2850b0fac4358285076d3e663fe8f98a09f10cc824504d8ab216e2825c5cb202541261f19047836611f2822cab7001a004400789b49dc31a6c77050438b8617da820c2b104bd1a9e35388e5137d40fe008800d207b003c4cd503b801e27ba817cb53205e2c1281cca13206f273438a4fb78d3e3eda81ac1d30506097a818c637206140ce5f7886aa06303dc1a98ca306ae0c0c18285f1095600ea817c6d71f8540b607b8128a05713842f8502983da301a813c4db0be1409605f85dc8983240c2608bf2a047030c08750038d0e400a810c88110fe1fac60b44c19b1a130446e40a1814203b2388c95b19a2321c4ac8993018a188402084cb1ba6353c388851491c3240c5f9890711c236347ed84c0a03f078413a4ca181d2328280ecd531806354280dc3dd1fe140665c0842d16ad405e3218f92a02b0c0c18289e2a02703dc68850118b96403c11a86190df23f92688c6411a21403e11a85051fc94036045808f0491402e097867ea0130abc15a8242a00f240c5f98d8d1fb613342f144c18982176a802c4bb0ec9400e1ed8880a003271c4eb4fff9576385c5574ffd89961d5a7fcc87f10fa3fe420b868712b6305c64380070012002c51d839110c6186c321863f145e26dc0628cf89ff7190c5174d538d76354a7fcc87f10fa0f6c20b86d3062e305c0628ff7945e3fd61d48edc9fe7294c3eb8a569fe303147888fef99be0c5a7f6c74b04d21eca7f5c3dd035611f27f4c3e71fcf031c18b4fe58022003401d4fe38e7a1f6c3b24fe1808214527efc7bf0b4a20ba753c1f90ead3a96440887d1d4a19fa72ec6b5110221f415385c51c063a9c72e87d70fd2019c0b781790d0617e47eec58f1c49397635a888110fa0a9c2e28e031d4e39740bc8067186e1a0c0538f3e9cbb0a9c2e286b51c0617d42fc864b0ad2139c03384ad1cb923de2b888f69fb71a7434c88f89fb30de41f24fd7935a176a7eac0c518fa3f227e9c6991f6d3f464eb8b029f9f1de45bb4fcd8b4e18ac3894fcb81ee049a7e4c6211b113f1e07b8c5c9f8b335c66d875511da0c627e1c5c30c6e3f0607b86129f7f06a448189829f7b18dc2f84fbb83d636427dcc68b1f6f16843894fb585be11ea7d9c38f1f6303dc1a943e587ca3ebe0fa83149f5b092412381d104493eae16f8a729f4b1f5c7d28e9d10f93ea65b7839116893e9e5e485a717153e963f5873d10fe0a8c14c87650f661edc26d85911ac53e8e68d85da9f4305f43664f9f85be0dc423d4f9d85be36ca7cdc5c709b612e27ccc2d5106d1106221844112093e5e52f8ae31f122f2a7cac64f1f270e5c4314f91826e301a7c3c64f1f0d3e3e2d385129f1b2d3c51d8abb1f113e2e048808d0e313e267c286c90d8e300c645887e959f2b3c008800d001e25ca4ccc4cf1332260a7c3c3a910c53e1643e88810832300a7c1c21b048d3e0661b84b90ad2159c43e4f7f8f7621f27bec1b511ca24b27bdc699099a176a4a4c9490a513de67bc837f06ea2c2a7bccb1106f22caa7bbcf7706da0de45934f7796160d8c5864f7587ba2a0a7b9c2650f69)) (q (ReplayFast.packedGroup 6 0xc7e18f800b0012001c08389ef10a2214c5328a071166229c45a82f910161e045278a05148226d452283750c52454445186fb1e3230646c05151800e002c004810713de214c503885114ca213444b846508ce0d2c30c8505010d0c7e0058009000e041c4f7831f1ff32144532431f9ac20c7c7fc915122af2044381889a9e4b113c22a8f24a2ab06840cd83d4a2a3021c74584651e49429e37a8c2e9ff71bdc0434ff988c6119c7924ff78016002400381071b4321444f74d6180160024003810713de0be4553c85314750c7e8b6889c820f1dfc0838a37063e2a9c1ed82f922aa29244268a2d0016002400380191b42283420a8a051fe6293c34d886d142627347fb8a65222622c4431863f148a275c36b8d61113e186422c8d6a9fef041c51b82f911b53fce31d8e8591923372700c63b190536860838a3705f228ec18f8aa705f6016c02e8475084a45448bf431f90ba041c51b82f914760bec51f839d1482002c00480070742266c1d189a1063e0d6c8aa8a490efe00643bc878514a6291431284cb1c02281444086871b4138061f182df1eda25dc3bc8ca71d7e294a286c8af22fd041e0058009000e429c5028107117a22ec2868a2f0c862174673c05b004e00948bd4ca181ea072a46dc855147514360038009001645f428680070012002c8538a0522aa2924425805f0052132c7f9450d800e002400590a7140a4554425805f00523fcc083885b0a191c460fc8711063114368aa8a49000e002400590a7140a041c45d8a4f0c42031445e8a41036622e400c83730f0a29142d38ce70d0e14344ec895b062e0f6c70088828a1b213466889cd0212328438c4107800e002400590a7140a4554425805f00523fcc3c28a45000e002400590a7140a455452484cb0a1a3fdc06286251d0a0d6c1bb8863146618ec3cb8a4f0032041c343887d0f76236a083c5a70c4a178c4d78c751326271c28a81070e353a163c28a4522aa29242868ff70c4a031426580070012002c8538a05145a016c02f9197189207e451983a710c618ec3a887bb10fa21fc366915706723fe2286d1551492001c004800b214e28145208e850a1a296c8c483db10fe1f4452b4e8586b60dcc7fd88628a1b1e1452291551492132c00380090016429c502850d230a26840628625232e1d443dd887d10fe1a1c1ed8e84a32f27644ed8c8712ba0c5c80185e2a3231a1c44051858c8645961d588628a1b29043c28a4522aa292426580070012002c8538a05133607e416f915f13b2276c66b8c87128a25744f48249062a0f6c440887f0d0e1eec286515f83f23122853c00b0012001c8be9165230a4554524805b004e00940058009000e1de4529915f10ba4654527869b0c3a46440628a2f025a04a40d281910396231c00c87bd0b4e429c43451958016002400388c9118a290400c87bd17f6283c3c391291335457e8aa8a490ef2294c2659165230a002c004800710c6457c1f98a0d1fee0e9c0628625133646440fc88671a661d5a8afd15514921de452984cb230a002c004800722be00643de87871c5e266a8b2d18522aa29240058009000e186c31f86430c7629144d08a4f018a1a6c8c89164a32726b42ee51918996178c4d9895d063207e48c15185a3220d6c8c28a2f205a28ec1af9182a05b009c012902ca323002c00480070c86463e8c289a0a31b1dfc52d4d659aca0c5a8c5ca0f10d546263c5915f14a5461e16f8a7ea30b0ddc8c1c7871465460626588daa2ff2154532517d8f0a26da6d0c5db135e30843a88da10f7607e443f831f146d3fce7f98a52a2f704b40948191039545e60d98d431b1145de50382f9146d3fce3a68ff3211d45d6265917383f236828b8c08722df207452b516d900a295a8b5c0871036295a8b4ce2110e5459e22788b1113d45963bc8a52a2c7132c6d051618f7a00628afc00b0012001c3cb87951336370c522515d899a1314603515b8f761ef43b28a52a2a7163c3415151801600240038f25063e45448a989a0a2b3066423451578012001c20a84050615455642686351d11454e4528f25147e28ec553886307b61054520842d06ce454c3788a4f03661b5c0058009000e1bec31a863f0efe25cc5248a4500321a247e690a3a14611f28a9cf25154e1054452884d19ca227c1658469033a1dac30c5151914a3b728a7c123229b06540e5514b8396048a8a4c631218d451e3ed87d900cd45161d1914381b60cc28a0c3db066944fe20d841d00cd312e43f887d08361074625513d881a103c74e80670ad221f289dce5d0d6a220443e840d081e15a4033513988560f4a89bc6891f9144d60a28682936326c42ef513385360f5a898c3d305320f62897c5f7174544b666583d705863bba895c2df106d44a60fc912494d716a453589a4a24f0fdc0d68482a24b1ea43a950e98d7e21f444082a721d2019c2b2872f0e721244891c195038d43a60ba817921d1448622f83d0a23f2b4c007800d13e930160f98c04a23b0fe43e4886aa2370e2c1a8510b806a23e4885511987d21a4c63c4c7b98f61772692c39b1a49445e3819115903e228a889c8b11fe9444645b8eeca21f065c07f510d8e8a1d1c4e0510b8afa44260c68bf2a20f02ec18b4cbf8bea17dc0be8cbe9e9f212c7a7510589ba4262881c00f002200e2880c1c5025935162d88d44a1ff191c62f50fd8122) (ReplayFast.packedGroup 6 0x118c61f80ff0c31274e6b08a411476041c02d800b0012001c215842d0872260453288a5113a227c37d87030e0a1e6e7b08087058a0f62286c63b220229244e98687018a040451d8d6114820d741869177062e1e6c529850d10c61e441d651778016002400383db07e6281445d88808f3718ec8808a49018a04041868d611482002c004800712ae283c3cd8a0522ee23145fe80188f37256c64381011ac222ec43183ad0f3629148cbc6251ccb132c2ef49d39ac2290400380090016274c50283f314760d740628e6499f3189467c51779ac20c34850c8630f0e0eb24e9c63b020228ec6b08a4106ba0c3445d90a110c603141d687910f36294c52284cb0c4a178c4d789b3184225743a889d3062d358651d8d6122fd1c4606287109fd719547f5517184721dd285bc8c110fd0fe61fc90b68a9b13242a6850e9b4f002c0048007149e369c78c516f8056009c8b5c6b522a317142fc496d91ca25b28a5c6352203170c7444feb87523faa850c00b0012001c50c864721993fde35188689fd7009c01291009dc719548804da780160024003869b22a2171450c4d619b4e358422b84590e06021a6b0c0070012002c6b08a3b1dc6466a7b4c271010d3b8e458889c9b4f358451d889b0012001c00588b12335358651d800b0012001c512919b08b222c4382889e9a6b031488c4a25a2de45aa416c61b0c4618a48668a4e88ef3cec51b433f87fe0f4218fc00b0012001c343867d1e31041e0058009000e0c7c00c884b005600a469a8a4f2332465c4ff8e6f067e3b8c519810714a61d943c987bb1b6a2912083c00b0012001c08389ef1a6a293c8cc919713f2336c8ce8a07060228fc17c89b51ac229046c883dd22ee0cfc50188f113fe39bc18f8019109a289400d81fb1fd60b5c416882f0b4e26dc6d3847d086211dc8428a1907ce3a243268a2e9b4f28ac512801b036206ac7b4482d8012001c005919d140e0be44da810713de34d45279199232e27e466d8301147e35845208d9103f63fac18f80191b4e1a1c50089cd18ea1d3c41691a10bb629227f5c009000e002c8ce8a0705f226d41808a3f1ac229041ee9177067e34d45279199232e280c47889ff1cde0c7c00c8a2b144a006c241883708f606c48504ee39ac2290419f8d35149e46648cb89ff1cde27e466d800b0012001c8ce8a0705f226d41808a3f063e0064425802b00520b7c7ba88311dc6294a6b0c00b0012001c8ce8a0722e235827ecc7b713810cfe003800b0012467450391a50ff2369c3438d35149e46648cb8a0311e2001c0058009233a281c1808a3f05f226d46b0810713de21448b88a6514820f7419f89a11e22338c2158fd8867f001c0058009020e27bc4288a65233a281c6b091711b4e1a1c69a8a4f2332465c50089cd063e006442680f72026452c522833f1bfa3f6636b88a29b4f001c0058009233a281c6b0810713de3fdc5178851234a45c45328fd901ee1fe46d34fd99a6a293c8cc919713f2336c003800b001246745038301147e0be44da884d1c0629247f48a0311e227fc7378d61063e0064512805d00b6006c520841f11061eec417883105ae0b748428f2588623faa6d3cd35149e46648cb89f919b6001c0058009233a281c1808a3f05f226d44268e0314923fa47fb8a2f1ac2017402d8f25083e369c7ec4f259ac222ac792889c9fb334d45279199232e280c47889ff1cde27e466d8007001600248ce8a07060228fc17c89b5063e006408389ef144a006c520914b0726266c16f90bd1fb220e421784312109452e69a805b004e00948a58123229a228a8a5cd35000e002c004919d140e016c013802508ce0d2c8a54ff7909a380c5248d35149e46648cb89f919b6002c0048007020e27bc8ce8a0705f226d41808a3f1ac20dec062831707ba45c45064d3580160024003919d140e0be41808d6100ba016c69a8ff7110245c420f4d35800e002c004919d140e34d4517800b0012001c08389ef10a2299407b86f1233d3fde6b088a91fee29928cbc00b0012001c08391ab13dd34d68d78a4900160024003810713de467450382f9136a0dec8cb80c510b234d48d651af9ac2213401580270d7e17e28d6c6870bb90586240816108f546a6454889aa33f21348cf51a1a332213401580271d1217e4343871b0366468223bc00b0012001c18f80191456289400d82dd08ee3f9c7b4516d878609d26b0c00b0012001c08389ef140a35844c08301154d456e375889e9ac3002c0048007020e27bc426916d149e46a46b08a0f199a2164428861b232e214c5328a2f140e1bc47e04d61a2b621ac1f48d61146d46a6004800b000e46748d4516da2b6002c0048007020e27bc8cc916d10d2283c66691ab90b2214c8d4d1a5140d45c617c800b0012001c08389ef10a2299445589cf1e4a1c1438191711139469e4618880a32f002c0048007020e27bc426802b004e186c3139196a34b0024003800b05f226d408389ef06f228cc1bd8a2f22ee28341ad885114ca3c9411780f706ad468e115845106ad468631b8a2ea33f18f4309519d8016002400381072337214c4f7515b80160024003831f0032212c015802922b545de0058009000e041c4f7837506d245da8ccc00b0012001c08389ef109a00ac013861b0c3e465e2fb8a18a31309c43d9516d909a45460058009000e1a1c34d8e031431)))) (q (q (ReplayFast.packedGroup 6 0x21c78c8d80863f0bdc42c408787e6170c52781070016002400389f91406329c4788f11138247644c083d104e2021c29e86f9063e36028ecc05b000e0ed42198cbb029e299434386fb1add463e31b902d0a190bde1ad800b0012001c17b8a5f08ee26d48c782f714be0d6c8ebc50d0c8640b28eac597010d474e265869b0bb53cee512889c88ef041c79d42f786b6143402e80250052475423b8a33045e095c15e878323a60bda8eac50d06b6041c0058009000e3ab41a9899b070603dc5174f69a38e3da28e9c50d020e214453284551d5947461ed869b10d9473e28691cd88aa3fe28e1c22f1d5a470c12b51cb866628da8e4c67d0b2e1ec28e3c81b0dfe228a8e2c34f0c31470e15e82f6a3830e3c8c6c0f7198145a607b863d19b1433622f88a280bf017c3bc8a5ea1970b7c1f98eb480bf1434015800b0012001c014877d133611dc39d87770eca00643dd91c500be10ac8c68a0510a2299422a8a41105b0b7c23d886b0cef329c4bb405fa19600ac014873b0eca1eec3bd8a45001600240038777003214343be899b020e017402f86770ff21db41a88359105a1fcc428881514c920b607484770a1a002c0048007105a21644ff8a011cde3344418882f05be169c5068a4f23820e3c4da89a10082042c0628a190c624332865c73b020e213a33bc02b00521cec3b2877700ba002c004805f0cee432c8c682750fe621443dc8a6511463d4433a85409ff714340838ffaa197143408382371ff71dd430683588cef19dc01580290e761d943bb877d10ae041c02e800900be0f641e98ffb0fe609dc202840b0582470a7fdc677020e0f648e2802b00521cec3b287bb0ef629140058009000e1ddc00c90cb04e228144288a6511461b5c7fd8a4f1b4e45a46fe46778e76041c33b884ea38b00a4015800b0012001c39d87650a1a041c01383db066a26d44e090cb140a0fcc1f48a0d1302112469783d107a61e8c33bc67711463fe233bc05b000e19dc7b050a787b62904286805d00b610ac22f846508ce11f421280870366429c5274dad861a280c47889f919b629040058009000e266c42b850d0436470c2158daca3871434083835106b203dc1d94dad88be28fc1ee8dad1b2147062868107004e00a41c2833288ef041c1ad837908ed46ee6d38868a367268431391b2a33b0acc8ce51b183a20c528cec2ad08f546368658a569b2f1cf46cb4d618ae616aa553ca37020e009c014914094771ef46c3479b897a301a286c00b0012001c553918d0c3646ec2868a371ac2290451d8107004e002c004800700520ccc19a83a10746217c1ed899b13421dfc00c82df233a10ac21684390f3626045328a4f237e06cc502889f0906369c36b9037a06e25f28cec00b0012001c3bf80190a1a28dc083802700520ccc1d189a10742266c19a83db231a186c8dd8d611482452c31d863f1492293c52281b30082169c23e897912fa247472289cd021e467428a518d9476214c52f918d0a1a28dc0838027005228ec4298a5f066a0f6c0058009000e0ccc1d0899b074626846b08a4110aa29948e08a4f05be29cc8808a4923761e148d88a44a38322bc3788e2914ad46fe0838027005246f620583348f3728ec6b08a4108722994457879a9ff71bd47fd51bb8a1a28dc083835b1e7546d6349886ca3630104312897d139a25e4722891d001600240038a4f0366043c3bf80190b4e3f848cec5d90e35466e34985dca2ff0b7c2d388369f5f0fbc7d74ce7850e11ea46dc69b1c6514362868a2f1476002c004800719ce236a4b1c80511ad236e6b0850d145e46c44b180f50102290451d805b004e00940058009000e04940d2914d0326063c46d8a651146466c6c9917f1301466e4b1850d145e03d40128027024a064c02d8d612362453446d8a65113e228c8da8a49149e001c00580090c26172c4b98689031e020451d8977194e45fc51f8e33140a22948cd517f820e017400483d9102a09da821c6372085258e51d917f020e14345178d612362016c0e58963233a307452b51b984e20f628cec027004a17f4305812492c7258c8ce8a3aa36f23d402151b58c6e44028cec85314be289467249639ac246c402d81cb0a1a28bc51d830d00ba002c0048007140a10a48ce896319cf190c8cd491791f2245a4b1cd61236214345178a3b004e00940058009000e339c09280e912c6466a8d9d1011431258e6b08a4107e646c4527850d145e28ec0058009000e452c1d58a4913361a6c6c0835d141e28544ab896311e20c546d6833ca363236c53286f10a1a28bc8d88a3b10a6297c4578a25113546766b08a411476041c02e800b0012001c215842d13020f448ce88a2a36318f40138025037a03d409251af92ee329c6c051ad859611c2553caa713dd1e6e6b08a411476041c02d800b0012001c215842d113e22744c086f50dee1bac3cd51ab84e211841ec51a587e611ea8d0c27707ad40a60fa90289fcf0fc47f3519f9166226a6c9c35d085a364a8cec2c5010e206c13b51998dae226a286ca3b00160024003850d2335274e0e88c068a1b28ec6b08a4106ba002c00480070a1a293c4e98a051fe245de8a58a189fe30fcc516c0c50d36188463c49d38a1a293c0808a3b1ac229041ae8a2d00b6002c004805f000e452c52489d311b629944528ff120360f6c4c088810d9a172c37d889b113e) (q (ReplayFast.packedGroup 6 0x289417b800b0012001c1c589ef070e266c42c8a0311e211f4241843305be299452d802980360c7c51b8107004e00a419a82f70016002400380870a1a0e2c4f78859140623c41c2880b214e15ce453889c80370c7c51b8107004e00a48a080070012002c5028f3b05ee021c286831f146e0e2c4f7805f14a60e1c4cd8859140623c44ff899313f2329c1c28a411456006c7f58573224e29cc43587bd0f8e1d3c52f88f9148a3dfe4d280411fc235842884a5f80be294c3de878114b515ce0058009000e2814043850d063e28dc1c28a4105ee0e2c4f78387133621644fc8ca705be296c4358f7f001600240038a05010e143418f8a37070a290417b838b13de017c52983871336216416f8feb048227fc4c9874f1fc214442b98a5f1dbf3b7c50c4a5f80be294c3e38f3b05ee002c0048007010e143418f8a37071627bc42c89f9194e28ac00d886d14be1a9486085aa9dbf002c00480071dbe27027f5c00b0012001c50280870a1a0c7c51b838505ee0e2c4f7805f14a60e1c4cd885913f2329c4e0874313fe32e4083805d00b6009c014886b0f761ef452d88030f022914020824504360cd4212884f0f660f047fd4f3b85ee002c0048007010e143418f8a37071627bc02f8a5310b227e4653838514823cec50287c907ea21aa79dc00b0012001c2868087063e28dc1c3899b070a290416c82f7071627bc42c8a0311e246fc51f8a2514e611ec4e08a4f085610cc53288151152227218fca57000e002c004831f14323b7e0838dd18e86369e2e1884e98fb1e0c3bf83b2863f017c529808705ee14340058009000e0c7c5068391071a27bc4cd8a3390b227e466d8d72863f031402f8a5305ee0c7c0fc8c7d018a28cc2ef4c81899632048af4a3380be294c18f8475010e0c34080823b0766002c0038009099645f218fca33063e369c4fc431f80160024003850d010e0e5418f89ee9b4f28cc062805f14a6002c00480071a4e132c3c489b699f31bf43094aa785b207dc1214a5f8e12369a524c7290cfd28961ee8aa6865b03f41ac4087810e1434083800b0012001c1968a4914be299422a83530f0a27bc18f89f9194e33e444e889f033e289267cc05f14a6002c0048007116a22dc00c87bd2375297e196885114bd11de23b8a369493002c0048007140a0cb45248a5f8f0a297a524c0871ff214340838455139e29240cf8352949314340838455139e22ac1a8889d05924752196ca451dbe292417b800b0012001c6e889ef10b227e4043850d1fd640b47fc800b000e00244d0850d020e11541a980fd2202293c1968a0511563cea196cca718ea017c5298107004e002c004800700521a6c8e88cf9065a03144da51018a1a400e22a91109fd73b7c0058009000e37444f780870a1a041c7f5835301ee1964428911114c93fae0058009000e27bc8e780869dbf002c00480071ba227bc043850d239a44040058007001227bc286810706a618147fc850d020e0d443b688a29ba3291404382f7001600240038feb22ee293c02f8a530012001c0058477136a132c3c3899b03f23b7c4ec89db190e25742ed86870d36281445e8dd111013fae02f8a530012001c0058477136a29142868feb1192268487f8a4909960314640800b000e002423b89b50a1a232487f8a4900be294c8af91829bc312fc3aa465183660422043c107004e00a48e582f700160024003865113de21644fc8cd7010e29246f08a5b20061e0c5195003801600240038edf1eff1e044db4edf80be457c5294de185ee002c00480070ca227bc42c89ff197227e466d805f14a6290428681071bc2266c0fc82df1eea090c4c0821b06a2117c7fc4de1904a1434083805d004a00a48e1465180be294c0438a4914820bdc0058009000e11dc4da8f7f149e3b7c50288bb10c6195432889a1148a031426585df135e32e46f04edf9efe293c0048007001611dc4da805f14a646547bf8edf149d3dfe0048007001611dc4da850d010e2924520810722de28148c7886323ae26847bf8353085645f402f8a53036603148018d4f2305400e062891b123a31d44bc8cf920063c427bfc1b3018a017c52982f701d2042448d8cd718ea18fc52284cb19f21a1c7bf8750a31f002c004800722de281445c801908ee26d428680871492290417b810723ae268406281b3231e27244e8891d11e2042407483530856120416f9182a31f290400580070012475c4d081b322de281445c801923b2476c8c78718a3b7041c00380090016021c524868912e6172c42786d710b61d9c30851d980160024003871b231f169c8be516f8012001c0058477136a021c5248a4105ee475c7f889a0a29746545024087a296021a6f0c7870efe266c6f080189e33191c4578862810f00ac01380871c07170c31885f6810f002c003800913de463c4d08a41149e021c0048007001611dc4da82f70a1a041c7018352810f293c00580070012463c4d08477136a290417b80871c0710ac7018a0507e63a267888e759cea25e2701c42b0b860bdc286800b0012001c8b78e0312e61a1c42c8ce314061b6c4788a6520e2117c4c040878a1a001c005800908ee463c52780fd0b86268452081b3063e28044e68087140a45bc7448e0312e618cc3028687148a1c5438d86db0b4e299452d88a7113d021e4fc8ca70012001c00589b51482017402d88650852) (ReplayFast.packedGroup 6 0x139a6c5c097012a362a8f2c4af1b41430e31d90c2a1a71bc486951e3893e113c21351e18b8a213a8efc095012601dc03a8079025604941cf80b9208a47761f98d64a3b70c04799884f0b9225aa1e3c3c71105409e2e39026a3b3036c2fa44d98fb213643d885950971475e22491d502da2ffa8eac3850661474617d82f91686473e1f18b409aef07e46bb8f74a39b102c17d83d0a1532fb485451cb91e211ea8e1c17b1abe46fe00a80e0a37710b453f91b3a0ae0eda8cac2730f6d460e199832f02f2460a8c7c2fb065e4626203840900cd460e1538066a2fb239c4f24c0f8e961e841528c0f0fdd45de1838309140d45be40e88a287db21a443687c307da36328a5c5c3229545b63a08764a2a7174c37e81490cfd452e31a85f0a28f021416082c70f72228c2af86fb0a8145062b5817d00cd44fe17d914282d705ac0a8513d910221f42078c02a277143420e8880a2131ea43aa51038f8e36aa880c8ab19e2436c85390ff8e0a43a622c889ea1b722ac86cc821218b115c44e50c1a0fa1a7c1f588dea14f2aec007800d0022281a846c2ff0e860bf455182f905f63d3c2af84b10eea08e4818c77d0f061fda816c2ff05fa1d0c3d887b3154614d453280771ed540862db88cb0e71407601180210ead404606a80dd02a1403e2e291531add3fee557800f002200344d04ff983621a7438a4feb82f2037a7f2c5211abd3f6602b805508aa117c20f4fa5866602ac60a4dc99b9211f2625c2dd1209001e0038c4a9f13001c89d4f85800e44f27b5c007227d3da600390da9ec3001c8814cb3800e32ca7a9c007228d3bce0038ef29e97001c7c44cbf800e32fa79dc00721d13a960038ea49deb001c8104edf800e40c274ec007203935460038d509d37001c8074e93800e3f92708c007202136b60038f849adb001c7d24d55800e3d4a694c0071ed501f6003807c9527001c549407b800e01ea01cc007007101fe003807e8077001c01d4cd5800e3d2a01ec00700792a8e0038aa28967001c2594cc9800e3a72645c0071d351fbe00387ee982f001c77a4c15800e3a4a608c0071ad91fd600387f49807001c66a4a61800e3552529c00714c129160038c8a946f001c60b4067800e019a4fac007182114360038c028a17001c60a42f7909a1a0c2858684820f05f40b883d4810f041c043850d05ee21344fa864b0c9e216c6d08a37110127d60038107010e143417b884d12d6332444089f50a4217e470881791806294a4fac50d19922204083861b010e0bdc3dd884d12d634a452289f50c92368451bc5f902f228da6d0c56909cd34a642687e51c22139c2fc4a45800e26dc4f7884b007600f400c85a70eea29143fc90d913fd332600389ef020e186c17b87bb109600ec01c803d107e291400c89ff199239bc39189f518aa26dc2d38d290ee9041e0038106810f021c17b4cc9800e00e4426803d0c31301625d875094a70a9c42687f11d5213742f885f90c9a28de19280de8a1b001c17b896b10ea21ec3648a3685ef001c4268039007a294c00c850d0d0e1afc4fa8a5713de0bdc5228a01139a186462a86d71bfa26da52bc007109a3012286c00700fa220c532850d109a212c03f8a570bf23f64603c55b0a81299614c916c94af001c01c803d02f20c9465180de8a1b21f452b805f1176143252bc00700f6220c532887d14ae294c4258c0711262a8a603c007109a2354602c6351e95295e0038415090a124c2028cc894a7295c43e8db914a52996426867f186a296e0b7814e94af001c4b58a57000e01fc36386b50a8225ac74e884b05323f6252bcd6d1b76294e45c850c949f1fe43ba4a4590b20d6c003884d109600ec01c803d10a6214450389e306ae1dd444c861885ef001c17b4a41852e09d223bc00708ed28fe20a8177110128de77989c0945f05dc0e44a2b82e20542512c575221121ce003803b007a1c963a188150ee914364f7885113c511de3fc8aa2863f0cc419a83a104250bde30d8107909a3d2a012c0070049021e3eb89c080bf22a443e405d87e621ca015c4cd098a3012012c8c32189006e0fb81ef180d002e1c684491d6d00260628c80800f14340058009000e006c30d8025146e00ac1c58389236627ba015c02508ed009e46490fe804b006c30d850d0056009c012800b0012001c02e805f13de188c313861f136e28bc52780f7024a13f430b87250a49017e02e801b010e017c52740878a1a1884517839723ad017e00d861b010e017c529800b0012001c43188bb2295021e02e801b0a1a002c0048007072e2684312917c80bb001c004800b1dbd016e8468c4c80531d0c40c91888037001c00580090a1a021c00d8a2f072e27bc7fc80070016002402f8a530a1a021c00d8a2f071226d41c9899b03f20e3c520839713de0bdc42c89f919b636444c0810700ba016c22f802914b6202c65688a3114e10a48908cf51ec2066c52b850d08be3da2014c0070016002402f8a530a1a021c00d8a2f071226d41c9899b03f20e3c520839713de0bdc42c89ff19720b7c6d682428037143404382f700160024003831f146e0e2c1c2838713de29044cd8859140623c400d91bf147e289451581b3149e291453280291152006416f847b138210ac52fc81511392916043850d063e28dc0058009000e0e2c6d04a2b810e143418f8a37070a290400d91bf147e))) (q (q (ReplayFast.packedGroup 6 0x2b9c56f88a71101088e03b807500f20be418090451eea2afa110c23f15d648f419c821b0e9a04145698a67012e024c03b807500ae28a403c8ab304460be46328301060641142518abf042e095c1c68ac307ba381c4fc8a0319b623c488391b1233a367411042239566086c11f8aeb04462b0c22a8d68844701e403b807515664904822823f15d648f491b8ac706720414569862b0436299c0448a290366397c4fc89ff1402280c66b8cdb1cde264c66889cd11e2490c1ac80e9021a367c92282b3044624dc49d892f1272253c4b78509031a111c03983dd1b2216042be85750906366c28782e3213e23e2284c10515a60224514871920ba142447d81fb0ea9491611f8aeb2486041456981b300ea0154838847d157e0f6c1e989fb02a2172c9195243820a2b4c215845f20e22afa920c23f15d648f40828ad3246e2b1c315821b19120e1c0748351085611545618e07036628045018cd111e2042423e923f81720f6c198523d86b60e0c1c0837b15662b0c55b845505f23ab291bc21b244b13f4736823f244a2baa703c62d10b136c61b5836f1a672acc3c38ae2984f214c613423f847e381a543ccd70ea108fe3c2923715961b4c6d88ac30e9a015402c923f150e490491e88bd047e2b9c18e8d32a48317ec2fa85c709cd34ce03c807700ea411402c874d0da62a1c02a8e83229602e406f84bb02023ffc3c38ab303f23a9c1af8d32847f1e145638db11586231c56f810515a6169c45e8ae7063a01643a686d3246e2b2c91f8e37155e1e1c3158ab30082170c741914b017212ec2738fe10a06263c4cb8e450c2a335c48089eb01d21d5c6d9823f021548fe91b8635159548f67c38cdd01bd2a1e00a85c9150d48ee369805500b23a0c31a914b1fea33742739239802a037a91bc10515a648dc573831d0d3621a450789ad1c4604147438ad2a46f36c456188bd0f0e2acc03c807700ea314c8228887012e025491b849f09420f6c202878508e62b1c19c8dc306ee3ffa91bc10515a60d6c1d48aaf0e22388a91ac69b10d148c6020837d03660b7c2d387191392272c6838e451cde09247f0874f1b65482e14582910905434e0828ad30c3e18b43148acb155e3f1c5634e1782d223e26d8cdb1067204145698475110e01dc03a807910a22b8c3698fff0f0a2b1c3158e17241611bc9188acb2466434c2e589c9159e26b43448dd2a46339b42e18e089c2f385c0828ad300ee01d402a807906020c1417c8abf208a037c219901b1d062b2a905c10515a636c419c8fff0f0a2b1c3158787156601041be81b30e9a015c91880e9021a24744bc89c921a648cc55f920b20e6411c1a48235156e0f6c109832ea46301040828ad300ee01d403c8cbd06b2411410d81f90e220914565893d0b8618d47e2521f843207a2869c10515a63ffc0d990d29fe30dcc7f8520f8b8a2b3a905c10515a611d4443807700ea2afc2379073156e446e17c911aa1a70414569807700ea01e42e585c3159e2b2c36d86210d121c5218ec7bd063939563e08d8c9857172c72a49478fa221f2082c105158e251c613c78515c525563dd8c26820b0414571894790a2487a15ac0b9062e036c55b4105a41622bc5758db124622afc4aa920b115e2bac2198095020a02646158acb0c8e1cc436b88c515be483c57383e306721e1c7ff8ab321a6010416f847b12f225dc4ba8d07121e31c4123824911220ad47d683b7126e251c81a5231a462487a919ce6d1c1148c66158acb0b8639b442a922f9c122aea90fcaeb18562b2c318921ea45b01e402c85c50b92171c2a08c4112d525569058ac3116e23244aa4f1789b63c5a082cc2b15961aac082522b8eee2b5a1fbc3f70d4a21b2910c6a3098e176a615d22115d6381c9108aeb1856040442a8ffea45302540498055025a04ac05280e4a4434884615522794ce02245148c4b85ae312a912ce3f0ee9488e3e282dd1061488631e921f8132025436986f10e61487633088692437149c3dd87b0a413314423850d386fa3872611c5d31845369610483349a2701041be8d1298572abc9078ae70132025403b807500f21b4c6158ae30c761cc43738acf0d2636946f150c399ee466a6d2d20f15ce430c4628adf0f0a2b1c3128c3a98572abc6158ad71b4a0e045618df5116e434a720c7bd23e1369690d862724121b4c04c80950e6218e4563885913f2335c6fa920f15ce22cc51d8ade98572abc2ea8e411b4a01d403b80792412486c90e8acf0b96189c9078ae71cda01dc03a807910a6214455d8aeb116e2b0c70f904510b203141f98c2aa43b189c9078ae70d26214c4288abb15d622dc561885913f2329c65d8adb157e2054866521b8de237d2720d209241e015c02a885310a22aec57586f1116e109422f8e409cab19fc33e853f109e02cc72a830712d548661f1886aa42f21342e7921581c20cd26d2caaf06b60dec1c18ab7156608346d2521387ea11ea908c5750b0220ba907d20b117622a44aa520d8a7e19f2905d0c315c648268698df4a40f0b7c70dce1b08f54816091824d8eea09343ce520381ee048a900c333014a30528ffc1a90e2947f6145847aa3f71eec414888307b611ea8fcc1a708f947de0a683d6a3eb1ef456f51f38f7a47a43a851f18d2621a28f7c7070c2547b625784eaa3d705343414e318132025c71851e99842284443451e7895e) (ReplayFast.packedGroup 6 0x1b4c15b887d11022b0c3dd83db04961e245594c5381261904096495f873e041456980950c36187c77f80db1595092e0828ad301322abc11f8aeb06fe092c42c861f10a62b2c7e38aba84970b7c4ff8a031cde23c470d4221820a2b4c571854d15be08fc57586d30b4e18a443e87bb04422acc1258ab7056e2b0c1bf8ca9056b31bc42c424b847e2bac6c281f910b227e466b8752844308fc575874d0da62b8c44083db00ae153402c887d0fe21eec0828ad30c522b7c2d38099155e01dc03a805500f2092c565895f208a361442c89f913fe335c66d8e6f105e1fe43a884bb0442107c91682b50bf1257e1258acb01322abc04a8093073e318a125c0570a9a01643a6823f15d61b4c43e87f10f760414569862915be169c265895f156e0adc5618c5313b2308466b899513fe27a42878859105e13bc6d787f904963c02629c6d310fa309e3dd8d8692bf04145698629047e2bac6c2885913f2335c6c34939847e2bac3de8e3115bd24be0828ad300ee01d403c869b0d1a483c565457d889e22722a6c23f1bae2baa284c0130af90ade4558d0a844308fc57588ab127103ae736807700ae01e402c88830f661ec42058275002e3ce42e585408133040404c8ac701d6088455b82b70f1214244978ae70a9a026427e8ac68a9b39b43ba854d15b524be0828ad3056e2b8c04c8ac70f122acc1c1878115be381c4fc8ca701d62b2c34d87bd10d115365718077125e15341d882390026078c2bec1d91829153611a82f9183a111e2e785cd12d50ade04c8e22844308845718e1d047e2bac56d881504422b8c2be80eb1af22b2a110c0eb159604145698099158e0dec3c48ab303f2381c4fc8cdb1bfd03ae56d823f15d6205404c8ac70da6040403b805501d6005400b85c709a613dc79985f91e02037c3c482f9047103ae11f8aeb102a02645638e6d00f201640758c1d0b8a17242a0896b0f72078491240eb98ca309c55d40998442026456f854d15c603ac56182b71c390c76265869b23e50ade0828ad30366169c315808914520df402082df2462091c4a18cb91a0e33444ca897b13d6043c7f0851314e642bc41c883702ca132414882b7221503ae2a68ae3047e2bac223844f01d62afc18e8c5315cd111e11f8aeb1162297c56d40eb8a9a2b8c3c38ab3047e2bac71a8abb1b6222c423a809915be08843698097012a10ac2278abf18a62b9c0758447156e0e7425083db10d6283c7228e3f157e314c3a68057013201643fb810515a62b7c2d3862b1cda01dc020851309de1dd456d901f0f6503ae0828ad30b4e299c0448a2912b2254c4ab8c211cde257c5078db3105e0cf4434907d055e03ac34f90c10ea61d4425f801a98a708fc575854d15c638d455d8db104421b4c03b807500f2314c3c39045156601040fc8c9d088d1536633854d0aea2b0a49cce79113915d611f8aeb115615d456d454d847e2bac633810515a6026456f85a70c561b4c0d983811cbe280450189cd11e21c6436b854d0f762b6c40a88a3085637222a6ce47020a2b4c04c8adf0b4e06cc31583811cbe28044e6823f13fe39bc41787f910720b5c6548ab30e36280c47889931cda08bc3ba84ef0a9a24e2633c10515a6026456f88570b4e18ac11f8aeb15ce1ef46338ac311ae06cc1c08e5f13fe280473789cd105e1c643fc919898cf2b6c3a688570a0e02643ce823f15d6391c40a8e6d045e115464c87750c1e228a04cc09913c31e0c5594099813208fc575877f15c622d456183811cbe280466889ff197227e46538c75020a2b4c0d988a715ce202c315822100822a9c086810f048a02740fc8ab713c22b2c6338cbb157e2b6c17d922d1839319e0828ad3011228a434f86a1150f239448980ca93c30414569862b23a502663bf8ae3020a2b4c315878315660e0c4f08e47012e026411f8aeb10161e0c55988470f761d4c6c381f915962adc17c85c31bd527866108c66847b2a1c4c7422184422aec11e877f1c7508f61108abb047a38ea4b7d17d100124e641c8aeb020a2b4c0448a2903660b7438c871b0dae484445188010856278470b847c925f08fc57588ab0aeb39e452f423d95be15d44f5810515a648dc56385a7043639b4284877509de18ac3c38ab30082144c4c78cd715b608f42bec23f15d61eec18e8d7b15cd08f611f8aeb0f0e2acc0828ad3158e169c3a68839195208f45618ffd116248ec5654575820a2b4c91b8ac70b4e086c73685090eea13bc1108abb1b6218ac7228ccd0a26381c0208d328a1308fc71f8aea85c721f45734221847e2bac71f9237158e088457187871566010411f8aeb1c6a2b0c0828ad30c56086c736877509de1dfc56f85a72462144c36b8e4519ca27ac57387bd1951088691b8ac704361b4c11f8aeb020204145698e6d00ee01d402a8079247a0884171884d05f23194182904501be1c4456585f91c7e12ac3ba42e3847e2bac91b8ac7247a0414569862b1a56088403c807700ea0b8c561821b047e2bac22a8351070a41140fc823b247a48dc42b86d319ae336c2238abf0a12124c2028cad15ce47d43a94509847e2bac3a68d8b116a1e72223c1f9047e2bac54b831515ce0f6c455888085c748dc5638221008208fc575923d020a2b4c315821b0da606cc72f89f91402280c66d8cd111e20434074822306b210ac22f847d09022afc1ed83e305be)) (q (ReplayFast.packedGroup 6 0x8fc5758043114a2b9c0828ad315961a6c12588eb044208fc575804311622b0c4568adf05be092c0828ad31b66388a10bd1291565010e110877f00f201dc03a8217208a010c573824b04421b4c04c8aaf15be0adc1df8f8710c6431c561835b017247721dfc04315ce2b7c11082b700f201dc03a8217208a092c04c8aaf020a2b4c56592290d360ea41d58ac315660174171c1f911d10ade1108099155e0414569861b0c9e195c5658ac70d3630ea10bc04315ce092c1108099155e04145698e371a622b2c30d86570d362b1c26589ab0bb61dfc3c3898f13d226bc56f8ab3184236cc2d38ffd04821452021c23f15d6375c03c807700ea2b7c0219045044208fc57586d311020f6c1258099155e088c55981f9042e0d6c1d49125158625e44f59206842f088404c8edd155d010e10b823f15d6088412586d301322abc0828ad3011228a41d18e371a620adc565861b0cae2b0c56384cb0b4e0b8c19981eb1ffa276466b8c87132a27a42ed8515195236cc34c869d00860b7447a42e3820a2b4c1108099155e08fc5758d310cae2b1c2d38e371596132c36982b71586186c12580b90bbe1e1c4d78ab31cde32a2125c6d30f76092c49c82e28497088411f8aeb114a22b48fa8ae6842f0884369823f15d6092c1df8325042e1eec4418ae70f7a24e44568ade842f085c125822315660bec55f8abb047e2bac1108099155e31bc69888a5115a22c45738adf158634ce1f192191a5719dc8c34c6f84960efc05c8099155e088471b8acb0c36195c8c08ac6941712c47a743bf81322abc110824b0746025404986430259092e10b8abb047e2bac11086d301322abc03b807500f2411412588a510fa22043dd83db077e2b0c7c383a9159648a432b8ac7099638742a6c35f1c5d0efe12582210da608fc57588a5110221f43a6805700aa016423a841f077e1dfc52f87f08497088411f8aeb15ce092c45688b115be2b0c3de854c84972b9c1108099155e08fc57589390a9a2b0c1d4824a8a9b01e403b8075208a085c55d835d07e6088c55981f91df9088e3c38220842f08843698099155e08fc575874d020a2b4c04b809300ee01d402b805500f238d41cb82f906020c0c1828ac3208a2afc20f82170a9a0d3412b8ab30446255c5078a0b1f2a220456588db15cd282e110823f15d625b645288ad15ce2ff456f454d8442026455780950126015409581230c9e0392110c099155e08fc575874d1cda0254049805515c608842a688a710a62aec07b896d109a319417c83052026140c651861901ca224c902496d81322abc5718853157603dc869823f15d608842a688ab1586229c56f807700ea01e44b6835b07120e4c42c9045156627e44ff81f905be336c65c8d9104862afc10d8d4c92db02645578ae310a62aec07b8221047e2bac2a688a70e9a0254049812b06aa1904117879c8f33076c10943fd92da0ff22a6c22115c6026455781050f32209446b854d044204143cc882511ae2b8c04c8aaf1416214c8c68aba9417282c11081050f32209446b8ae3047e2bac04b809500ae01542138e79092d282e11081050f32209446b8ae301322abc11f8aeb10a62aec4afc0f719f91e661108ae3047e2bac56f88b51586257c3cc835b06fe0da46378ab28f3302645578ae312be34ac56f8ae710b227e43cc8ae3044202645578d2b10b227e47368adb1e6a20ec41f874d020a2b4c6998d7b0d0e1a6c4978a0b159642a432685f49af7088411f8aeb116a2b0c56d8e6d01322abc5718d2b10b227e46998ca7107620fc3d9874d00ae21b465d83db157e09cc17d8213066934ce63a8099155e041456980b901b62b2c34d85dc8f33329c63a8cd701322abc571895f1a5639b4110823f15d62b9c56f8adb1e6a20ec41f88b515861d343cc839f158e42a4505886d19760f6c55f913f1596312426581eb0bc602e419b4a0b820a2b4c343869b125e2b2c4f0c0db0bf1257e1108adf15ce08fc57588b515862b8c03b807500f241141ba83f312be282c0fc89e094172b8c42c89f919b60c524afcadf15c6041456986290f022b1a2bac2730f6508865718099155e08fc5758097012a0884573857512be0e6c73c849e92bf02645578d2b12722b0c4af8ab306fe21644fc8853194e21ac55d91d10712282a695c10515a6186c30f86d31596036c8634c6b8b9631aa4afc099155e0e7c4af836918df2aec17c8099155e08bc07b835492bf0264557895f18de21624afc10515a618a44af8ac698df0264557839f127227e46539219157e0bec505c099155e0414569886b10d20f6c34d9143159515d65738939047e2bac03b807500f241146c2857515860fcc5058c531566026455788590c36214c73d91de98a70fcc894918a8aeb08fc5758099155e092c2a6c38f1c8d092e04b809500ae01548f184a084432b8c1108ac7049615345598c53159615d403c807700ea41140828ad3047e2bac6c2861f10b227e456d8cdb1586214c7ba8abb157e117c52f4c5384961b4c04c8aaf00ae0154326888110a62aec2e192331bf6107a2a6c099155e15341c98e468a9b092c2a68c531c8e31bc11f8aeb1b061d343698e6d00ae015402c887d11021fc47ec841f0602476c64ec22706a131be04c8aaf00aa48a407281170152319e117835498c7004c0724c5381322abc04a8c528497153456f823f15d6) (ReplayFast.packedGroup 6 0x184273cc23500fd39b606780f1024d39ae1b78b269ccf119c232904487eb0fd416e847a9cc7071439b4e5789de1c92724c19d016d391e2c2904c9c7f16ec3974e3d852a0bca71dc1ab210938de0208e8c9c6b18ec3084e31846e0e441a84e2f8aba150a713cb6303f22c3a711cf23161938761ae83711619385e0ce84689bf71a1433e8171029d37d603086d49be72d9c3de8b629bd7031447a4de3815a053a632c043113e319444d4ddb899618747354dd7808600347b04dc983f201626d8cee1172e1a4c5d24daf8b0a15642de4d9f88461a1433e81710ace1b526cec62122f1194606283730ca107360e581cd02e601140944d8b82f210a26c2c19f1855360e7ba8cdf217935ee381881b113533a640e889c99c7010c0078011001a2812637c7bb0f623c9a632c19d187d30ae164823e95d703f4309423f808608fa573c0430e0a3dbc007800d214e00ec01c83588e230ddc38844d98e921362571c5c3242d2b2e3168aca95bf0c1478d46cf808605b403346cb8d96018c3674a6b812229aa296c6252105006e010801a8057008401544d98a5a136256dc08d20bd2b5e2578f1695a7212c7904acb8702338a563c3711f5d2b0e2e18ede957f18747e94abb8b2e3d42259c84909652ade3a38f5495671d2c8ca4aaf871a468a533c631219106261809120814306240504a658e7e3e6a520c2c1203d1d6e3ad91e4945307945324a2583b629024b6c0ad221d25ae3a1910c92bf20545a7493998762d12497c043001e00340088a0c8da720543d9444780860034008800f15450efe1178b2084a7010c674423f801e3a4a02ace6110b1010e0218ad700aa398a10bd09b0631041648089b28113101444040798026082460a407787e601661ae831480af0c1c427405580862b5c7338df501122b6c02a85071cda01dc02b807900b220545f687b10f6613942a085c5183a07944b5830904e903ae36d868d0e25025e020837d0491022656d804315ae1eec3eb8088812b0c0422f835080ab015456f80432455024e17c80f707120d5203ac01301bd01560218ad71cce010c56b810515a601dc03a80790c520154666885901262afc822408981122b9a049c10515a618a40498ac310b221444298aeb157648f46f98cfc812721640218ad706ea0dfc6328ab680ab37d404980950f761b4c0218ad71cda015c02a809711061d94075884d0b96111c6ed820903b6107c42983d91fb22aea075ce6d00ae01544278323042e107a04bc10515a6169c3148093012a2b0c4f589c910ae20943698ae711ae1f0c56d80971bfa1c6434d892f03662b2c7de8aae812f1b4c736807700ea01e436b889b0ff220dc075810515a61a3436c86dd0e3606c4913409581261eec56d804315ae39b404b809500ee015c3b2885115d620543d981db04ea113c2238d2f07860bec24b825314dd085e429922e81d730ac567409393d6041456985a70da602244178ae70ff2024c56d804315ae39b403b80570fae1ecc82a876503b6101413a409380862b5c3fc86d31cda015c02a8adb0fae1ecc82a876501d6076c20f83c3077d022611f8acb020a2b4c0218ad701262b8c49c8089073a1e3c563861d042e1a6c736895f141e26b4512884e812724e410b823f15960414569869b0c3e257c50789ad199a25b4614835b00862b5c04a809306660834559838306da2abc9018aba944b010c56b84470bba08246d1496d820a28945694089847e2b2c0828ad312da257c5078ccd01122b8c512c61f10b102260218ad7127208fc0828ad315961a6c10b896d12be283c4d68a13139a28544788089041239b41dfc447109d02261df8ab315862b2c0828ad314ce02245148c6f07b635ec19983a3155e18840d98a730bba176c38d871508fa0b4c16c80c30a9623e45124d7b9596010c56b810515a602e42ee861d0f1e2b1a637cacb020a2b4c1978335074602e455786210bb925b649c8ac300862b5c4b68ae306fe3196559820d1b5d25b656183bf15660df41b28ffe927324e403c807700ea41140218ad712da2b8c55fc3790efa2aca4b6c07900ee01d4822823f15960414569869b157e2abc4b68fc8957f01e403b8075208a2afc56183711c3924e60218ad71272399a55fc3a90c8648a24b6c23f15960414569869b135a283c434495f847e2b2c082923515a524e611f8acb020a2b4c30f869b183221a210bc21715c624e403c807700ea085c571896d208a257c557823f15960414569861f10ca015c02a83b50496109c5078ccd10b201e403b8075208a025c04a809300aa0d6c1b1837515762b0c182849701ca0d2c091495f92be2adc4b6c2f91c8d257e11f8acb06f6031447a89399c922afa47ac3e91ac923ae0628361062d195e1f19186877f010c3c88ad685ef036c1cf8332856f0fcc713424b87d221aa11fc23f00861df456b423f842e2b8c559804315ae2194736805700b208fc2e1824b1bd631941818e5705f2136c17b82110a7e1d943bb87f284970414569807700ea01e4567868d10d2283c66690d310b20e0c1bc837f10a22abc55b8ac312be2baa11fc2171c79088e0f18238844302e4668810e842f010c6f1409991623e1a021c07700ea01e404c8aaf0442092c15b8e37208a010c5078223042d010e03c807700ea02645578221056e38dc822823f15d6010c458896d15850ade1108e1d0442))))) (q (q (q (ReplayFast.packedGroup 6 0x20544e0527785be3ad293ac5030a0a003401e5273846a1d1c007881f1e0d49c60ba81c69cf31a245654c89a22a11949198c89112a225c67e8505249e186442485cf1cf21dd267ec4470ece212430c4c89a46633f488a84650856015417c927106aa32241ad9273113630fc40f880b249e447c006892f207a003c7fd922b003149ce91982f9222a49c41aa835b191233f4232845f0856015436b88990e061bec7b7903f223e00347cd892f001e3fec567922b20922b2c00c8a050d121f9450c527199e2094a88ac2f924660d6488a823724df1c0c11f526d8d1a2b2a88ac2f924660d6411b9115047d49ae11b8e9b0c3149a604e80eca45718b473a9228a01732ec1dc8687201541261f19049245625da92fc17b01c135862888d610a2948ce07d914f24be49843ba85050c1e48cc6eb526780ce138c2f8526380c605cc9315265884a018c0ba817d24c716ec39852618e8e1d1401c525f81f60d3c11b91171ec1497660a80e100c2084a92dcca71da1334e1c1804110b2334c0854d09870601046848858853b0a7417a405581ee015292cc6491fb217d292bc2090665495611b846506a1453e40f88211bad01568a7805507120be41aa8353046e08d4233803b04a6494e280924ea4a31dec2d7859908461492927cf6f0b9a18628a7c38905f203bc1aa835300aa119c12984650b9e3a6c381861880ab01541c482f910a22db47d8809301ee08dc11782350a8e00ec2e780cd202602dc0258199024638442378f358382054a2a3c851045e2c9411b80f715522ba425187450a06173465190130c2a18645d18b930c3618f436b81a1177a094c7088f4d176212ec34485db135226bc63a890b1842271c33190671bfa04dc5ea8777178e13b43aa8547003501561c482f910a2215c79a8fb1012603dc11b822f046a11741298e111d36493c5d88ca31746453c4f187450b9a185430c861b0c7a3d345de84bb0d1201528a7c09307120be47d8845d046e3a6c224822f01ee173c06690130c2a186405b804b0c7a05048a74f3587120be422f809506a603cc07782371d5a08d411f8039103e1d14866889d0dfe1bd42c79251080e0ffc204840b02a2235c1ec8f3504ed49461c4818919ea054403080d704ee0cdc3d8875f0425493e1ad8b251f620dfc2248b80a49b18c45a5524b8ad622f4925849d093205dc1d4806705360f541e88ec1031e0c243578150a49715ac150806702e2041c1e982b9060e0bd43e88276a4930e3c6604d3f8ca60be404980f71f623a4469f8252a48f104c2088066a48b3a0c8a581790ad2019a920d2410cfd490e2e28d6f248319f40a2853700cd02d6206884d10fe0a6c8d880b507ad48f623d8cdf062948ee31a8e589de31034778512391523bb21b7c36f15ea0da4578436f87020dbc5a14c118e72448c39747e598221f9491bc87f10fa1b1c7b5523388ca3bfa917c1bd08ce03cc0d1522d917a3d2a915cca718d148a616f90aea44f080419747e58fca3daa912c26f001d483e410889ca3fb483c20d841d23f9483e4268335241e179c65988829087210c399521787ae06640a8520f909a037419a5207880610040335205881e10340335203910221f42078cb2a3fb21240338f5999663d628fac55f0fed4796453913d1822478e2068cc8a27b229c89e51df8dea44528eec44906a1476e14891fc99cf0a346734f5184ce0f42607c3cd1ea1010e0218c0ea283010c8a051838086460a8c7c043231d44ee021913aa27b010c89e402580860092003c043000d3e260218f889f0b010c7c24f6b80863daa7b4c0431ed13d860218f609967010c6594f5380863d4a779c0431de53d2e0218f4a8833010c20c4cbf808632fa79dc0431e753a960218ea49deb010c77a4e5d808639726a8c0431aa13a6e0218e9a9c23010c7084dad808636b26b6c0431ad935560218d549a53010c694400f8086003a006c0430019004602180109edf010c7b74cc98086332274fc0431d3d322e0218c8a8fdf010c3f74c178086305a608c04318211fd602187f49807010c6014a6180862982529c04314a529160218a44946f010c51b40478086011a024c043009130fe0218c3e80cf010c03349f5808627d2286c0430a19142e021850aa3630f5c1e88199145537c61c98df0a3471f443da519d80861adc3598066a33318dc2fb519581b605d40bb9143109a17d2112c8530449463602182570f1201228c4c16f02a145f61c98fb0a2f3010c7b5887f22430a9419a503b8086004481d4e8180861bfc3808e80985722746158358a21f21242b4856b0bf1158e39987370ac616ea886c0432311434e0be8424a1930a9c1528336a18f413c860c6772431426e06b839b1e5540fe021889d113633c40d08465207d420e021850d0f6540f602180112079417e2e5868518d619f4826c1711bc5407e05280fe9fff11841e882c511453bde0d08ef69f7f3ba47df87189fb3010c35e86c100cd3f4e182801318a20e2c0528a8a9f8f1acc3414faf8f6e1ec416282749f37010c007800d002226027aac7b10f6a1d2c7a8c2c304e93d3e02186b90d763dac7794f23808644ec43e4e9d808622f474e4f218b1a12c42a04f1b802e14ec13b4f1781f60d6277fc8211145378e0cb8de29dfb05cc0e34edf83423b7a770c6230996143a76fc1990cfd3a4e0a283d69d1b09ac3d94e7b89f2) (q (ReplayFast.packedGroup 6 0x278c07d8f170c2a327c10d82371ed2186c5c08bbd03660d1462e8ba3082200340cd86fd016e2ec405c86891a861772208c6d70df239e45d842d5926221440b28c59055a3ab459280a100aa0be43a282d501d2067c2088b930e42375c2c785971e9a1dd41a4877115162c2431780b919a51dc653287612401104605082d5033e2144498874508221bbc0088721846e4a02208c0a110a224c416a8605033e1d1402a8b0902ca31641568ead164a0e0c02382f9177a0e047618706870318b442887450b121be47a68f2f176212ec5d186891cc2381a16ac8511262059462c82ad1d5a2c94050805505f20c341ac8615193e08dc5c08f6905a90d165848bbd0366186c1c18b930082397c6848a0114063344478810f021a366c1a242d596122ef40d9861b04360e0c36b876d159621644ff8a011972334416a8b9300823424123810f021a0a1c1a2c09d07010b563a28c5d0a422e8c7a68689088e1bf45d842ad90a2015449880a103420ab4129834f046e38445d8822f068a059417c82d50c290ef63a18bce85ab214458486ef177a18b459283830ade086c36b88570ed20ef442c89f913fe280463a89231972264c4e682d518ba14845d18f4d0d12278c2ee8bf10cc50b565ea8bbd164a2aa45748a6316122e4c3ce86590082169c7dc874d0baa091c16a8fbe877b1ddc3c08659151e2a2c4f185ed1e990ab642889310142059411281a108561b5c02a8b0905f20c343ba88490e8a1cec4f18bc7013603ec675861506aa2c941ad838517024a345ea87811726397c02089f913fe280c66b8cb911e216ac1c086ef055a0af4006438197262c2472f8a01139a334430d8ae914c6215c5de865903662b2c2ea810f20ba059c54342ad8c621c8c3908ba3184e211a112c1a10b2e0b2c0c0c00d0022278a0b2c0a1046a1d1c0b28ceb1d5a183c065877482cb21444988747046a028402a8b0905f2215c5928165172618bc020818109de1414301860f0c120d641aa81a1001e0b0c0f481eb04120ca45e3822513b2265428884bb099644ba112c755189212ec89741818e8e08d417c87750b2e032c755819f1bae32247ab82090f39059642889310e8e08d405084fd0eea032c755819f24f9032e2cb81a10596003a050c93110a2104427e8b9300aa2c243b8850502ca20f459280410e8e08d40e7928b17020e0431784ef08562ba453182f910a621644fc89ff1406335c4878cb9132623c406585110a2616ac074854b0b360d5448a818108ba2db411281e904b20ef41db80a102b6245a112c62f10b227fc65c8041039e21445548ae903d608246848249178e0ab411284cb12762e8c0398c930b3a2ef248ac4bb10a21d1c27e8b930a0a215c61f800f057a0b0c0f481eb041208141948bc70f3a132c3a98ba30f76170c64985f9108e3324468483d846a0e1c6758201033a375c15e918c81970e043178859140623c45008cd113fe264c65c8aa915d2298c186804119a61444289810d017212ec2a581ad03662ef42d58d8d11ca244c06580bd1c062e8a065c8d9097a032a2d5cce705b209220b2c85100aa24c45848771082214149458b81070213f45c9862f0a0613bc21589e301f6173c6758613164a010442c89ff1402280c4c98cd1139a23c428885130976152c0b28ba30996379c5e3454f835a408a076c04101da11ec1238097051a274a076c2df05b236340298915134e03b403885aa82cb01042e78aa915d2298c31880d5177a17e40d990af0b3a1a1c086810f0e2a11f416c82d30316059448244118ee2214449892970822278c3a285cd0c3206741a792808823214402a8931161210445c083810ee210ac5748a63061a073c11a87470eea1fe49438ceb0c32185c59285c30c3621644ff8a031cde32e4478883d0e9a1dec3bb8b9317aa010416f912b049220c40b0854f051e07fa41ec85116120e0430d885913f231d45d182cb0856215c5e3928d17aa20ec3c0880d107a2e4c32c800f0996064c6e785daa51b2c941c08857104a48ac946879ca50f21444988747046a1dd43b8819d24f910464288931252e1dc402a8b0905f211241c2845308a24a2c94992870e761dec5c9929513c608d410483550eea07a4197927b082209e294ac62f0e760be42e6861901d20d3c669877501721644199876109714a1e498885105f21dc41c28453250e4a4c11d928b252e215c3ce929500fe1d142e686190c220d3c76985210b2212e294bc0fb0b9e186294ac2350e8e4a041aa5293926221443b88453164a08bc675929181f64a3e9309280a51b18e45de528b88a64a2a649c5c319254a2e12982f9070a11446eb8354a513003c93a5287a50618641aa85cf0b9a4a1611a89e2a50703ec1a78c8924ff49843ba477190a224c402a8b0905f21dc493f80fb24c2213c07d926101fa17344f18235250349f43ba527f9d56186462cc5cf0b9a278a3b8cead164a0e0c17c84ef0a0613f45c9862f008249fc1ac8eab0ee2278c2e78f1d1bce2e8c62c8bc6a4ff0be407d860d24c2213a62cc4cb18b2397a93ecbcf24f7206440b8dd6991320344078dd692630be4644846724f507fe0ff893111f549ee07e83590e0a228c919c70501fa119c0408eab0ee6493c30c85cf00f5472e29f8faea22b472c50a4ead85f20e1c7564c899912445423292330de249cc93a924f0c3221242e78aa324f3) (ReplayFast.packedGroup 6 0x1ddc42c8bc713f2335c66d81f90ea62a5c18a87bb17b60f6c85b426f8146085c428826f10960b543ba426f842e2144110826f05120604228880f11ee49fc1ac428990a2085c110826f0a8e0e3c584838d164a0d6c02a8b3f101a1e043ba8b930eee1d1472f8bc700fe27e40fc8f17252e335c243848b0b1238ac3a9426f8e8e1dd4406880f001d088607e845306b1085e42885050a0640540dc876f06b23c5c07e8f6113c6322417581ed859a09bc5e741b98a0a114c22892888147028c0dc801301f60c1447b872103da49d4229876f06b107b602a8851167e2c941bc8bd501f631745c985d515d2298c94b8ca30c2a1b5c584861b0c62397c0208bbd13f227fc50085a719b6264c4e685150e321c4c25d81af0d0e154426782168373028c2ea885117aa2ba402a8b3f14c606e4584837b03da0c0480a8b6d0a0608841f28c5d0c2a18641448b930c3618c436b822f1cbe2ef459289f913fe28042d380411a12336c4c989cd0a2a0f9c3898551099d0f9642890150a06212c07e834d2501088642881ed202a140c425821b0eea0884144434580823ba2144c85103da4054281884b0eea1fe41808b6d0606015459f80a303722c241bd85d517aa2ba4531885718ba185430c8b930c3618c41128e5f177a32bc4fc89ff0b4e2c943ce8cdb1cde264c7f080410e9a0f9c1f2909f212d07b602a8851167e028c0dc8b0906f617545ea8aa915d2298c1a281ed18ba185430c87211726186c31886d7164a397c0208bbd13f227fc50085a719b632e44c989cd1fc2144c38c8713094a06bc2a884cf1a120c5418c8f5f04360a2405d83591b1a23b40e788d891db278c3a282250ee9133e0fa81f9212d07b61a2805510a22cfc05181b916120dec5ea8aa915d2298c07480fd099e278c25188ed043608dc117823f164a011c2b781ad172618bc6698e5f0082342406080bb13fe07b40fa88d911ba264c6c689890b4613cc28948ed81fa4a3a267c0fd068a08d4428928e8823262c47d434580aa214459f80a303722c241bd84ef0a0a140c27e89e3172608d43a3862f10b227fc4c983451ad20d6459280e90c0e010466988ed0a210d162298451187e111a0dcc0f719460e3c48b40a390a22f5402a8b3f1746028c1a280ed202a140c0dc8b0901ee404c1c786150c322e4c30d863d0dae10445de8b250096169c1bc812310b20694500828d939a1c620dcc851202a140c251830116da2e8c5748055167e298c42b810106f6031431381b9164a21644fc8c7519b617742ef908b1ae63fa41f286870aa20f6c1f48bc711f62f6c4c2877b1102133c4618cd30cb238620dcc62700aa214459f80c506f61e245c9877d1cbe06165e389f90996349a076c47510a203b407b80fd24c22c240c28b25045e3af42288f610a0a08843ba40ed88ea21443908b25030a2c241c7924906aa3ec40768b6c830b01544288b3f06f22ba453180c50c4e21644fc8a0118ea336c66885dd0bbe422c6b98dff0aa205a41468bc711f21cec49589311726334c6a7818503721a247618bb092631dec5e3434590a22aa45748055167e298c04d80fb060a1c845928379068a2c24062862710b227e463a8cdb0bba177c8458d731bfe414c2a88169051a2f1c6c688d9097a17663bd8b92868b03ec182872111ee02dc00a801320260e3c9248e9100960d140918e111e69038e5548ae901c5028e4288ba317aa2aa45748055167e02e42ec8bbd0c3e028c04d80fb060a1c84592837910b227e463a8cdb01c717742ef8319062e05a4344802b17622f1c39d8ec2814702e44288ba300aa038c07280f720260e3c0aa8b930b4e028c30c89178a06405469e89e28147214407b924916da040430f847515522ba402a8b3f14c61b5c2088b2506f221644fc8a0118ea336c4e685dd0bbe414c1f28abf0e323f6c25e8d8d125623640da81850306028a208c38f01ee08bc6338caf08220c0c80a8225107b140c3ba45d990a2015441e88c317b6176407180f7202618f46fc86130c2a012c37786f3155e4a222ecced501722e8c59f85d91612039c1bd862702f621644fc8c7523362ec448ac6e70cfd20f641e801301f60c142ec872101ce01840b9817911ee0bd424e8453001a49d4377929691ef0c1411b84511e2d20f607180e501ee404c31e81c500c605ec30987718e721bbc2dd4721871a319a333c44907a5176618280fb20260e3c6fc8c670095151e1aa835101fa114494185051bad0d1680a83448823212c3a38745068b0d5407d89e285ab200c5e742ada19e042a110c0fd24f906b671686330b123cba0b2c4bb09b62f1c0fc8cf3048903b62a3928481430af4423405590a20be402a89311612028436b816518b20ab427785050c06183c28184fd19aa33ac5c98b2500820e0c110842b03424a2c93a8b8108b60b545de86e710a22ec41c180410c5e026c5548ae914c6214c72f89f913fe280450189231972264c66888f10a22144c2d5854b068a02dc05c80d519a6043c5d181ad097a03b21a2c54b025e054c3338155094e23da16ac62f03662b2c72f868713fe28044c98cd10a22043c25d80b90bb217cc5d142218c1e33ac592838309fa2e4c020862f0a0631643018cd505f20d6464f82371ed22e0474d8bbd0366066c72f80b704422802156c8511262059462c80a10dae015458482f9061a0ab47568b2505aa))) (q (q (ReplayFast.packedGroup 6 0x186c1ba83dd223e3a244d044a588ca49d40f6881f04aa226400886190b862862244c22f10960c1418182d50eea20841818305109a212c1178775103e095464c8c6b249e186430a8a0d12e601ec50c86d70de218dc7fd8087223e49b467143e5845e028c02a83e510960c1418189b50a061dd44108255249d0f9602a8225165e170c60e8b36877b494c00843818d123672112c78904490616233846524e649d40f6884b030908960518225045e0c0c071927308ca1d1c410877506b20cb63078efe851303145ac911916fd08960518225060a0a2416ac50300790a26182884b045e1c943ba882104aa493c4e0425581fa453a112c22f0baa028c42b80e3026e119493a872503da06143ba881f042f00444e041eda52e1c0c00641858e8a212411780e3026e119493a926119aa0d5430c83930de219620b2c0e3026e119493a845f1f36207c3818775252e1d144c0413781c60d6478b914f24c220f401c40ed8c4e188c57b40e388ce0cb2051c05510a2298c59f8ae91552028c42685c30b9631645d18bb1039e08d4071835506b20d6c21580ed0c1213f40dc826f17262e045b6862307ba04dc59283931612031418b895312b6336c479890b190e25dc1db83b90bba177c23d82810cba197c25e8690826f01544288b3f0146316411a884d01c60d6407681b9170218241378b6d07ba13f45c9842b06aa0d6c2e18ba31b862f1c5d18b930c46216450188f1217a0b52076c8510146316411a884d01c60d541ad8359039e172c5d885c3174621245548ae900aa2cfc5318775044a185c30d80ed161219041c783930c7a2e4c5c08b25177a1a2442c89f918ea336c2ed9025158e3f9c263879a81db214407180a318b208d4426835910921dd411286170c360d541ad85c31746015459f8101018a03b45c981370efa061442c413790ae040442880e30146316411a884d06b221243ba82250c2e170c07686591726015459f8ba3018a186c165835506b6172c5d88b250766320411084490912122c5e3800f16da162c69a873517b61b1452940ed90a2038c0518c59046a21341aa85c31746173c02a88570f1203b41d940e390a2028c62c8235109203f43069280814701544288b3f01462e041ba821701c603dc07e80fb1612498409b821b046e08bc11a8e9b047e2c9402389e30c221be43778f4d0dae2ec45de8acb07021a245c98ba30082059209bc851026e2e4c27e8288826f038c42880fb01ee2c2407e821700aa2cfc0518b8110ae18bc09b82890a0a140c6eb901513c60d441d9876b04aa07b2144c85101c603f4948413781f6498407e8375069621644fc8cdb026e18441128774826f141428183bd13c5038e10b805510a22cfc0518b8106ea2aa453186150c26141428184fd202a2e4c071835506b210ac0d0828912b2254c66d8c2111e625dc4fc88591cbe188c3148b0917462ef41c99169164a2ec41f280cf13c6073c3a3800f08b60b0c5b681e907ba42f40f583b908fa2f5409a8183026e1ddc0db8bc71252378446c43e587ca299c0d28bdb090f0fcc23e428990a2085c30986150a0640540718359034210ac1aa84fd1726141402a8b3f01462e041ba83bd24ea278c22d828916da25a448783dd199a25dc18b847d017206941f28e5f16110f961c9804b02490ef63a3800f08b60b0c5b68fbb03d10a26215800d08b62db41ee831717e20ee2071c851042e185427e8b930a0640543098055167e028c5c0837510ae08dc11782351d363da44f181a103362ef404d8353016e18a442c83b3017227e40678c7519b6038c5d1421780aa2144051821705121dbc30d8b3f17020dd45928859140623c44fc8cdb0a064054301860706b210ac1378b6d1eea3e7c16a8bc68513214410b8503202a180c303861b00aa2cfc0518b8106ea08bc6338359072610ac584826f16da0f741449071177a18c45d180c51a5a0c5a144c3751ce909be2828e9f08b6117467e421780aa214459f80a31702085c07480f701fa03ec3028b0924c209bc592822f250109be30d837510a209bc5c9804110b2334c50080c519a22e8c086863103662ef2137c61b06ea2144716863917462ef44908650842f186c02a8851167e028c5c08375042e2f1c1378b930c8231745848ba30f1228cc592426f90a2085c5e386190c36015459f80a317020dd45548ae914c621644fc89ff19b639bc1378b25045e1e0c5ea828910960c141818301202a1dd44768b6d09461fe41ab83dd1b220e4c18b81f303f62c2406080c5017623645d18d8d0c623f7c5de428990a2186c10b8bc704de2c9430c822f06b208947808bce844b032c112426f80aa214459f80a317020dd442c89f919b6335c42b823b03f23dd41378c4916da086c5d1830119460ecc1aa421790a2186436b861b00aa2cfc0518b8106ea2ba4531874d0efa2c9410b9013194618f45c98ba3177a21644fc89ff1402336c73789cd158e3f9c55f88ff13ba0a2416ac77717a90a2655f82df1bfa36cc34d87cc842f21443be873b0c32186c02a8b3f01462e041ba88570eee2f5442c89ff197217645848b81164a0ecc16f8041048e086c1aa877506ae0c0c11240a38146085c427426f80aa214459f81f906f2216468489f91612335c07b8ca318922e8a10bc8510779028e428826f045e2c94051821700aa2cfc180834d16da185430d837910a2) (ReplayFast.packedGroup 6 0xa0c4288b5712ff297c5a7448990a601544288b5710421dec5a281ed16a20b7c1bf82830912245c45482b51695245e429805503da11d4141885116ae208442b8916891311d45a888570912245e46b85538de2228a244c37f1152228c5a586d70b4e18a442c89ff1402280c73789cd11e244ac6fe868723f50a0e428885300aa2d5c41082ab03da2d4453c8ab91472215c21582c708ae11841618b431682122444b8283161a0dfc16f897f168a2b2c2778bf10e76245c5aa91a91696169c314885913fe28045018e6f132627344788ca92256143c240816123b6154c8fd81ab1b1a1a1c48185811bf9245e429805503da2d441f18a0d12ee329c48b4bf190ae1e72565c7750e761e724bfc4fd11db1c945a7428390a60154476805510a621445ab88210912225c21582c708ae11845a0877d169a0a0c5aa91a9169607b45a88b4305860aac53c8ab91472169c3148bf1099613245198acb10b20f841ee83df140236344728b27139a26fc4bf8af103661c6c38c86a90dba1b644814bf190a601545f889d9184226544ff850f10b213bc1b787751092266c078861897e3214c02a87510f762d3c3a187b2959718a44298055168612ec2658b47146621644fc8a0319b623c423e81b315e225fc8218ed9164d28ce5a1837506de25fc593428390a601540f68b511686215c43283e311ae1ef490c8a0f14121ea43a8878911e62d141db83b910a601540f68b51025e29e455c8a390f7a132c26484bf24322d1c50785c30f521d4c14181d3134232345a449a1826a3e42244c85300aa21445ab845708c22d0416182c7085620844da877509122d2c37889a0941b0dfc7da448990a6015427e8b4509de2d0c0f68b510b4e18a4244837506fe0dbc5938b0d0efa2d344bf850f131e335c506875092ff12ec2658b471277170c06d91988913214c02a84fd168a18a40f68b510b4e13bc42c89ff1402280c7378993139a23c428784bb09122d343be8b0d05be32a423d87bb07b60f8c43f8b548913214c02a81ed16a213f45a285a709de21445ab8ee1168e170c2444917941a4862244c89b0dae180c2448dfc91db1e245a244cf86fe0b7c9158af101e234445a282b58c520ad46d941ed90a601544288b5703da2d0c45a89a110a601544288b5703da2d0c45a87050e06429c22b8a5f00aa24ea0f6c85110a601545ab880b11da245c0f686f10e0a1c0c37d89dd1696094c5a482c1099e2d544da8781141a2d144bf8ed0936b01544da41ed922e2144429805516ae202c3c181ed0e8e28ca543c2c7047107b63c1885300aa21445ab8917101607b4519c239058e228a4bfc629183107b6429805510a22d5c4058781168a07b44bf8b55122e23b43bb8b4d0466078c0f0800f141a14145198a0f10d2226c4598b4b0d36369c5a34a3380aa214c3d48ccd1b0e21645a3861b1cb107b602a88530f062c344288b5712fe2d5448b88ed0eee2d344058081184a08e45a0874703c21e045a28a0d18a648645938a0f0f5233346c38e5f168e2bc406d81ec941b1eec3d98b4e93bb1c1493749d39c5a317438287031bad245e02a8917136b1d0c49dc853169d245e4298055122e2c9c4768777169a21445ab880b0f021e0c3ba8b45161a140c0fc89b5169618a442c89f919ae336c6248f75168e2d042e19177109d245e428885300aa2d5c405891713a624ec5a586f1233d274e02a891710a2214c5ab880b11da1ddc4c58b4b136b1bc445989a19c522d3a4c5c05510a6266c4c5877493371d1c3a28a06931701544298b4d09fa0b545a282fd0c5221644fc8c751ba62d1c2e188f69277202c49d8b490df625fc5aa869b168e25cc16a874705fa369a4b9c77524c231aa49dc6890d1a2d1c5aa87e5914e1f92498c2ff00aa173c4298acb0cc62bc409780cd124303c405b491785fe01542e7885311ef30745a748ed90a601541bf878316191f362658c1282ff036443b817e8e430c14181808687cb119c37b88a282cb066c18083d91dee0a6413b40a38cee3e7a02ac1650146015442983e48cbf1a4c6c043e58cbe1c1438183e5112e224c09b8ae71096111a09bc7050e061a4411b813710960c0c16a8774826f08dc1ac81370c1e2ada348c305001a08dc78b43e58cbe1c0c38283e501f60c14006846518550f9632f87030e0a1a4444e903f08be119422a8e6707ca0de47cd92731ec2111c497873b0966267c30d8d2d1ee91a4632f8705104220547b792731381197e39086911136202c32f472180264a5c390846508ce49d2390d297060a228c3b98f168d231a444518eff04aa3aac16a8619249e213401d83588d231194233889524e649d4348807f0e8a0ef41a787748d233d8467e465f99e2352444f889b07ca3de4215845f08ca119c7338255187e3e6c939800d125e185c4cd8019217a186c73a465187d2092c2ecc909077115ce6c689250271151e07b838f06ad055e1bc885913f2280466d8923139a2b1c33187150e26055c0c19084899f204c2b944a58c6639ea1f2c46508ce004206fc5f71e3e037a112c22b06ad059611280a302ca0f92244c6870be10cb637a91a883db170c42c87510c36382a0c2c747109d0596117848901c605943a3927308ca2084755832d0ee90596117848901c61e2442b813702ca10ac232845524ea07b4252877510921d140c292610c2a01fc5068c971946)) (q (ReplayFast.packedGroup 6 0x27e46538c7505be063401f8b4b02be21445ab807310ae2ae451c8f61229e0cb488b8acb16aa10ac10d869324420fdc1fa82431b0207fa0c6c85300aa00fc15a8b470c46057c4288b5716961bc45a184cb031a27646108c8713fe177c42c80b906b60dd41bf836f164e2c3431e8611109a17341998201140d0ad602a885110a62d5c5a586f1249a39620c6c05510a2214c5ab86f103da2d446c38b4f0f7a20548d48b5482bf0154428885316ae00fc5a586f103da2d4403980130b9e063430c8611214e453c0788639249a0cb4578836f168a2d1c5aa8e5f13f2335c4da877504721df451d8b4c807f214c02a815f168a1e2401f418d8b9e03e430c403f90a601544288b5700e6057c5a284fd031a08e40f08747007e1eec3698b4e807f214c02a81ed16a22c345a1885116ae01cc0af8b4513a62d1c30f837f10b227fc65c82df09fa39bc3bd8b4d031a086c123803f13ba27e466b8ca910621d442cd87f90976228c292842b0c8248ac578418d90a6015442888ed16ad057e429805503da2d445a18a79157228e44288b570b4e18a40c68b4d0e76154c2e185cf0b9617345a38a071692073c344877d161a0dfc15a88590f7627e44ff8a01140631d47378cb9139a23c42ed85dd22561c6c6fe84bb02be1fe40d586d70b021d9445181eb041210ac8048b2723b613022a9c05510a606345a6862903da01cc4288b571262154a15ac37f05be0ad2498c505214e1c14281873b16a22d0c427917716821dac451842b1262216450188f10efa2c347cf8b2712e30bfc17e82d492632d0c1bf89178efa2c322a9c553214e1c1430c8877833a1b964af88a28aa71cec40f87750efa08e41118c30831b01544298b4300e621445ab818d06b60dd41bf836f14662c9c58685530d0e11145a386891692172c37d867f0cfa1b9430c80f51bae02b48a7853912e608a450346e58b96141428190a722a6266c79b8a068aa701544298b0d0c5207b45a891f316aa154c6e98b47099f170c26745538c52214c02a81ed16a2169c55c8a39135e31d46108993138e1d4428a871b0f7e1f040ab44cf8c6e24ec06d85f50ace33247b581b184160cda0c6c62910a601540f68b510b4e2d0c039885110b227fc5008e6f19a227340c684bb099613245a385c3036237f438d86d703662bc431b82838c22184c28280f51bad06c62d38b570d0e06c46d982dd05ae1a1c53c8ab9147217c42fc863701722bc40d981090e32062c908890311ce36344e1868f0dc906c63dd87bd16aa2d3c3a188150f66220c5148c1c831b214c02a81ed16a22d0c3148859140623c450089cd13fe264c4fc8cd70e9a169c2838073157228e44288b5710ae1d4428785150f761ef43df87c1169e13bc5aa88150e4a27743ce88a3047610ac0ab847d21621c6a0abc1b1036646da039c85300aa07b45a8885116ae20841418ec5169201cc116877d169a1e245a281571686154c5a585a70c52228c36b818d10b227fc5008993139a1c4c38c86870d1206cc5a38af10b8618dc2fa85f1019e12ec4cd8d3b0a1d063631485a716860dd41b78a33164e06344e487130d0e1a245a384458b8618dc8ec418d9c8a143c72b8b4e82af214c02a81ed16a221445ab882100e61df45a6910116aa1ef43c48b4505063b145a488a322221b5c5a5868d1da238846fe407390a2214c02a8b5703da2d442a98b4b10ee2d0c8808b5500e61ef42678b4c80e70154429885116ae20841418ec51692154c5a58877168644045aa868d03da2d440ab82ab14f22ae47688a111412284c737890b139a01cc3308dfd0a4e2d145a784fd0e861c9416087b880e70634908807312e2111243bc85300aa0a0c4288b5712fe214c02a81ed16a22c3416f837f08ea154c5a5885116ae20841418ec51692215c46b88a30dae2d3c3a188770f7621d415a8b4509fa1c9416091470f7212b42939099168e187c34488590cc2242c4fb48778e8620843d987b100520b043ba84fd0c123c843ce855d20aa30748168e968aa7214c02a828310a22d5c410855282af0a0c428885300aa2d5c4108157168621dc37888b7114121de429805510a22d5c0ab8b4322022d5441082831d8a2d245a58489099f1cec3bd8b4500aa214c4288b5710420a0c7628b490d1a07b45a888a30dae37f44e38ca7124621a4330921b169d1226429805510a22d5c8808b550d1a07b45a88b0d169a1ef48f98ed10976283c3d48ccd0ea637bc0fb81ef164e12245a3893b15e23d94703448980aa214c5a681ed16a221445ab910116aa1ef47688a0f0f521d4c0f58a0911e6333434691f314f22ae451c861f099a13148c9885901720d6c19b83db07fe2d044d083b882af214c02a81ed16a22c344288b5710420a0c7628b49055629e451c837f1832122448b88a911462d2c36b8bf110ee2d042678b470c3e1a2442c815713f22c9c49191cd12620b044c544cf86fe0b7c15a8b4509fa2adc9158af10c8202142e184cf1336281c3ba84d30582426478f84b90aba420c2a2487790a2214c02a8b5703da2d44586837f05be306448b88a9169612245f882b5168a48ac57883b510ee2d3a613ce3b090121de3a188a9104213f43208775156e0b043d987b9228e21dc3ef8daf002a17342568c1d1a221494185811b02263caa5f8c8210f762d3c3a187b305821dd427e8bf0922f245c60cc85300aa) (ReplayFast.packedGroup 6 0x339c712867d0c062ada684c1a1033235ba679c2df16ed339e2e280130bea294c0894cd39e822f3a666cc971ec62f6264ccbcf192f00fc649c85516a53236646874b1855323604089f90b8a005c0098113029e294c0318c159476139a4fcc279002e27e460a87410ec23234007814b03421a04712853713fd323618382c7190309b40f44c3188c2118c0074c1593f209e400b842309d2146460a81a101962adc0074c199e4e2f3260ac681029630524fcc27913f21dec60c4c2b85960b0c3d94c1984f227e428c842317e2305600782cb156d27e600b84e909ca1d043b080630ab627e45f8c1a103321a024fcc013001e094c0a782c30d0621340f4491788ce11940074279922e09e44fc852101061714009900f0bea294e0b6814e93f3245c4fc827914a61714041808520d211ca529c083122e09e400b801309ce018c0a7900e93f309e42e289170106004c37f867d201e14bc2c6814f02da27e451dc5210be915361f4854c93f3171400b84e70e8217d46358da70c6e0c0c6b54279802e27e413c852f13fd28e6094812b02e60392519cb6716f62ce45db901b160528062e5861084f3245c4fc8083010a280413c8472941b491c501c385065d09e618187610e82021400b8f030ef608d427281e900ca09e2500c9f9122e020c00b801313ee053c03189ff8ef613924fcc917010a020c2118013002e13ac031814f13ee11cc27485190d021a0c2cb88491b8927de37f868093bb0e6c8a149c38f02139a4c5c78109d1245e1838917131526d61d0922693370e84197498b93161de44c580171261262e4bf853d12e525fe5598973807e2f2a4afc74700ad24c63c284e8922f17140c248f7881e019a23bc96b08ed23b603e807b00fe21de01f903a90b344347494831833a065c1ec47e78d6e3a0a3c6c06300ca109a372c12d0f22012a369c1f906e20912314c8cb1cc5181e2e8920c8aa7230c86e8a52892706a438a818b0219122637986ef0303003c0c042f38ac2159c39c42b588a2127a0f6c41b0fce21fa0c6c2fb2379044e2e2900f1c4a1a0a07cc03f17b1015635a85c51dea21f43eb8cb302de05e480786831c4a17e201fc05510a600fa039c84705720a543c682f2807f01cc4288b570226063407c82b5007d03e6039885116ae044c07c8b47031a2d2c43b8c96831b21445ab8073022603e45a390a70a0a170c30c8e590c6e057e6b588f682271c0c38290a681f321445ab81ed16a201cc08984fd0a0a2d14853862302be10ac231845903262d045a1803f169603e42e585ff1692158c4548b5507c61a4c8da8c3b142a2d34478877d141a2c3207cc07302261414853885116ae057c22c803f16962d0c2318b41033203e427e8b450c46184c31e836f10b227e4653818d16aa1dac8d441ff909e0bf417f803c831b063465d415f90a21b945ab40f980e6044c28290a710a22d5c0ce80f916aa448c880803f169503e603981130a0a429c07a8af101f2140c303860d19aa065c0ce80e909fa2d1431181ed16a221445ab8857031a30ec5a6815f19a6245a0afcaf10172031459382fd04121df492b83350ed60ec424988a0822721445ab811322022d540af86110c2e212442685cd0b9e172c01c8b4903fe03d48a7889b0eea228c45b848b091e08a40ec842b089e12145a5848916820cbc30f877b164e3ddc0259119017204b20ffc85116ae044c0af86110b9e185c15a80fe82bf07b45a8885116ae044c8808b550baa186c0af8b4d0f7a154c57881ff18d618645a4884d0b9e1a4c4348a0f0f5233348c9875310b203140f5835b182a2c9a2a9c63d0c822d2c18e8b4483ff18040f68b5110a22d5c089910116aa057c5a687bd0c3625b40c68c3b10d22d145078ccd10b21e247b2418d8d0e1a4c33f8b4882bf21445ab811322022d542ea807310ae06340ff855308b2257c3bd815f1141130639d84c08aa71cec07f914f002613063ba877d047107fe39d861b03da2d444288b5700e629e455c8a39023a03d408b863d0c82453c5a58b450eea1a6c3be82390446073c92b8b271eee21644fc8c75194e176c91090251dce0fe43cd418d8e76186c4288b57022601cc42b818d0c7a19043be804b03fe429c15ac4590dc907fe30c85cf10a22d5c039924f140e21346358b49022644045aa81ed10ae207c67891170eea36f42458485091e07645a0832f02462c9c7bb80b9223106362ea86e508b2429c678877b02bf22dc32c41138baa21445ab81ed16a201cc42b8b43007e057c5a5899b022618e431e8b4515e20dbc0c68e5f169a27e44ff8cdb197207fc30c924f109a281c3be8b0d07620b7c0208079048e2c9c10d908b0eea0f741f9881f16822d548538463224507fe01f8b4b0c722d1431e836f15e2397c4fc8ca710a22d5c30080ff12da06748918b5503fe2d24524889e83ff2d0c34991b51b022c9c5a791d11839044e0af899b007e2d2c0f68b51168617544288b5700e6184430b884d0b9a172c01c8b4903fe1dec5a682b501ea3d848a79251065a1dd4089811b008a2d540ec833306eb2c343de8c53164d0ad601f8b4b03da2d444288b5715e20dbc07f862710b206744fc9123194e39045aa41ff82be00e40e780e90baa215c5a28623031a2d343be8b0d03fe03d457883b119a601e40628b2683ff07b45a88b451686188c586837f10b2280c47889ff1972)))) (q (q (ReplayFast.packedGroup 6 0x1942246cccd0bd617143ac8e7084fb085c81189e30b8a1d647b1902d0b8a3c2c10b919d0d6a1aac4f187610eb21de4427904708ae3cdc677848d090a0aa40f2827ca08f235c234903f8596226a816c77713c53d8e2328f62a047278c10b90158ef6357a506c2f91419398e45b8e62a01f0e243284f639e6e3d8c42750098b2e00427f4d06d1fcd3c26134800f0e963c227f3c19d033201ec18280b69f7f3ce403d4f9187d20f8c5954f799ef23ca45be4c8996c632ec5bb49e399123e440d0821713c617ac2e2856721c61be412986151bae0b2c3c290e31f7d322610b89e30d6a1a1c25d8c891deb00fc77a4c899f22068437c8253042e278c2f585c50ace438c30a878119123efe8f3877481430b2c0504fbb91a633827c8c2170ace438c4f18f678b8a17ac3084d498022003c6a44f65895a09e27b1c303060a01fa428cc1910a13cde7858e25001a09e613c86849e17020c0cc8e250d093bd65e18bd723e62f42747c8bd18bd27e645e8ff493c7085c2b391ed1ab227e44f18e078342381c5f8c2c705961dd24f1c2170ace27e46ac84ed10ef14842e8861090e73a3c4364851994e21a45e6427982e206640a7421784f2085c42888770eb230ac4f184db1a122fc476c807f10e52fc62e28d6f079634ba4f1c8770ef6278c0d08851042e21dc3ac8c2b1cae3c2c2cb887293c7085c43b885113c61dec72b4aaba21a0cd243bc8771a1221445558ef50b8a085c13c8bf10a42134c76c8cd497e317148558683079a1d0c3db4aab90ee1714428821704f2181c611867d007200f485585210c2d21de428821704f2108c5f88e9f13c62aac7858597002213a403f878510ed3c2e3d887b510920f343414aab85962fb403e49e38cfa1a0442483cd0f6d21465558f3709b609e468482170eb230ac4288abb10e71de4730485198563c2c43989e310a21de44f748739e1621ca79bc21715561d6461582791e6e068455d80111c321e3c0d08e609e6f085c5558759185609e43038e190f1e3cd44768f0b8ba63c2c0064f35833201ec2e9867e9c33395c79a84e495573bd413c8217155634242e28f5f1c320054006900f0b2e294c51d8f369c333bd413c8217155634242e28f630a4238627b1d0ab0d06053c031806123ce3eba7b0c03d0e493cde8548f3709cd3d7e2e2867d0cfe42ac5298a3a9deb085c3a18c2a9557108c5f88ef51556366c33e8abb0b2e47b479bc0651ea92aae2118aab00221a0c27588491e6b01947d74ef585963dcc7aa4de79846379c770cc2308e619f276cc00d0b1e3a7a76ac9c11d3f174c8f54e93a48e384e17f8e129d1321b473dc69b173539e630c86110c8625b273ac823088d399e22886f91cc3003443b4e5f8a32280272bc55b095a1392713cde30d01382e01f8bd69b7b491c19a4c1587722da210bc2170ef225ca5f2c2f924020d52391c5d10ba627022dcc3dd07710e360428468842f09e45f285c51a120e34089814d08e619f42dc844b0df2085a2dccbe50b8a0e3413c8113029a11cc33e83cb1a1216e4391847100fa12bc8f0472388c236f410b45b988b617142dc884f095e18d466a45b98df221da239ce25095a01fa1c6cbe51a121714215838d1106044c43e83db025e294c0b784852126053c6f1852110b602cc855867d112e1c8c237846b058e18dc1aa835b179e00fc5b48b7d17722c141dc9057208d0e365f28279182a16e4239838d19a537f642a8751169936468ec85f5203e035464cc2d50c29194617c8332871b0e346848d908a3f389c594438d88a234242e2842b159638b493a86350f3a42ac30c838d0d020d2c6f1812f1ece37f2239cbe51a12305432884731c161b9c2dc8c1517ca34243288473010a0b2c15e851f108e231c64c4e4186c62d3a328c5b917ca342413c86511b2311446c84e3b918e317a70cc6f90022003466a46519a12171422886509597184c72c8dd701f613fc01e4651a4ea4a0c30c45b9982a2f94684842b08de11ac16582c71c16386437385b88c070e5443145b991a612ec3018e830c6a218c67080b906b62f3479385b90ea22d8c47a8b348c0b2d9c47a8b388c072f347938e3b0a42180c3028acb19d6044c09786509c7717140898a530be938ae5b488f5167538665f28d09182a11bc16582bd1c160214373851f108e23447418a530225382e5f285c5010a389433e4dfd979a3c9c328c03f16d2194459d4c1597ca09e40898199182a1bfc44c88970dd6147c6b484bb057a115c4238d11979a2efc79387510b7330845088e8f1a4d147e28f85610b7130565f281130332294c2e2867d0ab612b460a4be597ca344413c8dfc9c0f1be40084e038f0e45c26fec42317e23644611867d1bcf17444e04be59a22108c13c82cb058e34b4341814d1bce01f25eecbdd16a60d745be4bdd97ba2f926f3c4af13f21dd2688c2791a22379a6a3c2f91a8d379e2118bf11bce2aac6cd86f90cf9379e2118dcf8b961a0a6dec6ff0cfa366e2e885d300fd2aae008800d155613aa6c8c6f91ad300446a4c00d1381344621182791a5a1a0c0408d110a4234b416382cb13f23522529c0a714a5352630a80ad24fd34b62e885d300f9349e793886a9a2313a427680151555339e0318065084927e628c84ab09d109e613c89f90b8a257a646cb7707e62cd213cc27913f2342400782c30596171464687410f66) (q (ReplayFast.packedGroup 6 0x1f455d4d9189be17142fa80dd03fe028c49880d50e4642ac830879d1d5a364490ac2fb03092aee03f8d4892630bec7b2472385f61374886806715760f4226fc0a303fe1c8c2b38d591abe4434665814d09bd1c8e39184e90f0a24c24bfc1e10ee924c605181ff12623a7c4bf88eca3bf052c37686808e471de43b08759014607fc4988e9f1a1e0bec3bb877b09ca018c90a8723199a414e2e58e1e990332040074723909e414c46b8a5f113a227c9078723103e1c0400750539d3e1bac8ef86811d9a3bfc0a59052a42b0bec1ff8d252429137e3b082fb09be443455583d119961b3c55dc26b157524c617d855b084644343b083d119962aac0a686cf04d6099c23940a3a502028c49887852156139c2b391fb8c6a4a726fed29310aa37f45aa8b2723f62d0294fc3771c714a762e291470be94a6e42a8b54a53342ac8a35295846e0d42949cbc716da2f6c5ea8b25167e15345ab4931a50224c405152918b8a451c0898e25251f020c52952818ef2028a8adc11510c5389e7138612a05f1954742454d8f7a153280ac1f900b53c265f787509a671ef46994e9385f20e2c328884f03be2a2a6f4c2df1d7536f65e9869b176d27be19a832f0746038213dc84d0d0641846f44149915e456a051c27b0292028c35a90148147052453085670d0e09ec3b0875903fe12ec3bb877b0efa357c2e285ef0d5636f401f8b6917ae2f645e88b8f16422ee42d380a313de3c2459d8c9710aa283c7228e931e620e3c9404e93a10e3f8481740a397a22f645b48b2117ae1a1c5be84331d263c240518b3a9d273cdc4274dbd84f605243bd8d5f0eb207fc4b98ecd102a2a4a4f7ce931b7a0bf44f7528d909a3cda940c54715be4a02944c86d1f222ca46c08b58a4a73e449298b28a50f03cc6eb4149829225ca942c5cb0dce19f2390c721109d4a0e1a8811506b149f65ad843316dd49ce0568038a03340645b64c958b963252936cb6b16c21a6c5ae50418dda1a040c78734829341040a48ccca39314f48e44e1985ce0aa20a4d27d04f61d640ff92731e06395c70c926d0f6e0c0c7558149033e1a02940c235007549fe17c8387065d49f63bd827aa4e717144278303060a23b2937c67f0d061bfc71251bd909a0d6411f926f00750a2e41b828b105d3eae57c8b151f562dc2820c1ff237a1c04766927287770eec82083b8a4e71c040418e250b9619f2929c3f316b146f68de81ff0df63b328ded2530b8a07fc8de4efb82de3bea8dec6fb2379494e2e59252a4df21341188358a4a7494c13d4f8b9f162b42936ce571c3248ac0074f0b8dfe3c2a929c7590ef6395c272868300c637a4427525196f610b45a85249a4922d1a679ccf31635493e2238ab7154549360528038a49310b45b8427b8b9609ea915c7b1058a1eda1bdc36306f62bc290dc8551699278e8c6807c84f725cc4f1827aa41b2d9c7198b389f8f1ef412549e38f123c0c3a1920d2156139c85b87b11f8e018c40c819b13c509ee4b9827b0f3a148428c920d0e863c0c3088c5d0dfa375c93d87b30eea0994520520d8e863c0c6ac84eb084601943db9061244a3eba8fdcbef049547b6410822d0ee946f645191bd0cf947ae105832ea3b70bf40c24845908a044c85e85f4a37b164471251b78c2a03ec66651a1908a044c2fa870114a5467e5ac8439168146661f483baa32718540528cd4a31b1d2c8b8d2250f65454e3a582690f6d05260cb814906b2078403d514f90aa429a13dc27b0f0244ba8a3c67d217a1a0a897d0ab100637da895ca53066909ee2e5827aa17b066c529427ba17a09ec0ff87812156139c27480631f8e3cfc6f1819b016633341ac8e11846e3842888cbb9160a18845cf50dd8c623362867cb6308662dda85ec781216f42ac27385670cf942c65b5843316fd262e5b2843316f109ee13d85c5131542a60fc8b3c93c700340a748458cfa3d7c0418e2484f707fc3c0880b2156139c274889d1146018c0328fc7108a1c0437f814f1bd2004c006827b059a1da442741ff83fe1de44f1509f93ae2dba84cc39d0661425e3c284eca0a7003c4e05047860e27024e1c5c52476270c30a500985860af4154421788b60c048d041ff83fe085c4b984af095a17443db8c2b17da0f3434281a1201140b65a683631669408e7048ccc9fd309ac3db4fe58796213a4e1c6f91bad085e10b90230b8a29840ff89c30eb23bd64278309060e33524e1c21720461a1c35a89c309763bd27b2c759109d270e3bb82170ace270a555c2fb15552aee13389c0913306746eb41ff842e278c3ac81ff18562aec3bc88989577005c13c8abb0342004244cc5cb113129862f58fe4913322640ff89e30eb2085c80a85ef199a30ac7818fe91cc122660ff89e30eb2085c44c8a609ec722c466e48998cd622643d84f0996d238cc59d42798ba209e272fc84f1e720bfc03d4a6183fe278c3ac8c2b042e172c427827914c217ac8ce8613033a02bc784803884f3005429f827894c3357c7f28e5e84fb22f453041ff93c607fc255827d0eb2381a733c6b100cd07fe4f1877913c61ddc7b1821720461ad48ce827d034219a43b087590df2094c73a82cb05860af43ba82a903fe10847338ccc9ec71bec13e4f3785fa0bfc66a4f0b80fa398213ec21704fa00542e88f64891b05ec0be833484fb278c10b902304fa1de42464e71870e) (ReplayFast.packedGroup 6 0x472e00b874923950e961d281c50941408e3a4853f14ed392618490231c920032962c8590a6e1eda42cc2fb10b2019a694c74b060e34a2961c30920454afe22e845b1ec9490e8ce9242a07b003481e48f7a57e3bc447b52c19ed6220a95fc3d307a2051495e4a7b8e9229ea95ec26b00cd4aee29b856ca4270b649094799852e1e62317c4cd0f8e1d42076c0ed15f218bc5c1528ba5160d4a95cd16916314ade06a9150a56739bc956cbc9176a3e9c41752ab90aa2d4293bc6a50d463632626c3e324ed03be077803897cf17145f3495599b6329c1258955189949be5978363168d411e2e280dd208d062e0c5926ea54b0fa41db52a186f20e0c577526f830e04328fbd2070ccd4726200829b07a1199e18086669ea33d445ec51a1a33a35ba29cc3cb0a721a128bbc40d146d42a622e845b001d425e18491f6a08f46742fc503b8ba219fc33e81450a66019a811c14d184644c41e98685233a399c0be855d0da93d9e39784950e613d96006903a9e870c048bb4e678d5a399a785c53d100e1ec26fac45b00193256898919c90ef14e4008475980ca37d2334cccb07ae0b0c13b44df8e7e1d0401c40a38146137c2b388510ef219a40ffd0e32475028e0ff866901463b344b945eb8ba200440a586848147137c2b380a321c619a47b380a309be159c871866909da21dc27540a389be1d6464a85c50bd6136c77a80a2992b1dec3ac866909be159c72b84e5002a1744255868502e23c2c6f18c95029d3cfe5be83f3167537f60b8868498673d0c80c4671909a19c48984a61972e169c5c14a5b95560bec14b904693ff00f401c861688e71a145309131061211ca428c779212d1f9e14c87b68cd31f9c3c286690fce137c2b3877909d919a626f866d0cd207fc2f5919d10a2134c051913114c2296a428c4df0d6a46742f786b70bd61f9c37d86e713fe19b433586690ace1a1c0ff84bb1866438c27391e72566185400a8017109e48ac3c382c51bfa21744698e3111a60b9c0258c19179e3cfc9238495061604b482d87f91eb621444f4882f177e47cc5dd85a717213d6e58f8bd317822d9c59c8b0303f20ddc02d4f3f892e3d6c07b8f409c63481c1ea4dfd90c60d0c6694d51917a3542688c49d10ba125a619c7790fcd27fe3bf87e6858b0b1481149c1881a30ca3f3c9730fce137c33584af24564ad23f3c4df03fe028c3f38567138227fc27549c18cda4674530913106122702530c30704ce0f623f3c4df03fe028c530866921521f9c52dc30919a91f9e336866907b23d94135919d1ab1137e26f80150ba212b425788450fce19f24c5d2ad16792116441868320c2213c1e28a5a8fcf211426f84ad095e3b548e485d1002a07fc95587e70ef21e149378f3f00c612ec27691a110b621849528d108fcf4aac42286d709be12b42578ed5239212ac00b801503fe4ad43f387790f0a12ec276806304f61e1c5e7806500c6084c7188ce713de37f495082370eea1fe44c54e31979e38c47a047e7895a174400a87e69317262c4484dfd983237f295ac6f90dfa0042959c6fd138718d44e152b18b2e208a3f3c683228e1f9c79f52af8dd21bb400852ab8df64aaa956cb9117422c8c5e28bbb0e222c1a955c4df095a12bc76a84af0ba24a8a954c78500954a9e5a5869b168d39ee73d8bb4a543306450e87a9177e41ee83d8b3685770afc15d507b9d4e2c72422c4df095a4a848e487950f16174400a884509da018c83d4845a39218d48e484df0ba212b42578ed525421e2c42252a59df63cfa951ce0919a54a8626f84ad0ba212bc8e48e0920c24a8476a8cd2a5431bfc7458010a5272e245cc862515fd44ae52d912a9087210c39851c989be12b425791c8a5032cbc0fc8b14a3933b544b95047a21a0f4270cc40104c63862811c2c10ee93d465a9843916f93c2e2e890229c83390459b4be397c60da41b68b1085770aec3ba4ee1847236422c4c5890b2e211a76ac5d120c24724915801089bf172c05184df1daa3c2c7708c3503093c2e0518ed50b96137c7ee8683078a06147854e8b915a3a2a76ac4df0b96028c0ff8ed51dc2411c1838f509dab3f7476a830707a2079e0f3884ea42b40cc3a849d5879e1eda26fc0a309be172c90a92810d061d0c4ea87b6a5031e1485552158ef2137a897c805113942a655986790a4139de42586791ced3b261838ec88a430c1c29050478cfa19fc2ad814500cd3c2e7ee8ed489bf028c0ff84df1e0600a4785830704e6003c0a583d89e17137c05187430b9623b4767c309109d137e2e580a309be044c0a6895f138136462c985970ee9137e6c885cb0146137c27584e9084601943c48e9f20c219f410c89c10df232061838747190208cc0074d918b96028c3ac8d9102260534823884e9b231dec05185cb0eb21ddc72b8e9f20c219f46c8884f1b7b0c1c4984d91909e0c1c7854abba1522c8a498c07d00fe01ec73a47239b7a2e72290c27307b1137e05181ff05f6137c29085670bde46748868ecf1555148626f85c501460bec3918931157614842f6886109ce0ccc427806503be1e1c1094abb8146137c2e282fb0bea035442781850e862702391c0a309be171417d87230a4217b455d90ab1d3e30744e085c52429277617d83ff13b92aee3b084e315551c8e05184df0b8a07fc2fa80dd01aa24c439190ab20c236448978ef50e8e))) (q (q (ReplayFast.packedGroup 6 0x27f617d840b13fa4ba4778803b00fa01ec01c920893fb28dc68787dd13f94a6e94d8bdaa73314dc8864c398fee4d3461c530f8e024c3a9cbc73d05f6082496f48598fb221629cac0a30ec93d0e33983d49a9b08fc0088dd7214e3d0c6a64c0f8f72366c6075393a26209da16bc43505ae12029c8c5a7189620da9c7c701271b118c44f538b835e1c529c4c1ab0e3145de43e917710fd4e1e2319384a6034c04184814d23554e160a5852101021c0498785eb8a7e17aa980c81d04e24c043a493838a7e1ee29c0c75926994dfe593937d90aa2cfa9bdc3091dee44c46c580b6a6f302040a5867f0d0a157478787590daa0f5c0bd8e4926f2150c00b8276a6f314fc139807aa6ef086c88d4225872608929bacb771afe2bfa674c45719d14dce006801126e526de0068011001e26da563c837158e42129b9c00f14314c7e1ee8d7f1eea2bb297cc015002e0c2a0dec653037a1cca918c0c70d3a17728ebc0c70bb90fb61f583eca13718ac9184dbd917636f2565c30915950076046801c826f119409b41658342059243dc87b1dad3cee209909a80870c1c0214e078a06381a267c39f099d3c5e8a091d69adb0c1478b4a3f881228fa02ac0551ad9359e40a92f90e86297c678889b0e0a3cea2a9c8c30aa6359c5225263902a22bc44d86eb0e861bd444e81a11e77094c3ba844705861ee4615855f1e4129ae80e8a6a93fb27f40334e49829a3922713c5cb1c4d36f63238f3a9597212c6de466985f619a20abc5c31595007600e8156826f208409b4cfd9bae33f20b2c08102c9492e0bd92628dcb1e3c372487b90f6492a8bcc06522f12b9e3818ae6a137018484d404384e6010a896c2fb2259267e008899e9bfb1bfc6fe4a5b80ca296a948c5ef2521381e3a28e069e6b068479a40098c4a00220d6c4f9035934fe1c48d3ea0bf1bec82f4ec7909a3b1a980c81d2601491637b931e9db33b64611427984f2181a4dac2fd136948be37b922ea3af0a9c9224dc58e8e3712252c5c309493f2e31e8fca9cdb18dc7364a3f85f2475a247c48f147d3a6e11b8e9a9aab1d2c6aa4c33876a30ca9b4c47526d14d963739364a66b1d0499a52cd8dd646a292bc6b525992f761868bdc9a8f0e146a344898de212228e1c2fd24ad3c6e0428f1a883317bc8e1418f918610620b5c18f02d5301e2568c06a2830a9c8a0537183561c529a9c09f077549f693e8b8716de2cb480d8af69aa7157c3f846818d5e4d4c6e0887d054e354c74b8681083d4dbe5848b3f20362e029b6cbc116722c0c5c68711163d4d769ae8bc6a6d72efc5c58dc31639413e65d8677209d49fe106927ea6d34d8c1b38aee944b48ac51287b6a6cf0e3445153658b9618ec3098e35115e31929b1c35d06c22bd29b0cb99165e2e7471c8b14a6bf029c0b680e0946728cc5ce5041854a21fa340c16f02ea12d434085850e69354e6e086af1aa6291461b8565208237329aecb3f17262c943888b08a6b72ddc5b18b35178e2e645d98aff26b310cc80d535391761abc6e0887d1ed6157c2b2904126214aee95d92c0a1930a948649353065d4d5e79e8b6ca6ab0b7c91e5353815203829a8c35f06ee2bc29a7c35f1c714d362b587f6a697125c46953498b8a1aac32385f080f30bf403c5347a49a2a2a9a2c4cb17254c1e0069306a68707ac05c8650a6830dc46e14f938caa3e4a67fc4cb06620cbc05c81eb19fd4cfe0ec803aa67b005407f4ea58b8a1ad4752533b86be2cea826c67d209a1a1299cca370cde1f7c8a952f5818e4bd299bc45708b23d922ecc3e3243210b42ec53358fd6081c3b2533396ce2c3c6ea8b58a6632ed40d98b00a65f0834738532388364c8a1c6c08307194cb60b78066a6572d2c5a38b271f922bc2994d2c10a6e1ec2993c849146e19bc53b5325925e10b48535323841649fa990cb7b07ba2ce22cac5950b2212e403f531f916e43a2782c81b1e094c7614b8c0aa63714f453b53198a7a2a7a98bc9f50532109298ac193033a04aa989cc8922c321a44368df30f7a0f8c5bd499f801a003c8b0899e9ebf115c22c8ce294a73d7c97e45f394a617ca988c0630ad63732987c46300f64b0e2e992c2a61b064c234530b8aba1a126b7cd6f22a2066452952fda5fa35ba984c73d18561ecc51287649bfb14f47858dfd1801490e29e9242a5f7229c97d4f0b982e3c2a828c3e3194e243c90c83b70f764142983c00f0022267a64ac66d19294c1673d8bcca607119444e530188c234a403e52ff9f2221aa97eca5322a14bee402889a9dab1d2429f8ed49c9b21240a68e4d212d411e0309046a5f31bec44d4a7b8ba229ea97bc0f10071303e44b8c0f0d094bd605f802aa5e71ad42e2888110fa102c7b585690abe4bc68a39150a5df143435d92ed8a162202975c5f5259a4164089462d87ce23e2313c62d0c4e2e5a974c26b212d4b9e0a6807ea5cb19342f852e38a1a220a4fec14513fa21627a7cf4f1e45490e53b9242924317140a6830912414b86864919ca5bf09cc0f44f3782e605d41984ec79d8e3cda96ec30707ad4b6e15c8846a5b31d546398058a5af0b0c1e94dcd8cfa373434052d584c60f4288fc011223d4b4e00980e0a5a32b2426590fca59f28dc335866d081a09ac7f4884b07ad32761818c9c9243033c49052cd8b8a17c2965c40704160bec19752c9a4322de2963c07f0a85) (ReplayFast.packedGroup 6 0x19c6722867117352116427884525de216c89a4845807621ec4988e7505aa381c162884513820f5451b8ed72409211643d866d0cf2211425c88518ad2214276bc5330d053b3e2e5895f1cd20aec01d87870ef23bbc9518c391dae052c767807b0a7e41849c087b101461dac53d4ed7801a004476b4eef8ef21e1c73482bb00764a8c7778c398052206413887b90cf214fc61c93d69ddf1bb4957800d1daf24bc822844719c640f400c87f9133e432a5facbf117e93b3e0cf81a126f539e643687bd19190f369c983d885771be401dc03b05761d0c42484b507990aee3bf85cb12be0aea724cbc116062c7c0048b8c896b141471a42bb8576366c01d84b522ee1de43f680a30b2a4f6a61ace0904711f569ba8b98896b392c29e88172636366c733867c85771dfc15d43cf84d61f543d942bb8b96257c25a8e49007645dc25a821712621e1c3bc8e69042a1fb460c8785186a213c1808bcd1d9e052c1e78e7505761a1c73c8868857740ec33e82a909620aea767c21712621e1c3bc8e69042a45dc3f686850cfe12c473393df04c640241ea4c35807645dc73484b50ef230643c2878707b6213c61a8687179a21b473cca0f0f522efc9dc907a896b12d429cc5cb12bd145e28b8730896b172c3c287790f0e00ec8bb9241278e39a403084b51d9e039429c8e79103249ec9e493ce9d9f308c974800d228200a273cc5390ff220648228ce3125e004481e899f2196006229ccaa30a7e2a7a25ad1df1d9e01ea10bc14d042e308a01dc77f0075015e78784b500c63c3201dc03b010a14e442487450e8e1d0c03f814d18461a142ae80571ca31d6436a827702fa425a02bc03b0a7221243a3874500fe0534342858d184615743a180850106015c90290971dde3b5c94b84709c9714f440b8c408a7327ec29c4dbf8b2216346e24c81860e1ae451b920504cf099c1eb453980ae00ec6cd887b109e14e403f403b807621243a183cd92d64f940a68217a616394201dc057042e00ec226844b001d00ee01d87790f0e085c72585cb060e005c73483cd1902086403287591b7d392e3bc8787042e00ec2e583071cd20f340078c81273e00a21e6ce6926f1085e02b8217089a112c1e68e74842f0f3410b8e498ba2174c498421780ae3f947348057079a2fc401d86850cfe15743ac8f0f0a86085c2588bf527bd0f362e587790076015c724814d079a4ecc3039381181539263bc803b00ae1a1433f855d0a7e4e0436a8c2b02f639249d94d2da5ae392201dd3e700752fc616588228077015c01d89fb860e3b0a01dc87b13f621342e88d2d007224c401d807b1d3a4bbc238885d06a927ee43d884f1c120f2c33f86850d7627ec49884b117e24f7a5fac2c70ee927ee1e48e9d1c96420c03d91ac90f7174c76740578efe015a338cbb517924f745df45958a022fd2239c78710f5022645e808880af1de42e58e7908e64b0c9c08d9f0ce2165478180568b2b172c23992c30ce21de46cf8e792702165402bc0570eb224c416a84b90aba1b5408382c504ed165696185cb278600a4276c011001e4eca239ce790b961de435c920508e6141430886190c7e27ec33884ec88e71ae42e584730e8639443384473946e1ae42e58f431c123b0c72883071596165416a847327c139e62e58c230cfe1654338c7450e8e4eca2cac84f1c120c1c16a8e7889db4fb404280830d7228dc2768671109e0c1c1848acb0b2a140443b93a6a7db3c0c7a19380a7d73ff45c553e997462e4c59f8b25161200245e353e78e864f9435c8e5112d54f96611896aa7c74db45db53e1946e19c47a184b90ce627049efc8231c0534e669c8ddaa7634ec45ba4f438d72481451b86bb0a1a09ac7a153dd9bb62e2a725c50d1c954f6e565884e9ad330c46b4524180ca1ab492053d9a6be0f5a9ebd2d7212e0c1c03e53d58e7e1d0403f4d0d861234329e9c2710fdd4f465d08bc517222cf45918009160d4f3e7fd903d260e26dc9b9800920894f3639e826b1ea61eda9e5c8bb25dd4f261d481c50caa049a9e3ce6724814f161ae9398a787477c0a592c30a4201ea8efc081010617aa8bbc8bb0d5e37048bb8089081e48142b28c370e6a1cbc8ef8655038d4836789920ca783215459353bf818a0c6a9dec9b7223e4dcc81e8ffb208a1c4498353bb80c601843fb53b99716132c5cd4a558c861842482ca5515322b6448253b794a22a5456a8904a76b15ac3f953b3807a00e430c487b917a21ec04452cf81ee0e5c9678fb09c9b172c17d884f20d600f40a68e4d0dfa183c00680b7064e4b5e96b83d6a7632dbc57a8b1116ee1c44595530581fa375a93ed30510d941ae183906a9ff33fe45c1862115ed3fe630e862b15f13c9693e8b5a957f0f7430e897913923c9423d8abf1ff2312a9d6d3ad18a14ebe5ad917f161d4eb61298cbca6bb2e8c9ae8bbca75709dc1ea4e2f8d0a38bc33f53a9939a4cc65bc8bb526623e9c38c53a78cfa166435c85c0a74b2ed45e48b8b1602426c58e53a386ba0d945854845908a220c2999204a7430a8c10c539f854a086261cc2a71871350607b8d40a73b15a427652efa5de45da967c25306a944d62e583070612335429f92cf0a1a21d489a52cf9daa4b3c725539b8c1e04927a1cf431fd14e66727886c98ff31fc2ee53858cee29ca726c14d109239349cc8684a4134c040078c312709)) (q (ReplayFast.packedGroup 6 0x85e0ce88a2829f3e143424087956a4344558405d810e1bac13c8c910c8a017405390de80bb0d2c04386eb192209e485d8c650b8a1aac6008607029e017410b8d091d99085e00788ec829f020440e814f00fa1d2c1bd4087810e085c13c84dd09c20d2c2e28e811d9a1d0c40a8c011a121bfe12990e30ee9085e1a582170dfe021a4f1c7bd16711c0659187bd163d1bfe37f8701001a207413c85c50e86307454980a9147514665e08bb315fe2c6c6798a7316ed085e043821704f2137426984e1069617147408ecd0e8620546008d0921c6493a10bc2790696021c26987010dfe1d0c40a8519249d021e1a580871d02085a47bd1412241214e041853d1bf5085e043834b0b8a3004303867f042e411c95b814f10a63efc97e485380ba052c4298f64829f0204980814e842f021c47b8278810f0174043834b042e20743a18a928a372f745ef8b3a86f7018c0308a9f0fee14fc4f141e386f639ac577408786961d0c40a8a53010e0d2c40a874304f201742e285f122a230743bd9147015214fc03e878903c63b4a043c0870e021bfc1a5930124123c3411f800d1ec1021e38086ff069609e42e286b524ae45ac04391470a7e30743a188150152146c9274087810e4bba7c2c58d096238ba47bc5c525ca23da7bcc20922d93b6623092d490a7214c6a64ecf97a62ce41f48b669d674b047b591208aa315442a5871289ef13dc25c4ea59d2e220a73bc7450e8e01f2736c457103a22826fed3871ec935be1078fe291ef171433f905922a10f1e4558f4a810f224c44b86b50e0217149808ed920d63c34043884f11ee39dc3ee87b5078e1a0a324c64921d517ce75490e68bd73e1444042798be61ddc1a58d670be622d43a185c51bfa1bec97d8ecd0bd609e440a805d216e35bc34386b7233a305c7f68c2b276633f478e846703261e0c1d78e6d1ef200fc5e18bd716422da480a8b3a9adf35bc76645f3869617ac37d85f31d661aac74045f386961bec76685eb04f2171485b8ea50d5643746488631033a17ca43bc6fb010a14148bb929710ed3ace766875d1add3a967668d6f1d03205444d8ecd0e8601748ce86b526363a0446b8459088d1d763ae80a29d03208473aceff1136115c46b4c6591523a92604c3e91d65295e5b78b45230e2c4a529c6ff0e02111a4e0c1bb18110d2e02e8972842f00fc740405d8f0a32042e293650df618d4621923b0a0a140c63288a5115a085c5518743102a3074766928d015e295c215846d0696463472780ff0f0e1de442e8a530f76012c0968687017201745e98b7f16aa4e8c6c1405d80ba2dec5a893a30c09017602e8b5916863f3c588934f1655017673a93a300ba49f493c8b291616169c82889c0954741342a18e2f00c6378a10bc6fb2476140c28286350b8a257c2f5821719a917ae2e28c1d102a1d0c835930106123b3c5518f0d0bd53e2642e80a31f121fb293ec05d166549e602e8b2ca4bb03544b5524385f62aac203829707ad380e04088a3033238bc34280170e8a12c47015241a56628428bbc81f26cd459e3a2884ea26b2ecc5c48fcd15fd425e4058c3ca0772a3c4b5405d87e601720c2c303030921de43b8dfaa0131da41aa487790ee36fc9634d8396fe2c8c5e28b6b1b062cf27f5c1f91fcb0f7491e4f9b9c722c427a1c30119293c3e1b88aec9e1b1bfc38080109ddf0fcc9e24ecf8b8a3b3a76bc6870be93b3e37f881b0a7a490c342874925cd393e0e5817302ee17d202ece4f00b939d65a58b45164e2d3458685a70f7a44a44f58ca89ca31ef45a64e07a64a3e6a185c015002e0c2c7994be78c9e17148ec80db07464b8432780a317cd301660285f68eb742ac3da90ab0eb61ee26fac64f22c9367e3ad80a29ad33e2492b4d0d8b8a1ad497988811f123fac2fc4c81916230d486c8d0d0022003411f800f1ec23202686c6ff19dd320645890d9186a352261cc7ed014530d6458870121d1295640b93188d0322ec340485190a2028a29cc50314aa293215dd25d1515052640c87b880af00ec15d870108c64e3c8b38ecd0292229429c805697eb172c0c240578296118c380808101064c3c1e685d105f619fc02b875927550aee01d86fb05752b2e5b88b1517062e644fdd09b15f10aee29c82ba938327a465445959e6e072a15dc779057627044b582bb138200ec4cf8595002249e422345958076207c6cd807f0b2a33946cf49c18076267c00985d3029a308c0068685103e14f42978ce51ca1267e2308efe8cf32e5c7d58b9c857700ec93188af0dd6052467784611ad100ee01d82bb0e8a1d1c3a18679029606842394679857600ec3b4896b0cf21be46fa8d6c90f70c745a64845a74a2de233cc2bb0e86334a338cc371d3d0aee3bf82ba88e7020403d830907990aee01d86fd0b960aec2398e9d00761de461c86711c96003a338c03b057611cc74e86e70ef230e43c28671223e111c9b98ce3002200344db87f90d36267c00c85a7132119c674e877918721e1c61a8d9088e70aec01d867108e60224224844b0cda39d49588c810b26380a338c5cb12be1de43f680a30f0a0aec01d8845179a19e45658931029a1be473a887b25ae13bc1ed927d0ce2283a43dcbf510f519e600a859500220b5433c487b858a3432422c6e7007519e622582c5097219e42998e3085771dfc4fd85cb1d9e0aec01d86fd1089) (ReplayFast.packedGroup 6 0xc1c1334f65a1261ad48314f61a03e03fc2fa80151e1b1b1c27340f99e1a03e272ac7bf1ca93c365e387a9174631240fc87871649372645d8f931fea45945ab8b811b922c92782c8810fbe322a76fc0f714713b4e10780669d8b07e43de91249d031a3c9c54e7597322e9c3448bb29cd721342e6933f065d397e6d88baf17761a245d04e4b9ff22e1c3128afc87032cd45d383811765147628e804a9c5f22ec70bc87f10fa10346454e03a28248da6fed14501b621e47b58dfb89ba17ea69cd3430bbd34ae425884d097134262b586cc99fb16cc2928d590e610b4e169842f215d320e43e85650e711cde2c585970e6d316606e83a30c9e4654096497f882a22f443f46239746111c3118c5912fe2ec262ccbd5164a2e8c5e384471726188c3848f030b7e316464086871daa13a495d4c81935e176c5d14c599e061d0c737899322fe376c3fc84ef26521ecc3d88775264e0b1429f8e5f047d25fe5928b93178e2f5464086890b4e176c01f89af18ea2f647378993138e45fc6ed8fe113ae1fe42778b090dae190c308884918b225fc3d94c81977a03e4635c8bb10fe21f461ac6c31ed5188e5c98ba30c36188c312861d17b22c245de83a3190513b630980f509d930ae17d8331231e03741528066981f18dc5f54c01807e2da25efc3f305be46bc23d4ad388ea0c349444a558c6a452c855929c93ef2d7c1258b30815f2d041258b268073184430a87030e0a02bc01c8dd7103a2b4a37dc73d1ea61d9410782091f5e157403346eba63a472a340c05d1999111e5d19345178d08f65498b9e80bb0174640844680bb08f422386eb24c6425c5e486fb13ee017411e844724c6015c3758681212e22bc44d87f90f0e1de460c8b791477313458e49f7888e08f402e80570eb3498c5b246fb847a111c375805d00ae498c3408bcc888f25cc01f844714762da411e881b259a2f5c3758085113622dc5be8a55142a23c4451808308d222cc5e8842b0e861d643be931b1642399c7cf86fb1675111e223823d0dd638a44b94447847a25cc375844713ed29261b38b0493ef27dc11e88a917be22dc4b986eb1d9a456470b85cb149233624fbc03f16a600fc11e88a917be2da445b8b7d17ae22cc5e8897300ba10b440e89f712ee195c59086eb11460f8c5cf87430efa30ac3c48bc315261eec90a4bdf807e25cc9808dfc94ab486465d87bb0d0e3c144248c0093ef27dc4249050947714f440d823d0dd631046cd93c70d0a408c97344479d9a119422349f7847a1bac5ef486f88be227a37dc083047a1bac39d91771c3e0be483b8d9b041236fc4fb46d58f863fda297d03f1dd90fb67c88b28847b0fb43bc83ed0df601742978815113622c476690970daa015c11e87591c2e172c51d475da6c22d723acc7431d9a111c233853d1e064c4452a452f87da1de4297467797422d745a38b9d162a17661f186570cee21ba297c3ed0df614bc2e58d090eb21d7402e83ed0df614bc2e5875910161b54684889f186a015c5b285d9025e053c42d861097ef08d442e835093df12344f745d996f230645a785d91799214e5ce834b13211d6645184670106380a297c05d07da015c11e86fb0eb2214c45888950a5e33f2429c23d0df633bc6a44759847a1bec5fb88a28dab0fb437d88a519ca227c40a8d0907da1bec6728815114a33bc11e8d4887db1bec1f68973047a00fc60786d51eca34ac635819d1d991b562e5805d0106471c40d853d196e300442981430eb21b549888f549a5725cc01f8bb900ba2e7c1f68bd70d36303c5b486fb1d9a20543a18d670a0a13f42159337171e2df446b861d19760f8c5078a09135a23cc1db82590f661f3c6e98bc287db303c4b983ed0a7a141482f43ed92e6303c01f8bb9047a1bec7b292fb17a201745cf85cb1d9a20540ce8edf07da31ac30986870e9a13bc27e861b152634e45c74877a466038a313c14b1c5d14be04185cb0a0a21dc297905e8c3f189c57c861f15f934262e5819d0332053c635475d84aa48cc6358eab1ada0b52276c00d09d90fb63ae8bc287d70fac93b83ec92c7228c4b1889e9923078411c49f7a25627da223cecd102a1d0c23384468ebb1f5c3ae9308981f1bec4b9823d1d9a20543a184631136111c29e8e4b2636303a632c7471515309e0b08c26987b0a5c13b4c2d83662bda5fbc81f1a912f8600e851495272e3c2658bc28be72e5c5fb8bb2847b1bec02e823d00ae3bfc41082c3187a339444d85cb0be61d0c61587b90ef2216c9c0855f0fee184c33f80611bc517ce11e86fb0b960174040882100ae3bfc16385f3113602145518a3b90b6184a11ec6fb007e08f422b88a3103a2f2a11ec03f16fa017411e8b9f17722f5c34d86fb147611845b48cbb141223cc1f182cb1cea226c21583b9025e2a4c2e58461058e0b2c04080850be638ba51dc89f1146204c46b423d92e62074762823d0e7a1f5c615423d8df628ec01f8bb917a225cc5e1805d103a3b141638b9f0e861c9461584ef09fa1eec5c784cb047a376a5efcca7121e2982549c743107e30aa530c3e32015294e5b08b4b085a2dd21b4c36917c128ee4098c2c87bf0f7c47c45f3802a1d142f9877491db1c945e545f38ba212c46fd44e187c634aa213c499093e481c92382a702ea109a1bdc38b05f249521a5ca61173909e644085f310f9017602e878104f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c03384b310fe15ac44044b385f6102c1d18331019a0cbc89f805701ae24bc0ed82971176229425949818f0e2602259c2fb07460cc406680d7227e015c32184b300fe01ec38389fe89670bec2e6884f09661d2407a81510cd124be17d840b125d26063bc879892cf12244eb494d85f6102c1978331151e1e6406e892fa42e47322b9c2fb08160e844da91eb066230ac06a80dd0fba44b40a88081033209dc8e6452f8f320cba28ec85d066112363448fcd0913346c743447785f6102c43f888118ae32cc3f58171091a082433443f78db61c4a127c8b119d235ec87f800c847f1ef47684181812e40147f0416b836618ac38d40e58c86165404980f7049e147430b403d8de214ba01bc41b10fd00b63eb873d20f1003e0078e1680331a247ea4011801a3982007c50b1e090036007800d002200f411f8019214e352439291948033375c11f8c51003218ec321863f001e0044006919f0ef21e1c9de4019801e0044006919f143200f46eb823f19aa185c42681810de2447c23b892f005a00645038ae71a9a3144967842b1302411480d8ffa805b003c008800d007a375c30b81810de2447c23b892f19aa172c567919f14321a2436b884d091200dc43188a519c600b438a81a5036604ac7fd402d8d1212244e489c7135a329c8cd91b51b0202e41ed83312089006642e800f0022003401e8dd70c2e0604378911f08ee24bc66a85cb159e467c50c86890dae00648b283a11ff63674822401986b60ce40078011001a00f46eb861703021bc488f877f003211dc4978cd50b962b3c8cf8a190d121b5c4268489006e40f416f802d140a0fdc82283ad01ca04940d2903702d50396072817b02f222020b5c1a5039605ac6c9848102ea44e44c043f788ee24bc007800d00221dfc00c82df007a375c30b81810de2447c66a85cb159e467c50c86890dae12247028ffb03661c544e888f12452120c2158e0707b6330c5158880805b11dc497800f001a00443bf801905be335401e8dd70c2e0604378911f0b962b3c8cf8a190d121b5c2448967129a00b44db90451c0a3fec0d987151392271c4e889ad194e248c478919b1da21b541fb8cbb0cc6366405e920b0ae526de16f8bdf1b020fcc2158437086a283c5089399113a255c73780c70ff22b1a23bc011001a003c66a85cb159e467c50c803d1bae185c0c086f1223e1a2436b877f003222c47fa8cdd1cfe3fec822835b074e44dc7ea903d18ea07e44e393070f1e275c4db4181802200340078cd50b9600f46eb861703021c1c23b892f1192317c8a74477802200340078cd503021dfc00c8477007a375c30b86d7109a467c50c8489047e46545038c51237a0d54967904508560d6c1ca8ffb112240f40628a1d14420b7c4d688f110ba11ec8d285dd07b64644502519f8c6a467a8d7c6bf128d1226006800f0022186c244919f8b8633528cac85503011226007800d0022122450c45d799ae336c2eb44899cc2122488f861d0f0a26da244c0110c3600340078e6119aa27fc244884d232a26dc3128ffb259e453a8cac7851cc136e635f85f48fc31f846dc502b8c8a1afc8154e8d8fb63a32335c5f10cd612e28c5d27b2705333e2fb8a278ace3a0a31cc639199d288e5138a2304ad45de5d1869b17b5405e81185daa00340045c99159202e462a8accb93165a2dbc2ea870915ee3c9401d8b850d121b6c6ce50019ace2e2a7bdcea91a1131fe4a48d67177d25263448e050f0a3fe43c38c7f17122f1c57f8b1b0b4e1b6c0208fcd1392271c72289231fc2144c33084c7097a15e42798949131131fe3448e050f0a3fe463f84cb22b2176c5848c750db6400263fc7850d1238147fc8af71726290c5428b130db63dec38a87131d0206a40d98b6f073a21545a2918f085606e463f8a1d143626b465385dd017245da63fc2f911221fe43fe88271b8a421454581f7017231fc3a9518f85f20e7488d8c9f22d708d40524f7b950a2b1434489c9138e27444d68d07194e23c42ed85dd1ef6131405c80c3017a006c8b58b6f073a45dc8c5c855168945de17c8d4706622e448b6c3db236945ae16f837d10aa48a41218b4508564dda8acc6210d12132c2d385db135e31d44c989c71fc22c947f1c6db13ad383e17c82fd1ad60b547f14ca18c6a0e8c62c80db21be04a409688bd194116561d182f91c1e3ec40c98594a257169c84d8fe1132e391447889eb2452223c8bf50c1972a2e9418e8bae9edb43047b6512182ee071a3f3d14102fa1d243f350eba28205f43a487650fcf159c25687e700cd439e2e384db0bf245043b250df8b86193c62c8be7127647642b386d097df21a45f78ea6a1bb3d3438350d1a24a462a85dcd67176942de03086d087c31d0c73443df87c20f7a857cbdb0db62eba7d1c1b31f453d767ae8bda814b2a2c05282baa0c739147f04d6197361a245d449a780a6269c6b0505f90aa2d22828c85516d941365cb85f31c96176a823cb43239e2d5280cc3d707a206648d64c33a03230cc8cf503fa336177c811cb9109962f1280acb7f0d262dc27d1cfa30e29402e379863b0c253fde42a8bbc820b041408745e58bca17b47f349839306261c48180530afe0a2a6c5d1311b160f4a2f5c6bf0bd53fb65a586db16913f8e0cf86109f7f21545a14f618b861854308819f1ec13e461ee8fef1b253e16343914a84cf) (q (ReplayFast.packedGroup 6 0x2f546898b80900f201c404801081cb0be41cb8fb10126341407251b991763e4a8dbd1911bc946c645d887ca1df064c0c883589ee743bc434429b81060a6a261c8dd098623e2783c2fb07ad39364248cd58f6616443db4cb7902e3c1a42fccb705f633543a1884f0b864644649827326be0cc41c5885e99ab0bec042827125ae0f4422d82cb12da335419a8331233e41ac4278e4d0426383c3a4863500ca3dcc02b8540a33f21242e685cb232f1ecc3dc855f0a81393604282fb20d6213c30a82131c1e1d2472680650a823dca66ac2fb25ae029c9af85c30c6a3ccc8358cd490bf0f441eb8967033225b40088703103635ec42f86130c2e21242c687b8996f0bec78a83ff073a1e6419883d1089a0f5c2258011014e05b465b8150a32b00245cb51918b9e173403d514f88b646e289fc0d902fa17d289cc2df048544868bf8b809903020c042846e8c47188c3c28b928c472cfc2ea88251702141c2d3861d0f0e1de45928447190239bc6548bcf0f76188a0c0c2df19521eec0c0511f8d122ec273bce77172d30d67918c350d9944468648036a1ff27244e389ad194e40fc91f91b4a1832eac8608ba69a872e347438bc092cf0f5c1e8819908e1178e1c085e322b10e0657f838116ed178e4b385e31672123459845e38996259c2f18b73091a2dea4b3c9671605178e06281b31a86178a84fcfc918ea271c6ce909ea1873aa443f50a799e241e4850c46308c2004283cccf1113e483c3828010a08b207451549ed93da1c4a81ec81f002140de59c8aef16662cac5968ffb8b4e05aa7d2c9cd1f993d9e1e991c902e2019a069c0d300f53c2e20283d09847181c611807a9ab32e8c5cb8b95069603aa67ed0c323e1326679b81c88f3718948cd85db2442030c05e879a991f17446474c9384e64b7247bc68d21de3b42476c0110466489440c82cc8e57085c30d85c309d516ce7ec92668ad3037436085f489d71cec6f28f1d1931085e076861b1e163e9430f803f0b9e173403d8ffb0c7213ac47682350eda085c07f44eb8ef62f642e785cd00f613ac6e28c9289d721342e787810f122c840238bd11ff618e42e6807b10921fe47b38bd711ee13ac29285b30b163dac3958cfd0ad11cae43f872b110533f607e8ccc8ad349ec00887f1054a3d5a275c4eb1ab215a467e8883032249c27b3cbc30b962eb45cf85cd0f7a1a4c8f88991141e28442cd87a91cde14946ea84bb09d635645be875700c63d9c0f58ae2a00b322c3978f2310fa15943f848f7882a230c685887f24be23dc6454ffb8b9e173442486ef0de60044927881917953e9630f8f0b0c361854308819f0dde1bc47d2801124c203fc82d881912e5187e30f91109f4b186c78591b69dc33b840084e0f854a084a64cce0f19313da64268fa494b71d0c40a8a5b0e493c2e27e80ed81da2c145cf8625171d3c169558bd49e071b6c5cb4eb3970e1b6c5c94e9f978e2ecc36d8ba69cfb40745284e7786961c4a226c44d07a1384e40b8e07903200426f8c44d0021375e16a877500fe094a64cc84d05fa32626cac5d30ba201ea498cb490d122d2a03fc1a11cf901f642582fd05fe24c203dc07b00fe01f40084d5b8b8617e209fc13f0d0531ce0fc835f1bfe31cc8af4d4d973e1a4c5d6480f901e20340084d499ed2186265bccb70a7a1be42e5867d02e2205c3a18f0314ee3c2c286934c99c71e0c11c4cc3916e436214ac29505e92b9e1c48fb0959f22cc37888a0958f44843974a8f870e4b2c6648d0e94b729043dc41cd92162822022c0451f8203dc6f88195039928ae3828703002128668ce92f0940f1afc44049ff8b4e1a344c849fda61a158a4a6ce1719661b14207888091d7009445d86cd07b623ac4ad8c87018a0c34384894c91d735fc4758b42936f18942658d94929b04048cb8d5b21411f5623380108d9b22043628ef28cd30c341ee83150faa4c7c9404573873a3212259c5690be10a6e0428470852f132c57b40d1852e0bec2e7884f0e760bec14b85cf109e1fa400989b7117612cc2058573129a4d7c06883d705361d0c334429b80ca0a6c3668d0e929b1fa414b8013136e22ec17d840b063e019403086cd1d6515ce2b982970b9e1fa44db88a5117a22ec17d840b01aa384c31a878708da3a4c3cc847107ae021405691ee91730e2c19847e9852e005400989b7114a22f401d85c5140a308c74f92b713fa3f722b9c29700260bec2058cc3014e296c18f451d86621e649ec429789660bec20582970a3a0cbc198935f13020f5a28ec85d136d0a5e14b8d0f136e102c28e8cb30fd20374615818d10be1d8c2fd451d8a3a0a5c68789b711720bec20589ff140e15cc03387f101ba09cc18f4573936e15a492b857310ba2532503c85b136d27fe4db82971a1e0bec20591cd07ae066442e8331185640442b4892f90b6495a367c5f10bea15a4367451d852e343c4db88a5117a0bec205806500c20a6c61591cd07ae24bc1c5814b0b8a11c473b884e852f26dc45284b305f6102c50291b10a3a332414b885d065d14764ff817b0a3927fe070851c936f102c44089ff136e0174502c6b5007527fe205887f110215ac23b82fb002627fc7798067225a029c8bc49ff80c205ec18f49b7881621fc440856b08ee0bec8d8829b1992019c4f7817b03b60c7a259c2fb08160e8c89f832f0662015c06b80cd125e) (ReplayFast.packedGroup 6 0xe9c87985cf04da154c14482610dde0d1a130c1bf232221344248011046607a416282610c12322c2b18491234d0a2610c93a1208109b631d80cb119206fc43183a706b643cc2e185cb0b9e17348c8884d10921de41f686090dde0044927826d10320a221f6c5c30b9e03fc2e59191109a185c1a3876b0022447c1368289a7a22c743ae828916ca2efc71c8b36837f020c0df86f30ac50a265d58b8d16062ce45b386251a6909b6136844b038f0f648c483d081971e1c3bf81c70dde1bcc008860b0c12173c2e6919110921de492780cb10323aac41141c78b9e18ec0e383470bfa170c8c881cf0b961dfc3bc8787242e0eb4787886311760fb43b5860d1046467c1398c3305121cdc3ae869325123d6c5078a15135a341c4ab88f1010e25941fa8ac714e22bb43cd8b12958f172c2e192171e1e1d74349862d17be0b7c91f87bd1eda2ca2411c63b075a218c45d8c19163a18b45e68b7918a62cda1f6c7870bfa170c3bc93e90efe173c1a385cb2322212430b80ff12da02040ce83ed0eea07848cf8f4087db3c3c90b87f910461484619828907da1cde6c18bd287db3c3c3ae83ed0d263d6c5ef885516190d1e0419096838f18ec2fe85c32322212411a87870efe1de40e392af2152141465b8dc5068e1fe445d8c19163a2cdc5e6873716e22bd45b780091f9d1cde1f98d272196283c8948bc0838f1dfc8c882350c76213475583510c1a03f442e8dc5038e1cdc2c58ac6a55f1dfc8c882350c76213464092af10ba0d5430680fd1b8a0b2c00852af838e4aae0c98562a53b25dc83f43ed96720fb45858de91669306e2a786951836246a787d29d15ea3c3c577529da53a0ddc1b98b10a53b2cac1be8b0a838f158c71f81c685132dc457a8b6f0c4a0a22946d0711f3e2bb21a3c617068e218a63dcb7515fa2d841ee80c518f635fa710ce21236949de5e98b7f160e2eec7fd8b9085132dc457a8b2b05122dca88fd191244a467a618c81b103a00422fec5fd20f2445c88f8787115e22b445290d90b86172c3bc8c30a23f173c2e688490c121c14449924e9863262c72f88a31d9a1fe458e8c19173621a49d88a0f142226b47378bb51baa350a2fed1910bfa225480087871861400648b85051b8930c62fe885b115e172c2e188a51cbe225c45690d90b9e46443bc898b200230c423190978a0a03fc30b5001a42e4a245078a13135a255c4e6932b209a40dc94e8ff9251a1d7469a92768bfb43648c88cf1122e1e1c1d688630bfa43643c383ad10c618ec6b390a71136425c3fc8bb50b961e1c2e18779242e1c245cd936d2002447c7bdc2791ef649c288fc709131630644ff50d9916243623b8d11f174505d63bf88bb191622040ba87710e6545668ac8b82a547346c7fd529da6d24d8c5955297914a429a946cb5f16ba2bcc89b8b28a4fb4dbc5b64dbd8efe191c6de8862a4f32bcc3158b60a4ef2bfc5768af51eea2bba4dbc9b715d949c643f8e9713f9499e32a8d30a4c726842dc4f039e062e527b0c6110c2a3d840cf9261a03e17da91fcb27161a2d1c57880091689485e5a48ba7170a2c5c5988afb18e62e5290acb2f16e22e5c58a8b5d15f2337e7ba8cdf20e5483e0fc8018a4132bd4595800916e144565b9843316bd02de05b807aa1df22740d0889a87033a7c1c08b989a332c445858b0f15da4d6458a4d1790aa4fa22bec8b10af918b63ce8c89178e18b430b86150dde1bcc424884d232217342e780110466493c1658359243518b63ce8b89191218b45e288bb10c62f1c5e0876f0a0a1d9c68b900b1a32299c35f8efd0be2401617990e29a332bfc5bb837d243633847048b3516c641fc4bc89570cd1345e42685cf0b8618242b18e3f038e038487783ad22f24012644c8af1a2d18b657f8b7706fa2f0416f8cd9174e2f1c5df862d17321a4c6449115085610e45a683011d560d648c88d18a22b1a4c57f837d05be2f7c59a885f219f0f6c88a91b499132ddc5b190cf19120f8c88a462d96ee0df402082df15aa29442e18c43201618542c9876f00220aac90487bb0f8a1f0c0148b63219e0f8c23d89791a0e255c42a921b1f5a314449b862d166948265bb837d00820b7c90d8c51166a432c5fd87fb141e284450a8d071cde23c41248839224e46940fa85a3087a4eda71fc56300c605dc71f51eb9ace2c7286cd0d919e247ac83c51ef913e47ae22c8010a147071446584a0998b0be41a98cc5032232627b3c56b22823d9a15ac2eb05690a5e14b8af891df23bc7fd436783660d9c85151cf918622128e6c7f913e934264408d0910fd430e20e90c2a39700945df51c99e461b348a08c6aa37b01745d388a5104a00f463f8bb2a35346f484751239a0e391473781809f4334a48c84c2d985a2dba4fec87d1f4221fa3f5d1911c111bee17e82ff00f507560ea89a080bf1bec20d841d1966017a37dc8a90fd511de06b847680bf322c02f447787120cc2003c4770fae3c8c62b800702fa1bea3f5c87f11021fac64546f78dea1bda01ec785224618ec378803d214e33c44fe88af1dda18ec378846710c646a41a38c3f0c2d471e769832e92830df416f83e30866250468950eb82e60bd624d84a1057a0bd2847c73d0fae315c43e817d00ce0a8c875908ea37b1f7443e8c370ace00b2851d0a31ff51bde37b8010a0c7418c4e44309861201ea682c8c51192))) (q (q (ReplayFast.packedGroup 6 0x64c51740b3909a17442e989ef040a01ea056c07d0d5e1e1404480ac80fb1dfc044805d007601f407088bb0caa1de44318d31075209e2056c0b301590386056808900fa1e14059c39700ba00ec2e589f90c861e1c07b8beb01ca012c51c876720ed02b602e8cd280fb02243bf80e104f61de4056805d002a01f466980150026017401d838b01661e1c05240b380ba32f46288f351a0502b63bc892f117609ec07085d30efe022402e803b26b6150c34190610cfa02cc0568a050f0a1be470886911b9610ac519935d17d348547928e4b1602132c5da8d1922564822502c08900ba00ec6198f41174649f45de454384f60174044803b01c2174c00a8a050a86163c2c6867f015a1862502c55f1d4924be3bc877f01120174070827b007609e43c385d310fa22041538d53228e3a4c669427b81c2174c3bf808900ba00ec13e8d51117a1e1c75488811a16291461b868304f6378c427892f250a1e149ae816f90aa05ba497c391201105be91f8b4c81c31de43bf80e1125e3aa4441816f1b9d24be070808900ba00ec13d892f00f617448b3492f8112038402e803b04f62fd22dfc5bf1e92020c6e6411387422fa2070c11311060f6c02e91b11aa2022401d87850f0e1de4070935b1e1e2cdc9f4936b24290386089887d10ba1dfc04487790f0e220c02e92c1083a14cc070807d18ca3b0a089c77f01121eec2af87850f0e1de43f88ea9054e220445d885d10b6432445e877f0112017401d935b1a2e4fa491f92151c963c9426585cb20f606144ec82d5139a184436b93308113022472e8113125d1fa60bc82a30656107a089c0891cba4a4442d9092811319c445d86b50112171402e8bcf0fd2193c2f89093022603640a581cb1e8203dc50247e98fd218d435a85c525d528161cb8e090256148c6cf467180ba281402b8d691102193c90286711a1935ce3bf8bc898f722ec4a64c0da2fe2c72563c1f90c3a458a4b2c61d22e521ee42a8b4516a221ec5aa48e797aa2f6c5c98bc70bfb187461d411981ea1bcc30b40b5835e46444268397158e3504025403d8f0e06bc02585fd11ce2b1c08c877f007a3c1401e81af0c8622ec431835b00962b1c05a8b43164e2c3416f8779169a07e45a7800f0d9a30cc1ed923c816b00f463d8965007a06bc32188bb10c60d6c2e180b516e22dbc7e78b790d9a0f6c6e1403d91761dfc01e40b592ca06bc32188bb10c60d6c0258ac70b9622ec3bc82df10aa2f1c0fc80b5247a30cc0078bce816b0f6c1ee888116da02d4645496591761dfc01e937c823306bc0258ac711ce17f432189650efe04649bf4965835e012c5638c0d161a259463dc855164930360d7804b158e1dfc6068c7b16862d54678c82319131de45a64c7b835e012c563877f181a215463d45538996154a63dc96517022f6c4118380988b1bc444d4c0d96a225945f7c85517a92b1e32185c30b9e0e5c76f49658efe190c08cc6f1115e31146448cf10232158a473c5fd16662c645ba88e7177625944c6c77f176d2596411828891cf06bc0258b1911ce0e5c599877916ea1dfc5db82df16960dc45d981f912ca2ed44c68bbd144722946b3498d887248f24b2cb7523220f6c1ee8b61252e2ed46498ec904e606648d6829b8536467a473cb3316ea06bc32185c30b9e1dfc51c88630ef22edc07b8bb31696208c5dd88a51fed208e5fe8ec5141d17f60d785c30b963fd44fc88c71192397c5dd8bb716662c643bc85f31766154e3de8bee835f170c06581af15fa2e5c5c38b330a5b1e1c58c800905131de45d941af835e0a221c0c779178d0a262fe85c30ef21e1c9f441afa322172c2e185fd0efe0e047fc8289019621340d7852d0ff22e6c2a986871cbe178e45e8dac8aa72e5478188491cee27244e387a91246198429387b10f761de43c38b991bde2c52296cf031ff214b473b89c518e2224442a842b168e0e4411a83508a5b1a1c72f88bd051736b45cd41afa322172c2e185fd0efe0e047fc82890196154c57d81af0d0e397c45e8dad175106be2e58b85175606bc3c38b16835f169c7e48c75138e1c6c0d787130dbe1b844d789931cde2b345468a4b1fc2131c145898d0a590a2e02988e70ffa0a2a2a9d1910b96170c2fe877f0702032c3c386890db61de413689b318ea25744e38e4913ae44d457b8d7316250e067fc81cf156a29d451a8b3915de2cc45978b2d167e169c34486db1f9a27244e389cb135a248c73785db0bba198425e84c7018602f400288d9133a363414587fb0a510a263bf80cb0bfa170c2e5884905122cac59c8aef16622ccc5978b2d167e169c31086890aa63fec3c889c91396448c58542898efe032c2fe85c30b960a243bc878722b23fe49f483810bc62dc457c8f03162a426c5ce45e38aa62bec0048b168aa71a2436d85e28513032c2fe85c30b962bf45cb8b8705122c64004877907010a2614480cb0b96170c3bf85fd172e2ef457e80c51c9601248c8884d10921e4473a85f30bbe26bc42a8c2116961d541ca822703d6288c0f442898196172c2e185fd172e2ef457e80c51c96464442688490bba31ec4d78c21051221543c88b4b070217cc5da82270eaa09cc60642898b86032c3bc828887db2d745798b5b161e00245b14347839a198a144cafd170e2c648ca8bb284db3fe47e485db04c30a5c57f40cb8efe032c31d88c910c6) (ReplayFast.packedGroup 6 0x169c4c88889210d216693c8b5a8fff2b7c64e807a8287050c03d45d380ba1de42e985cb20da33323d3c5c50a7e136c50c45d38fb6399c2e9807b0dce181a2e9c7db1cce174c7a981431229136626c87ff00ad136626c86e70f9e136436b87a71ea605143ec87bb10b21ffc01f8bd117722cec5cf92350d36284c4e689d7171e1a048fb8b7d1fe2412c58247ff9ea605143ed87fe90b31f5c70547ff8b8a4674341853f0f9b0c2469744d99ea6051426c8c9302fa172c33f44d99ea6051464783090fb61f5c61184d900f645040bd85d31a591e9e7a981450fb61f6488687ff19261e9c3e68685191e174c03d47cd9ea605143ec910d19260bec96b8ef70f9a00423ffc73d10b24b123e6c2fb1b3634ba26ccc231b3614f43428171029a019c26c807a86130c1c18447278ad6126c24c81770542019a391c74314ee296a369c2bd05391a464648ff48cab036435b85f48b57171c3638cc90fbe454c1348e4d0a81150e02582d58b860b54702453981b6403a279d0ab15ae36843d8441186ca1042251c343081a142c664887c868722043648ef285771074795407180de01c43ff41958c8607545a881950f0a037c02e8bab0ef21e1c0788bc1163e012c1a18bd3057622c44578b7b176e0d9434684a316ce458450789ad12ae350c7ba8b9d19422ce2251ce69167210460fc82b685770aec06f434381be229415d42d58746190c8ec8ca10e5a1c7203ec643075203c43bc8c8503aa01f4490895f1dea0b5429c8615138619ac16280a323161fb216ccd01062903c64b5876701e218520cac787032a0e8c3bc82d8856f0adc6c042d997821e1416c42bb9ace2f220cac7872322173c42688490f0a1de45e0819501ea183415d877503b2078416c8e6b066605e44fa8bc885b32e342e18b9d09962c7c2e58bab007a2ce43448964857749ec5e441958f0a170c32187870096218c2e781d516a228e4094812b01ae0aec0ca86170a0a1dac16c931511462fba16cd11f179106562e588490e4e06548a68d9122261c1a15dc5cf0ede39ac30b84950e4e453206fc03f17a22f5442a8b5101be07561cb80f703aa213413ecd3d232107561cb86431f822fac282827b0342075442592ce84f72b7c2a141d58c862fac2828fc103424b3c61f8303060a375a06fc03f17a2075406f8bd510aa2d4401f8bd10f0e09ec424873b04f909ee15d803f17a2037c5ce827b171a2c0c3128779007e2f445ea8ff310aa2d4417c838b01be2e7413d8b8d178233fc1ed841517a61c8c3e6841085772c0c13d8b8d17aa21545a8803f17a21e1c58f80410716037c5ce862516f60df415d8bb705b206cc0428081046e4eb45f280e903d6043448d877919ae0d0a15dcbd510aa2d4401f8bd10f0e2c7c17c838b057610ac06f8b9d04f62e3458186250e1218ec670877911762f045e98cff07b6128c69387430821128e13d8b8d09960df4020862515ba29645078a150f5224746838e4511e2440c2a785ab134d10465ea885516a20be406f8b9d236a3b0c5d542d997aa21545a8803f17a22c0c5bd827b171a0be415d80df173a18945db81b305b211bc07e8c51046a464469b807e868709ec5c68c4917810b665db8bd510aa2d4417c803f17a20e2c06f8b9d04f6015c0688bab17a61c8c36d87150ef243fa15dcbd510aa2d4401f8bd105760b641c582f9197a2b7c30086548577037c5ea885516a200fc5e881d50f0e33841c582f90ef22b7c5fb82ba85b300fc5e881d58ef200fc5e8827b1672037c5ce87871c91037e5ea803f17a2037c91d885516a2170c0ea818505a9037e5ea81d512d600fc5e8877917821e1c58f85c30c6a21545a8827b171a2b7452c86d701be020c042856f0b2e364428286ef0b1e1be46e2821b0c2a303c5db8bab00f603a41a78349069a2c0c31584a30972135c02084bb05b22ce45458c9901720374033827f0686042c1be8b7b248e283414e8d10868718ac48f891d132627242888e811f72104427942d983f20ddc7e28c9a81bf2f540ea803f17a2170c31a885516a20b642a1861501fa2f5442a8b510b86075401f8bd10f0e1de416c8543181e2c0c31a861517822c7c008823722362ce40fc80df06ee12ec3aa89db12ba0c54348830106862d9c7678863117a4c82348cbd503aa170c32ac96b109d150e16a860f1d550b664b585c30342004416581851bad075601f8bd10ef22f043c38b1f0b8618d442a8b5104f62e3456e8a9d14b203ec1828c430c2a164c3b78fd31ada0d5459c842b037206841ad839703f23f145bd8011160624f44bb845b008209243698b6705b241cc9908f75176e25644a986e7184223cc5d587551bc216e41db84c903a90bfe1f98d8119f62a0a13dc03f0f0a2f42059c689099635f2056c0db22f50226819875680fb172c32180f519f100ee044807d146e02b43bc803b083602cc10583a113360cdc17f925e8167022403e8a370ef200ec20d80b3015a1aec13e827b0a86184c308896d029d150e20d886110b6444213ec38b05f2061415d884f0ed23f4a13dc08900fa28dc3bc803b083602cc056805d0dfa1be40088cd3071608dc7e982f9030a0aea01dc78704f601f435780ad00ba1dfc044803b26b61e145e7921517d24f8a13dc0ad00fa1ae43578a370112017413e8d51117a2914150878701c20e441ce878502de2f3a070c4a10932)) (q (ReplayFast.packedGroup 6 0x34da4c1c4e916ba05a40ba802716b21dfc5b3878723722c3c3bc8b6b10462d8a0bac169168205d4457905090cf3ce403d417589d22d740b4877f0d0e1e143c381750a861c3e3238e850b86452c2b48c110d1f15842c3417589d22d740b486470f0e2c3c431835b0ef22d8c3c2877f16ce1a1c594851f2292452c05c84bb063205d44ac8c211d4e2d943de868b804a2daa0b4c16906271dfc5b3416996c213a45ae86870e1e2db40b483130d3e1a2c5b58b5f0b8a00ec3a1868f16821c8429f91fa8d1f1c3c828416989d22d7434381550d421a3c0b1816902ce2dac5af85c5040600ec5ac87430a1a213c76a80d50df62d046198b2906ba3fbc23e470f96c213a45ae868700ba2d7c3468b6b114a21f478b88808ab31e1c587431386262d642ac8b6b117a1a1c6d68b648ab31e142748b5d16c21a345af85c50d0e3a0c8a5877925310c4e18983fd8f0a2d6a189c5590e1e13a469d8b610a0e2bcc42c87870b4e141c51e8abd14fa2c3c9d78ca900821ff418989d1132e34d42898d2d13063ba2189c37d00820b7c0d98901128a23c40878d1314e6482c189886707f91c3e2748b5d16c2169c34389eb13e227cc72289cd11e21c3c2ac8af303661c6436b914b247612ec277850e8e1f141c23a8b61110e13a45ae88590e1e1e1c587804b03aa0b5416f8b4118664e8c2404d3b96c21e1c34c8d378ef22d8a34ccb0f0dbe426c579855990aa07545a044e9947a2af453e85d50ab21c2434486990d3a1a6c9368b5f0efe01741018b6716da2d643c28b5b0c3a169c3bc8b6309d2276466b89cd13d234d469687fb0f0e4eba69ac6e1271134b62d38c4b272220e43fe89031ca915662ac8b610c761a1c68c8b6b0d262d7c2e586e70c22140c3b386fb1d85346645d8f2316c9345e37d884e9a23091c288821b1a7515663c2877916c61dfc5b3878716522d84343863b007a05d44648d1116d61a4c5af86e7096a1cbc71f85bb0ab2389a688c5d513f20fb20bac63b161e2ca45ac882316d622ec5b286cd1d2e46c415381750a19343639f807a9a170d0c7018f229a0b07ac6d14cff917636f2600c8bd19fd26ae06a884e8b7f141430842dd8c3a132c3e082dd135627a46d944e989d200fc6828b6889d31a1c5af8b6516d617544128f4f1a161eec76a84e90b7e22ec6004d0b96b6361c5b14d0596b62d8c26587550f0e147a2dfd2c12576018c29b85be9a071bec19a4d018f8207dc7fe4cff9e962d9267dd1fd0412054267ccdf310d133a637091fe99a7132c4d54c8f83c21eca022c3930c82011260dc7530ea207cc261416185be36640b08c27120639546544bf78e8a1d1c9264909849624249524bef833e49ea2c3c5bb0b0e1bbc72c4bdf8c7a3f02573c8a511391da63b4823515bf05444274105820a17724a4cbbb0b4e2f4a335c5d51291030e0618c1a8073017401c466988ea19a22e8c5d10cd52a6e8c88d48939f0dc45ef491786ba3e42399c30317ed1c8e37d93468cab17345f74617902a1c8a305c5c51ec918061818d4088e7051c23945aba322464a182c5c50ca90bf618285aa82270bf4089447785f211da2e4d3cb0075171e180914e89bf0be45734467902a37da182d3391b29080e74e803a82a3171c10140d58606054203dc0d500f505060a0807a828f051c03d40fb81f601ea067c0cf00f50336066807a829b053403d40a9815201ea055c0ab00f5080e2e4807a814f029c03d4151860a01ea058c0b100f5026e04d807a802b00540a840138026054207fc01301fd042617c810904061c14381825309bd080e17c81090406119c26fc35315be137c70f446788ce094a101c109040603ec9ea8e1e8b9f2f4c5918b7f1a262e4227ccb170d262c5213ed01516e5080e041810924d5071e27c86410c2d0426426827d007e18048c885c301ee01e4669860d0c1603f407485cd0b9e21344248b05173e2cec0e380c516d20424076861f20062df41b983dd062e254c479873308560d3c48b83b70b5e09640f48203008e1d8429247339146323c5e54109818a01745d6810916fa273c22a8bd7193a44641bb8b20838f017419c845f1536071a084c373018a01745d683dd1a6a0c5c5eb895b190e334489b85dd02122ee434381a511521cca669c78f016932865818af515da3e7c5794c9b8c2e18543828703223d323e40e881b1cc1308e344937092cb25945844c0f832a2c0a4b2caf715fa25947e84bf59ff2392c5cb4bef9ede18425f4ca2b271a003222cc8b119d2226c44f881b08b2003252dc2df14b52a0e0d2848294b73ac46d94a579162317a51ccdb51baa2dba51bcb1921962dd233bc67716e128be216904894333ca457a8b1106d62d0a502cbd3176e2d9c5818b7b24a241245d549ef94ae2d6a4d3cba1172a2d7457c8b7120922e5a4cdcf1d1e6601ea4b5cb190db62c5a4b2cafd0db62bea3d3cd0516111b4e25086d3093513663bc84d90e7a414c34045d3a2ee2ef226cc7790e7a174c2e287db09b21e9c340892fa0ee41b403d45d38fae13643ed87d90f7600fc2e9877917ae2da459d8b9f160a0fa40628d6506ee40c4590491f849648d4597491596da2e8c5848b25167e0ddc6f545d3807e01742e9891f122a2ef45dc892190aa07545a5491f8f0a01748258ccc922b00fc02e87d70f9e13643dd877917ae2f445ec8b6916762e7c5c7869b0c3a) (ReplayFast.packedGroup 6 0x2d3c6ea87f916bd2d865b784cb1ffa34142f04b5f8e860a6e734919104e60a6c69449db8d2647ca2e4c0b30c76047c69888bb0d220654457878703aa1724347cbdb17022f1c5ab8d331649172608f81d50c7634c43488fbf03aa22ec059819510aa2d345a28b55168e2d643de84cb1e11047e348863b0e1200f43bc8b5f117646e4431918506b603c408f868f0b924f040598fbf07ba21545868b4d168e370c5a245c9917618ec70b85c9273a003c77a85030c223e045b0468f8c7622ec431835b230a1c2401e8691115e2e045e38b93167e2c940fc8ba30d1e3ff44ed895d1b923dd41ed8b6d0d9a370470b939d1dea2204281856b0c222d8625c86ef0a891a3e4578b810f7638bc72d80b2823f22ec31d8a670d7e047c39c868f22952d7e3488787115e1de40ea819525362d7c42a8b6096c705b40cb4b61969a0dd45a14b5f915e1de40ea929b032a2e045e38b3f16bb208c5924b5b8e863bd248fc17907a91cbe0338fd90e5e15842f848af8f0a2d6c31d88af1016208440f891f0dee004404192aa91330b2c44c4b5b915e31125acc7bd24312ca690285fb023e320a234c38d08d2094c4108774961f0df47da4af3994e4b22575c69319752b4e00391a8946b4d44577836b164d1e6e349879a923f22bc77643b5966a2ce43de83b5146a295448f8855015d28d659a8a0f135a28d430d803f167618d431f863b165e2cb48e98b32946b28d452ac03f167528d69e08a1511e20ed459c8b0b03aa2bbc51a90f324a62cac7878ea0946b284c4e68a111cde283c3d48b3516722c2c3de8ab514ea28d45998785165a1d4c6da81f70ffa1fec4448fb6923f2cd43de80b325fe3c4c3438a7d16661a3448f8b310f0a295253ec63b21e529ae44380de90631d0c1808e090052054455982731b7e42a400888311d5528f636b923a944f335c653875110d225ce25d8f8482532e245898b6f18a62cb2058c0b1015604a2497c6f315d524362b391e690b30e248a14769915a3a2c8ab8be88eb3028c9a4471d834a1c5a324cfd90c911a660048b1c8d171bdc44d46079b8a03ec1a787450ee917a637786f30021152e2a589728b7f3c9c46289728ab31bf437c80108a971dfc793451f8d7a3a0a24dc50301a910de228845300210bbe17c928a8387232c923849b0932070c1778066832f10dc0cb8012886f49cc0cb8014886b2e6c8f88ba8882318c42df43ed8ace139a0bac8bf235d05a636b860682c318f45f540b38f0a1de45ad877f16ce2d8c0ba8b5d099602cc5a081610c761e1c0b491f316d622ec67083ec82c31e1c5ad877916c62d840b08b0e87fb22ec61a43ed81662d040ba8b2903aa0fb20b0c77f16ce02cc5a0817516ba05a426585a70c3a176c4d789931fc2075457940b38f0a2d6c3bf841116c21de45b1817516ba05845b6805d16be02cc6f9843516d505861fe8b590f0a2d6c0ba8b5d0efe2d9c3bc8b6302d210445b082dd0f0e2c3c51e8abd14fa1a6421b843906ca25e44f5917f0ffa058221bc4110f0a05d45ae8b5b0ef22d8c2658b610c3a05a47eb44118efe2d9c3c38b0f07fa2d6416f836502ea2d743c28b5b0ef22d8c26583390eb230cc5b2841116d622ec36683db08f625e43d487550ea2147c3dd8c6a88231dfc5b3817516ba1e145ad877916c6132c0b491f287fb0ff43c28b5b02ea2d7420886251fea2bca208c17516ba1e145ad877916c6132c3bf8b6702d2176c5b2841116c230ec34544118ef21dfc5b3878502ea2d744d789ad141e264c5ad8b6309961e1c58781690b4e3f845798cf913f22daa1fec17516ba1e145ad877916c6132c3bf8b6702d222f48f98b6a82eb1de43c3817486271d0c497417582ea147c5878411086e28544e8854b19fe1dfc5b3831316b21044579816916c23fec1fe454b86262d640ba8b2902d22b4c5b54437928a1044579831316b21dfc5b38d1307f90c4e600877906261e1c5b18b0f02ea2ca45b587bd02d20b8c434441183aa2d04208809920a110463c38b0f02ea2ca45a0816916b210dc2088b6a886f3cf45b68435914a359c5b24411882234da0bac17507431e1c10fc7850a8505d60ba85e90d7e34620bac5e90efe15641ce83a106b605d45b58779161e2d645b382df0e122bcc5a08169147a2af453e8b631be64c4c5078a11142a1ea46838e6f11e24ccc65491270aee10dc21a92130a9629ac47c804117e6087c6ef454b82d2152c8f944358aee2d645a08abd14fa10e421a896e886f10dc0d384808bd315641ce8b5907420d6c0ba8b4106262bcc5b081b3161e05a416f878516b621640208ffb1392274448e8d0711e204344868dde8ab332942ac87850bd22d845ad877f16ce2bcc0b4871d114a22c45b58b5905be23bc3bc8df28e3b05d49ab45e982ea2d0478c905082eb05d438e85e909d11c760ba82138716194417c833105461e143c387790426005c51384e681e70e2c3c282f90f0e193c7ca80db0a72451402581290546316438e80f300ce12540e588bb19cd05d631a838b19c2452c0ba84e90bed179e1be8dde89d30be40c2884f0e8a01ea0bac2f902a2179c3b483310ca23a6443c820521a505a62748b5d02ea05a45b28d2d85f237420b4c787161e05a46964d35a04e03546f249839d360d620b4cb29130613a45ae8cff02d134b62748b5d02d205d40138b6b0efe2ca45ac8b671046)))) (q (q (ReplayFast.packedGroup 6 0x10d61d48bbf17522c745c5804b179e10d45da8f451f4e21a436d8a0f142626b44ab89cd1d0e03ac38b8b9b0c3606940ea82d5025a2d3c59b80b906be307a21acbc9177e2c745c590f7205e2e6c59b86930aa50a5e5e48bbf17522e2c3fc8435166e0ddc71c80b30afa2f3c2538bb509a2154c14b44d18d260a5a21acbc917522e2c21a8bcf094e3fcc5da44a78d1a21a436d8fa5142510d64578f631e8a2ed44348a0f135a3a1c31a8b9a8673191c74242918ef21e141488bbf18322f3419c81ff08690ce650787a90ea22e2c265829783fe2e6a148c77918321e1c3c28bc9179a2efc5c58b1d17522de45da8a5b047d02b61d1864f18b202b20fac1f507162ce20adc4e91d25003e45d800e827318ec2e68e350c2a1bcc99e4003933223bc45c86350c76190c31f861b0006295409c82970ef22bfa09cc0df0c3618d431f86430c7622e4477800314aa04e43bc84468273169c36d80eb1392271c4d68e45194e248c4368869047e0a443e183db0046198c330815b094e04e456484d08273169c89b919b01721c3c55a8b0b00a601044ce85130af214a2001c8650d962e347598b9317062bdc00181391392271c4d68ca7226e466c4368b2d017220ba09cc3390e2a04e40d98fa882731c540d98b6f0e26166c25d8139135a44dc8cd8b2d01720be4387833307b6491c0f591b51412242c33085270ada1eec09c87a90ea6154209cc9b9141e08fc2a8400394aa2a145c68eb314862b145c98b8315ee176c4d48c75135a31c448589c7141e3a8c33186610e2633a443688690daa15c441382911b1a22444928d71088214a4001813894ab295457c834b162a418c6ac4a558bb626bc63a8993138e259452a8b2520ea2f5252ac6db1f9a037a4ccc63b0c7e2e1443286350ef243022a8c6db0cc203ac7e68551094e15c44cc48ef8c762edc47787bd0ef23572477c63b0c6a22e4321863f10d2283c4d688df8ef2413245cc6350c7639ec432863b0c6a36c42e988b90b9618d4428c8510626140c53d48b990aa4a9a44dc7431d861bec29f850310a234aa417c3db0e1d1e3e40187b28da71054369832e8bdf017406f4241a0b2362a0facc0f01662dec06f88af176e3fc45ce81b307e60c344328add14b206541ad8bab140a31a43469049072a283c5098a1500b64e642178b1f1eb6170c31a8e45139a23c40fa80b9018229cc3c785f704822e3425d862b02d6144485285a12215083e2f7820f197e17dc19884db0df517be19985ef066d20ae4178839050e0abc46f4001819200049a947419fc21ce628984bb09de3c7c20c85f68e6f478402b472d86123792387c2f911711b063fc882b1f061dd22f7c84b21ce1bea2b1ccc90836158a2dfc7411a19158e3648cc91966083c2b1833510961bec2d5c4db0ec9158e664820f0d9232cc2f78765266a34322a6c89b113a1184515451f94aa12461d68b2716564e8c585937d15de2cac3c28b2d00820174457877f16622ccc59c81b30c560b7c2488635165e1a2481b89c913a2247468388f1021a377c19d922889231dfc59c88af16660174598877910c62cd44528b3d0f7a1a3447742bf9756303c89b8b3883ff170c08f863b0d2207fc15f871f0d7a1b04621923b21f243842fb42bf8f0e452c15f84ab2292047c34884e700c601d492685c3201649d40ff88bb115e02a46d090ab119212441798b3e892322ec2488b3d076a02cc0148b368923232478785c32016452c2559149017222ec45784910ece153428f929a8a9b170c31d8ef48a3f02cc5b288f48923232445d8e9b06b210ac22d8c3f05861cdc05987b50b7e23d215fc11f0d2245248a581ff117623242e1863b115e38d430a84190dde1bcc03181790022407c8f382be85e72f6c5c08bc716ba2f5215fc78720b202e4787905b058a20645f883d5179a306438780b283ff170c08f863b03fe38d430a86f3057e1cb480f851e857f170c0ff8e350de61bbc008863b10c61a4408f88af14fa0e5417986870d7a3f6436086bf083217dc25d84e723ce005c82d82c5042a1fe440c82bf179a30643f682a907b6037c8f98cf31d69106691c80750b550bce08f863b2296452477e873905e6161a0ffc63b10c60d6c34885c3023e22bc24880b9083229f41ca892f1dfa1414281876f0ac6004406a860f06b210ac22d80b303fe40148a541ff8d0e1afc39b81ff1eb61ef438744918b8618ec87244198c76218c1ad86910b86047c45780b916c212ec255841921c6368403182f30ac21e1c3b38c110922221477a80b325362d7c5b2854d16492d9653588551ca115365ed8bc716ae2cfc2a68bd496c318ec34885c3023e3c7c3b3850300ea02a44274b5fa5361c3e47a83b5167d1a462e1811f0c761a443878ce10d7a1cb4316c7670c591cb62e1863b1c6a185437986e5a03e4cf427385f68d2318ec2e1811f0d2238d430a86ef0de61c7c0089149203e0e2c17c8237252a2fdc44c87748d1f1a3c5ea46918ece170c316c5031a2d172637d8767109d07fe3168b1a823f18ec08f8d31074617242e191d91276036c396871f0d7a1b940ff45c98ef2047c31d8d3111761a4445785c902322f345b08bce8233075431d88af16be206440b876b023200425b0c1d5023e1e1c2e483a30d22065490d8ef900ae2d84349905e96c31ef417d88af10d2283c50887a9135a39bc5b08855161a) (q (ReplayFast.packedGroup 6 0x15c44d80b30ef22cfc1ee8dc3178d042e3bc877f17aa02245de809d13f22e4c5e385d5088e2c9430e91730c4502765c98089177a2c94584862b02162e8c04e818b0efe080c45e8bd5179e1dc456985a7178e111c7438c771fc1062e3bf810b0112174c5d18bbd0ef2239a08cc3e9273102760858089164a1dfc5848b8106fa2ef40d98ba3172601043158ae914c62aa45ea85a70ef22f1c223909b1fc2263c4cb8e4519ae31d4480894511e227ac680854f0426043c0c58ddf1a2648a4890809d056607bc2c088e082172c945c98b09008202245de862b0c6a170c08581190c2a48ec07486d7084a2e040d98213123a27243bf8bbd1a422f52212d23b0dae170c31a861501fa02245de8b930c56317c71d88bd17aa2f3c5ed85a724f61de43a18dc520b62f1c07d92b50f7a3d7485a421383660df408641198216170c28180d5183a2f3a085c7790b8618d4109810b247618540cf901f199d042e1098b25178e2c245ab836b172601040448bbd0c5613bc212810b22961b1c3598bdb176204642d38e53047d042e27785c30c6a2ef45c98b090c5612ec2b385111d06265c4c980b91202272c08580e90c261b5c3bf8fcd17a9109627785c30c6a2ef45c98b090c561a1c8a58e83097642ac25580b90a22265c480810f03662e045e787431dea451c2f18f5c84270bcc109868721c2452a179c5c30c6a48ec30a819f0dc9084e5928b0916ae0dac2e18635172601040448bbd0c5613bc3bf8bd50b4e144c4cb89931202272c28184e70bee02e408580e90c261b5c7e64089811204663bf8bd481f3136c3e64089870220945e7878517262c940448bdb1176003c01291c901662e0459f81f91eea256465c8d13023e2c22044c7bd0e9a03e404488250f0a047c3c28447174602cc5e78b93164a2c2448a80410c4a3fcc5c082df243231341be8a0f0ff2341c72287431a21022607c80b30f0a209459287bd10ca1d345e7856d097642ac08c8b8105e61a3c1f18c4d167e0e2c17c80890ff207ac109832f01ba339c212829923061ed22b6d3490c8e03e40598785104a2e4c59287bd10ca1d345e7811917020bcc3479219189a2cfc1c582f919c2283c50887f91a0e39bc3a180f30f4e32a4584914b03d60df40208fd90d7a0cbc8c186c11e42154614c87b48233191c07c80b3164a3a1487990f7167e4d4471c40f98f0a1d344128b9303fe18ec3de8bcf1746015c5d8869310d230ec507862501f22c24742811883330664009449985f6266c13989f51925123e3d987b70b2215020e4c3d108ba116c00840f9967e1de407c4193917a0e7420a84990942064c24781c8886b189421a44e986fa01040d9862b0b4e33444ca89cd021e3f847fd80b91b51134603d83308993284c4e68b7917162ed47fd8b00890f31d44d689c7141e21a493b44698b8618d4741890d0bed10d606291808633316c6ef42db87163d020d3c43d034e121a148c2db0f8a36ca082c291020a10d45bc83190c6a3a3c7a04435863204143bc8bbf0f0a1e1c42a8889169e07fc0ea93a48653191c45d88630d7e17ac5038b291b790c6618c8b9a864f335c63a8d390ea90c6608288870ef22efc3c28787052200ec42a80df11122ea458e8b8b169e07545808009091a2cdc5da827f8716380213cc6891a8504163c28b8b05221fe45e78ce51456436c5bc82910ff22f3c5738ce51456436c452854d086a43bc13c831908d2212c55b91910ef200ec3c38e050f0a1b5c457827f020a02e454588611ec22f247028845176631fc5cc427f97562c5c5d28ba721362bea082c2910ff22f3c5738ce51456436c452854d086a43bc13c831908d21d144258779156e1e1c7028a190f0a1b5c457827f18ca01ec5fa8105114a38144578bb5064e2e644fd8b14864f229470288af108a46f213fc2910ff22f3c5738ce51456436c452854d086a43bc13c831908d2212c55b91910ef21e1c7028a1921861e1421586d7115e218413f8f6122f22fd418f83db064e041467982df1052460458a4105981e2c7c5db8b9d008206cc3448104864f2fd423d93a912f90c6628186090b9109fe4308329064e0c8480f8ae3109e1d9c30a427985221fe45e78ae719ca28ac16390db114a153438187850f0e012c3bc843521de22bc13c84e90aa2170c31a86c710c60d6c1d680f10eea1bfc281860f0bee134405c81cf169e2cdc14888a504f21544664827f01661fe4573842b115e00ec5da8b7907ba0c647cf847b162e20a42644319816625e44ab8319177d13262b6831912b2254c6108e6f197223cc73e907b010e12fc264857914e2498c58845799f3a2de22b6cb1b16ee33cc1ee8db3127e29fa18cc31706320f740fc8b108aa32294457803b1ef513a6457819527c60eb46528b9c89a3193c7278125819e049221ac7f9179e0a444528ce5260628aa14bc2f9198a1b4c2298c9885231de41488bbf18321fb43c28787179a0a5c5da8759173610d408f8b00886b015c0598b8b09962c7402086250c76172c3738e3509de14444c78cd715e63a1483d429785221de45df8bcd0f0e1e145c587ed0146306438482970d0e452c73d4297979201745e788691426273414b8b0111123f3214bcbc9063a2e6c4348a0f0f522c745f38def166d0a463bc8c190f0e1e141488bc9179a2efc5c58b1d052e2c0421a88af01323d145da85fd1735) (ReplayFast.packedGroup 6 0x28c436868704961eec01f8ccd175a2f2c2e58ed506250ac665383e900de028c43686870dca243c66d83a7007e29745ec8bad173e236c1f58bb9126a325c2e586e722d219fc582812f05624efa1d3cca707d201bc436865b007e3532051c03f01450ac61f483b923320ac481a40a389f2329c1f483a700de0eec436824b0aaa297402e8bad0d2e1b945e883f911f22df40518431154210bc5f9856f0f7a2f0c5e5873d0f762554603846689f301bc1dd8ca7074e092c5e887bd178642fc3be8b208147329c1d3806f077601741258bd10f7a2f0c5e5873d16fa1eec051890f254a348c12c812f0f661edc40d881d180e00444aa837317ba48bc58243bb80de00fc05188b70de22f2c73683ba888722dc40a81fc877722dc6bd924500210e9e037803f1796028c147c8b3100a311212fcb990d262e9a0fec89d08ae1a2a064c03f1759028e02e806f194e0fa4436803f1ee101be0ae8779194e092c2a580a3115e243c06483e910da1a1c0fe806f0f7a2ecc6768ba683fb22b43ca8805113a10ac95282590eb6452a0aec779004e329c5e3808904961ef43cb8bd48193028c0138ca707d203245d891b5174503260518ca710ca22bc0ae40a3804e1b4a037cbb719da2eaa013c779014601bc27c88c903fa009c3238cdb061a218c1d388551c45028e03784f9119207f43238d1c80df07f40648cdb07d2174c0378b75118e028c5d9828f062a097c1bb835f15fa3e545a5428f83f2097e3cb8b1881471e2c2e9406f8ba61e2c65383e910da1a1c12585550f763b9c63485d3104a07f43728cdb00de2e9c52887cb051e0c6c05c80a322a101be653824b07d221b42aa8ee718d2174c0fe86e5223a01bc52588ff11ca252c48983bb03f2097a1ddc5d5121e336c1f48315063600041bb825f8f2e2c5a037cca70496152c1f4886d0d0e1eec2e981fd19b61714037831b0172028c2fc406f994e092c3dd83e910da1a1c76a81fd0b8a44742aa8ee718d21b94487802103f207cc47f88e51296249c1dd88550bde41b404d813b00de110c12f92a48bdf1e5c58645d3994e0fa42e98fc7176e31a42f78baa8ba7329c1f4886d0d0e092c3dd81fd051231a43bc8ba71a4e171476a8313243507f665381fd0dfe174c46d82888ba70fa466d86ff194e3f1c2e946ff994e1bfc3d341fd83fa1dc43d3c77917311dc60fe8ca70dff3f1c375c77f173907f665381fd1f8e336c1f485d38efe1e1c607908b163d07f60fe8cdb0ef2329c1f4877f0f0e2c6c845824b15fe45a45b244f98192329c7e78fc70efe2dea0fecca703fa0fa43bc84f91f8e1dfc53544f9994e46d45cc41fd994e1de43bf8ba71f8e2eaa0aece5f1c6503264878ca717f610cc3dd92a504b203240ae874d0a96074e3a1878e82bb03244128ca71b02243c2198d2302ba2fec2aa82850dca336c0e98c610f95074e064837103a61e5c06441d38f162c6a064cca71b02243c2198d2302ba2fec2aa92a5050a11d43728cdb07d20c342e9801f013e23fc47d8d8d1266252c48889250dd61d645fe81d3062a0dc41b980c911b61e1c27c8e1d25723c3a0e9c1d30dfe07f23accb9d1afe303a37fcd8102ba10cc5358f9f206a25d403787fd18e204ec32e8d748dd7329c5fd8d810aaa243c2198d2302ba0a1437283e919b64a942e980b90dfd174e18b831b06e20dcc01081d3181e23fc5fe85d28dcb336c65383e90dd62b2401f8ae10dca2b046c087590d0e2b745fe8ad51d0602e418b83710f222ac23acc6e5158200fc5708cdb0eb21e5c55847599eea1e2c56a46e58dca02e43758ac9007e2b8465383e910da1bfe3438e828dcb1bac564803f15c2336c65383e9062e1dfc56e86ff15720d7c37246ff87d2009c5688c69049621b456687bb0f7a1a1c56c85c515aa1cf476a89aa8dd7329c7198cdb0d362b4401f8ae10dd602e40628aad0dfe1de456a46ff99b61e1c5588a971eea0d6c56092a91dc51bae036806b00d20144026804f07d20c6c3bc93b703f21b963c38ab08db3230c7a540a185d6232c0e290a3093e450405046d5a322404a369c05d0d1d1b2e01f86c197b21a3e3c380888c7f00a4008462f9b2a379c7ee86828c47167c36c87128c1321346d291908bfb0be450145eb99f6158c4f045e38dba308a2e9c93303f91726976887c827f36540be8179027e14fc05b458181ee0d6475582370b0200422c8d295250e0d4a2c0c63d232224ba2bcc7430c7622ec431884f13560d042818f008adb033c2fb4567802e1d2c24741dd8e7a4e5437586350b8a213c0ee80a9014617da2a7c7c723d218ba223d0c31a111096184884e81131e1404443818f7a07e44ec87528217250c078c5c309d1027606d820e811302740ea804b013a042c5d180f117b62c944fc8b810efe2f5416f8bcf05aa2cfc5ab835f01120e040fc818b01660ace6198fe483171d0c4fc85c30c86128c77a906b0a0648ec651819f10ba393c770812d0052036428640f1809602740858ba305aa2cfc5928b5706be170c3218b9301122ef4432818b17021dfc3bc80f117aa2f3c5e387bd1c7202cc03e8ef51762140c4ff923b19461fe40cf8ad721b9062e025809d02162e8c16a8b3f16ae2c941f98779178e07e417f897325b1042e3bc85d50112042c2e98bbd0efe239a085c5d5013a2e4c0448bbd164a27e45e78b8103aa2d5c1b2810b0ee2))) (q (q (ReplayFast.packedGroup 6 0x1fe4082914b0e8613ca1d3c779152a2a943de882506322a4423a82df11a601745468ed1142239bc6d9878515090c663bc8a95006600bc01a88c51176232454e8aa515021e1c538882314ea1e14348811f150a2a24536862509960df418c851087072154554437f90aa29e21bcc6ef17bd0db61c9860086d700fc550433b8c66422218dc9f504e64c5a17bc63d1cc50b862318ef71d990a0e139826b028e04f429a806684fb020404181c912cd097e3e888c110fe200c3e887430f62230461b8a44848f2eac3bf8bac83a73c8454f40e981d22d520bdc16904fa2ff412f41699cf221a208bc23f171103a649c8b4c812328ac141404d809a2ac401f878715c1023e2b185f909c6136c7b58d0280df0504033406d94160352035c2f704020542034c30123b9014617c84151405013e06286251a9d0136036806b00d20144026804f00de2412046c4d30be1022e77d8196810f1f3c0e9406f8476021c037808d15c2022c01288bb07fa2b047878f931c3a2ad2046c06f010e0d6c18d874304760dfc1c1836d06f22b045568ab9156a10546a38f3b05f20cbc2868e910f320e9c1f5876b2105022e037808706361d0c0468ab5011e2ae417c884f0b960244560837d0115024620a922d12fe22f46a38d0902f644ea047c23b06d60d945568ac11e7614344bf408d810e0d7c1bb8ab901170754556406f810e013c028806900d601b4026831b276e1d0c11d808f15ca022c568803f15c21dfc3c28add158a012c3de8db313d227c465389cd047e2b3491a886915921a1c2e2884f011a2ad41af806f15720c0455e408d822e1bec0b48f8a81172b94170804f00a201a4035806d009a0c6c9db808706b6023c048877f0f0a2b743de883913d627a47228ca7011a218c04588c9156a0dc4560408d958a186c32392d0811721ac1ed87431d0a2b041be836524322ab455c91d1157a36dc23b873713023762043c04f00a201a4035806d009a0c6c9db823b011e0234048803f15c21dfc3c28add158a012c045861b010e03a457287bd022e3a144578ac10d1e20e44f589e913e6341c65388f1201a21ac24081eb07b610e46db8ab8822f2b4430e862b1592437c55640e98c3615cc1fe8ad10c3a18ac56480ad1559021e045823b007e2b843c2804b158a1dfc56e804f00a201a4035806d009a0c6c9db8743156a021c49e8d0719b627ac23c8ae501d2174c047809121aa20e43fc87bb0f6646c4086c299191503a611d8ad10c3a18ac5648aad245a0754560818b1eea2af2045c03f15c21e14562877f15ba013c028806900d601b4026831b276e08ec047808d01162ad4043893d128632e46838cdb132a27344bd89eb21fa132c564847915ca48b45608f75157a128c00788a50219022e01f8ae10f0a2b143bf8add009e0144034806b00da013418d93b7011e022c04880e90436091c4a18cb91a0e26544e6897b13d643f42658ac9022e43d45724117811e02349168d0b1582229445d810d890243547c5888f0d1d03a601f8ae10f0a2b143bf8add0e86022c04880e91286341c4ca89eb0a2613bc1fc40e9807e2b843c28ac50efe2b74027805100d201ac036804d06364edc11d808f0116091c80681eb01d22ae4086833b03d6045c19a433b8f0a2b143bf8add109a1bec19d898f1c8a27ac23c8ae50bde216c21f45ef9a162204564868719a5174e45d86cc88f3023c04890f486772b1404580910a2613bc392832590aa1a3a086c785158a07ac0748ab90efe2b743a1808b01220f6c086884d05f61bec1928abd067643f428984bb099613bc53d8ac90eea12e42fc85f70c8e1e843d6885b246e311a19dc3db131e265c65388f106762b0420a8ebf15c90cee047808d085a11e2086c785158a07ac0748ab90efe2b74047808b011a045c199839d074621745608aad0ba6265c48088f1021a0cec23c45d3958a1d0c047808b012243f428984cb09de2b243ba8d0b0ff23aec5724117958a1d0c047808b011a024405c811721fa144c265874f09de2b243ba85430ff22ab44198c6d021d045e05c808b011a263c4cb8c751202043c55680db1cca2b22074c08f0116023404882f91b6e446c1c58c5107b610ac0ce833301d20fac2778513132e2404478810d08f22ab456081171d32317a2aac0fd24f513e626985f6887f1d0c28187750c222fbc30a43f9949e435213ac2750a621ed21f5c7430eea49ec1aa43a78e861db411a8237019a004429d87b086371de4170c03f15c10a1e17c91d4850b09ac1eb4131850e20ac170894f1ae2240c29481310dba1992000c03f00de0ac45e8800107d607e40b3c7771785028e93986188003336c1f4831b003e0ac43728ca7049621b42aa816700021d343e58cdb07d2329c43680a300de243c14283a70baa1a6c9df803f17b235345dc8b05087e45a45a943a7807e336c1f4890f194e0a14215886d0d0e0c541ad80a300de2f645cf843f16a60e9c5618b04874f0e9c0378cdb07d20c541bb83eb8f062c821ddc0fb016d0006653824b19b60fa418d886d02ce15541d3801f062a01bc372890f19ae00fc5e187830f0244745908b8f11ca23fc1bb89131296312400043a78562028c06f42b1874e196c1588ca707d201bc051886d0d0e092c3de8cdb007e33345e18f710b8618c43bd85f501721df418b8b2100960ddc85f8df916090e9e65383e900de) (ReplayFast.packedGroup 6 0xcac545874b04e627d431d87f910c623146f48baa86571de43c38ba901e22e9428e870308120cac47d91bf1ed2241e3a1842491f703c45d29267118a1e1408f470385f60cc419787991e0e09f49af816d00260054066451d85f60e741ff8f15205e0ce428e457f81e22e940078ba881e303c4079c77f175503c63bc8ba701e22ebc3de8787162e03cc598857f05c627da2bfc7850f0e2c5c3bc8ba701e62cc40788baf01ca2e543848b850b4e2ea43a1857f02a22b7c70484250e062bec1c080410c5626542898fe109de12ec477853511f51c0e3a1878701ca2e54384864f0a0610fc91d82c58eda0b122bfc0e5172a2ea416ac5c320d503ce3c28b850f0e012c34780f1175e03945ca8779174e1ef43c38b1714960b5457d8a2701e505de3fd84f881e718ac02085a7131e271c4f485131b6a0a447cc84ef0afe28f432140f181ca2e54078922d175103c63bc878701ca2e545b98325169203cc0788ba902170c04068874310622b7c3ef823504e6487a04bc2df0216025a079c787162e0df41b88afb1662193c7ca87030a8503c61928b490d1e44540598787162e2dcc16f8779174e03c47f58b3081e303945ca8787162e03cc57d878524522e14078897c806f1dfc45e839d082a00dc79181771a1124163728ca881cb1a3c82f87090baa03943bf8779218223e2481c77f11ff000c7dd40e58e121a3c47f80d1120627e4072490390ae091c384890303262dca481cafb0f0e2c5c3bc8ba711f2188631084cb225523fe59888f90f0e2c5c3bc8ba70e22075457d48fd914a0c9247dc5c30c6a452c78f86d091f31e145c2448f90fa21fc0be8e97083e27f414c830b091d23be6958308867f0bec19f48e7979622ac14bce2914be113c99b858f0b26185a128d06721023a02109ca45239d043e0d9837d042649a408741938efe0e2c02888bd0326094414b45cf8b9e2c1a472c053130d238e17d827315bd027632783a3013915462a88f548e0701dc6fe41b181b6332443c81b0894b1c0c25248e18b86425246ec5c31c3d236603290b691832e245bb9187127e45fa459d1e70d8e17d2447c2011ce1216617c885883630e7c0d8486180f617d2420c7431081027606d809d23860542275c2d50b8618d42754841902e1ee2154c88305523322419c5a713da36d2417c415234d20ae31b80908fab02cc2199073194113de3a284f680d7213403547cd8a062992340c613249643e21a4c0d5069202da107c5c301b60e2431b820e8c5f3b4c506446588ca1f52313c19f1ad515660a6862e8a4304145e54473a21a4b5a041c081029611cc041814f8b8a15640a7923a8107020c0a580810b8a156434284b71c121a02239c0830b8a477c29f874920c246741358fe9054e45520f3ce411795047608e81150bed04fe2a588688107052c04191a100ba0c24898845d199a052c04191a1061211b4898408381060c242e281a1033e325409f90608107171418480830c4e06840a583d903ce11ca09fc14b07a644c429b8521027e019a3e5cf7716424cec5a947ad84123492297c52f0f6504c63bf8bc0809b11e41d3402f805e0134098479b809a3df23cac04d005e306a1efc04d07bd130e026802f09851dc6026802f20511d3e017804d0f351cde026802f12dd1bfe017804d22b91b960178c268da700bc0268abe8d4f00bc0268c4a8d2f013401792f48d2300bc02689a0803700bc026801a805700bc026802a8d17013485c4643805e01347db4641809a3f6a314c04d005e401a220c04d005e1102300c04d0d4d17be0178ada8ba700bc8424005805e00122dbc02f11c515ce01788dc8a2300bc46c44f9805e01345f944a1805e01344834479809a00bc4814447805e013447e43fd809a2392029c04d00a50fe602688fa87d7013447c43a7809a3632166c84105990e0e7ec9148858b0e0c1628c9087071ee42c78707232e020400b823886ff3e84734436b80ba10544558446863332dc7034035838a190401a90208573112c1ea4033916a455c01940a1832e185201bc41505ea028401b429585720a5203bc6fb109a193403b40a189420a8417a40898df6213403bc0db09f100d62db8629014217a2019cd4b002100be017836a8063271c389402f806600bc01a8779152a1e14542807714da00c4540878714e20df40448a890c4a132c2888997128a377c1f5408980622a0403b8a6d0f0e29c41be8785150a1de4019802f0b861dfc54e81ff1bbe2a44274894280631e1c03b8a6d00621e145428779152a29c4044863b0c6a2a44544871114ea1dfc54e8a991ace226c3358a8c811300c43c28a850ef22a5403b8a6d19ba29d40d7837721ae24f466b808914f20e44652915f151102263bc8785150a2a5403b8a6d06ee435c49e81f918e63f14544407780621e145428779152a07543218e0514f229d48b28a7100ee0d7c86b81f9150224f47c38cd718922a2203bc0311c0a29d40ea8a7906ba1de454a8a7121ae07e449e8cdb10aa01dc7ba8089154a4a5c059403187062294554837f07061dfc54e8785150a22f45408319152200bc0188a6d0c563e3c4cb890104260e9a1bfc1d506fd0e0e1c183eb8efe2a721c1c383074f1e1c5384383874e2a043c283eb14da075453c88b107050fae5428aa50ef22a543de882506322a443158f8f131e391465389eb10d248d46da86871512)) (q (ReplayFast.packedGroup 6 0xe544758af0826326dc58940f1848a003c05983dd012e1e140ef88bb0efe2f046078b8d1ae633fc5ce875911d62564610915f0c76180c58f400f812e22bc347800f1e82025c00780d10f0a2e2c09880f1166d04c60078329173503c64578097117619c4078878518f638bc3dd800f0efe041419480d1048a077c384843515fe04c4528929306e603142e88b1b0082375406189eb035e26b46838e09030a177c6898745097a131c04d87708ba30e546ae8862886b38bc3dd800f086a2c02122c0971176091400785d116f2022e33884050115174600785cf969e0c9e4578324848b025c3c28245064e1de48e58096864f3fcc3a6877f03fe00941938b9a891322bc347885514fa2d1a193c02503be2c040128b8b0f0e009434c8b36848b22ec12291c916f109160ef8b6f16f22cac57a88bb0d9a3a5c67f908f16e22ddc00487871621077e3bf811e812f1e1404b419f828e0f4a04bc72303aa025c3bc819f0f0e4f420cfcb91012e2e84583862503be0914391877920462f141c5877f0f0e067c24481eb14fa173c193893c89131c8c17c878716461de43bf81df178a025c5c88245033e0e2c5d08b07204636dc3288be5240202e40bc92d3046e1dac2778a9a848b2f343bc8bc503be025c3c38b23048a2aec02b80b3167a2e848118bdb0e8612245bf90b107ba3dd4884895912d225e461083b720fe3a9c12c8bd30f761e3a244c48911921de404b87230f0e09147c993d08913025c3bc87230f0e09140ea898a848b025c44d8bcc833f2f4c5d08bbb1cbe122447c40978efe1e1c0ef819f0f0a4a6c5bf8bd30ef22c8c31a88fb160e2f140ef8b9103fe2eec469809719c22aea0cfc7230722067c28181b90ede03541a8419f83be1de447d8723122618d462f8b070f0a2e440ff8bbb0c5625242e18bc51cb218540cf89110e6603ec3a2824500221c1c11b85d1087e30e2122c745164601046c88f4d043612ec6638244922311443038911086d244e2e1815a9223205c95840ff8b86396430a819f01fd164e2c98355121b068412948fb83aa1c8a47ccbbb1742397c85789d68ed7189471b85de8e47077c94d45e785823242287c1511839077e3c2877f03bd03fe07f933d0e4511664568cac83bf2f340ef868708b21de43a1881509e6452a0efc1df1799091e4108a2b0ed648ea0efc45903be1de45838b91115e091c4e5824f24ed091e3c38b2300822f4c5e288af177618ac4a48cb91326144c27787250436091412385e716fd09165918b3d15760ddc12244599722077c3bc88af17762c1c315894900ba397c5d09017204626bc4c98fe111f1077e5e98b91115e2eec02e850f16fe22c404c8e5f174218743bc8bc5202e26bc4c98ddb179a13bc22c881514be15f40ef8f5e8a1f22bc5e984751722252428787870ef2193c591804b178a02b459e8abb179a1d0c40a84f311f632a43dd84670f66452c40a8743115e01742ae86d103a63c7c3ba81e102a123ee5e98bcd0e860dc44f58d0712ae44e47ba821b16d6170c41e8ef48a1f143c47cc7871645143e5c888af17762e8430e805d1cbe2f4c4a4823b11f21c4c36b81d50ef2405c81189af1cde264c654917f0a1e2f343dd87f909de1d0c3928ecd191e2a1a47cc9c9135a1de480b42b185622c2c6268b2a85630ac44f488b3146d13660408463079910861ed83e30e1e02cc22f8cf516c632f20eec4d903b9043e02082d30842043a459ca391b6a2c4a2b3c9ab19990f1e2e183c7245a18dc2b388b3199a26ac471cccd0a062faa27fc4ff1d7122ce39e87490e96033c459856c905b1b1c8f34567a45a0f1c2e190131999148e3648c028a3b1b1c66486b504d2159a250c8490be9108648c84a081930324044cba901e202245118bae866744944bc89eb1c350cae43f8ea91a1102260788ba9049e022218dc8150af9091e31a8f6283bf163c30b408981e222bc5d2877f17561de45d38089172a0c7447c40f38e960c6a044c787162e1de45d38b730efe2eac4118b3101e22ea443288af01e602b406d83a30c9e012c0448523228a0ccc54585fb0f32077c62340f38f0e2c5c3bc8ba70efe2eac4118b3105be03c45d487bd115e2e9457d80f307b60f8c42f80b281e74e1443540f181e60cac05980f1174a1a3c42a8b490c761084598882d175e3a3c12383dd16e5108634788551692075457d80f1174a18ec210832b01661e1c58b8ff319c236dc3c28b73117607ac5c28941175d10860788ba508423fcc28e8baf166203cc416c32b01661e1c58b8779174e15fe3de82e31f8d147621080f1174a00945d444218a3a0f6c1958421048f0cac347911516e602cc0788ba50f0e2c5c3bc8ba710ae091c45d91b905be2bec1be847b12f2255c7ba8b3123922ea2210c42116e61a3c5d7832b222a1e1c58b8779174e1dfc5d5870306fa23ec57d432b905a0f6c3c38b170ef22e9c1958b3103f215fc5d7877f17561ef4868482d8efe0cac598857f175e03c45d28787162e1de45d38bab10462dcc464851d01170e4466084490116199a195c68f06560e2c82f47038f7a20b228ed05f0d1d0cae3bc878701e22e945d4851d16e60bec5d3857f175e2c5c195864710c623145d587bd05be1d0c471840906623c1c13e901088130f6c20491cd1d690cae3bc878701e22e945d4851d16e60bec2bf8baf162e2e9c38183db0812) (ReplayFast.packedGroup 6 0x28ec5e0413f8f0a1dfc001811f0ef221942ea88af0d1e1a4c09f8a0f142228544d68d071cde23c40bd8b8925262bfc2ed903f097a02f400fc78717822ddc5c48693003e2c6c679837d0082344c6ef81d10e9e15cc91183f5126e1ff421c8fac82f71a4c3bf878503322dbc5bd817b187506663c2877f000622bc34786930f0e007c384819915ee2e3458987bd05be0df46ea8ca9224e1ff43fd89db099a16a44d189a508f20fac21e83f483331a4c3bf84cb0332176c3128b02827f1a4c01e87850efe000c08f8779236a04fc98983db1cd2217c4da91908333132c4ed417b95ea18945b7416f8f6638f4423413b8dde12d201ec77f02de04ec3bc8785000622bc34787090baa1e1c0bd8057016629ac31d803d14fa1b9c1da8a011e1e140c189854b020a23d451d80c515e905ee3bc87850f0e05bc09d8003011205ec5c6849517121ef40948cfd1192186c62f417b81121a4c3c3816f0ef21e142ea817b252618945778aed0aa6303a0bdc0890d261e1c0b7813b0ef21e14001819914fa05ea0ccc693166a30ec59c417b8baa2194724817b1876283c57f89ad1b1105be3c2800302763e4c462811e827704ec3c281df000504ee3bc8785000622bc34785d502dd007e011801f0bc104ae9af8c92822f15c42bd899081e70184203819904cd03a65768a2f162102c6485866280071e1c00190d9000602c43c2805d01120c643bf80e9020a1de407940e98396000c21a80b10f0a1dfc095805d0112221c18c881510ba1de408b80e9027633dc13c40e990ca28642ea8ff90d36045c074813b141e28445098a15135a39bc4e688f10bb6121431185e30e6e0b5c0d9826083972194001843501621e143bf8a1900ba0c6434d8d67214e21cc2648a0481e7219434d80f282572194058800300ba022418c869b0e861cec08280f38a9604fc2438a1104f239bc45940b18f0a02c400180f308b20652079c319104a02c421a800300ba022434d82b111621de43c3885d088e045c40a87431d9a04ec36b8a0f1412284c4d6890b139a0e5433089d70a4e2c4c63785d902520dfc05940b18f0a000c15888ad032a225c44a88b1086a017404483190d3621943bc878710ba216c08b804b262a111c3a1813b141e28544d688f1072a02c405983e30cae27bc7438b1a816301744cf801101624eec0e5812b012246440cb80f3192502c63a184670f6614ec13980b1084904ee34d91b510d24c4c09d83db0f760bec297448591661ef45c4917f1635111e3c38779020a04fc7588779088d0ac63bf800322261e1c3c28003214e06540598d671c0a1de42a581050561111e2a588b2886b000c21a8137826e28aa21ac00306f7038c1a088a281c7207c410825508ca004475592332322038c24d861882130dec515810908ca207c1a0410987160be43c38cbd223604248b5434188ca0afe80085052322181c30c401b80361d4a12ec69b1c42275a0accc0f1bba2dea09dced110da36044f18c8c822f2dec5bb831d16dd03963a18e0880071dfc001409f86ee483a001c341057e0e2c17c83190d1e21942ea869b0f0e07543c28bf5013e039404480030ef2338408b90ff11a61c4c8c7842b090a224438780df104e02e467e40e5868207542ea878517ea0c6434d889b020a1de42a580df10662e2a04fc34103aa17543c28bf5057e0c64347869b0db6039444d8779027e283c4d68cb10baa226c02b80b30dc21b7c36d869b0bba02e438783db1d122824479888d076e0ee40ac809f0276249c492844704ba2e2c91083a6857f0d0418c868f0d3617543c38435141e284c4d689cd03aa1e1415f80570166131c3bc83b4898f0d040ea85d50f0a0c6434d877904d9125659680c515ed0afe15f868e886b0d0418c869b0f0a02d43bc813f0e86382490680b2857f022415f89650db644dc4eb8b2c86831de418c87850efe0d021cacb451d0e2d321a0c68f10ca21ea08bc69b143a286c50f89ad194e273413c89d7022d0ca63bf8b5086331e143bf8341176e0c64194808886330c6402e83bc8633175418c8089086a0e5459943198efe0c645db44918afa22c41c8886f00d233042cb8d84886b2bf42968b8686831de41a08b3316ea0fcc3c38bb316662dd458c83711b862e1a1dec9210d1d0d062ea877f176e0d04044839591362ed21a0c6930baa1de45d985f323e50ca634985d50652283c4d688df0ef20d041948a0f135a1ea41ce8693170e17545d985f318761ef42f0861b0eae02e43c38cdd03d6012c19b849502590d063498b8716661de45d985530f0e2c6218cc693170e17545fa831886531a4c43487bd05110c6661d828884ff4cf41de4245a37e01848754185904a04143448ffb139639bc606413196662ce45778b2d165e2cd434492a31d0d03c691c8da0801f025c3c28245001e03c43c388bb0c76218c0ef81af08ea12444978b37183a1d0c2bc8341063103c613f88bb2392173a007c779048a003c04b878503be22ec0788dbd115e1a3c05983dd08ea077c45d870902622e649ba8cdb12ee41fc58d85d1243504c60598131030a2e6a0b7c78702dd06161ee830d08ea077c3c38f0f26d504c605988af0d1e0f741868433117618ec431835b02623be41ca928126aa2c52098c8bb0c76218c1ad81df02621e1c3344131917618ec43181df115e1a3c4ad8cdb190e25dc42a907f0262))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2c8c88cab019910e639f85aa82f72014453817b113910d62278ecc87eb436c51543df9156436c67791ee87571d0c1178cb7086e3af465780d501fa49ec41e43a98b4a4242051c74b0e921ebc2c7858d01463c1a019c8b5006628ac40990c4806722d4874803287470e1417c8350872b46441398e4c87031f5c28e82092582138c6cb419b833613620e4c2f90e860f848c8823504e632dc0e4418d92e218420b6c16d0319026e04d8bde81a703f430c408d82a202340694375819e01ec1d9433982a202340ae433384e21cf43f7432983f244e2141c2cb0342165c008406f84e209ac14180110a623c6c0374319889637c2189c7c707d50c3622482c4860f37143038a9a83fb22dc0fe8cc3248a40f216dc8c3004a313c41782a50fe90b1664f8a3f032e2ffa0c8c38505f210dc24b8c9903220bba159c151196a0572158c04b1bf1099e37b88d6815f427405742618b6e24b20dfc05d0191062e18392de82bf464430c40d382a217c42fa84dd01a6019a0aec15110c1044e67d808f0bda16fc3b240eb8df6266a057c5d30e310276044803f16a502263c38b0d013a2bc40448b430f0a2d143bf8b510ef22d340578b4700062d54007818b169502be3bc8b4d0f0a2d143c38b0d0efe2d440448b4302be027457886350b8611b40ff8b4b022613a484d8b5512fa2d3c36b8f6124521d0c76685031dea30ca044c78502be06fc5a58787161a02745788b45008218ac05788bd1162231c5aa8b5716a2000c2d38b470c6a170c1308b2701121ce428a4089931e264c0ae89cb016603ac0418088815f1dfc644815f037e2d445a28787015e09845a3800316aa2d3c1018036815f057c0df8b4b168a1e1c586809d15e22c9c3888b47146a2d442d3862b015e38e41c080b3139a020c8538b4901d62d5a0dfc63b11921e143bf81be82bf1dfc5a8809d15e2057c1338b4700062d54007820316962d243c29101168a2d5c7f6848d1911099e3c2877f0ef2099c0ff8b4a84cf1dfc0af8b4504ce02bc3c38b0d013a2c9c5a88779169a2bc4020862b0b4e0e044ca8fe10a2612ec27786350b86498430a40af815e2d52133c77f16a2057c130c33916960e743c3809d15e218d43bc8e7f190a03fc5a6903b16ae2d5428187bd094e1bec761808882bf1dfc0af800f00062d1c122c7850ef207fa0afc785048a2d1c3bf8b510f0e2c343bc8b4d16962d0c04e8af1168a426c31a85c30dae057c30942458ef22d343bf811316aa2d2c5a18b510f0e2c3404e8af10f0a2d140c5c621169e288c5ab41138ef22d2c5a88b4d0f0a0912057c8bd1f1902763c38267013a2c9c0c58b43118e2d44130885d0c9e32145aa8b0d0ef22d343de8b4f02260b8c057411384ce0274593818b1686231c130874321ee026432785c31dea01f4281843f058a184204ec261043e098404e8b4d01b6099c327879702262d440a891d90bee1a1c0d884bb23e62d520c5c7870ef22c345a6818b16aa208c194418b961a099c3bf8b4d169e0c3470e847516a20b7c45281f9056222ec13087850096062a133c2b304c23e1c3278d3104ce2d546b48b4f09461d0c1a18f17091d099e130864f1a622c9c6fa8b0d1f0e099c5a142b384c2193c6988b271bea2c347c38b43001e099e3bf8cf1032909861308edd168e000c5aa88a516ae1de43bf8b51001e2d2c3c28b450b4e187413389311fda1c4c68d839484cf2d1c0018785168a2d5445e8b430ef22d3402b803b16821e1c44d8b0d164e387472d426199122d1c0018b5504c2229413383a916861dfc5a883ab161a0b7c00783a3164e0d6c0fc82b316820f7419987bb24e10ace5a3800316aa4a5c130cb4700062d541d5800f07520d6c1d1826716ae3fb4130878516890ac65a18b2705662d02133c3a916861dfc5a883ab161a0b7c1d18b2706b60174133426196861dfc5a88b0d05be2c9c432800f0baa0984498826780ae1de45a08c331fd62d32130c5070efe2d44432800f1696275c4e489ad0ef20e52122cb450f7a2d0c0018b4704c202242e2826715e209142d384e913e232a2133c003168e1e1c2a1837484c3169c3de8b43047e28447378ca9048b1e1c58641df89c617aa0e5c1cb225e2f2a0e5ccc905320a7c29186c9039601740ef838d179620142a89083096e358a0efc46503a3162461741cba3c644f20bdc46308c2004440887d1185e163c3da83c110fd04fe26f8b2e8277168438683df08f90116022809b86da464201ec3850b6a16c421b81c28007074401e8003074604fc4258787003f1d1c3a280cd18c9000e001863b000604fc00f80890baa015c3a28743109204ec66c86e71545007e0e8813f0e86152c01e8785000617548f88a0f142228544d68e6f11e2007c30d92931d0a05ea00fc003115e1a3c3bf813f0e8607442a591f1142a23c45088e6f141e341c4d686930e8e1d1404d87850bb6077c5c48aff039612f400f41df8006074409f87430a9647c450789ad142a23c45088e6f007a3fcc0bd41d18e7604fa0e5c03d1fe6000a09fc003007a3fcc09f4199866e0cbc12286fa827f1dfc01e878510ca175400188af0d1e1de431d811f027e022402b8cd90dce172c3c380b30c2212d444d8503020a1bec0cc81cb141e349c42a83db208e03ec387924b25a5072e2a5803d0f0a000c457868f0baa1ea49f581eb05b648020ccc54b16ee) (q (ReplayFast.packedGroup 6 0x1f63bc877f01e603243c280ab02721e1c05385c312be085402b803b0fda020c31a806900fa047482c901f029e185470c8503233a15642f840ab81e6032402e80ab00ae00ec3c28139012e04143c380a700d2234c9568ca513d20eb47c48ca7032a452c343816881e7015c08280ab0272042c94b80f3012e09145088e6f0f0a4ab209cc78700d2029c10f804705f61e142758da724ba047631a85c302e217dc27384ab05e5045638987150b4e30b2053c10b014e000c94b809681e7113c4589078814f2e6c02bc0ab00ae01a4044831b0649015e08a80a700ae042c3b4811d0e860f8440a837f2322051c62080f30ef247d208ec0a7022a025c0018b7100ae397c0348089165e0fcc1ae82d90f0e4a043d34115821622942a68115208a227a08ac81b035d04462f38a8707a9041e47e808881a3212c06840f990fa229408540ab80d20c9c04440a781f202ac03485c320d6041c053811102820472088c5c30c6a3c7c03080630e92134c26d84ad09560bcc91586150c220c1406c92590caa03d42cb8706814f041c2e1906b01f202ac088806702e2029c08a811d86121eac21241158222019c79984d70a6a0592053c0a71e661d2429a89d48223041c2e1906b0c6a02ac13581110be23a0c0c4884b061212b47f441118156170c31a810701421034135806500d20444898884b06123fa460587e709621b4430a86110272047438f8862822302ac2e18635020e02841e28f3316b5028613583d107aa212c1848fe9181612c405041078b8641ac31a80f901561e7c0cb87a30f423c5c56f8e69084a0f5408380670a1a305c7a982a1022204540b2c50311dd045631a85c309a612ac0ff86110cda2362088c6350b8617c474184d3095641640ff86150c22045408890452696218a083c061020e1b3a07cc0ab00d234a40a880f904d609c40b2884b061218d40c5819700ce3c7c25586550337022c34741978ad612ca0c5c7b117da14d478f806682cb02ac694850e81f302ac69480f902ca212c9c1830882cb3ccc0a683d881f302ac69480f902ca062679980a707b105960b280f9015634a40a8884b05f60c243dc84ad0be2193c91c9059123d059607c80ab020e06240338165054e143460b8f5307a20f5442582fb032e41640e98ca282cb34a468f87b3221a4814903884b0e92029c6c540f981f205940c4c56b0aba1ed20b2c0ab01f2041c0b240f9815634a40a885f50bf2192c07c875a82cb02ac694815100ce1d0c2129083079e2b5c2fc85f70c8e1b42055c0ab07960b5428740ab85aa02ac0b2806902a2062c0cd8f330e920f2431a846d03121ee425684b10a76452c78f85f72476185420c81af0e0e1c7c8ad41af88c61184006419b82a2241a0c5c0690112113c19241718c6a333a055c2fb1e6605c41ff9099192602ac43341718b860bec799806920d639a47398867016e06740b88189031609ac1e0831e83173c1c3da910f2219062661891ac82e31ebc783910d0aba156c2fc416580ba042e34780690117215404440698f0a0c04034808b0b8a213c6cf914b0ece022c0348083138648ec22d8f4280d301a422f808b0602042c0c58165114a2b9c21e8cc90946165c0cd840d1db200320b2c08b03160544085806908be1244457830111b205c40be8165223632f40cb83d9058230741e6417188be0c040c48cf502e2065c1ac82c1183a09da0b2c17d0851042e045830103162b7c08580fb095e452a085c06901160c04085845f092232f41a9839704823a0a085c45f0116091c573406980d2025c045830103162b7c3a281af02160544007863501f6310c30a816520dd06be045830103161cec56f418b8116170c4af41298e9609cc3db818b0fbe0862065d10d185501a63bc81af0192022c0658129072201a43bf8785046a05440728105176a490476841298efe04a2122ced110d62ccc1f98b74825306bc12280cb0192022c3c287870252170c0728105176a27fc06f4245835e2194045838b0efe0c344698ca4835f022c09fc77f0489032e04587bb1062152a045c4830116025c00180570602032c5b8844923821e1416281af1839032e09f808b012e1dfc18080030906032c3c2811f173a1e1c58a838b05be30743a181c90ef23da45cc87990f7a1022065c1d50f0a032c60e413f88ea022c04b878700062c5402b8e5f027e2cbc1b88d81142a23c415b848725022e743c58b98827f022c04b813f0f0e015c481442191fe025a09fc08b012e000c02b8787115e124422f8e5f16e211645ce8485142a23c42438b2f027e108433c448780062dc45cb83f303aa3eaa242c0031b0221b42108b2e88b3117c22c44838116025c0018b9a887b229443742d796662e5c58c8b8700122bf2045c785011503463a487a502820f5a045c0d1060202d460e8057252e1a3c5cd87850baa000c04b87790efe022c068800f01922de43c381d502622c0416b86db1d3e3acc8ca896a85af000c3bf8e49001e2de42ea82d7274a39d216bc003001e427c5da408b917a022a0d5c1ab087a11f2085c78702150136353835d09060b5c1f7804c869302cc5b4426f885a364c82b85b8811b3324046408f8bf2023c27187632581051e3a58574824303dc09091911d5609bc6e2412181ee0c047e086190a0609bc7d883591d5604841a481471d3511de1c482f91ed611dc8e34479846a) (ReplayFast.packedGroup 6 0x2d43c2808916e22dbc57a8b1118e63f3a079c8a51ef502d63c380b50efe2dec0558b2b001a022402b80b316220d7c07980971c723f3a079c03b016a22946b38b78816b1de4079878701562cd43c28b2d0efe2ce4006808900ae02cc2e193a30a3e2c2c0838097016a461c1ed810b0e86213c185810901b21434971851d0151042e0558b36816b0034044877f014e215c4bd8e6f22fe215405a4107801a022402b80b3085a02ac929870281e7015c006808901660f741ae80f3020e1e1c58d810b062e02e4084410b801a022402b80b310ae255c507885516b21b0404b88a523d504262e186350f0a0034055805708d205c42fb84e7002e4be456f41078f0a0034044877f014e015c08380b281e71e1400680890efe029c02b80b301e6041e0ca8c0f023a06cc05c891681e70034044805701660f7421687850efe029c42b8f9f12f225dc4ab80011eea025c42a88c1016b1b045118104810700340448057016610b43bf80ab014e000c3468b9d165e273c58a403b8336003600685d50f0a1e1c0ea877f0156029c01388570ef24f8c01d8b2b165a2c2c59a8aef02621884064805d0d8100ee02b80b3015600340ea87870f0a1de4787803b15ea2bfc5768e5b15ed00ee02b80b3015600342ea8785016a07543c38f0f014e3fe40018097018a00ec064868918f20f747e78b6f24122c4201dc851007500363bf80ab014e009c02b80b3001a020c5978b7107ba07543c3878515f23fe47878fab162a2e0c1a5897912f6341c4ab8e451cde19a439d81808107020c071c13706f5020e00680270d1e1dfc05580a700ae02cc3c381d51e1e038c04b92530ef2020c00089770a321f547cd40e38efe07543c38785004e1a3c31a80a700ae02cc0718107020a1de406486db01e6279c6388d7516f1041e2e186350e8630744d58503087e0d3430a40e38156015c01d860b24ae0774855400d8efe2e7406f877f00ae017409b80e32476310c67285050a0603f404b800d01aa07d492a4101820a025c60c800313fe2e0a056c6fb1d8e13d43138c54815702b408480aa81d3018406b82ba815702b407487870efe04143bc81390156040445280ad01d21fe43bf81050e861e143bc81390f0e02ac080885d021e03240538ff90d1e1b6c5658689022a27244e389ad1246177433088550172149c044865113021ee2074c779015a1dfc074810b020e2f2209cc5c30c6a1e1c3c291db02b604747b0850300f5041e2e18d0b1a2a041a085c0e90f0e02ae056877f17821e145c68b9d0996029c5bd80ab163e043c0648689021609e2087c89b0075042e6078041014e18ac52c8b7b00ae02cc4d789b318ea264c48088f1138e3f8424982d302b2167427c810f085a04ea074c0ad01d2042670281d5020d03fe3448fe281d303a4056877f014e009c42b8785021600ec0648787027203fc360810920f20cac044842b07b62de46b0813f171600ec0648185160104fe57c8367170503fe3c280a7110e03fa09cc03b01921dfc053802700ae02cc4528b790d1e10cc36d8891142e03ca085c787015a1e1407480a71ff2015c059889b01920404452868f0db62b2c3448115138a31c46ba8af516de12345bb4101913603243c280a71ace1a3c07fc66b0db62b2a07cc6110c4e1852074c0ad0c6a170c1d0878501d204e468a876f1ec103a605680e9114a1a3c3c385c302b63d02079cb8b0b4e20dc4228cf281d30e843c285c30c6a3294670811d24ba0c8442740ad8f0a009c3c38779009602b42ca80e912260422074c7850efe1e1c01380ad0716025c00180a70842234c6708ca511722e7444d8446815b066c3c2878700961de43bf80970006029c013805700ba032434680e9015a06545cc87bd0ced03a604b80a700ba032434687870efe1e1407980e910ba2dec6b3844681e701743c38a1901e6170c31a87790c5a03fa074c097014e1a3450c8089004e015c0598a0501d2138465d40f3812e000c0138057016649244d3401f9096007a053c787014e009c5998b1916ea1dfc5db8057016603cc347907f12f2255c7ba828881e7042c3c380f30202029c1d68027026e038c1a08ecd1769029e085802701e604043c38047014e1e1427585c3071604741908c1d1769029e0138857014e03e436040a7814e042a09cc5c30c6a1d0c21f8d1682171de40138bb300ae02cc5ba810b0d1e10cc079878716320df409c8b3307ba07e491e82df131904e6085868f0116009c07981010f0e0be408f8bb50e863b0c68a91910b9a3da42848799196e446c6288899232d047e3c38912821703cc0138b750f0e2c641be80570166042c65285c3115a22945db809707c61de45d988230e062ed45998d1514a5042e01380f9972e000c07c809681e703cc08588a5004e42ea085c027077a2bf207cc8a5217503ce0138afd16ea015c059809700062e5c3c38b19043e2ccc1b8877f0ef2303c71c8bb2804f1e1c0078003027e015c0598b71162a03cc59788af0d1e009c4bb907f0dd503ce09f800f00062c5402b80b316e20f8c457868f08661e140798af906fa1dfc5ce87030f4d03ce08f88c524cd02ae607837d163d029e1c5808a81072c2c5958b3508661c0a03ec1db187901a660c8e5f0006214a02bc779010601f43dd805700d202242a5809711fa21fa041c05700fa1de42a580970f76029c90286c701f1))) (q (q (ReplayFast.packedGroup 6 0xdcc0d3429f8b0e1702047c563011d0a5e0a8856c851f173421f427d889a09f2011c02309850a2e01186fe8513019492140df8606037a141c74909fd080e2e6820285031d1441e42798b86104213bc38505dd09b639d903a84cf4504393424f8e8632da126c6891d0d05263a1814884330e4c10c42498b860cea037c27300dd091e3639104848b0bf40a84241807e053a11ed02d01c108969378104843f00fc0ad421981ee0db48c88218842b45f44868214843308bc633835710960354281883d0506186210bc6850191058607b836d23222f7c0b085e90456089410a82c30596212c06a84b10f71085607b839306a9000e00183748397000c0e542038006238a0f3c00303cd07fe001851a83eb000c3e541ed8006159a0f0c00311cd0776001829683b7000c10b40ed800603b20eac0030e55074e001861e83a3000c71541cd800608f20d7c003152506860018962833f000c95f419b80064cda0ccc0031ea106560018f3e8327000c64b418b800633320c4c0031829061600183be8303000c126417b800642fa0b8c0031e6105a60018f9682cf000c1d8416580060eca0aec003119d056e0018b2082b3000c5dc414f8006297209fc00316f904ee00188d48273000c1d7413180062d4a08fc00317a1047600188cc822b000c468410f80062f5a085c00311ad04260018b8e820f000c32c410580062e7a080c003167503ce0018b0481c3000c5e1408780061e72039c00317722e7c039861d0f022e3a039c00317722f5c5cf803308ea2344043807281bf03f469e4087800600cc36086db0192172c36b869b199a22343c08b8f010e26a44d688f3141e29846c0886d06922cec1ed81c8810f000c6e9816680e7000c5cf869b08ea200c3c08b8f01be21b45078a13135a27346e987131786166c3e78073010d037e0018033199a11d41ed8f3f07c607241a440b58f8e496c47b89c70a921c4a04cc15100f605741f685f680bb01740648a2b014e09c48d583db0f6a04bc4368527039a1992019c0b5100a00cc0a38029184a28ac93a90cd19c61c92019c0b508ce20143a187b300ba00cc52082c103c201947908783047228ac8c891c5114500ce00180b508ce1d0c04c828f00661ddc02e87810e4a1e0c258803f17722f5c5e18b691ee22e3c5908cbb141e26b44ab8e871eea2e7c59d86fb1b4d02d641f8d66816717d42fc86331b41029e51588971db500ce001803f00662df204cc80502f6229c3e889471b76029c20b80991489029e4538947014e1f440bd880500ba05f420f829f0532074484187491ac6468a053c7d1114e05ec40281ed10fe3c8c7b58099913a15747aa409780ba1d0c71481a10dee094c1618725029212c48cb408b80060dbc5a98a4916f902264918660810700fc00640698612067a02bc7b300de1ec201dd275098100de001889d04ce228a013c00314be099c766400f8006382a006cbcb0007000c0348635001a3d8c01d868e8007000c00691130d1e07540454003801a01a41ce80270006025c3bf88bd082a003c3c881990ebe25fa007c00f001a01a40138003012e1dfc01b824f06d500de034800f001a009c00180970326066a013c77f001a215c01380370d81009e0078069001a009c04b81931df1009e0078887004e141c1a58b9d15f22e5c5238bf500ae02cc04180c91ab2129c4e489c70f7a1f143e18e45194e2e6483e83f90f2226141a28b14810701a444d8b9a80d30264034800f801e000c244800c80d31dfc04c80270a0e0034034868f0106080c45e8787019227e45fa8a6b10aa02241c88779016a169c36d80df165e2c545cc8af925020ddc02080a713921c4c343828a814f1ea468389571bde092418a87bb059e0f6c05340df8db6141c34489d7139226b4743826d166902d616b8bb281071e1c3bf8099012e000c5ce8b2f00ae02cc58a857f0f4d01a63bf80990f0e01a404480b5012e000c5978b1506be1de404140b5813e0032034c00d1162017422a877914be3854034809f012d01a63bf8099004e141c43280688157239477440a781c2221204cc00d0c6a026404b8e8f01120c9404fc3f507bd02663bc80270a0e003431a877f03fe027c02e80c90132093c52b8e7f023a152c082835b0172009c02b80b311ea18144ff8b32813f1de401385070efe07fc02b80b30d1e1e1c06f83b510aa02240ea809f15fa2ecc94f8b18813f1a3c3bc80570166009c3bf878710aa02240ea83b50002263c06f85a7013e15fc57f862b0b8618d401380410e81027e01385a700ae02cc00089e9138e21945188aed163643c438087fd1112222c3fd890910720a043214037849e2e6a013c785006e2cb40138b830006003c5c38097001a080c06488bd0f0e2c4c3bc8ff51712027c57b4037801a009c3c28b830006025c101877f001e22f420a87790f0e00dc195408380ae025c001875c804f1e140068027049e2e2a013c68f004e00ee42a80890ef2047a013c00d00ae02cc5968027117a231c04b8b8d10aa02243bc81d50f0e2e2457b929f1625009e31a800d18be022a006c77f001a065401d87790f0e02d402e80c9004e359c45280970006020c5b8402780ba032405a87850efe02ac053802700ae03cc080400d81561e1c006851f1e1e02d402b80890efe029c01380b3020e10b4519928d12f2255c3bc8668820f02ac3c3800d0a3e) (ReplayFast.packedGroup 6 0x54e1138c9d06aa095c0ce82bd08dd02de2e182f906b6194419882a308163dac20e8cc911c217d42fc80f309ae0df40ad888f0ffe03ec2f28153016d0f86971800c8117022c267836586ca2f8c09f43a58fe2019c66485f502f2220a1b1c379033e160219dc4d309ed0ba635483fd137d092e1698356847b1bec913807a83ff212c3a5874909a107d616087b683cf0ffc17b8029063200440a58cca837705140d18d5502990176174805c83470b143a487b080bb07d43c4805c813b09ac7f48319067638c202ec18b0376062c01f810f023e068c0ff809d089e092c11e87bd03ce110c0df810f0212047c0ac868d13fe1fe42a688a30dae28ac02e884b054f09c440e87b2813b00fc04e824b01c1099e087810106920fa40df800d18d20a9a125c77d03e9027601f810f023e1ef4084818b037e07fc04e89ff02b2110c0f3409d807e062c0d1809d03ea07fc1ad87f903ce04041a4810f023e1ef41258a0f135a042400089e9138e06fc22184670e861ecc0ac82590b4e1a341268db312120414167842b0c6e170c133911701221e348f684b106b90d8631e82ec862348ac559801105760c141ab430f85a60dbc559844682ef1ff40bb42f78e86205c22c42f18f620b0403342ed8bd213b20d1c09d03460ba6214818a85a3304c91a425b8316078e019800c813b02740f183e1020108963778505049e184411491908347068c0c540318d1a496c01841bb813e07fa0d1c1a3037600fc084823d03fe0d6c12d822503c2047c08787ed08860c740ac425b83c21fb412d82a78886056212dc5c30c6e078408781bf023e1eec2d3823f0d1a27fc5088a130ff239bc4e68db3059e096c13384570121099e45184970dae1c7212dc5c3054e065c3fb41bb8f1207d20d1c03f031607fc0f081ff04b6066c0fa835b03460bc43f188b5084d068e08781ff04b6066c0df809d02020d8407987bb03ea0d6c08f826702b21a347688a13139a0bb40d186d714561c1444982e905a2169c4eb87170e26003408281a50c363d4c88f913f092d068e3dd811f06b607fc0fa825b013a04041b080f30336099c0ac810f037e3b445088e6f03460b3c3c981090b4e3b2c41a41a383fe07d412d809d02020d84079819b05ee068c008916f03cd068e0dd89c101ea0a9c99681a285ef1f640f342ed823e0d6c0ff81f504b60274080836101e6066c1338159113e043c3dd81bf1da2284c4e6868d03361b5c51582e9093e069438b85a705a31e4c0844267838a22dc24f826705d2004437b81bd0e6a0a4e2b285ba84b71eec04e81f503fe11540c581bf06d20d8c1b080f303c2043c12d86f5038a22dc1498649044a1a4c16888a10856113c1a483e910e2282447983b704b20bdc2d685850fe61cf43dc42d18dea206c2c593b50e690a4e17682a70749096e04e836906c6043c1b080f3023e053c0ff81bf0ade021423a81590ef6042412d81050b8620aa12dc5a70d1a3b4450989cd141e26b4508861d13ae48c48cd85db204a488438d86dd06220c3c25e85ef036a1e6c49482d10a22096c149445985a61ec222ac7cf03cd113603381450699111e1f982bb087f0b4c181835681b316cc06c83828807100420185b2887b44740fd88e8885300cc0f3442185820d5a20fc145019104d61ed82d881631a5409a80b10bb5057e755815e86a74a549828352882305341a644098de617fc39843f98022203c82d43f5802e1d14281919109710fce16b82f300cd0b2617582c9108d0fb60a5830507a621341a643e186c203ca1dcc7190cba0ee2196c1591bba04fa0e5c8a70fc2072c721428d81de0cb2137c1b320e20d9c137897d0cba0a321efc4e51abe3a921ecc105079f056430e83cd8ef6042213dd20310fe0c6c90241b983160e3c7068fc3037209ea1e5c5c31f790f261ed83f31106043a0efc1df08ed0f1615b8de4816302c44d4427d8c363f0203ec08100fa09f21dec3bd03150f0618682cb00210efe17c838909be0b1c04980f71d2a11e21dec21902b62b1c1dac78102110ece0ac813f20363dd41d8c0f30432056a1d7cac702110dfe0fc837e875b0ddc07943a186ae42f4064439d9fba3894947834c872f1d1c3a280ce872b1d1c77a439390aa04c21c8c101071705ec1bfc78302b50afe01f811e81df119440f8137057d007e3a3874505f20e240778c67003d0cb609b911711463bfc43b8010812f2054454832d012e297a1bdd191072a428476443758d26329c491921c86d300fc080436586d204c41b2815a803f1cec00f42c781260b1c26f409b8bd2026a010c021107102b631980ac80af051c02b408f99f6023a13cc6ef04f10dbe03093cc86db196c368436b8cb61c1a009c65b0025005632d801486bf196c2a2435d8cb615020a9c65b02a5032634180c886af19f4064434d8cfe03220a6c14d0191050e0a180c886971acc06443458d6e03221a0c6bb01910cee33980c8828b0514064414b82960322195c67b01910c9e33a80c8864b19bc06443218d6a032218fc53301910c6e35c80c8861b1bf406443058dda0322181c6e901910bf637380c885e71ac406442ef8d5e032216bc6ad01910b5635580c885a714f406442cb8df20322162c53f01910b0629b80c88577365406442b78b960322017c5c501910086010802e816b1a7c05a42a1a03a1e5201cc84d007102b603b80ac834f)) (q (ReplayFast.packedGroup 6 0xc04286850b1d920f4c1e8813d02821e8c13880110a02060475b8086826f1bec7bc91b6825f0bbc03b82c12581044e20581c881b7206440b8353002216040b280fd1b1d033e1828010815346dc3be83230421028628682f080f71cf43eb830f05de01ec18882c1240901ee177888280eb46dc3be823500ea3aaa03bc2fd05de0adc1ab407586a203dc0b2405585761042022c0450ef600fc03a804500aa072c08f813f00ee020c06781bf06921cf43eb8101102a1ecc2e180a11bca0794098830b00f602a431b88e10122099466440cf8fae00ee39e82a7102a30940a385c3014200ea03dc42d07ba056408485a701e605c4137405580ea020c022805502761ddc022c077008a01ec067805c80f7011401f81e3007e011408f80cf00f502de21790ec811b1e24084407b80ea00fc0ac8077008a0da409f808d069201ec4bb83dd026210b48c38d931e220694079800d1ace20543a1830b016e254c4798189076e04bc12c87b3210621d40bf40b781e6056c18b80b90f1202da03dc045019e01dc1b4803f011a0d2409f83dd19b60c5c05c890f00ee01141b4803f027e02341a483dd026210b41db8259001a359c40a874306161ecc43a807a819f170c05040b7a0863c3447040a1851a04dc07780d51146140c12a8618811b170c02280cf048e18cc25280b7240a4284835808d00c21f7c05040cf808a020c8f280a3183a20541848c250502021c116827f0c6e0244410822d05020e5477a80cf052e20b425040b7848e4814252863323ca06fc1d2835f016e0c2426984f511dd028e180828c812b0da41ad805d06e2061404a406d8f7e36aa022c6cb0b86036c036807500ee00fc09f810101c20d240ac843301461b6c0898a1d1442255c4788f7520e6056c07980450315044e0c988910ff205d2051c06d0c66036c19080a30226064a0bacc5d1c5a13f480980fd1b8a1e241b580fb008e06b2089cc1d01aa0b1419d40db80da01d404184a30f0204ea036c5c30d9605d406d803f01c201dc03a815903160d24080813f00da2874510895711e23dd483983b080db01dc03a813f069205640c586db0866040444887f9001a0d2408981b10e86056c11b8cdf00da38340794113845e06c2036d06d00da213a06dc17500ee01d42ea88650642036c36b817902e200fc079814f027e0404070834902b20dcc0d983dd20e625e44be8957139a0f9c18a81fb022506c63a182810e4105e619088e1079642ac1d04175810603940c541138e2a417417440db81b60d341ab863720b242ac6ad40f18e9214d43d840d185820324059c1bb0296201a03fc0b30a1a05e41a1407581e201d40ba808280eb044c35f85c314ce18c449785f100ea2fac1bc84ab00220354067823125060b0c03f80d90e76081c0f4407f822601d435f86310b8617c45f584ab01aa0de47e082152026021a03ac6bf0c62170c0898d3514ce044c31885c3125e3bf403b86bf0be212ec05c807500fe034428b861080ff01dc0898a670c62170c4978efd00ea1afc2f884bb017201fc39880d18dae00fc09f86c1023e040407080f306920dcc1ee8433062e25644a98cdb184231c44bb889108f620a43a8407594ce1afc31885c30be224bc18080751c1201fc8f3873100c617a487c841908b6260a03ac6bf0c8a36e481581b10be2134c26e807520b203420d8c3971c11054e2fc90ab0191044e0c580f19152170c31886f11aad036e01790ad06ad03469028309074a44cc4414075a0b203440bc840d00ea0232068d2e31926018404640cb99aa0d72059cea901e1028e01780a30be902b66df8840814700bc1d0839d0be101de01f8076811f0fd4281835f0b1e396203fc561053d01de03b8d2d001901ee2e180b280ef003468580771152062a03bc0db001a342c047807b088a09140d8808700ee307203dc0db001a342c09d8159027e01ec06586871992091443c887500fe02b46d380d103fe082c0b3407f826203cc08f80a3069210b40d981091ff6274447892290902056c167820b0552099451580d10df63b34526850300fd034679988670669028e17d82e11db209ac7348c310022028c3da40cb81b60034685813b011e04fc03d80cb01a2170c3198f39067103460df8349026210b40ac80f30366047c08481710b4e03441ed847d06ce25dc4be890f139a0ee2068d2e3110603746ad8da1215612ac30b40cb88160bec68792e30fba032c06e8167155608040688da681b71f940c540b79db2274a047c563001a41543eb808f0702102c7b587e902260aca045c2f90402054a03dc03f011604fc03d81df01e60df40ad932f041a49fc2df80dd1eb23daa03dc13f011601ec05b815b06fa03cc29c80db10b219341518f6b199237ea05bc35b011601ec9918cc905f2170c05b80dd048e019a05bc3310bf213747b5407b811601ec03ec2f9051901ee04582f906b6170c03e884f04da0c842e1808b05f20d6c2678049016e102c7b5807b0bf2223c85584d701f60d5c1aa822b078101ee17c87e90742054c18f807a816f170c04582f9109e0d6c198823d1102220c06e84af180617c4318813a80fb170c045813f05f20d6c05b80dd01b603cc024837d02b64c8c664822708162a3c796832f25c608f4896807d0029089e09f808b016e03741f0813f011602dc06d80f306fa056c17c835b0fd2054c03d8f330019) (ReplayFast.packedGroup 6 0x4c402c828b0ea61eec00688150e861ecc12c81d7043a02a202fc007012e020a02cc1fb07de016200bc007008a00fc082801700c6017c1e74063802e011401f8105000e018c08981d302b203dc26f82c70c3a119451581c70211018e01f8017008a04140038083014e056430e810903a600cc30d8077102a1d0c27e8789025e185c64d85e71b5e108c8418525023603a200bc00700fa005c003804501061f5c0504017800e01f401f8131000e06fc02281050226056434480e1027e053c041803300ee20543a1811f069210b4090836502b60b7c04384fd025e185c10d85e70a4e420c3d980630f76005c76686d71456198415589b9137626f46838e6f11e22a9c4824017871a2a1c00b835c824308ec3c4801d8066047c0df868901c204240d7824d0b4e0b744d78c75135a264c4e38ddb0a2a1c6c277801d0c2e1efc2938556822700fc003800d014f22a461a40a18e7a2054233877d0f66179c392877b0962395c09b407788160bec1708c310a9a029c7ff8011183a01dc286837a80ef0bec2058c1d049e46440ec816d1925001e0228077000e0284089803f027e0414090877701c1048608086c102b21b6c3448d9d077a03ca089c00700ee011401f8159020a044c30e83b48227001c3bb80a1007e044c0c540a18106001c050818b02420adc69741218e7a1f4406a81a3058a20243db8a291076315a050c083000e011401f813f020a03840c580a102020e2c090834907ba0ed43c18dc302b50286003808303161f4440187431a2a1ec419383252582018c0868849014104863e880b302420c6c16080d115660aea090c5c70602481464983d307ae0aec22e826b0022019c1698341083d044e03b81590d821b6c0038045022603cc00f821901260efc11a87ea822705640828689027e3e8c3c081cc820f041c308410d86361082003c17d007e047c03b8159027e020c09d86cb008a044c00383d902021dec3be810902b6169c8bf89f113e62734478810d20fe0d22089c12102f2286c4918a1d12ae341c4d6803f022604040708045020a047c03b8159027e020c36581810d12093489b8661021203cc29380cb0f12056c16f885503f23dd4098824306921b5410d8128830305e450e8957007e044c0708045020a01dc041813b0302040409f86cb069210cc1d9818a82fb020c03b813b0ff205f40c44179807e044c08080830312038409f807702761b2c0228121112235d42158199069204140ac81810d123674079821901ee056c7558ac70daa0422090c113010600fc0708077027e04ec3658045024201dc01f81590d961b6c09f8083027610cc0c083488243056436d82b7020a064c0c081010692406c0798219202604840844113831200fc0708045020a01dc0ac808302761b2c79181790d0e1b6c0c68a1d143e26b44e6824d065a042407981130f120efc0c9418d80ee00fc0ac86cb0276020c0bc86db027e35d40898348831300fc0708189031a040409f81bb80ba05ec1b983b0831b1b2c01f8101111200fc08f86cb0ff61fe4445803f027e01dc3658855026201140828159031a1a246ce80f30432056c1d781b189fa371436a418d808a00fc082811f00ee056409f814f010604ec0c082b70692406c1d980f312ae404c36981088313020c01f86cb0ff221540988d15030b464411a8dc5025e1834675808682fb1f5c43e8c5702fa1cf43d987b1053230dc03341818b920d0418d92051de505fe3eb87b30f6229bc72b8d9682f33c8c1a0831b1ed63bca086d203021a1a1c1fb410da40609ec1a08cb280ef01dc086808282e70c041b141658d2a475a0b0c041216504363e888030e861ecc45f8947021a1b320a1c78302dd04f60a58305069901de03b808301b6062a073c2b705fa184206dc0db01ce20642f4412f89fa3c02073c0db0aaa18e206dc74309fa371482d91910bd22fe2050c50d0142019496040cb82f602a63c4815a80f70adc5fc40778106032c3eb8045007e041408f86c1027e01ec1a4877d0866056c16f807702020f7483f837112f248f44ab81eb2116365c07983df0c7a080a03bc77d02b61cf43eb80070152395c06d90550e5201da06dd22b0f62205c00887b704b20d2421983db083646ec7d7813101be0d6c8d9847a81531f5c6cb8f791ade02a4645905480f7011408980db1cae01ec215819900eb0c0403a40db8e7a1f5c3db836f1566322c8db83c320a901ee03d894d0e7a1f5c6cb877d005a29bc66a87b30eda036c3618729051e0d7206dc7d71b2e1df4080813f02b60dc416f81eb079248f2065c03f01c2011408281af021204fc04180db0692039c08083dd019604861a4810107ba4d040ad40cb819603b40b0818a819704040c5816101e603141b989b080ef01dc3a1887f1106322c361871f01e2213c8c8801722a609a406540f1909a0632073c0450106039c0c58d15232208d404980f1083a4b4c447808681e346444418c8b0d8a081457140e781061f7c28687dd191610740c582f9010e1d0c42791910452080412781e9066a460c14987a3244a05cc204818080ef0bbc15b807705fa04bc8ed834d058a050c28640db810600fc089818b0e8601141808141027a036c014814700ae17a48c883d30242481420780e701e20eea0a0c45b033e205c2828307049d044e3a182fb0816044c734829b232209cc80c413d8e86)))) (q (q (ReplayFast.packedGroup 6 0x422053c03f001a00fc00480e102b2040406f80a7015a02ec7688a0f0f520dfc3a940bb82b2037c34688030e8603843dd8783028e00a402b815b03f204d4034c7430cce04443ba824f050249d418c8068814f00fc07087810202037c1a483e9014e0dfc86840a7807e037c0808349000224f4084800901c2209423a81590f921e0c0ad81f9037203cc05d80a6800f001c133411d800e0db2039c00700e500de0038036804f001c013411b800e4eea08ac00709e5044e00381a0821f001c9c0410d800e4c5a007c007001d042e0039264820f001c84640f9800e0572074c00702390396003811481bf001c08740d1800e042a059c0070fed02b62e180b3005a0c6416580ac8177001c087810106920fa40a780c7019621ac0e890d1141e02ec0fd87a90541032e3e48312818f0fa435080c1273102ce059802d240e38c41e9826b0612019c1628345019102ce1a587d301a102b61698216814f0104074409f85ee18fa04bc7bb0a961d0c40187b30f621e0472392db02dd022616287b88013001c01f808902b20414070810f0012047c3de869b10d2283c080831d02121e24894815a8113025c01f809f0112026e45b809a813f001c01f80e1021e002408f87bd020204fc0658bfd039a3c2204dc1dd0019025e003803f01c2043c004811f0f7a041404481bf0d2621a450787a9020247cc3a986971aca07f40ca4089800e00fc0708101020a002408f8089141e1ea408787bd01c237bc3a8815b0f120732044c007021e1ef48f8818b000e043c3de8fc710d60d241ed800d01ca0aec7648273015a42a2004c009007e04143c081cd01c2001c0ac81090c3a043c34d81010f0645cc0ad407f919607146fc82b50136012a03dc6a30a9d017e1fd86a5018e4e62028c0f7155e026a016c145182e02ca004c03f03c600fc082810101c200243c0802d0315011e10d824e805b001c31e810f043203dc0ad804b005637e434982ff027d00ae17e82b70c25002601f810501e61e04084810101c21e0c004815a803b0d5c162805480330bf403d4007800e00fc00c808903160be4028801d04124644012cd2f0019007600e80a7003202240c5807f000e014420a80970105007600c8089000e062c16d80508033022401f80a7008e00fc00c805f000d006601f8007003203cc00e81e103710076003809f007e029c023818b007e0064079807f000e37e47e5804b004a1b547578c62803300fc00c81050056029c00e8046805700fc06f8006803b029c00381fd003a062a00cc03f020201fc0ad80e103f20034015803f020201fc0ad8377014e056400c81bf0059029e01f80a7000d03a64a882e481bf22ac0b440d78c36074c13e8beb01ee0e3c2c98fb2814f097c0064089807e0784003407f807e001c04f818b00df0eac006405f831e0032023c00d005b00fc0ac800701ae011c39e818b005a017c1c7807f02fe205c3b684370a8d017e023873d031600fc06b8159005a04143eb86c101e601bc15b81ed0a060b1402f922b09aa0f04083406f807e040408f86db0d121dec89b810918ea271c7e6402d807e1b0439e80df0fae047c00385c3078e029c01690691a5e03cc1088a250db6035403084170a4e48e497182490d0e04247e68089138d011e06b803f0202062c023803f02b60384003806f071e021c03fc6d500fe06c2037c03f020a07e43608159023e053c07981d31af203141bb8711003237fc7ea87bf0f8201bc4ac895312b6257434e8641074e0d246108e6f18e2321c4e689891ae21d5426284f10a5603a437086df0e163e6431440e981d22244220859f0b0503a64138dc702ed011e0c580d7000e170c1e380470e861c8404385030c66091c0d685bd1e5d035e00383ab0315028e1cd81c101ae04b204bc38505f2025c051402d8642001c3be9055148a138c160802c81bf001c20284491d921faa054c43706a5029e3eb80071b2e10e427180d5148a30741229054812f025c21b859081470e1417c8097086e064494a829c812f1d0c3cc8cd5015a383a04ad191030a01fe06f8e1280fb1dcc0af406f800e10142248a6906023b247788f0b04e201bc0a58145029a0aec008850d00ce1d243d885970219018e15b83c100c501de2e1925d109d018e125834d0296004202fc2b7058a140c25c40458e862d6c427850301f100ae0128006803b18c42e1892f14ce1afc00386d904f210dc00882370746151c00e824718ba084c75490f8803b001c13c84370c62170c4978011046e151c1d186bf0be2299c461807f10f9005e13c86310b8638b434040078106007439d8017000e011440a877b0efa05fa00ec007002e011402f803f003a078c0ac810506d2047c30e810901c204fc065878909fa056c0fc82df005624f4121821b0e4a0032015c1f90bad00760038045007e041402f8159027e005c1b4802b012a05ec10f8789003a0032015c00700be00fc022801706d200ac003804d807e078a015c105005624f44bb898f138e27a407181bf02b20414344813f009a031c1f88c78809b04c40ac811f037e041434486230bc60384443800d102a01342d287bf1fbe20e402cc2af0e6d01360a7804d00b20424097878904360ca40ad4059899645d42d382dd17c100ae0df81590d12038409f8c7519b6059412690250bb60424015878902b63dd40518348805703840158cdb19ae) (q (ReplayFast.packedGroup 6 0x170c3188c04802b0aec09b400b8326000c01f811f01be001c09f810100461df40ad82df006e0d240058977234a10ac00a4037800600fc08f8007027e040406f800125390056003807480170c04003803f027e040406f8ca7002a3604082800b0d360562011c003007e047c06f8007032a04fc0808009004203842e1863104f21ef44118bfd21a210f44978d6502b6283c50a81f3002202e410c87a912ae23c415580f30ea2069c77291070976008c2fd84f90d0e0b5437181171ee50096068806c802f0ccc01b400b820a037c003813f0202360432f800d0d0e0bf415b800b058a0d5a00ac10101be0004012834880171cf417e80a700c6015474682071ead001e005800700ba00fc00b814b0efa005200bc003007e001c02e800b06b604040048279086e0d4c180806f0691002e00b803f0d82002c0ac8003000e017408f810101be11d43be815b00fe0ddc3bd91c1037204241a481050b4e187400088db0d36271c4f48a0f210e1c6c7cc89ad0dc21b7c91885ee8017002c00bc00701c60172005c03f01be000c08f80e10f7a00240ac800700ba04042e180170212169c0dc807f02b6002c1d583490a42302200bc00700ba00fc3c49013002b01fc0ad4007807e005404d803f001a008439d8015037e00fc06f81590d1a000c08f8815002e041400384350dae0dd44e389d70799001e01f80df0006040400b810500be005401081bf02b21a3408f814f08ea0d24003800107d2016c08c8a0f138e28b405f89ad079a1a342d3861d13ae488438d85db0dba1e6c0da84bd03e2098200bc015102a06fc01f80df02b21a340108017089e10d4694803b0dae05443dd872d1ee6149c3e64017807e0564001811f00421dec08485a7002a06fc06f868d02020d24000811912c2271c05c80e302620c2c00b80f302e23f3438d86d702063b34215819b008e0cf200bc73b1b4e170c3bd81bf0c6e410c470809109c61df422b8eff023a00e402581c12735005601f81010102062c03e8017001a1124180877d013a036c00a8e1301fa1bcc0224017807e02040c5807d029603cc3be815b0e12000c08f8101029e037c23a83490002246c00b810500be031408c81d10d261a8c3e2801907d60424076892b00820ab402740178102062c03e814b0e7600fc00682790b8618c44978011046e10dc0018e13051e416c06a835901f6183c476801705ce0e0a03ec18b0102000c01f811f0202037c00480e1037218c42e182790f7a24bc21b801100de0d24005815b03f237bc8688c2107b628444348687018209c4006406f81c2047c06f857f00de056a022c07d0441005606f8015020a1a4c39d814b089203cc0768d29018a33f42ee87bb135a015c507916d00d1005609d86310b860054022408d811a003204ec2fd0e7a029c032836f0fb60b1416983190139029e15b82fd07e604d42264081800600fc08f810101be056405380e903161df40558349238203cc0128081020902ae0c5877d02b2037c00083e9138e02ac082869b145a046407980b9071e03dc3bd81090096169c30e8eeb024502ae06f800113d2271c4c7877d02b61d340ac86c1029e17540dc877b01e605c408480c70b4e01041488f9901b20ea405540d991121fec321406980d209c415c4081945a0f6c09440158c7a07143bd82790b860364201804b06320bb4030826301020f54009801524e604920a5c77d0ef60ac20a4ced110d21a4c5cb4143856e0bf45ef413d84d60fca04ec401013a3b2402a413b8602170c6974137827a10fc0084135856e1082090c693068e21a203fd2a1075a0402001c00300fe00fc1c8407f807e078c3bb803f00061e0c10f810106ee03cc0dc8008806b00d403f40038eee000a089c0730019009618085c3004904461a2834b00cd000e01f81e3007e0384080814f01be008438480090baa062c36085c30c6209e43c0892f0212203c008823705020354088813f032a044c1a48001086625dc23e81a50f06056c0fc8f751aee484c16c895912a600343e3868702c630844798f01108618043aa8de10b72183c25d869106aa17ec0e78002822300fc08886c082270c042e1827902e6067c63e83528223002401082790c62170c01f800d07261d0c497843707f200442818e9b05d603541ac88ed01f503061ea9059229102ee2248dec811b1d0c01782d5027a10fc0908010804300fc0538021001a00cc0688d66804300fc0ac80a701c2003423a80df037e0404019811f0f7a08fc5078a110f5239bc6f7815b015e02343de823f141e1ea43a98a0912162844737868d23e636d46d982af004102be3469211022e23da036cd7b0a9a428482281128043169c03684bf0041029e01f81590202038406f814f00121b04053813f032a02ec08f87bd17fa208c5078a13142a056c4ab89cd11e206ac0c58d65062a08642e180b903f603cc0d98f110182223421d85d3015e3d1c30d8ed6815b1eec0068781015902ee05380e5007e04043c1813f01c2037c0ad809718a502b6401874300521ec47238142814f00fc07080a702020024088800d01be047c3de815b02b202b41a485c305c602ea094c4490602470433383d11d820a5424e40bb8e863b4405d812184e205241628424822303840ac80ad0692002c0c540bb90d23b443438062815b037c08f87bd000238e44f4815b03160eac3c485211b6a) (ReplayFast.packedGroup 6 0xfc00f80e1000600240168781021200bc0e681050d26017c4348a0f135a176c006802b020d00be01f800f020a05640a48cf7049900b601f8009027e007c00680e30f0601cc0ad878102120734015803f001e0904070801f001a01cc38487c7020a000c349882501e6041c1be80410bb6030c4d780cb13263dfa015c03f014604640a080448013003c01f8009003e0414001869310d2283c4d6800f007e007c08280030d2603843c18781009604240e6824d0bb617840ac861b020e02e487d4009807e003c120801f001a1e040e681090f06056c07186c1100603843e387c90f76032423a810500061a4c4128111011e015c0ac856f0692093436d861d135226bc63a89ad01621a2c638890b1326271c06584411ae2277c44886610e2a24ac0388529036a12a48324003807e000c019802b0f06003415b87430012140c017402b807e0adc01e800c800700fc019800302860adc31e80e70056141428180f525ee0d843b7800d101e06fc016918d244a11ac1664033807e000c09f801f022500264018743056e0bf430c877512da179c1a680090f6500be08e884e800706fc0c580c9000600fc007801f020a056434d87810212073430e800d00761eec168401f8eee00fc0f1818b0f0200bc00f80350156013c2e1805500ee213c35e91e6805f00fc00f808d0069007e0c5803f001e056400f80f3006a00cc09f81b301ca1b043c080ad02e200bc768868d0db640e201ac03f0d82064c01f80350f02013c0064035807e003c1a486c1003e03cc0ac878302b600d409f80e506fa025c863403583161e0c064811f00a1007e01f81e3007e007c034800c803f062c026815d006a007c0c54035809a00fc36080350325013602681b8806703dc05384490cce033c05d4017902a00cc055801680d702ac6f28151014a01ac3ec80a91ea5031e06e80ab01a20f440a292bc8153031c077409ba7a6009a016c09b015200b2049c743020202ac092815f026e3d9c1f98093063100b6055802d050a026a03bc0772291048e0df80ab0e8601ac40a8157023634a409184630025049605382bb04e6324c764832b10820c6204ac743012901a60558dd080af1d0c0538057028e01a2088c0c9000500be2e180ab012a01dc0a58745029a00ba05dc0a701761e640924101889609c409c402580660092067cec1019d01ae0558743102a051c0ab402f820204440178152803f007c0358e08812b02ac017884e80030254000407780ee00020b1cf790001057e0f3800081e303c4000415d877e000200fc01f0001055e4cd8000829f1eb4000414ba3b6000209dc62f000104e619f8000826b0a1c000412d841e0002094c609000104962fe800080d701ac00041238932000208fc26d000103360668000823b1bec000411989be000208bcf690001041e0ed800082073c1c00041018512000207ed397000103de4ee800081df2aac00040ed99d60002075c93b0001037e756800080f301e400040dda21a000206cc10700010356900800081a7460c00040d199960002067c399000103261c28000818f037400040c585f20002060c32f000102fe19b800081570bec00040a9880e0002053c3ff00010296104800081470e2400040a1873e000204ec1b7030e060c331409b87e6000417d802d01360aec0648137058211ca04dc001005a09cc649874b221a1f4c0fa404580020be402240998fb200ea049c81705a629da048c279011d0176042881704e901167d882c70126320474a8235232203dc6558044806b00043c08ead19d6012464088988007000417c803500061e0c047880d0a0a1bbc3bb8dc523220172047c00105f202a2045c303019d0206000930504ed01fe1d58086809300041c3822f19d608641408049011603ea03ec02f007901d627e82b7061a034a037c0a10001011e40a804680db000430d80a303a9017e40580ef159d0176052805b80020e1417c8355193e18642298e9a80ab00042e191db0c6217c404c86bd011d014646e8000809f00042e188030e8618c413c8569125e305c1fc850322e20262023c0010b861d0c8ed8d150f6603ac2f38280808b000426f8093046a094c0668fe6807b3454000403b80020e1417c82f7015100e62e18c5d01b603f47098174806f10c48fc400b856e1cf40054023800234fc02882b0804300041c282f900c2104c79b927f05e9002e70f800080130bcc60b400785a61662001c8cb0002170c3188569125e000c21b84510dde35140ab872f0d7a08145064003800200f41c285c30c6215a41d181c300ca065c39782c90bd10006003803f020204fc0dd8021007e000408281010006001c011813101be04fc00586c1037e1a4c77780c501e602e40ca91b5142a23c4004811f0ef618f43be815b0272012c16f8a830259000600080090e7600fc00586c1006e05642e186310de23bd42818610806f00fc004877b0212002c36080010e76008c09881bf0006047c003813f0202037c34685a71b023bbc50980b9139a05ac07985c30c6e410c26d8ef4800300fc1a48007027e040406f800112ee000c08f8023026210b47cf815b0efa0022011c03f0016038c3604021807e002c3608007000603446b3800c8013001c01f813f0006047c08080df01c22ff45078021032a255c18b80b9000e00fc09f8003023e040406f80e117fa283c3d487bd0012))) (q (q (ReplayFast.packedGroup 5 0xb7c32980a324aa009c37b8011085613ec2cc853b08fe1c946e281a5069e033409340058012003c001803f000203843de81bf02b21a341a4802d02b6038c09885d9027e077440a874309fa04bc30b85e70a4e1ecc47b811b0abe1b5c03389f51d9a0a9422b848b04460302000c003005a021c01f86c1000e00040ac80db0725000601f8009001e090400086c101c21ef4016815b047e1a3436d925b141e27a43d48069020a048447b80af23e601ec3a984c50a5207bc0fb899d000a04cc0294007807e0024007800101560384016815b003200bc09f801b002a10ac00383650e060f6c014808b12ce00cc3cc826b04e6059c08b83f3003900a640c80288067001c0558967027a00ca014c00301561d0c014827125ae02243dc814d0582010c0594033800603e404581bd08e1001e01f845b033e022c27d88170b5e001a00ac03f0012003c016815b05be038406382d7002a1fe47098ebb07b60fb200ac0c705ae02ac3a187ef1a5209c400a401b801e00fc1208009005a056c00c802f027e0b7c08280010d8203843de8159246a283c5088a151a0e39bc4788dd519521fe43fe812f0436006c0cc8365154e1b9200dc00309fa1d0c03a905b0036027a017c0030002024c080815f0037043c0314019812a00060008003005a021a000c03f0d8200bc01980190692062c001803f0012003c08280e10f7a47c450789ad0f521a4c016815b018a032406d80012026056406b80f30db633f42ed80b504a202f4262801a8067002401f800f06921b0407087bd005a056c09f843307c6313438187f906ca0df40d880f2803300fc01786c1007e00641c98003056e032401d808f021e0b2c125402f801e002401f83490d8203843de802d02b600bc0848033027e10cc5ac83e305be28443818e6f06ca0df46d980f300560562019c003005e01fc0c5402f805e00e40c5402f80fa062a016c77d0006003c004803f005e06fc070802d02460414349878902120c7461d81590c36089437890a11d9900b60078009007e000c070802f102a06fc0168743006604143498869141e1ea44d687890212073418e8c3b1ffa17840ac861b020e07ac05c8443044a028437880bf021a01840854033805e1d0c01986f11b4e18c40784033800600fc0078009005e20543a18789022a042407081bf110e00b40ac823f0b4e27fc34680eb1422284c07981711cde273438d8db30c4606a402c402f8efa00cc0c5822f049e00ba019c18b0f1203b406f819d1c260124001878900fd00be01f819f01bd00b6004800f007e1ef43be80e0803f00fc0048b0f027d003607d808123220a0a004c2bf00071ddc01f825b001e) (ReplayFast.packedGroup 4 0x38c00387bb0fb23d4c3ed875f00da002c36b8ecd08ae122c06c80d2801700c400740078002000c0168005808e01ba001c18b001e00fc3608349005a056c0018005027e10cc1f18007001604145758a1511e2007c01580f280171d0c028400780160002002c003000a032406280010046023c03c80850dde464402d800d0ec20352002c0c90121000e001803f001e002436083490002056407480050212001c09f83e30022041400586db04b9004601f86c1007e003c0ac807d0d1a0004016815b025a03cc1be904e800f000c01f800f001204240ac8001004204ec04c868d0db6001c08283d901fe09744e483db135a30a409a4007800204ec7a980c909c6058c047806500b900163bd8001800600b4000800500224284003872509f6021a003c00f001200fc00180e10002001c221813f005a056c008842b000a117c1b2870307b6118c2308815037e1d0c2f382390f66040c08d80128023000c00080070886001405588150e86026a003c001000a038c0128005015600040168743014e040422784351dee3b247704005800600b4043800f007e00241a48001110e03843de802d02b60014221813f16b20f8c6268a11142a39bc4788ca90cae166c2bb8131000e03cc1be8037016e1cda003c009007e000c40a83e5018a00b40ad8443027e)) (q (ReplayFast.packedGroup 3 0x904016815b0002000c0038887037e01ac0828693001601bc3dd8f5310d205545078a11141228546838e6f121623c4002813f002e0d9416f842b21421204909856f0ef604246548db31baa168c02983eb13ca24ac40081610139002e00380030002117c0028016800f002401f800f005a056c002813f05be000c0558001078a46dc6e880fd04e6041411a823312ce06641b290ce800b000c05380ab000246dc6f28dd10252053c0954003801200fc007802d02b6001c09f82df000a000c1a480e302620d947b640058002000c01687bb01c60012003c009007e0004001877b0212110c0ac85a703ba00b40258815037e) (ReplayFast.packedGroup 0 0x20c007803f0012)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h53 h58 h59 h64 h107 h115 h116 h122 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2832 u51 51) u53 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z3863,Z873,Z873⟩,Z1509,(R u107 Z2200 107)⟩,⟨⟨(R u71 Z311 71),(R (R Z3207 u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z3953,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1612 u64 64),(R Z2326 u125 125)⟩,⟨⟨Z527,Z3380,Z527,Z527⟩,⟨(R u121 Z1255 121),(R Z4027 u53 53),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u115 Z1784 115),Z2424⟩,⟨⟨Z686,Z3620,Z686,Z686⟩,⟨Z1394,Z4101,Z1394,Z1394⟩,(R u7 Z1978 7),(R u116 (R u115 Z2679 115) 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u115 Z2850 115),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z3886,Z919,Z919⟩,Z1529,Z2236⟩,⟨⟨(R u1 Z379 1),(R Z3262 u123 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z3973,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1639,Z2345⟩,⟨⟨Z569,Z3437,Z569,Z569⟩,⟨Z1298,Z4045,Z1298,Z1298⟩,(R u116 Z1839 116),Z2466⟩,⟨⟨(R u71 Z732 71),Z3688,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1416,Z4121,Z1416,Z1416⟩,Z2022,Z2729⟩⟩,⟨⟨⟨Z161,(R u116 Z2898 116),Z161,Z161⟩,⟨Z963,Z3914,Z963,Z963⟩,Z1549,(R u107 Z2258 107)⟩,⟨⟨Z433,Z3305,Z433,Z433⟩,⟨(R u71 Z1148 71),Z3989,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1698,Z2368⟩,⟨⟨Z612,Z3512,Z612,Z612⟩,⟨Z1350,Z4063,Z1350,Z1350⟩,(R Z1900 u69 69),(R u121 Z2523 121)⟩,⟨⟨Z777,Z3756,Z777,Z777⟩,⟨Z1456,Z4149,Z1456,Z1456⟩,Z2063,Z2766⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u116 Z3098 116),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1031,Z3936,Z1031,Z1031⟩,Z1575,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z469,Z3321,Z469,Z469⟩,⟨Z1184,Z4009,Z1184,Z1184⟩,Z1733,Z2392⟩,⟨⟨(R u6 Z647 6),Z3574,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1378,Z4082,Z1378,Z1378⟩,(R u70 Z1944 70),(R u116 Z2583 116)⟩,⟨⟨(R u65 Z830 65),Z3820,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1484,(R (R Z2142 u41 41) u58 58),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2836,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3873,Z880,Z880⟩,Z1513,(R u107 Z2207 107)⟩,⟨⟨Z315,(R u59 Z3228 59),Z315,Z315⟩,⟨(R u6 Z1071 6),Z3957,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1619,Z2330⟩,⟨⟨Z550,Z3386,Z550,Z550⟩,⟨(R u121 Z1261 121),Z4031,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1812,Z2435⟩,⟨⟨(R u7 Z697 7),Z3644,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1404,Z4106,Z1404,Z1404⟩,(R u71 Z1993 71),(R u116 (R u115 Z2683 115) 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2863,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u115 Z928 115),Z3900,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1533,Z2240⟩,⟨⟨(R u65 Z402 65),Z3293,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1105,Z3977,Z1105,Z1105⟩,(R u1 Z1653 1),Z2354⟩,⟨⟨Z577,Z3469,Z577,Z577⟩,⟨Z1309,Z4049,Z1309,Z1309⟩,(R (R Z1875 u5 5) u53 53),Z2473⟩,⟨⟨Z746,Z3707,Z746,Z746⟩,⟨Z1420,(R Z4135 u53 53),Z1420,Z1420⟩,Z2033,Z2738⟩⟩,⟨⟨⟨Z189,(R u121 Z2942 121),Z189,Z189⟩,⟨(R Z977 u52 52),Z3918,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1561,Z2262⟩,⟨⟨Z443,Z3309,Z443,Z443⟩,⟨(R u71 Z1155 71),Z3993,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1705,Z2374⟩,⟨⟨Z619,Z3519,Z619,Z619⟩,⟨Z1356,Z4068,Z1356,Z1356⟩,(R u6 Z1909 6),(R u121 Z2531 121)⟩,⟨⟨Z787,Z3760,Z787,Z787⟩,⟨Z1465,(R Z4158 u53 53),Z1465,Z1465⟩,(R u121 Z2100 121),Z2771⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z3941,Z1037,Z1037⟩,Z1581,Z2303⟩,⟨⟨Z474,Z3331,Z474,Z474⟩,⟨Z1194,Z4013,Z1194,Z1194⟩,Z1743,Z2410⟩,⟨⟨(R u6 Z653 6),Z3593,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1382,Z4087,Z1382,Z1382⟩,(R u70 Z1950 70),(R u116 (R u115 Z2624 115) 116)⟩,⟨⟨Z840,Z3827,Z840,Z840⟩,Z1488,Z2152,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z892,Z3877,Z892,Z892⟩,Z1518,(R (R u107 Z2217 107) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3235 u61 61) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),Z3963,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1625,Z2334⟩,⟨⟨Z554,Z3415,Z554,Z554⟩,⟨Z1283,Z4035,Z1283,Z1283⟩,(R Z1823 u52 52),Z2450⟩,⟨⟨(R u71 Z717 71),Z3654,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1408,Z4111,Z1408,Z1408⟩,(R u71 Z2000 71),(R u116 Z2688 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2881 u52 52) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z3905,Z935,Z935⟩,Z1537,(R u107 Z2250 107)⟩,⟨⟨(R u65 Z409 65),Z3297,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1124 7),Z3981,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1679 65),Z2359⟩,⟨⟨Z584,Z3491,Z584,Z584⟩,⟨(R Z1318 u122 122),Z4054,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1881,Z2483⟩,⟨⟨Z755,Z3713,Z755,Z755⟩,⟨Z1426,Z4139,Z1426,Z1426⟩,Z2045,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u59 (R u57 Z3000 57) 59),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u116 Z990 116),Z3925,(R u116 Z990 116),(R u116 Z990 116)⟩,Z1565,Z2266⟩,⟨⟨Z453,Z3313,Z453,Z453⟩,⟨Z1167,Z3999,Z1167,Z1167⟩,Z1718,Z2379⟩,⟨⟨(R Z628 u69 69),Z3546,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1370 u123 123),Z4073,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1923 6),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u1 Z795 1),Z3764,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1476 u125 125),Z4162,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2107 121),Z2781⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3183 u58 58) u61 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z3945,Z1045,Z1045⟩,Z1585,Z2309⟩,⟨⟨(R u107 Z504 107),Z3339,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1207,Z4017,Z1207,Z1207⟩,(R (R Z1770 u43 43) u51 51),(R u107 Z2414 107)⟩,⟨⟨(R u70 Z668 70),Z3611,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1386,Z4091,Z1386,Z1386⟩,(R u7 Z1962 7),(R u115 Z2636 115)⟩,⟨⟨Z850,Z3831,Z850,Z850⟩,Z1493,(R Z2164 u122 122),Z2802⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u115 Z2845 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z3881,Z897,Z897⟩,Z1523,(R (R u107 Z2222 107) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3257,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),(R Z3969 u53 53),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1635,Z2340⟩,⟨⟨Z559,Z3425,Z559,Z559⟩,⟨(R (R Z1293 u25 25) u58 58),Z4040,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u116 Z1828 116),(R Z2460 u64 64)⟩,⟨⟨(R u71 Z726 71),Z3661,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1412,Z4116,Z1412,Z1412⟩,Z2005,(R u116 Z2692 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2885 u52 52) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z945,Z3909,Z945,Z945⟩,Z1541,(R u107 Z2254 107)⟩,⟨⟨Z421,Z3301,Z421,Z421⟩,⟨(R u71 Z1139 71),Z3985,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1687,Z2363⟩,⟨⟨(R Z601 u5 5),Z3501,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z4059,Z1322,Z1322⟩,Z1889,Z2487⟩,⟨⟨Z763,Z3737,Z763,Z763⟩,⟨(R (R Z1451 u25 25) u61 61),Z4144,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2059,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3078 u52 52) u58 58) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z3931,Z1004,Z1004⟩,Z1570,Z2275⟩,⟨⟨Z460,Z3317,Z460,Z460⟩,⟨Z1174,(R Z4005 u53 53),Z1174,Z1174⟩,Z1725,Z2384⟩,⟨⟨(R u6 Z638 6),Z3568,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1374 u123 123),Z4077,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1935 70),(R u116 Z2570 116)⟩,⟨⟨(R u65 Z821 65),Z3782,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1480 u125 125),Z4166,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2135,Z2785⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3200,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1054 u69 69),Z3949,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1608,Z2317⟩,⟨⟨(R u107 Z513 107),Z3373,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u121 Z1246 121),Z4021,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u107 Z1777 107),(R u107 Z2419 107)⟩,⟨⟨(R u70 Z676 70),Z3616,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1390,(R Z4097 u53 53),Z1390,Z1390⟩,(R u7 Z1971 7),(R u116 (R u115 Z2675 115) 116)⟩,⟨⟨Z860,Z3859,Z860,Z860⟩,Z1499,(R Z2168 u122 122),Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u115 Z2833 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z3864,Z875,Z875⟩,Z1510,(R u107 Z2201 107)⟩,⟨⟨(R u71 Z312 71),(R (R Z3209 u122 122) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z3954,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1613 u64 64),(R Z2327 u125 125)⟩,⟨⟨Z528,Z3382,Z528,Z528⟩,⟨(R u121 Z1257 121),Z4028,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u115 (R u107 Z1786 107) 115),(R u107 Z2425 107)⟩,⟨⟨(R u7 Z688 7),Z3632,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1395,Z4102,Z1395,Z1395⟩,Z1979,(R u116 (R u115 Z2680 115) 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2856,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z923 u51 51),Z3896,(R Z923 u51 51),(R Z923 u51 51)⟩,Z1530,Z2237⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R (R Z3263 u123 123) u125 125),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1100 70),Z3974,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1640,Z2346⟩,⟨⟨Z574,Z3439,Z574,Z574⟩,⟨Z1300,Z4046,Z1300,Z1300⟩,(R u116 Z1841 116),Z2467⟩,⟨⟨Z735,Z3689,Z735,Z735⟩,⟨Z1417,Z4122,Z1417,Z1417⟩,Z2023,Z2730⟩⟩,⟨⟨⟨Z162,(R u116 Z2902 116),Z162,Z162⟩,⟨(R Z973 u52 52),Z3915,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1550,(R u107 Z2259 107)⟩,⟨⟨Z434,Z3306,Z434,Z434⟩,⟨(R u71 Z1150 71),Z3990,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1699,Z2369⟩,⟨⟨Z613,Z3514,Z613,Z613⟩,⟨Z1351,Z4064,Z1351,Z1351⟩,(R Z1901 u69 69),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z781,Z3757,Z781,Z781⟩,⟨Z1459,Z4150,Z1459,Z1459⟩,(R u121 (R u107 Z2093 107) 121),Z2767⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3101 u122 122) u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z3937,Z1032,Z1032⟩,Z1576,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z471,Z3323,Z471,Z471⟩,⟨Z1186,Z4010,Z1186,Z1186⟩,Z1736,Z2396⟩,⟨⟨(R u6 Z648 6),Z3575,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1379,Z4083,Z1379,Z1379⟩,(R u70 Z1946 70),Z2586⟩,⟨⟨(R u65 Z832 65),Z3823,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1485,(R Z2143 u58 58),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u115 Z2837 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3874,Z882,Z882⟩,Z1514,(R u107 Z2209 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u59 Z3229 59),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1073 6),Z3958,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1620,Z2331⟩,⟨⟨Z551,Z3388,Z551,Z551⟩,⟨Z1263,Z4032,Z1263,Z1263⟩,Z1814,Z2437⟩,⟨⟨(R u7 Z704 7),Z3645,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1405,(R Z4108 u53 53),Z1405,Z1405⟩,(R u71 Z1994 71),(R u116 Z2684 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2869,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z929,Z3901,Z929,Z929⟩,Z1534,Z2241⟩,⟨⟨(R u65 Z403 65),Z3294,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1110,Z3978,Z1110,Z1110⟩,(R u65 Z1670 65),Z2356⟩,⟨⟨Z578,Z3470,Z578,Z578⟩,⟨Z1312,Z4050,Z1312,Z1312⟩,(R (R Z1877 u5 5) u53 53),Z2475⟩,⟨⟨Z749,Z3708,Z749,Z749⟩,⟨Z1421,Z4136,Z1421,Z1421⟩,Z2035,Z2739⟩⟩,⟨⟨⟨Z190,(R u121 Z2943 121),Z190,Z190⟩,⟨(R u116 Z981 116),Z3921,(R u116 Z981 116),(R u116 Z981 116)⟩,Z1562,Z2263⟩,⟨⟨Z446,Z3310,Z446,Z446⟩,⟨(R u71 Z1156 71),Z3994,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1707,Z2376⟩,⟨⟨Z622,Z3524,Z622,Z622⟩,⟨Z1360,Z4069,Z1360,Z1360⟩,(R u6 Z1918 6),(R u121 Z2532 121)⟩,⟨⟨Z789,Z3761,Z789,Z789⟩,⟨Z1466,(R Z4159 u53 53),Z1466,Z1466⟩,(R u121 (R u107 Z2102 107) 121),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z3942,Z1039,Z1039⟩,Z1582,Z2304⟩,⟨⟨Z477,Z3333,Z477,Z477⟩,⟨Z1198,Z4014,Z1198,Z1198⟩,Z1744,Z2411⟩,⟨⟨(R u70 Z661 70),Z3596,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1383,Z4088,Z1383,Z1383⟩,(R u70 Z1951 70),(R u116 (R u115 Z2626 115) 116)⟩,⟨⟨Z845,Z3828,Z845,Z845⟩,Z1490,Z2154,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z3878,Z894,Z894⟩,Z1519,(R (R u107 Z2219 107) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3245,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1079,Z3964,Z1079,Z1079⟩,Z1626,Z2335⟩,⟨⟨Z555,Z3417,Z555,Z555⟩,⟨Z1286,Z4036,Z1286,Z1286⟩,(R Z1824 u52 52),(R Z2456 u64 64)⟩,⟨⟨(R u71 Z720 71),Z3656,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1409,Z4112,Z1409,Z1409⟩,(R u71 Z2002 71),(R u116 Z2689 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2882 u52 52),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u115 Z937 115),Z3906,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1538,(R u107 Z2251 107)⟩,⟨⟨(R u65 Z411 65),Z3298,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1127 7),Z3982,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1682 65),Z2360⟩,⟨⟨Z587,Z3495,Z587,Z587⟩,⟨(R Z1319 u122 122),Z4055,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1883,Z2484⟩,⟨⟨Z758,Z3715,Z758,Z758⟩,⟨Z1427,Z4140,Z1427,Z1427⟩,Z2048,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u59 (R u57 Z3003 57) 59),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u116 Z992 116),Z3926,(R u116 Z992 116),(R u116 Z992 116)⟩,Z1566,Z2267⟩,⟨⟨Z454,Z3314,Z454,Z454⟩,⟨Z1168,Z4000,Z1168,Z1168⟩,Z1721,Z2380⟩,⟨⟨(R Z630 u69 69),Z3563,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1371 u123 123),Z4074,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u6 Z1924 6),(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u1 Z798 1),Z3776,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1477 u125 125),Z4163,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2109 121),Z2782⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,Z3946,Z1048,Z1048⟩,Z1586,Z2311⟩,⟨⟨Z506,Z3341,Z506,Z506⟩,⟨Z1210,Z4018,Z1210,Z1210⟩,(R (R Z1772 u43 43) u51 51),(R u107 Z2415 107)⟩,⟨⟨(R u70 Z670 70),Z3613,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1387,Z4093,Z1387,Z1387⟩,(R u7 Z1965 7),(R u115 Z2639 115)⟩,⟨⟨Z854,Z3832,Z854,Z854⟩,Z1494,Z2165,Z2803⟩⟩⟩,⟨⟨⟨⟨Z35,Z2846,Z35,Z35⟩,⟨Z898,Z3882,Z898,Z898⟩,Z1525,Z2223⟩,⟨⟨Z368,(R (R Z3258 u123 123) u125 125),Z368,Z368⟩,⟨(R u70 Z1093 70),(R Z3970 u53 53),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1636,Z2341⟩,⟨⟨Z561,Z3433,Z561,Z561⟩,⟨(R (R Z1294 u25 25) u58 58),Z4041,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u116 Z1833 116),(R Z2461 u64 64)⟩,⟨⟨(R u71 Z727 71),Z3663,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1413,(R Z4118 u53 53),Z1413,Z1413⟩,Z2011,(R u116 Z2693 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u116 Z2890 116),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z3910,Z951,Z951⟩,Z1543,(R u107 Z2255 107)⟩,⟨⟨Z424,Z3302,Z424,Z424⟩,⟨(R u71 Z1142 71),Z3986,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1693,Z2365⟩,⟨⟨(R Z602 u5 5),Z3505,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1339,Z4060,Z1339,Z1339⟩,Z1890,(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z771,Z3738,Z771,Z771⟩,⟨(R (R Z1453 u25 25) u61 61),Z4145,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2060,Z2753⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u116 Z3095 116),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1005,Z3932,Z1005,Z1005⟩,Z1571,Z2276⟩,⟨⟨Z463,Z3318,Z463,Z463⟩,⟨Z1176,(R Z4006 u53 53),Z1176,Z1176⟩,Z1727,Z2385⟩,⟨⟨(R u6 Z641 6),Z3569,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1375,Z4078,Z1375,Z1375⟩,(R u70 Z1938 70),Z2573⟩,⟨⟨(R u65 Z824 65),Z3783,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1481,Z4167,Z1481,Z1481⟩,(R (R Z2138 u41 41) u58 58),Z2786⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3204,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1055 u69 69),Z3950,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1609 u64 64),Z2320⟩,⟨⟨(R u107 Z516 107),Z3375,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u121 Z1249 121),Z4023,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u115 Z1778 115),(R u107 Z2420 107)⟩,⟨⟨(R u70 Z677 70),Z3617,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1391,Z4098,Z1391,Z1391⟩,(R u7 Z1974 7),(R u116 (R u115 Z2676 115) 116)⟩,⟨⟨Z863,Z3860,Z863,Z863⟩,Z1500,(R Z2169 u122 122),Z2814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2834,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3866,Z876,Z876⟩,Z1511,(R u107 Z2203 107)⟩,⟨⟨(R u71 Z313 71),(R Z3210 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z3955,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1617,(R Z2328 u125 125)⟩,⟨⟨Z542,Z3384,Z542,Z542⟩,⟨(R u121 Z1258 121),Z4029,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u115 (R u107 Z1789 107) 115),(R u107 Z2427 107)⟩,⟨⟨(R u7 Z691 7),Z3635,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1402,Z4104,Z1402,Z1402⟩,(R u71 Z1988 71),(R u116 (R u115 Z2681 115) 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z924 u51 51),Z3897,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1531,Z2238⟩,⟨⟨(R u65 Z396 65),Z3291,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z3975,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1644 1),Z2348⟩,⟨⟨Z575,Z3441,Z575,Z575⟩,⟨Z1301,Z4047,Z1301,Z1301⟩,Z1847,Z2470⟩,⟨⟨Z739,Z3690,Z739,Z739⟩,⟨Z1418,Z4132,Z1418,Z1418⟩,Z2025,Z2733⟩⟩,⟨⟨⟨Z187,(R u116 Z2903 116),Z187,Z187⟩,⟨(R Z975 u52 52),Z3916,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1559,Z2260⟩,⟨⟨Z437,Z3307,Z437,Z437⟩,⟨(R u71 Z1152 71),Z3991,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1701,Z2371⟩,⟨⟨Z616,Z3515,Z616,Z616⟩,⟨Z1353,Z4065,Z1353,Z1353⟩,(R Z1902 u69 69),(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z784,Z3758,Z784,Z784⟩,⟨Z1460,Z4151,Z1460,Z1460⟩,(R u121 Z2096 121),Z2768⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3158,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z3938,Z1034,Z1034⟩,Z1578,(R Z2300 u61 61)⟩,⟨⟨Z472,Z3327,Z472,Z472⟩,⟨Z1187,Z4011,Z1187,Z1187⟩,Z1741,(R Z2408 u43 43)⟩,⟨⟨(R u6 Z650 6),Z3589,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1380,(R Z4085 u53 53),Z1380,Z1380⟩,(R u70 Z1947 70),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z835 65),Z3825,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1486,Z2145,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u115 Z2838 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z886,Z3875,Z886,Z886⟩,Z1516,(R u107 Z2211 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u59 Z3230 59),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z3961,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1622,Z2332⟩,⟨⟨Z552,Z3390,Z552,Z552⟩,⟨Z1269,Z4033,Z1269,Z1269⟩,Z1817,Z2444⟩,⟨⟨(R u7 Z706 7),Z3651,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1406,Z4109,Z1406,Z1406⟩,(R u71 Z1997 71),(R u116 Z2686 116)⟩⟩,⟨⟨⟨Z88,Z2875,Z88,Z88⟩,⟨(R u115 Z931 115),Z3902,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1535,Z2242⟩,⟨⟨(R u65 Z405 65),Z3295,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z3979,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1673 65),Z2357⟩,⟨⟨Z579,Z3472,Z579,Z579⟩,⟨Z1316,Z4051,Z1316,Z1316⟩,Z1879,Z2477⟩,⟨⟨Z751,Z3710,Z751,Z751⟩,⟨Z1422,Z4137,Z1422,Z1422⟩,Z2039,Z2742⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z2944 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u116 Z986 116),Z3922,(R u116 Z986 116),(R u116 Z986 116)⟩,Z1563,Z2264⟩,⟨⟨Z450,Z3311,Z450,Z450⟩,⟨Z1158,Z3997,Z1158,Z1158⟩,Z1710,Z2377⟩,⟨⟨Z625,Z3531,Z625,Z625⟩,⟨Z1362,Z4070,Z1362,Z1362⟩,(R u6 Z1920 6),Z2541⟩,⟨⟨Z790,Z3762,Z790,Z790⟩,⟨Z1468,(R Z4160 u53 53),Z1468,Z1468⟩,(R u121 (R u107 Z2104 107) 121),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z3943,Z1041,Z1041⟩,Z1583,Z2306⟩,⟨⟨(R Z500 u43 43),Z3335,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨Z1200,Z4015,Z1200,Z1200⟩,Z1745,Z2412⟩,⟨⟨(R u70 Z664 70),Z3602,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1384,Z4089,Z1384,Z1384⟩,Z1952,(R u116 (R u115 Z2627 115) 116)⟩,⟨⟨Z847,Z3829,Z847,Z847⟩,Z1491,Z2158,Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u115 Z2843 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,Z3879,Z895,Z895⟩,Z1520,(R (R u107 Z2220 107) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3246,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z3965,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1629,Z2336⟩,⟨⟨Z556,Z3422,Z556,Z556⟩,⟨(R (R Z1291 u25 25) u58 58),Z4037,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R Z1825 u52 52),(R Z2458 u64 64)⟩,⟨⟨(R u71 Z721 71),Z3658,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1410,Z4114,Z1410,Z1410⟩,(R u71 Z2003 71),(R u116 Z2690 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2883 u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u115 Z939 115),Z3907,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1539,(R u107 Z2252 107)⟩,⟨⟨(R u65 Z412 65),Z3299,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1129 7),Z3983,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1684 65),Z2361⟩,⟨⟨Z590,Z3498,Z590,Z590⟩,⟨(R Z1320 u122 122),Z4056,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1884,Z2485⟩,⟨⟨Z760,Z3733,Z760,Z760⟩,⟨Z1428,(R Z4142 u53 53),Z1428,Z1428⟩,Z2051,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u59 (R u57 Z3012 57) 59),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u116 Z995 116),(R Z3929 u53 53),(R u116 Z995 116),(R u116 Z995 116)⟩,Z1567,Z2268⟩,⟨⟨Z457,Z3315,Z457,Z457⟩,⟨Z1170,Z4001,Z1170,Z1170⟩,Z1722,Z2381⟩,⟨⟨Z633,Z3564,Z633,Z633⟩,⟨(R Z1372 u123 123),Z4075,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1925 6),(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u1 Z804 1),Z3778,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1478 u125 125),Z4164,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2117,Z2783⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3198,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z3947,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1587,Z2313⟩,⟨⟨(R u107 Z507 107),Z3353,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1212,Z4019,Z1212,Z1212⟩,(R u107 Z1774 107),Z2416⟩,⟨⟨(R u70 Z673 70),Z3614,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1388,Z4094,Z1388,Z1388⟩,(R u7 Z1967 7),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z856,Z3854,Z856,Z856⟩,Z1496,(R Z2166 u122 122),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2847,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z900,Z3883,Z900,Z900⟩,Z1526,Z2234⟩,⟨⟨(R u1 Z370 1),(R (R Z3259 u123 123) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z3971,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1637,Z2342⟩,⟨⟨Z563,Z3434,Z563,Z563⟩,⟨(R Z1295 u58 58),(R Z4043 u53 53),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u116 Z1835 116),Z2462⟩,⟨⟨(R u71 Z729 71),Z3670,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1414,Z4119,Z1414,Z1414⟩,Z2016,(R u116 Z2699 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u116 Z2891 116),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z3911,Z952,Z952⟩,Z1544,(R u107 Z2256 107)⟩,⟨⟨Z425,Z3303,Z425,Z425⟩,⟨(R u71 Z1144 71),Z3987,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1695,Z2366⟩,⟨⟨Z609,Z3509,Z609,Z609⟩,⟨(R Z1343 u25 25),Z4061,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1892,(R u121 Z2519 121)⟩,⟨⟨Z772,Z3741,Z772,Z772⟩,⟨(R (R Z1454 u25 25) u61 61),Z4146,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2061,Z2764⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u116 Z3096 116),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1006,Z3933,Z1006,Z1006⟩,Z1572,Z2280⟩,⟨⟨Z466,Z3319,Z466,Z466⟩,⟨Z1178,Z4007,Z1178,Z1178⟩,Z1730,Z2386⟩,⟨⟨(R u6 Z642 6),Z3570,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1376,Z4079,Z1376,Z1376⟩,(R u70 Z1940 70),(R u116 Z2579 116)⟩,⟨⟨(R u65 Z826 65),Z3816,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1482,(R (R Z2140 u41 41) u58 58),Z2787⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3205 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),Z3951,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1610 u64 64),(R Z2323 u125 125)⟩,⟨⟨(R u107 Z519 107),Z3376,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u121 Z1251 121),Z4024,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u115 (R u107 Z1780 107) 115),(R u107 Z2421 107)⟩,⟨⟨(R u70 Z679 70),Z3618,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1392,Z4099,Z1392,Z1392⟩,(R u7 Z1976 7),(R u116 (R u115 Z2677 115) 116)⟩,⟨⟨Z868,Z3861,Z868,Z868⟩,Z1506,(R u107 Z2197 107),Z2815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3868,Z878,Z878⟩,Z1512,(R u107 Z2205 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3211,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z3956,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1618,Z2329⟩,⟨⟨Z544,Z3385,Z544,Z544⟩,⟨(R u121 Z1260 121),Z4030,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1799,Z2432⟩,⟨⟨(R u7 Z695 7),Z3641,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1403,Z4105,Z1403,Z1403⟩,(R u71 Z1991 71),(R u116 (R u115 Z2682 115) 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2862,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z926,Z3898,Z926,Z926⟩,Z1532,Z2239⟩,⟨⟨(R u65 Z399 65),Z3292,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z3976,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1647 1),Z2351⟩,⟨⟨Z576,Z3446,Z576,Z576⟩,⟨Z1307,Z4048,Z1307,Z1307⟩,Z1852,Z2471⟩,⟨⟨Z745,Z3696,Z745,Z745⟩,⟨Z1419,Z4133,Z1419,Z1419⟩,Z2028,Z2736⟩⟩,⟨⟨⟨Z188,Z2909,Z188,Z188⟩,⟨(R Z976 u52 52),Z3917,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1560,Z2261⟩,⟨⟨Z440,Z3308,Z440,Z440⟩,⟨(R u71 Z1153 71),Z3992,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1704,Z2372⟩,⟨⟨Z618,Z3517,Z618,Z618⟩,⟨Z1354,Z4066,Z1354,Z1354⟩,Z1905,(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z786,Z3759,Z786,Z786⟩,⟨Z1462,Z4152,Z1462,Z1462⟩,(R u121 Z2098 121),Z2770⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3178,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z3940,Z1035,Z1035⟩,Z1579,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z473,Z3328,Z473,Z473⟩,⟨Z1191,Z4012,Z1191,Z1191⟩,Z1742,(R u107 Z2409 107)⟩,⟨⟨(R u6 Z651 6),Z3591,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1381,Z4086,Z1381,Z1381⟩,(R u70 Z1949 70),(R u116 (R u115 Z2623 115) 116)⟩,⟨⟨(R u65 Z837 65),Z3826,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1487,Z2150,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u115 Z2839 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z3876,Z889,Z889⟩,Z1517,(R u107 Z2214 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3231,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1076 6),Z3962,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1623,Z2333⟩,⟨⟨Z553,Z3403,Z553,Z553⟩,⟨Z1281,Z4034,Z1281,Z1281⟩,(R Z1820 u52 52),Z2448⟩,⟨⟨(R u71 Z714 71),Z3653,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1407,Z4110,Z1407,Z1407⟩,(R u71 Z1999 71),(R u116 Z2687 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2880 u52 52) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u115 Z933 115),Z3904,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1536,Z2243⟩,⟨⟨(R u65 Z408 65),Z3296,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1120 7),Z3980,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1676 65),Z2358⟩,⟨⟨Z580,Z3479,Z580,Z580⟩,⟨(R Z1317 u122 122),Z4052,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1880,Z2482⟩,⟨⟨Z752,Z3712,Z752,Z752⟩,⟨Z1423,Z4138,Z1423,Z1423⟩,Z2042,Z2745⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u116 Z987 116),Z3924,(R u116 Z987 116),(R u116 Z987 116)⟩,Z1564,Z2265⟩,⟨⟨Z451,Z3312,Z451,Z451⟩,⟨Z1163,Z3998,Z1163,Z1163⟩,Z1716,Z2378⟩,⟨⟨(R Z627 u69 69),Z3545,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1365,(R Z4072 u53 53),Z1365,Z1365⟩,(R u6 Z1921 6),Z2560⟩,⟨⟨Z792,Z3763,Z792,Z792⟩,⟨Z1471,(R Z4161 u53 53),Z1471,Z1471⟩,(R u121 (R u107 Z2106 107) 121),Z2780⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3182 u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z3944,Z1043,Z1043⟩,Z1584,Z2307⟩,⟨⟨Z503,Z3337,Z503,Z503⟩,⟨Z1204,Z4016,Z1204,Z1204⟩,Z1746,(R u107 Z2413 107)⟩,⟨⟨(R u70 Z667 70),Z3609,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1385,Z4090,Z1385,Z1385⟩,Z1958,(R u116 (R u115 Z2630 115) 116)⟩,⟨⟨Z849,Z3830,Z849,Z849⟩,Z1492,Z2161,Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u115 Z2844 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z3880,Z896,Z896⟩,Z1522,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3247,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z3966,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1634,Z2339⟩,⟨⟨Z557,Z3424,Z557,Z557⟩,⟨(R (R Z1292 u25 25) u58 58),Z4039,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1826,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z723 71),Z3660,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1411,Z4115,Z1411,Z1411⟩,(R u71 Z2004 71),(R u116 Z2691 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2884 u52 52) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u115 Z942 115),Z3908,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1540,(R u107 Z2253 107)⟩,⟨⟨Z417,Z3300,Z417,Z417⟩,⟨(R u7 Z1130 7),Z3984,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1685 65),Z2362⟩,⟨⟨Z599,Z3500,Z599,Z599⟩,⟨(R Z1321 u122 122),(R Z4058 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1886,Z2486⟩,⟨⟨Z761,Z3735,Z761,Z761⟩,⟨(R (R Z1450 u25 25) u61 61),Z4143,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2054,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3052,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,(R Z3930 u53 53),Z998,Z998⟩,Z1569,Z2269⟩,⟨⟨Z459,Z3316,Z459,Z459⟩,⟨Z1172,Z4002,Z1172,Z1172⟩,Z1724,Z2382⟩,⟨⟨(R u6 Z635 6),Z3566,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1373 u123 123),Z4076,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1926,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3780,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R Z1479 u125 125),Z4165,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2132,Z2784⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3199,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z3948,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1589,Z2315⟩,⟨⟨(R u107 Z510 107),Z3372,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1213,Z4020,Z1213,Z1213⟩,(R u115 Z1775 115),Z2418⟩,⟨⟨(R u70 Z674 70),Z3615,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1389,Z4095,Z1389,Z1389⟩,(R u7 Z1968 7),(R u116 (R u115 Z2674 115) 116)⟩,⟨⟨Z858,Z3858,Z858,Z858⟩,Z1497,(R Z2167 u122 122),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u115 Z2849 115),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z903,Z3885,Z903,Z903⟩,Z1528,Z2235⟩,⟨⟨(R u1 Z373 1),(R (R Z3260 u123 123) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z3972,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1638,Z2343⟩,⟨⟨Z565,Z3436,Z565,Z565⟩,⟨Z1296,Z4044,Z1296,Z1296⟩,(R u116 Z1837 116),Z2464⟩,⟨⟨(R u71 Z730 71),Z3674,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1415,Z4120,Z1415,Z1415⟩,Z2019,Z2727⟩⟩,⟨⟨⟨Z141,(R u116 Z2896 116),Z141,Z141⟩,⟨Z962,Z3912,Z962,Z962⟩,Z1547,(R u107 Z2257 107)⟩,⟨⟨Z431,Z3304,Z431,Z431⟩,⟨(R u71 Z1146 71),Z3988,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1696,Z2367⟩,⟨⟨Z610,Z3510,Z610,Z610⟩,⟨Z1349,Z4062,Z1349,Z1349⟩,Z1895,(R u121 Z2522 121)⟩,⟨⟨Z775,Z3746,Z775,Z775⟩,⟨Z1455,(R Z4148 u53 53),Z1455,Z1455⟩,Z2062,Z2765⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3097,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3934,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1573,Z2285⟩,⟨⟨Z468,Z3320,Z468,Z468⟩,⟨Z1181,Z4008,Z1181,Z1181⟩,Z1731,Z2390⟩,⟨⟨(R u6 Z644 6),Z3572,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1377,Z4081,Z1377,Z1377⟩,(R u70 Z1941 70),(R u116 Z2580 116)⟩,⟨⟨(R u65 Z828 65),Z3818,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1483,(R (R Z2141 u41 41) u58 58),Z2788⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3206 u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z3952,Z1057,Z1057⟩,(R Z1611 u64 64),(R Z2325 u125 125)⟩,⟨⟨Z521,Z3378,Z521,Z521⟩,⟨(R u121 Z1252 121),Z4025,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u107 Z1783 107),Z2422⟩,⟨⟨Z682,Z3619,Z682,Z682⟩,⟨Z1393,Z4100,Z1393,Z1393⟩,(R u7 Z1977 7),(R u116 (R u115 Z2678 115) 116)⟩,⟨⟨Z870,Z3862,Z870,Z870⟩,Z1508,(R u107 Z2198 107),(R (R Z2829 u51 51) u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
