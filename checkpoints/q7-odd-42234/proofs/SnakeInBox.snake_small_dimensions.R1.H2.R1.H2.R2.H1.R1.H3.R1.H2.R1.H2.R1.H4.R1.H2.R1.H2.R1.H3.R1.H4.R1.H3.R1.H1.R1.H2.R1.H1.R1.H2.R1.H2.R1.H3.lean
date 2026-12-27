import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131951596797976) (lf 286739) (lf 286739)) (lf 837765199746654370) (lf 8265082710607389065360) (lf 141303419248833)) (node (node (lf 1695919) (lf 131954281152576) (lf 1695919) (lf 1695919)) (lf 103366241058964) (lf 6510338135) (lf 3473719)) (node (lf 7969822186296669536392) (lf 106115691405487) (lf 57731139051561) (lf 3506545)) (node (lf 2617548835) (lf 99135754527523827993837576) (lf 131407411994799) (lf 14228185172))) (node (node (node (lf 303109) (lf 16912810024) (lf 303109) (lf 303109)) (lf 15906349229) (lf 52232775721031) (lf 3211529)) (node (node (lf 1220629) (lf 126458065109076) (lf 1220629) (lf 1220629)) (lf 101717107974313) (lf 106390194929471084095537184) (lf 3342661)) (node (lf 4093878293) (lf 96718788228420168508112928) (lf 136904835670185) (lf 10200743941)) (node (lf 125906229436579) (lf 129206375243971) (lf 141303419363561) (lf 2064519))) (node (node (node (lf 79791760533807327459983364) (lf 105565330604086) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452263) (lf 48934106505241) (lf 3391763)) (node (node (lf 7822122132367603810436) (lf 1917146) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015911211163) (lf 1153045214162190496) (lf 3473751)) (node (lf 10805829787) (lf 55530505183301) (lf 132507057873125) (lf 14362001413)) (node (lf 56628540203047) (lf 14027432133) (lf 1761463) (lf 14228267092))) (node (node (node (lf 1417373) (lf 1786042) (lf 1417373) (lf 1417373)) (lf 132504104607913) (lf 123709622395033) (lf 3227943)) (node (node (lf 7896026202252887867526) (lf 131956831289446) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 139100906021037) (lf 61029808136231) (lf 3539301)) (node (lf 53328528777241) (lf 8412670172895966150788) (lf 9298240007368016167116) (lf 2064389)) (node (lf 101716705222793) (lf 16040845519) (lf 778303) (lf 2031761)))) (node (node (node (node (lf 1335429) (lf 100066832859176) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 1531274456747122756) (lf 3187075)) (node (node (lf 270353) (lf 117661166649416) (lf 270353) (lf 270353)) (lf 12819292327) (lf 6376054863) (lf 3277117)) (node (lf 120407194837147) (lf 105015911309471) (lf 136904835916005) (lf 3219847)) (node (lf 11476983971) (lf 119311039013061) (lf 1076488969238724782) (lf 1785991))) (node (node (node (lf 1351813) (lf 109963242962996) (lf 1351813) (lf 1351813)) (lf 4228259887) (lf 1540282755513507862) (lf 3178765)) (node (node (lf 46732801187861) (lf 16913170516) (lf 46732801187861) (lf 46732801187861)) (lf 136902151184565) (lf 141302345490649) (lf 3457353)) (node (lf 10537361557) (lf 9445602264933595545776) (lf 131407546245323) (lf 12080021509)) (node (lf 125906229502117) (lf 129207314768067) (lf 141303419314385) (lf 11275477032))) (node (node (node (lf 7379382255801213173892) (lf 14631223350) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695688745) (lf 123709622509781) (lf 3277079)) (node (node (lf 1237015) (lf 125359358771296) (lf 1237015) (lf 1237015)) (lf 104466155389082) (lf 1603340847951945764) (lf 3318163)) (node (lf 10671579287) (lf 117111478853827) (lf 139104127639781) (lf 15033171973)) (node (lf 100617059377319) (lf 1695823) (lf 16712016089) (lf 1786001))) (node (node (node (lf 253969) (lf 1917114) (lf 253969) (lf 253969)) (lf 8855301943827497287824) (lf 122610245001371) (lf 3424553)) (node (node (lf 18143619751945) (lf 2031850) (lf 18143619751945) (lf 18143619751945)) (lf 139101174472861) (lf 13208364209916567142438) (lf 3457383)) (node (lf 123705863954589) (lf 47834058006599) (lf 9298226494919463764140) (lf 10201653272)) (node (lf 8560081976655523119240) (lf 62128917192783) (lf 8657969217) (lf 98966247473176)))) (node (node (node (node (lf 1597575) (lf 116559507521576) (lf 1597575) (lf 1597575)) (lf 11611234469) (lf 1531274456545656852) (lf 3260675)) (node (node (lf 1319057) (lf 15705112648) (lf 1319057) (lf 1319057)) (lf 31339772813353) (lf 123710025195679) (lf 3408193)) (node (lf 120409073901723) (lf 35738356260913) (lf 132506789388489) (lf 3441023)) (node (lf 29140078370853) (lf 8560262142083443769540) (lf 62129722499121) (lf 15435874311))) (node (node (node (lf 319495) (lf 123157382692916) (lf 319495) (lf 319495)) (lf 7449468967) (lf 14967054551) (lf 3293453)) (node (node (lf 99516339626131) (lf 126458199326806) (lf 99516339626131) (lf 99516339626131)) (lf 136902151184553) (lf 141302345490593) (lf 3391829)) (node (lf 12684861589) (lf 9445602263833815416992) (lf 130857723322538) (lf 1523717)) (node (lf 8412526040113757855876) (lf 6241787981) (lf 9445818464107210014896) (lf 12215001142))) (node (node (node (lf 630801) (lf 15704965174) (lf 630801) (lf 630801)) (lf 62126769446953) (lf 119311441666201) (lf 3490073)) (node (node (lf 47830836371475) (lf 16644833376) (lf 47830836371475) (lf 47830836371475)) (lf 1423172670715166748) (lf 128108474179749) (lf 3473761)) (node (lf 14966579351) (lf 125908377182403) (lf 139104127639725) (lf 15435874309)) (node (lf 1384489) (lf 7449862223) (lf 141303956054201) (lf 15302008932))) (node (node (node (lf 1302673) (lf 109964048269376) (lf 1302673) (lf 1302673)) (lf 1387141674337476628) (lf 122060489179290) (lf 3391797)) (node (node (lf 88520954912905) (lf 2064632) (lf 88520954912905) (lf 88520954912905)) (lf 9298023808193998979228) (lf 62129454243941) (lf 3309933)) (node (lf 123705863938201) (lf 56630687948871) (lf 62129856897071) (lf 12214919222)) (node (lf 102816082665643) (lf 62128917192777) (lf 141304224751841) (lf 109961363914776)))) (node (node (node (node (lf 873787397950718084) (lf 126455112319016) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 118761551593620) (lf 3514795)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (lf 31339772715033) (lf 53332690051153) (lf 3522881)) (node (lf 1286173) (lf 35738221944865) (lf 128108474212521) (lf 1089543)) (node (lf 99517145063587) (lf 8560262142083443769480) (lf 111225898279995991998988336) (lf 16107233392))) (node (node (node (lf 1368199) (lf 131953475846196) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 48934106603593) (lf 3244303)) (node (node (lf 117108525703317) (lf 16913186902) (lf 117108525703317) (lf 117108525703317)) (lf 9150449853405433495704) (lf 1013431976446263456) (lf 3539285)) (node (lf 4228112411) (lf 13624729795) (lf 62129722662989) (lf 13422362629)) (node (lf 56628540153895) (lf 7315628109) (lf 2040039) (lf 12886089792))) (node (node (node (lf 9887797121271134814212) (lf 12886425664) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132503030849705) (lf 136903762026697) (lf 3211553)) (node (node (lf 87421443301523) (lf 131956697071716) (lf 87421443301523) (lf 87421443301523)) (lf 139101174472891) (lf 127558718357668) (lf 3391845)) (node (lf 35736342749209) (lf 125908377247941) (lf 139104396091597) (lf 16107044869)) (node (lf 89464347826477860678582280) (lf 14966972619) (lf 140754468831420) (lf 1917073))) (node (node (node (lf 1433735) (lf 123158187999296) (lf 1433735) (lf 1433735)) (lf 103915996881045) (lf 53332555767837) (lf 3522869)) (node (lf 101715631349897) (lf 4362592303) (lf 62129454243881) (lf 3408241)) (node (lf 8264866511433774596240) (lf 8486466157489704943750) (lf 7449927727) (lf 12886007872)) (node (lf 102816082649251) (lf 132506252353743) (lf 141304224555201) (lf 123155503644696))))) (node (node (node (node (node (lf 548899) (lf 16644243480) (lf 548899) (lf 548899)) (lf 1053937981860438178) (lf 8855378520966094717072) (lf 1157563658807279808)) (node (node (lf 927837191354318982) (lf 16644571200) (lf 927837191354318982) (lf 927837191354318982)) (lf 1396149973103861798) (lf 53332690001951) (lf 3506487)) (node (lf 7969822190145161576584) (lf 106115691405471) (lf 62129453998121) (lf 3252619)) (node (lf 1306066984232058915) (lf 99135754527527676485877768) (lf 1080995317913796814) (lf 14362001415))) (node (node (node (lf 565253) (lf 100067638165556) (lf 565253) (lf 565253)) (lf 8707709976289488486564) (lf 48934106488855) (lf 3227913)) (node (node (lf 29138736029715) (lf 15705210964) (lf 29138736029715) (lf 29138736029715)) (lf 136902151184567) (lf 106390194929471083827036192) (lf 3375433)) (node (lf 6241361941) (lf 141300197744829) (lf 9150666052579048063176) (lf 10201636888)) (node (lf 99517413531813) (lf 129207314784459) (lf 132507192074417) (lf 10200743953))) (node (node (node (lf 79791760605864921497911300) (lf 109963377180726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040583343) (lf 53332287332425) (lf 3424531)) (node (node (lf 7822230218758660702340) (lf 16107913328) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 104466222637226) (lf 1876069) (lf 3490135)) (node (lf 10805829783) (lf 55531042054213) (lf 139104396091627) (lf 14362386518)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 17249018089) (lf 14362001425))) (node (node (node (lf 1679517) (lf 15033909344) (lf 1679517) (lf 1679517)) (lf 7084346957107568115856) (lf 136904298930329) (lf 3309863)) (node (node (lf 7896026205551489900678) (lf 16644882534) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 139100906021021) (lf 1612349146718330950) (lf 3359079)) (node (lf 53330676293661) (lf 1630279) (lf 9298240007368016167084) (lf 2064517)) (node (lf 128104984289417) (lf 8781650092566125297862) (lf 1720445433782452286) (lf 2064401)))) (node (node (node (node (lf 1597573) (lf 12483625000) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 12544200349672429617172) (lf 3195139)) (node (node (lf 401425) (lf 14631370824) (lf 401425) (lf 401425)) (lf 855785096552431766) (lf 6376054815) (lf 3309885)) (node (lf 120407060603027) (lf 864796144299262110) (lf 128108608659657) (lf 3416479)) (node (lf 93469629776035) (lf 128107668906181) (lf 1974385) (lf 15033171975))) (node (node (node (lf 1613957) (lf 116560312827956) (lf 1613957) (lf 1613957)) (lf 7449485359) (lf 1540279456911376406) (lf 3195149)) (node (node (lf 86321931657363) (lf 14631485526) (lf 86321931657363) (lf 86321931657363)) (lf 136901614280873) (lf 123710025179297) (lf 3178833)) (node (lf 12684861595) (lf 9445602264933595545760) (lf 130307900137643) (lf 12080685108)) (node (lf 6641602578041397330052) (lf 981897982156300482) (lf 132506789224625) (lf 12080021521))) (node (node (node (lf 7379454313395251101828) (lf 123157516910646) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446959) (lf 136903762043093) (lf 3375385)) (node (node (lf 47830433718291) (lf 126458870415456) (lf 47830433718291) (lf 47830433718291)) (lf 1548349) (lf 13134568226422339960868) (lf 3375457)) (node (lf 12819095707) (lf 125907571876035) (lf 130307900350669) (lf 15033475168)) (node (lf 127005338427555) (lf 5436465223) (lf 16712016057) (lf 15033171985))) (node (node (node (lf 385041) (lf 16107651184) (lf 385041) (lf 385041)) (lf 1482805) (lf 14899962058) (lf 3522857)) (node (node (lf 84628054252200188107210772) (lf 2064618) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 139100905971885) (lf 1612349146650951718) (lf 3506535)) (node (lf 123705863954585) (lf 56630687899719) (lf 9298240007367613317292) (lf 11275395112)) (node (lf 8560118005452542083208) (lf 53331750395977) (lf 8657838145) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 119311307415701) (lf 3326211)) (node (node (lf 1450129) (lf 131954818023496) (lf 1450129) (lf 1450129)) (lf 31339772813337) (lf 122610245099727) (lf 3440961)) (node (lf 120409073868947) (lf 35738356260897) (lf 132506789388457) (lf 3473791)) (node (lf 55528894308389) (lf 7969930299079227113608) (lf 62129454063665) (lf 15436144742))) (node (node (node (lf 581639) (lf 125356405981236) (lf 581639) (lf 581639)) (lf 7449600047) (lf 122609976533143) (lf 3326221)) (node (node (lf 117108525670547) (lf 15705227350) (lf 117108525670547) (lf 117108525670547)) (lf 136902151184537) (lf 123709622460577) (lf 3424597)) (node (lf 846764701413228692) (lf 4765294659) (lf 129758144315562) (lf 1523845)) (node (lf 1368103) (lf 7315529805) (lf 9445818464107209818288) (lf 1523729))) (node (node (node (lf 368645) (lf 131953610063926) (lf 368645) (lf 368645)) (lf 91880723694654925561987088) (lf 123709622493385) (lf 3522841)) (node (node (lf 47832446984211) (lf 16913268832) (lf 47832446984211) (lf 47832446984211)) (lf 106115557187765) (lf 130307497435301) (lf 3490145)) (node (lf 14966841503) (lf 117111747322053) (lf 139104396091621) (lf 15436128358)) (node (lf 26940786663433) (lf 14027448523) (lf 1153058409375531192) (lf 15435874321))) (node (node (node (lf 1433745) (lf 116561118134336) (lf 1433745) (lf 1433745)) (lf 1387139475112755220) (lf 14698496154) (lf 3424565)) (node (lf 101715631349909) (lf 1564735) (lf 57731273498697) (lf 3342701)) (node (lf 123708011454621) (lf 113812943986883) (lf 7584211023) (lf 1523719)) (node (lf 102815948431523) (lf 101553310987325458780586000) (lf 141304224751809) (lf 116558433779736)))) (node (node (node (node (lf 1089541) (lf 15704850472) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 14295793812) (lf 3547567)) (node (node (lf 10403094675) (lf 14631469140) (lf 10403094675) (lf 10403094675)) (lf 35737953542185) (lf 53332689952801) (lf 3547567)) (node (lf 2214830101) (lf 96718788228421268288241712) (lf 136905372803273) (lf 1187845)) (node (lf 125905424130211) (lf 8560262142083443753096) (lf 111225898279995991730552880) (lf 2031623))) (node (node (node (lf 1630343) (lf 16644472884) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 48934106603545) (lf 3260687)) (node (node (lf 117110136316053) (lf 15034171488) (lf 117110136316053) (lf 117110136316053)) (lf 105016045559979) (lf 1153045214564909216) (lf 3359063)) (node (lf 4228112407) (lf 111063963566275) (lf 62129722662957) (lf 13422862408)) (node (lf 30239724199971) (lf 14027432139) (lf 2040023) (lf 13422362641))) (node (node (node (lf 1286289) (lf 13423296584) (lf 1286289) (lf 1286289)) (lf 132504104607919) (lf 119311307448473) (lf 3522851)) (node (node (lf 100615582834835) (lf 16644866148) (lf 100615582834835) (lf 100615582834835)) (lf 103916399665325) (lf 129757741613220) (lf 3424613)) (node (lf 53328528793625) (lf 7822338331541218279556) (lf 139104396091565) (lf 16107217008)) (node (lf 89464347826477860678565896) (lf 16040714443) (lf 17181941948) (lf 16107044881))) (node (node (node (lf 1695879) (lf 125357211287616) (lf 1695879) (lf 1695879)) (lf 103366442524836) (lf 1567305453124812828) (lf 3359031)) (node (lf 6789122479188201341064) (lf 4362592287) (lf 57731273269289) (lf 3441009)) (node (lf 8265006124671624773776) (lf 1646665) (lf 132507192090831) (lf 13422362631)) (node (lf 129204361715875) (lf 123709085556937) (lf 141303956250849) (lf 125354526933016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912678936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 8855446076609906966672) (lf 1157561459784024256)) (node (node (lf 1187857) (lf 16913006656) (lf 1187857) (lf 1187857)) (lf 1396149973103861782) (lf 6510338127) (lf 3522871)) (node (lf 7969822190145161560200) (lf 106115691372719) (lf 13282160193960214593576) (lf 3449251)) (node (lf 11208532131) (lf 99135754527527676485861384) (lf 1080995317913796782) (lf 14362402902))) (node (node (node (lf 1122437) (lf 12483723316) (lf 1122437) (lf 1122437)) (lf 1433647) (lf 52232641372183) (lf 3293449)) (node (node (lf 46732801122323) (lf 131955623329876) (lf 46732801122323) (lf 46732801122323)) (lf 101717107875993) (lf 106390194929469984315408416) (lf 3408201)) (node (lf 6241624093) (lf 106115691389105) (lf 9150666052579048063144) (lf 11274616837)) (node (lf 125905692598437) (lf 120410416439491) (lf 132507057856721) (lf 10201735192))) (node (node (node (lf 110512261243017) (lf 116560447045686) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715651750) (lf 53332287332377) (lf 3522835)) (node (node (lf 7822230220957683957892) (lf 2031834) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104466222637210) (lf 59930162274341) (lf 3539287)) (node (lf 12819112095) (lf 55531042086981) (lf 132507057873101) (lf 1785861)) (node (lf 96218610196643) (lf 15906480325) (lf 17249018073) (lf 14362484822))) (node (node (node (lf 1679533) (lf 15302344804) (lf 1679533) (lf 1679533)) (lf 8855234388183685070992) (lf 136903761928345) (lf 3375401)) (node (node (lf 7896026205551422750854) (lf 16913317990) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139101174472885) (lf 1612349146718330918) (lf 3408231)) (node (lf 53330676293657) (lf 47833655337027) (lf 8855504637150434525356) (lf 1187847)) (node (lf 6789194545579406164104) (lf 1712209) (lf 2105473) (lf 2064529)))) (node (node (node (node (lf 1204359) (lf 105564391079976) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 1531274456747122708) (lf 3219847)) (node (node (lf 663569) (lf 123158724870216) (lf 663569) (lf 663569)) (lf 1515577) (lf 123710025195735) (lf 3350935)) (node (lf 120409073885339) (lf 864796144030826654) (lf 136904835915977) (lf 3359103)) (node (lf 1351717) (lf 128106595131529) (lf 62129856946257) (lf 15033491552))) (node (node (node (lf 73735) (lf 117659824472116) (lf 73735) (lf 73735)) (lf 4228243499) (lf 12617996333166656798742) (lf 3244301)) (node (node (lf 99516071190675) (lf 123159664394326) (lf 99516071190675) (lf 99516071190675)) (lf 136901614280857) (lf 141302345490641) (lf 3342673)) (node (lf 10805813397) (lf 9445602264933595480224) (lf 131407411765419) (lf 12214255621)) (node (lf 8412490009117514285188) (lf 1053955576194228418) (lf 141303419117745) (lf 12080783412))) (node (node (node (lf 237585) (lf 125356540198966) (lf 237585) (lf 237585)) (lf 62125695672361) (lf 119311441764505) (lf 3408153)) (node (node (lf 47830836387863) (lf 15705309280) (lf 47830836387863) (lf 47830836387863)) (lf 35738221977645) (lf 1603338648727093284) (lf 3408225)) (node (lf 14966579355) (lf 117111747289283) (lf 130307900350637) (lf 15301640197)) (node (lf 8486322024707362447494) (lf 6375989319) (lf 16711884985) (lf 15033573472))) (node (node (node (lf 647185) (lf 2031802) (lf 647185) (lf 647185)) (lf 11363464596172608667668) (lf 122060489179290) (lf 3211569)) (node (node (lf 84628054252196339615170568) (lf 16644964464) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 139100905971869) (lf 16040927463) (lf 3539303)) (node (lf 123708011454623) (lf 47834057990211) (lf 1957999) (lf 12080021511)) (node (lf 8560118009301034123400) (lf 62127843418185) (lf 70926084087873) (lf 12483493912)))) (node (node (node (node (lf 1597587) (lf 14631108648) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 14497259716) (lf 3350935)) (node (node (lf 1712273) (lf 16644636744) (lf 1712273) (lf 1712273)) (lf 35737953558569) (lf 1008928926440472734) (lf 3473729)) (node (lf 837756402579759250) (lf 35738356228145) (lf 136904835899593) (lf 3506559)) (node (lf 55528894341157) (lf 8560226109437932765320) (lf 111225898279995991999184976) (lf 1917063))) (node (node (node (lf 1122439) (lf 126455917625396) (lf 1122439) (lf 1122439)) (lf 11879702699) (lf 1777753) (lf 3162383)) (node (node (lf 117110136283283) (lf 131955757547606) (lf 117110136283283) (lf 117110136283283)) (lf 136901614182553) (lf 141302345375905) (lf 3473749)) (node (lf 4228128799) (lf 13356277955) (lf 130857655943338) (lf 12885426181)) (node (lf 56627600613411) (lf 6241755205) (lf 9445818464106941382832) (lf 1523857))) (node (node (node (lf 630813) (lf 16644489270) (lf 630813) (lf 630813)) (lf 106114751783085) (lf 136904298930389) (lf 3162395)) (node (node (lf 47832447049751) (lf 126459138850916) (lf 47832447049751) (lf 47832447049751)) (lf 106115557187757) (lf 129757943210180) (lf 3514795)) (node (lf 8191210140627843104918) (lf 125907840344261) (lf 132507057823949) (lf 1916933)) (node (lf 89464347826477860678582308) (lf 14966989007) (lf 141304224653501) (lf 15436226662))) (node (node (node (lf 1695889) (lf 117660629778496) (lf 1695889) (lf 1695889)) (lf 1387141674136010772) (lf 122060489179290) (lf 3473717)) (node (lf 101715094446217) (lf 35738356211743) (lf 57731273498665) (lf 3285391)) (node (lf 123708011454617) (lf 8486466154191170060422) (lf 7584210991) (lf 1523847)) (node (lf 129204227498147) (lf 101553901283135817486237712) (lf 141304224686305) (lf 117657945423896)))) (node (node (node (node (lf 73733) (lf 131952670539816) (lf 73733) (lf 73733)) (lf 12684992677) (lf 118761551593620) (lf 3383707)) (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (lf 35737953542169) (lf 53332555735073) (lf 3178821)) (node (lf 4093911069) (lf 96718788228421268288241696) (lf 136905372803241) (lf 1089553)) (node (lf 99517413499043) (lf 120410416455883) (lf 111225898279994892218925104) (lf 2031751))) (node (node (node (lf 40134926082057) (lf 16912908340) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 53332287348809) (lf 3293455)) (node (node (lf 117110136348821) (lf 15302606948) (lf 117110136348821) (lf 117110136348821)) (lf 105016045559963) (lf 1153045214564843680) (lf 3408215)) (node (lf 6375596055) (lf 1613893) (lf 1639371844329504812) (lf 14227767301)) (node (lf 56628003266595) (lf 13758980293) (lf 2039991) (lf 13422960712))) (node (node (node (lf 1679505) (lf 14228602964) (lf 1679505) (lf 1679505)) (lf 132503030833321) (lf 136903762026649) (lf 3326245)) (node (node (lf 100615985504407) (lf 16913301604) (lf 100615985504407) (lf 100615985504407)) (lf 103916399665309) (lf 1892455) (lf 3457381)) (node (lf 53330676293663) (lf 8412634141899923931268) (lf 139104127590605) (lf 2031621)) (node (lf 101716705222821) (lf 14966972615) (lf 16980476092) (lf 16107315312))) (node (node (node (lf 1433759) (lf 126456722931776) (lf 1433759) (lf 1433759)) (lf 103366442524820) (lf 1826911) (lf 3408183)) (node (lf 7969714099905612644488) (lf 4228309039) (lf 62129454227529) (lf 3457393)) (node (lf 8265006124671624741008) (lf 40136939708425) (lf 132507192090799) (lf 13422878792)) (node (lf 129205167055019) (lf 132506252353741) (lf 141303956250817) (lf 126454038577176))))) (node (node (node (node (node (lf 1204357) (lf 98967321215016) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 51132995510293) (lf 3162371)) (node (node (lf 139273) (lf 116561655005256) (lf 139273) (lf 139273)) (lf 1396146674501730326) (lf 6510338079) (lf 3178813)) (node (lf 155033153011739) (lf 105015911309487) (lf 132506789404901) (lf 3187075)) (node (lf 11476967587) (lf 128106595147973) (lf 1080995317645164718) (lf 1785863))) (node (node (node (lf 1220741) (lf 105565196386356) (lf 1220741) (lf 1220741)) (lf 3288719399) (lf 1540282755513507910) (lf 3326217)) (node (node (lf 46732801155093) (lf 16644735060) (lf 46732801155093) (lf 46732801155093)) (lf 106115288703145) (lf 123710025179345) (lf 3424585)) (node (lf 10805813403) (lf 106115691323553) (lf 8855486620552901755048) (lf 11275378728)) (node (lf 125906229469349) (lf 129207314800843) (lf 132507057660081) (lf 11274616849))) (node (node (node (lf 6198790635083801870468) (lf 117659958689846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1450033) (lf 48933972287513) (lf 3211543)) (node (node (lf 7822230220957885309060) (lf 2064602) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103366643761306) (lf 1603340847951945796) (lf 3342685)) (node (lf 14966595743) (lf 97926681079912863791333380) (lf 132507057873069) (lf 1785989)) (node (lf 100616656707747) (lf 1062963875027697860) (lf 17249018041) (lf 1785873))) (node (node (node (lf 918828892453732484) (lf 15436562534) (lf 918828892453732484) (lf 918828892453732484)) (lf 8855301943827497320592) (lf 8265118743802991411352) (lf 3408169)) (node (node (lf 1253401) (lf 16108044400) (lf 1253401) (lf 1253401)) (lf 139101174472877) (lf 1612345848116068390) (lf 3424615)) (node (lf 87045020344130017658339344) (lf 56629748359235) (lf 9298240007368015970476) (lf 1187975)) (node (lf 8560118009301034123428) (lf 53331750412361) (lf 8657969249) (lf 92369177608216)))) (node (node (node (node (lf 1335431) (lf 109962437656616) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 1531272257522401300) (lf 3227907)) (node (node (lf 1187977) (lf 126457259802696) (lf 1187977) (lf 1187977)) (lf 35737953558581) (lf 123710025195727) (lf 3375425)) (node (lf 120407194820755) (lf 860289795624386718) (lf 136905372803301) (lf 3383707)) (node (lf 55528894275619) (lf 128107668971721) (lf 62129856716849) (lf 15301927012))) (node (node (node (lf 188423) (lf 14631206964) (lf 188423) (lf 188423)) (lf 4228243495) (lf 1540282755446259734) (lf 3260685)) (node (node (lf 117108257235091) (lf 125358687682646) (lf 117108257235091) (lf 117108257235091)) (lf 106115288604825) (lf 123710025113761) (lf 3375445)) (node (lf 12684894365) (lf 9445602264933327044768) (lf 130857723322570) (lf 12214902838)) (node (lf 8412526040113556504708) (lf 5436448837) (lf 9445818464107210014928) (lf 12214255633))) (node (node (node (lf 368657) (lf 126456051843126) (lf 368657) (lf 368657)) (lf 62126769446957) (lf 136904298930391) (lf 3424537)) (node (node (lf 47832447000599) (lf 131956428636256) (lf 47832447000599) (lf 47832447000599)) (lf 35738221977629) (lf 130307766132933) (lf 3440993)) (node (lf 12819095703) (lf 125907840311491) (lf 139104127639757) (lf 15301910628)) (node (lf 8486322024707295297670) (lf 7449731143) (lf 141303956185305) (lf 15301640209))) (node (node (node (lf 9961593105864873607174) (lf 2064570) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1387141674337476644) (lf 14899962010) (lf 3375413)) (node (node (lf 84628054252200188107194376) (lf 16913399920) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 7084401006900703232156) (lf 1908841) (lf 3309929)) (node (lf 106113677893785) (lf 56630687883331) (lf 7584211047) (lf 12080701492)) (node (lf 8560118009301034107016) (lf 62128917192781) (lf 141304224751857) (lf 105563317338136)))) (node (node (node (node (lf 1597603) (lf 123156577386536) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 14497259668) (lf 3482023)) (node (node (lf 1234000593027235859) (lf 16913072200) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35737953558553) (lf 1843297) (lf 3506497)) (node (lf 981871590655615122) (lf 35738356162593) (lf 136904835899561) (lf 3539327)) (node (lf 88255274378863047984037892) (lf 8560262138234951729288) (lf 111225898279995991999184944) (lf 16107044871))) (node (node (node (lf 1237127) (lf 15704948788) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 53332287348821) (lf 3211535)) (node (node (lf 99516339658901) (lf 16644751446) (lf 99516339658901) (lf 99516339658901)) (lf 7084382990303170461848) (lf 1153045214564909264) (lf 3490133)) (node (lf 6375612447) (lf 13624713411) (lf 1941613) (lf 12885991488)) (node (lf 56628003282983) (lf 7315497029) (lf 9445818463007429755056) (lf 12885426193))) (node (node (node (lf 630829) (lf 16912924726) (lf 630829) (lf 630829)) (lf 106114751783081) (lf 123709622493337) (lf 3277083)) (node (node (lf 84022336846697872777953286) (lf 15705342052) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115557187741) (lf 129757943210148) (lf 3375461)) (node (lf 1318945) (lf 125908377215173) (lf 132507057823917) (lf 1917061)) (node (lf 89464347826474012186542088) (lf 13893198023) (lf 17181941996) (lf 1916945))) (node (node (node (lf 1302663) (lf 14631305280) (lf 1302663) (lf 1302663)) (lf 103916265447573) (lf 53332555767885) (lf 3506485)) (node (lf 119309428007061) (lf 4362592311) (lf 62129454243913) (lf 3375473)) (node (lf 7084274890716363292816) (lf 8486466157489772093574) (lf 7449927759) (lf 12885426183)) (node (lf 129205167038635) (lf 123709085573321) (lf 141304224686273) (lf 14630977560)))) (node (node (node (node (lf 172037) (lf 16644374568) (lf 172037) (lf 172037)) (lf 15906218149) (lf 1761367) (lf 3178761)) (node (node (lf 84672462880915) (lf 125358553464916) (lf 84672462880915) (lf 84672462880915)) (lf 35737953443865) (lf 106390194929471084095537232) (lf 3227973)) (node (lf 6241394717) (lf 96718788228421268019740704) (lf 132506789159081) (lf 1187973)) (node (lf 125905692565667) (lf 120410282221763) (lf 132507192107241) (lf 2064391))) (node (node (node (lf 79790579942186610048679940) (lf 12483739702) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226791) (lf 53332287348761) (lf 3326223)) (node (node (lf 6641530511650192507012) (lf 15436824678) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103916399583387) (lf 9445746397715736690848) (lf 3424599)) (node (lf 6375858207) (lf 55531042021443) (lf 1639370194458083372) (lf 14228168788)) (node (lf 56628540137507) (lf 15906480331) (lf 1892535) (lf 14227767313))) (node (node (node (lf 1286277) (lf 14362820694) (lf 1286277) (lf 1286277)) (lf 132504104607917) (lf 136904298930377) (lf 3162407)) (node (node (lf 6715326495144419672198) (lf 15705358438) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139100906021045) (lf 57731273252903) (lf 3506533)) (node (lf 35736342732825) (lf 8412670170696942895236) (lf 139104127590573) (lf 2031749)) (node (lf 128105521160357) (lf 16040714439) (lf 140754468831420) (lf 2031633))) (node (node (node (lf 1695903) (lf 15705047104) (lf 1695903) (lf 1695903)) (lf 101167217803412) (lf 53332690001999) (lf 3424567)) (node (lf 7969822190145161576596) (lf 106115691405495) (lf 62129454227497) (lf 3482023)) (node (lf 1335331) (lf 99135754527527676485877828) (lf 131407411994831) (lf 14227767303)) (node (lf 129205167022243) (lf 132506252353737) (lf 141303956119745) (lf 15704719384))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94c02c860d0cd91a7e381869e93ef07f416149f58a4227ce23285d293e3026c09480c493df061c0d7418983120b0a4f6c04508ca040a4f5c1bf09c927a60ff82c293cf069c31f416d82da04440aa498186aa13522b1c2c9058604ac48645578aae26022b0c56100ca158a4f2c56f09c9278e03180610ac927862ed89df88de11ac110812b124e019a4eec91709d10f2e23f84a30796109a4edc06300ca0bba4ecc4370811275e0cd84d692d700e44b549d38326274c4d749d5825611ca31ac7070c69274e4a2826e93a30cdc1d6498789c6261c26349cf804e00ac20d4917922e0a0a4a4c4f106860dfc4a48408939b146c4e249cb89e2131a49ec45912791ace38286b28db71c1436d464f8e0a193a353c7050d4d1a1634d86849393109c27189c78dd21b024e2c095011e1d9c03a839907360d241bc49c3812a024c2b685b30a861f624c8c093012226424d2c43d134924f628a8095011e24f24e0c6ff0df926fe27b86cc937b0dac4ddc3f106fd26e62dc8586936f1f844a5c553012a024c2f7850f0b6d1ade35b894b04e10a5e0678297133a0bdc4cf82849273024c04882a9127118e631c806e936b1294369c6d50da526ce2c3852e936302ec08249af832613224d6c537098d26ae0538272935313bc29087a9134f06e427249a587e2127a4d1c5bb0fc119fe382867e93431c44373c7050dcd267e36186d50d052676067842893332664138499b84a2165a4ccc98b0cdd265e16585dc82b7056c251498d8be21f8235dc5ef0fc11a662dd87c48c37186c34c461d8c3a1aec21480cf13192656049809100e601c419785bd061d264e2f683f10b392646179832d05b21ed2387c5b90fa919ee33d870f0c95263e2f785d6931b16f43d8437d88560df407646378c6e01ba4c2c2ab03dd25f6053840e8c5318a402c497b832624ca4b9c0a7081918264a884c68c0f1824303496f86d6109a4aec0a704e1255e19b83bd06c1156e2fb855a927f0ff44b942e785d20b9a396c3c307821352386c5d70aba157c38647258bce1f722adc5d70ab61564386c06705d2176a371c2af02ea040a338c2e504f9199e33386708dbb16dc11c85ae8d531bfc354461984560c7a30bc75d0c2e18642de872d0e621d844a08729051e1cd433ac2d90bb5186630b828d0eba25b4390871b003624fc39a85bd0e5a0a3c39487310ec21d5416f827d016e23fc2ee46178eba25b43908021003e1c342de85bb0b721cb43a087510e621d844a0872904e619bc33a86770c3a185c30c86e30dba1adc4b787250ba613bc4c2897d0eb21ce42b786cc8e4b0acc15a873512ae1c924a0c2df0bb51c363ae896d0e42008c010801f0bca24fc39a89410e9216f42dd85b90b8a1cb43a0875105ee12043b085ef0eb215bc2f1870d0c3a19bc35782730e5226244bd895c92fb13bc28a897c92af06e417b895692df10d422e896e8b3314dc2cc46678e16199a49dc93b084d1afe38286be93171c3c35d497b886a25b439089890e7a10dc4bd49898176105a4c3c9350dad2616277850f12fb25d43a646cd86d6138a31fc2d304f5185603786150c7d163e2f1831f0b1e128a358c6b10e161b324b6c96d12f9260e08982c892fb25f43ae49818aaa019a4bfc2e50bb519ae30d866a92fb16ec3a046698e0a19a24bdc9410e9125e64a8893292ef12142f149758046008426649738aaa16da4b2c55912c925c62b784e292df257c39e496d819e1cb42de875c92d708fc041496986c6138a343c68705a1259e38586708db31c2c36c49658ab6019a328c6d50ca1258e1a984148cab1c1c32a496185be0b124afc023003e103a4aec40f0e79124e24983a708e9256e1a6841492b3157c03349578042007c139828312ab240433746798c3619e2173c2e700cd254e30c86b692a3103c4a7c6dd0dfe1ad24a6c6b712971b5433b49498d4a251e38586b0928b247433a49438e1e1c324a0c5f10ec124fe2f987608cc31c0c330493d86ae0e6a1e8c371084e0f44271493b8d7e1c14388493985ca0cc249bc66f126b1c3c371493386861332498c4d909ae0f142ab8066925f07fc29a492d877e0854033492b877e11ca494c46b124f0efc2eb490992122332492c0d501a6242a48bc6810dd31bfc374490b837e0704305c60b0009242648b890b03fa07fc3e6878d0e96242445d83a9074e0064041811312470b14490c15308dd247e089846e923b185c36e491b819e0a1248ac9150d75245e48581fd0f9a1e343a5891711a622ec088810d010623fc48cc52f07c211aa48bc4731175245630e86ae9227136c26a85170355240e00281951205244617188fe9217242c3e6874b11a62444163890991a60b8c48449118a6623fc17182c692171f343a5890b0256242446988ff0a652436298853504420efc033490b9216044c45d490b8e961e343e682c30296242c2988535077e243400c88bb021a0e9c0338083043e243e11f818a921b0ea445d490b82961f343c6874b0486020c1ed853311a622ec08688fe92131f343a588d311760b841d180668c6f18dc315c0590c1b183431549078c120294303c607000924161d485329207016430387070c512406387867a91ff15442a7806691fb0b4c16248fb86e61c261d2833a8c1701bc30587090c6d23e631b806e91ef0cdc29748f591b6238c27888ec91e7229c45b843711a1) (ReplayFast.packedGroup 6 0x16ca53ac6410d89257614e895c94e708841774a718dce1b32537c5bd10a5022e046808b0b3525662ae8958846308c40c987ce8057009c015841d0e7d29b60488095098129ae019802f085529a624684ba89970d1429c84ca94cf0a6c441435788a60d5a14fc29f02ca0c7a532c53b0b2d06d60da84e494c70cdc530c3bd06b9297e523841a8c47188c3164a5594aa0dfa52ec3ef076e165252dc365084d29661de847294af135c26d851506b5267e046899e94ab262c351484f8b72213a529c45906ad29461eb83ac9497292c2354a4f8a821352526c7670a6526961f889a5023e128a525c14d08e5292625183b10941291e094809b017d25b62a485dc8f5b28cc47c46c98a92136a32cc7ad001a004400786c887cf003c32f4167801e1c0a00fc65911f2059c1f384a2803b007c00e896d01d929161a884149487029413a4a41814a103251fc3450c6d28f641c856f1069154e2a985d6947712042144a3994661bca118c0870116076a115c22b04620752205c63511f218a4519834508151d5e2b7887c8e9f1d3c2a48756946f16f442047538b721d4a0fac1f50a6128d6054827080730044006803893c314e41f785948997064c26549df8bb6277c2eb478f8bb6175c11089cf13c21e3c2a4855d00ce04ac0988473083627561ec89d08f1f176c2eb8221139e27844ea813100ce249c239809b0f1d275611089cf082e106c22c83c506ba019c19b89d4946711e423b862a928b251413943eb88ee0faa379c44512e514f629e80590de528c63e987910c6d28be0db81b50c150fae1f5849e945b136426a821f035528ae39684009453239c1f88890944f16f442b4a25831a1362511c5bd10a128862a485d6909f16f44274a1f943e227421c888c943f10dc21e8886943b0dac4e4435786ae105250dc2b30ba5286628784d6908f16f44234a17811a022425147c98f920044006800f0cb5001601180050d4128562de88229427175c2ed82e911fd28462de8844909b16f442648098b7a2022507c92706760f142eb4a0b88ee0d1420449f59176120445549ef87aa0f741cc49d383fe158a4cfc3ef07d218da4b8c0cf08591e8611e824103151e760ff89fb0a611e664fd852e8f2b02041ec85350ed208023c9c3dd07b20cea071c15101c51e3e0a681148f1b0f842c3807d09291e2603d807709291e16214899f050d1e060a880e48093023c024477d8172105a3bcc337069a1dc23b7c0130edd1dd603181148ee314bc3b4856a8ecf061c3b3476f816a09fc13e821d03591dae1d483a306ba10523b4c52f042a14d23b3c21103551d8e27a89d28eb713c44b840198eb600623a3c7430ed51c9e39f87688e3f1cdc3b3470b8e5e1c2a383c7630e0d1c163a587048e071d7c38146f58eae1bd236ac73b0da91b2639586c88d871c8c361469b8ea61a6a346c74f0d19197e393865e8cbb1ccc32e465b8e8e196a329c71f0ca500d60128034810700a44f7404b846a282a024c0250095011e012804680870094024402d810e00b201fc087007d01060438042805b00b4020403f805a00fa021c02d008500460088082801f003c041400d801a020a00cc79900311dae3c280188ed31e0400c47678ef20062385c77100311c1e3d080188e0b1e3400c47038f3a006237ac79500311b563be80188d931dbc00c46c38ed2006234dc79300311a363c780188cbf1dac00c465d8eea006232dc7890031194e3b3801880f301e400c407780ee006201dc03b003100e601c8018806b00d400c407b80f6006201bc037003101663468058800b1a3400246458d1a1972313c68d0c4d01be364806e8c4b1b24312462f8dea18ba309c6f50c25184637a86108c1f1c0c30746238e06188a321c7070cbd18ee382863a812f1c2c04b41838d36060a319c69b0c65190634d86528c7b1b5436141838cb6060a04bc641012d18ee32180968c67191404b406f8c7a01ba317c63b00dd016631980588c5b18b402c46138c5e0162002c6130009184630880048c1f183c0024925805e2492485c0311215273622c89cc93db0ad44fa49e589e227924d7c2b513d90d1e27a89ae82cf02240b341978042065a06bc02f01ad070e01881c28047008c1a343f3811a0fca020c01d008100fe00e803e87eb02341fa4043803a010a4f7c21113dd18fe154863e9417024c50549e7854e279a49cc5f312710de601d837886eb00ec1ba437780760dda1afc02b06bd012e01a804a880302542004405812a1012201c095080502fe01380be8187009c06140c1804e0302062c02701890996049826484c7024c1314269812609a20bbc09102ed05f6048817c808f00d40234049806a01220bcc09102f1037e01b80de81c700dc07140e1806e03820e6c0390399039601b80e486b700ac1ad40c7804e031a133c09304cd06c601481b082f702440bd41cf8072073a1b0c02b06c10d76015835c835f00a40d741ad805206b20d5c029035527c601389f093a30ef44e849578056255a506c1990346080a505c20f04cd28260b2829d0639281e1d3846a940b0f841ea85b494070a4c48d4a018a5611ca339c7050ce527fe2a5852f077a13524fec14d058927ee2a2854700cd27e60fb82c28c6b18d403746ff842a080a119c23304620a0a318c0590d9218c237ec4b30b6d1b462d883c30b6919b637e86ff0da118360a3832e84a7)) (q (ReplayFast.packedGroup 6 0x244e21d89729223176c2eb82e30e31243632f82ed0bb5240e36d84cc8e171ec4007800d00221c2a47fcaa108dd1ac621b80a90f121ac420646c38f4a003c008800d0d851e7614782828f330fbc23b83cc8f13058c23c84a08ebf04c405f4637849e18da3a9c333084d001e0038a908e97001c5474743800e2a4a01bc007006d1cfe00389588e77001c54f4737800e277a01cc00700711cce0038a128e5f001c3ce472b800e274a03cc00700f11c8e00387888e3f001c3cc4077800e01da03dc00700f5155e00385568ac7001c2b1471d800e27ea38cc00712c91c36003870c85cf001c173455b800e156a382c00712591ade00389308d2f001c4894067800e019a34ac0071219197e00388fe8ca7001c4884619814e059402f80ef147218840204591878a0d7228cc21904cd14064bf85f30e0500ee1088200806b04b419640198e06001c2de870b0ca623fc17685430032153c2a885490a6e01dc03c8501061a1c7c2f482f7006a09f409489610cb900d600382ed00321a3401d803500f60ab415586c30cbe06b412884ff050202f41b085db0be21744382840507260a7c36a86951382264a280c2ed15561c0a119c0070465107e24582fb0bc50f36240849e86fb0d1419f890286cb10ac1e68428845706dc11584e4826f0334214813701d508ce2fc8a12845f064c1394157819e03aa07dc0a701f503f628e85d281f70d0c4a8850080bf0b340ca826c80530594075402787c214ba003c75f0b7a001a005c22f0015006e0c0826e8017089c18d40098b220c82003c01b0e56009c0058009000e00a432e828105be1c1a015c5430bad009621d899c80371ccc39b872f083e1d2c2f582f701f6017c00d87170c362aca00dc0fb00561c8c01280270e5e2aa43a187330e6e0a3c17b805f050a032407e815705ea0df420f874b090217ac38e87190016002400d80070bc608cc55986930d2e273c33986bf0da61cfc21b875f0796128415a88f90cbe2ad4519405f81f62adc5548743083e1d2c24087330e6e1cbc17b85eb00561c8c02f8027004a1a0c33f863d0d26273c39f84370852032455880fc81f72aa43a1841f0e96120439987370e5e0bdc2f5802b0e460a3c38e8719004e009400d84350d6e1d7c22e84650e7e1cec1b2867d0d0619fc4a389670c7a1b4c3498711023610a428c83eb040a178c06480d50c5603ec47c81570c310d96397841f0e9600ac39187330e6e1adc55b82f70bd60a3c02f8027004a0a1406480fb02ae05ec0a083650e2e186c3a943658e66107c02f86b7004e00ac39180250e5e2aa43a18737051e0bdc14280c901f605ec0a0815701a60a0c17a874b0ebe119439d8435156e12042f5871d0e32002c004801b000e178c32e8233058a1d4c16586930ce61afc1378519084e06041b24ab182ae2ac40bd4ab7957205140158723004a009c0a78ab695731ccc20f8aa900561c8c02f8027004a001c0bd80e5156f03f407d86b78b9a1ada559c72f083e00ac39187330e6e0a3c02f8027004a0a140648ab301f92ad6166819104dd0816166826f040a0c6a319c0a50c652ace0ab817b028a2ac60a087538e661cdc397828f00160024003831d05961d4a226c44d08312abe1668270886710cc1c946238c4600fa554c5bb0ebd107e003800b0012107c3a385bb0e051d4e162865c8e9f090c186441f8016002400387070d6e1ccc39b872f05ee002c004800700561c8c20f846306fa0ad432f828f0e9e1d4c141474f8be2175c557867d12ce09bc0c9874e946b080c16346b780160024003870285eb0a3c17a80d5050919be1678a348a3312241b4842686fb009c01280070202041409fc14301c900ae0058009000e1c0c0058009000e2aa4015874b00160024003813f139e1c9a09fc72f019e10fc399873702ca0a3c38e801b014e03ac326864b128e259c480898b12e609c41428519085210ac23b8479059a04fa015c72f0e661cdc147800b0012001c2dd8743019e19bc2f8802b014e10ec557899904e20df423e86770daa194422f80eb02ae12ea1bec43b014e0df2337c00b0012001c383437d8d6e09c43378677131619441be4aaf8016002400382cb0e0e2ab62f885da8e67002c00480070e661d7c383867b85b22aaa076c0ed0cf60a1a344c5fd0a36174a280c1930a0224ca305c2d10c261a221b2c3650c151d4e0dc8752955717cc2ed4aa98b761d1a015c00b0012001c3938455005525564aa827092ef1a1414343b18ae625da1d7c5730912178a092c31f023a0c6a08fc3af0762102208dc125063a047c08d840c824b0494090840c932f14dc4cb4aa783fa14c2552c2f70505266621d80a713322672551c43b052d245621b899d122a1bca550c3d908e511262248416953f15342a58066953b02ec13e4a9b80c601842b44a998856271c2734a978a360e6a54ac36f06e2182a549c2eb05da019a548c78f0bb62a3e2eb82e105c60f140334a8d887625f235bc43b014e1adc2074a8b87fe0e62544c33506f12a1e1ff84c0950b08541634213858a0b2410982f095070b1410982c895030b14163823b0dfd29fe36c86f88ed7105c523876b08e529f60a3817694f704c420b4a799212218a53bc7cd001e00343824903831e240a09fc0330c560f3409f88f88a330a1411782868147028c13843978a3201141cb4037801e004401b45b384be) (ReplayFast.packedGroup 6 0x6e427a8193099a1b5c3708935120219ac33c84e509ce0a0c143822b03aa09bc13983cf0276081c18881210c6a1a1a3f0c4170836114c1ae47d588fa123c46985e70fa91f7621e896e8fb3178c4d084e48fab15bc4e689e48fa317a43e6c2f70bc51f1624082968033007c006801100310806299852f047a08023e0c24f14c91ef600f800f001a004432e47b9803e24342eb4733803e17cc39947b58dd618f421e848112dd1ec60dc84fb09cd03f615885fd01f91ea600f83a300ce042423747a583361e8233bc1490ced1e560a98765829611ba38dc10d058d113e28f844e8e1f007c1d483a3021a044c033890f00f11b2e1ff845f096d1a6e1a1869986d613cc4c34677813a0452332c4fd0686110c4dd45cd89e613c44494037803e003401b458f87a60eec2024029814e0a74014417d82f605f409680450201161609882f08b0710dc278836b06860fc452a896e89d3255448d44cb803e003c008800d0e0d113e02281ec87d7090401cc01f00710ede00f812900cd0ec62c180810b090df627e8a7e804300841be42a380662a52075c031145d0256149899881271d4451840918bce0ec2047c29b1569021627f84ca80eb110c1f5407387c21e5201dc187007501c600f800f001a004434d405d803e25aa01cc00f0071016e454898d1171007e00f87bd00ba1f4438d87e10b7a1f843d8805d0fa2016c0c6808509ad016e049844f0f9a024402e87d10fca01d40398071011e196400f87bd127a1f04147805b0f4a029c0b289ab0cee194407580cf0d31016e02e87d1003e1ef449e808f08ca016c15a87a90e1e01743e8894b0fba0244128807500e601c40478659051e13e40dc81d50cca24045524093889e1f3402e87d1003e0edc3de40918fca1f843dc85f30cea1ed2047c7e10122024c3d4808f0b7a0a543d8408f811e1ee42e687e0811f1f842dd87e10b7213a42de87b100ba1f4400f87bd127a1f0436587110eca1afc22787cd012a023c3e282a307321f94232894b0f4a163c3ee4765803e1ef402e87d10e3714543f046cb8fc228ec3d885bb0f8a113c3e685b90fca1f542f5848105ee270c2f1458f819e0594240858f131913a600f87bd00ba1f4422787cd0fc20ede49e87c1086e1a6200fc01f0fc90926147826e803f007c02e89b70fa1074e17b81b90f39007e04281d3089e1f942eb86050b721f743ea856f09ee007c22781d3010a1f942eb86050f9a0fc419e82490d320dfe1b5837f12621a8a124c44f0f9a10f434c41d3810a1f843f285f30bad04d63b382c2803f007c02e87d109aa021649c87d8803f01743e884ef13461f143f0850f0a2e14243ee87a90faa0dac22787cd07e210f43b280850e36179c240856f12621b2c37b86a3134a128c2cd859507060dfc1248251049a0edc01e81d30c5613a400f86e9026a1c4c2f1493980ba1f442a487e4926f004c05f47ad8ae21eb2049c05d0fa2145c049808f034e261248bc9770dd91f262fe8a1a8e4b061c0d646bb85be1772342c96907250a8e1b1807300e201d43e28379084e0ce454940918b9a1ee202ec7e10b721c943de82a30f821aec3dc844f0f9a1f5448b85bb0f8a120421e836b00ba117404887a48b9b24e43f2409181260244039807100ea16f42e687b1065e0cc44ca897105e60b4c36286590d0a280a02ec72509860a8c3e085bb089e01d4038849500e6017420a835d066e1f2248bc6bb122e1ee2392c2a30f821aec3dc844f0f9a16e43ea89370fba1c942b787e50be626442de87b10b761f5422c844f0f9a1f144e28481135227364d085e2926f16ec4e649178be61f92151c70f0d761ee4039807100ea2af43f289390cb2245c3ee84f114c20a3415182b105661ec43d487a50372064c49b4a618d761ee43f285f30126024453049178d761ee43f285f313222af40498091122e298619882d91329245e14682a305621ec43d48a6109ea245c2724937935624dc2724abd93861f9255dc209041a0c8255cc62100592aae0d8818a8d771aec51dc5bd0fc1263621b8a3a8d771ec455587a90d762acc4c64ab78a7618a2559c29509ea2ac60dc84e50dda1a1455249c38ade1f742f789c28d7726343f2856f0fba1aec4e14aab8fc22aac3ee87d90fca17bc0154aab8f620bdc22787cd0bd60254049808f15561f842dd85b90f8a1f5424084f10bc61c4437386cd0eb627943de8363036614841cc85cd03d92aae2b7898d8faa16e43f0458f85ee17ac36286bf0c361b3c388858e889f113c3f2477986a21de202dc091011e016c08281030132031231bc24b0c6d122e066848b0851113e4c6844e94db0ea4235444f889e1f8230ec2510641113e53684550f82113c3e284630f4a117c3de85d70a6e025404884bd08fa10d455587d106861f642a187dd09fa131c30e86d6955715243ec4aa99202246a550c20906352a7e0da860681ef044c16340c781ee031a549c47d0f912a46089847294ff0fc41a1859514fe131a547c6d90d792986049808f036606e43d482b10a3a07b251cc2fd0aea178a509c1050206026407247c988d61f224fdc39915120e6a4efc2e90cbd274e16f82c2939f23dc530497383fe14ca4b2c27b12b30b6c16e806692a309fc13d84d709b204c41e2822100cd243e294821f121e158a498c93509c524b615582ad008d119e16b810d02650e5623380470729))) (q (q (ReplayFast.packedGroup 6 0xe9c2c343238be61c3215dc2bb119e17a443c42bb8bce17ac4404289831601e208ac3e10021042646985eb110901ce2fe85b280bb01740848073022a134451d82bb05120d443ca832314fa1c1a191ca3b123e2614237807b03ee0af429882230b4613b42c342bb92da0b8417182bb00ce0ef429942898212045451d807300ba0c8c0a98a7d05120d2c38342898646054c0848a3b130e0a22191c07302120174536830b923e1c1a100c26f050104560398a59022a1e540398201152629f4084805d15561e5453182898a5e0f8426542018f2a01cc084805d14da247c237807900f60af42ee84ca822b01cc084805d12ae2954548846b022a14bc1f080110e0e14cc15d85dc822b090c47b807880e704241008a3b06161e541ac828904020c2c1a8805d0f2a042451d811500e600343834115947611bc283811502561774383430b8212080451d805d0a16054c039801106460d54265828985120c2a285c109040228ec02e8a6d064614543b287030a0f281c0064323930e2a541ad42018f2a2a4c10085dd0bae0c8c185420195260174084850b0f2a2a84100800d11fe0f841e08507139d080602e81090a161e541008aab86921c1a100ca6308e604540308200939f273c2974aa188d611bc53183c10a0d2a4e51d81088a17255c52a8a930a1601cc235450b92ae142c2394a9580ca0802549c2430a5d0426084886894b3177415e82e105c629640334a7d801a0f6454849f995221c0a4c3c3bd066e0d6a3bac9d1066e01ea2efc36b130d147e22188ac8a23215414788828a170044006877506c10f0604d89f8836323bc44285ed11a502fe47785e711a5017605f8795001e28ec02e8109878226ea02ec0bf0f2a003c11d805d021213440c54109947601f40848017002626ec08a89f900c6141c1ae4109817e005c08481b109a20d7c007811102a611b44e883a303fe0d6c298850b0a22161a1afc23f03bf07e40c541b1821202fc00b836112ae0d7c031806512e60e2c1c6846b02a6003c02e81f90362148447586bb155506c60a9800f060e0c040fc805d08fa004c47886bb018a062c0d881df0a3e177c0728101114e220c45b88551546200a2efc48d08e6181415e85de821302fc53e84d10212274451d800f02a628ec3b2800e9477090c11d8530821328ec08481531525042623681091527003c02e823b031529f600b836112ae018c51dca3b14ab054c0a5846c9477004c08a847293f304a408a45078716105a187c101020604b4062428985ce177205fc0bf010201fc18785bd017e020403f830b11e2177419185d6817f020405f88ff058227e426885130a0e0a224fcc0bf002e28ec28d835d077a25cc47f83c1857a177447540bf810227e447f82c10b7202fc2688517078102fe47f82bd0bba02fc1ec896b92e623aa286c2ab12d50e1e155827a817f27e41c385b911fe0af42ee810d0582005c009833d08d60e741ae80670b760e2c1c68521082e02fc0ce85bd024323743cf87e311ca208442b81211079142645c848111a50c9652a88ae84d322d424088ce817f020403f822304d20c9419382ff0c7e284c05f438793f2020400b83870a2a1344284851706b60ef428647d591c20dac449450d88e60b041e0c5bd039a062a1c3c9f9002e0d844ab835f00ca0f041c3850d0a4229f4179847305822a4c0d886bb0b7a23bc46e88e51042215c0dc87d495270204144c18b0512073253fc095100929f64b983b107c5299645b848111a128ee51d88fe93f327e424788f114c317742eb82d90c0927e64fc88f094ab12044644a3b857a28c62ee88f0945f1aec47849fd93fa28bc3f9843f113928be21b843b0ff127f64568899088a1fd24fcc9f9073a25524fcc471057a17724efc2e300cd27360868131058d242e485828282cf00340b349c580ce0e8c38f49c38a62151438e871b84de1c6a0a4c23f061902760a4809d01c9075e0c9829b03ad095e12b8305065d26ee47f89d108e526de38f871d139d113605d844c8517072414549a9895210524d2c2ff0589268e2da85af0436098a4ccc011001a003c3a342678c6a187c02041eb83da07ac10b8266932b019c1ac841484cb085c132491588ae105a3d4c4910f51182e48a80cf1356025423c8477005206543054991842a0b0a4c2c46f08d604341d1806692ef0b844fc4971898229f425b429f8bda094414f496b833209ea2acc5db0bae15643a14969808e0e4a0fdc1fb001d2596163814b022d256616b82d500cd25562ee895185c6252e1708066927b176c2eb82e30e7d24e62fa890e925b0dac445420d841a2a8200fc01f13bd246e00f892c9223007c4b24395803e0e52487c01f1221243600f89508467007c1194007803e001a3a5c01f0e951d0e00f87428e7f007c39f473b803e1cea39bc01f0e6d1e3e00f878e8e5f007c397472b803e1caa38fc01f0e3d003e00f800e801b007c0064011803e00422abc01f0aad158e00f85628e3b007c38e4719803e1c62386c01f0e190b9e00f82e68ab7007c2ad4705803e1c1235bc01f0d6d011e00f80468087007c0214067803e019a34ac01f0d29197e00f865e8ca7007c32947e5825e2a72343c21d035d028e14e80a282cf007c008816687cf023c31543cf85ee2202137c01f12b108ae00f865f0a61037e00f801107cd026604c80de83ab054c4fe41218522) (ReplayFast.packedGroup 6 0x54424a4433867616a4292852311e2095c530886c85d30cec2d485250a4623c41728257055e01142288433067616a429184510a4a23c417282af008a0ba42ee44338a9e197c0b78105020602e4094849308650ba616c82e705d20e8c23987650cee0402219c40508e611bc4ab843284af0abc02285f902ea1184371838f14d2123c2488a1304ae00da172c2e511d10a9e27782a68d0b233445188b309020f3420f87890bc619c617c899e838f071c0f242e591e20cec2d4852305ca19c4302886d0ca6175a338c6710ca621b2338c05d0d8e14064a8886c85cb16a447882e50c0a176a172c8f11462197c2a882e510d90a9e38887130db61b9c4e082a685cb04344c2848f0922059c0fe82c6854f16541f284ef0ade26b4342401991e20cec2d48525003223a415382e504f60a9c0cc85010ce1006600c88e895f30efc23540198b5223c419d85230f72181457c801910d9140617285dd0a9e197c2a88afb01621d941d4850095f70434500825c8033018c573806113be09744c2823b03fe123c2488018873f0e741cf837895f3197c02e85dd0f721d0c2ea86c787f62b7a23dc0590d8e11ea579c3fb096d262622d898895d715145784719835a061c57745a58b4a2bcc38c4969821a11cc1ec8aeb0589167e11d82c487c70e741e3859f07c507c60f882c2895712ac0ba896894ef004453b4af792b20c0419645a991d223c4436854300ba0e0c56f85a90bad0e0e2a18954811b023404387c306d60e0a57ac95915c52b861fe8ae08447151c1114af3825e12f2578c3a312e52bbe12e83a30a651c6e086847484bb1c6c033422385b609740fb81a304452bb64b989e9074625620adc0590c561ab40ad43f58aee0dc4271415b91f20fd40ad4aeb86020c0c0b34ae984de2b8a06fc00d01bd277e571897713bd2b9e3a185dc95c70b14161810d15c52b862a2805d15c12b960db857909c92b8e0fb806695c3151456f44e7806600c427345f58bea00aa56fc3a3078d2b762298414935b13bc19e89ad00b91c96108872484db28cc0b184a4828302a4167826c824f0504093817686770cec4364adb892211ba19dc8f1067615244744ad9817a106a267c4cf00b926964ac89a494fb23bc4728857110a15bc3e8499185aa26422d0ca7d123d144e00782028677017447888e909b61aec2eb8513067616844b682e300ce0e8c5488aca8b4308744b645138a2616843b3853086770ea419d852f07be28ba56bc46f08d604341cf806691f723ec03d4ad585aa06240f9438f897a0e3c25d4aa78afa2a9a4fbca3b13ed2b4e1d3857b0a5d2b3e1d2801094f70b14163823b0405287e10e82f093f3004408884748b8709bc560430b87f2141a02ec30b0b8601724a5c45d1311214e247849100210cde16982a90651017602e833703f623aa194c2c3046a0ca22d1c959058513b647685e911050e2e44185eb11a10d362ee834d12950c2e02e833703f623a2144c2d503e20a22100cacf10a907ee5258919146a004202ec8530b86017447541cb90a222cc04a87fe80bb214c50f830b00ba247c235846f130a168c088821d077a13b41d38a1f0e0e072c0fd405d90a6170c185805d143e2b544b58a7b00ba287c10083bd08d2255c5318959071627e253dc05d143e214c100851515a2261c1de846912b217244fcca7b04250c2e50f805d13d21774185805d143e27a4569896b95221c1a429c8e9143e0174429896b13f12b564b9846907c127e64748a1f00ba27a44298a1f00ba27e24b5cad1077a2b4423483e1059207dc0fe806702621c0c4b58a7c93f327e4569c46905892b4623982bf0a6525ae0a8809e90a723a450f898503ee11bc088846b074e0174161891f043a1c0c39587a1001d09160e282448eeb044416445a3943e2614268c2e10bb9072e0ef81cb001d07ce0f9818a879f0f3c42943e183fe0b22100c7750b92080420b80b515a2287c3ba84d10d7601741f085a30b761c8c3ba8a1f04021aec268805d082e0f84531896a87c302d405e83e095a308043ba8455082e02d405e805d143e134435d83e114c61c1c35d896a89a313441ac85cb12212b3e17b888287c30d4c137806707c20b0a100ca1f00ba080454886bb12d61c1a566c111092211b20efc1df001d2b2e4b9807b145f14bc51a85868eeb28bc50f4201877a255c13784d105860b141008113076e07dc0f9877495931d9420b4ac78b7a2b1647288dd11de20844428857158715bc5594a1f90de21b42e1c5c30bad274640389a710450f063b289bb13a201fc1e049b3946a24644d9451f943e222428f889895830a0413d82ad018126f647288b911de234c4de88968b5716ac1974abf88ae262255ec0b9122924661d389188513095411141fb83f60a22013c3a7004d1d5e3ab8880956b1e342354aab874e123c23542898a620fac14485868413166c1048594954322dc453843b1005187643e861d103100d60988034952b285c3e54a938382296606982a2946b14bc11e853292fb22a441e897d1009043e0878076940f144441d49cf8922123c007476f83f614c23b2c46b0b6611ca386c8b911ca25bc44b45b3829a0f0209fc1050ede04fc08045a394c611aa285c8e70ade237a283c48f07c513b6287851b06b90b061838a34822b0cdc2998a3b11ee0b0423a815302290f860f9870686a328ec0fb85310a66)) (q (ReplayFast.packedGroup 6 0xacc23186fd0a3a012450981050206036c01b80c504b60c1401a41af856206bc07e46dd8bf6146c1ff86dc8dc70964371460d8bfa0ac41308a05092a054c30641bf90ce06fc381c86f0e6621a237ec2b308ca1a220e0c00d00221bf20dfc6cd08fa00ac42f886b10ba218c42c84370b7a15bc3d98731107e0bdc14787d10e2219fc35f82f505060a1421381c1037e29620a3c465008a14844f7849502a2051c4d746d5801a004400786d48dfb003c393402b90de17bc01588688de717ac3fc45538bde154a371c51d0b611b3600c886c881b02a423c840c8d97282c363862b146602a420646c78a7606542644601886e1802223c5e7088d1ac627986cc8b1f162c2c74619850a0354069890a8c170a7430c415b942e056a300c2930c15120e27e8482835f18040d746a389e21b8a346cafb00cd12ae25784aa829f053c1e0432986020ca2343c52b0e1d177e2fe86ca8b5311e43584447886e1e6219bc301066d111627a8ae481f7111c07d4029888a00a221fc43f0f89169621c896e8b1f137428541bd8c5618a447c81bd0c0d15e652e80228ae3152426b41bd8ae206f427242e585f215e42f1403b8a822b4a00cc86f0de616ec2d4886f10d2163c00c803b10d6219c43285cd05c900ee2a484d50076135a2c7c86f10d216a400c852310de21a439985bd0b49148e1c7854909aa135c1aa8522871f1194235858f071d173e41887e91046033c4c645ab877e1592249c7fd0fd61fec278849309c916a6351886e8b4b2174431885f10b21fb441f84811545149e41885eb104d13ee27d88208a3f147c27d84f71039147e44984f9101d13a62b784f70b550ed61da847a8967029c14984e8871317f407e8261071216da201c4630805069e0d382ab121911c62a084d509ae261c5264403856a174a01dc987146a00ec29943d788be0dfa1e0c5ff08c6286a1cdc46b08de255c04e845f008a26bc25a839a871f255c1c8833907ae0de21bfc5fb07fe12da0d7c26103da07bc0c28687035e0cc410f86fc865f09840f681ef030a073c120823f0b6a12cc1974129843a019a060c09b02520302095c5090e19006600c886f02561e3c2e7841708de1054094805d0cbe0f02095c01910de0dfc1c785f10bb6175c39f812b08dd0e3e437801906fe16ec191850f0576145c28a84ef10d6219c2b7885f1016216c431885906d60fc412889310dee166a1bfc01910de16a41bf85f10bb6175c2d282210a3e276c1778565025604bc23884bd074e0e3c201451f8bb624a4173437f803216ec00c84ef06fe148428e886710d60b94432437f8bbe21bc00c852710ce21a4399868c85cb147c2b782e50d8e216c1a183f106fe217a363c7490f96223424188ac85cb221c44c889d0f6a0b92293c0190a4e146c4354527803221bc29386a38bde1cda2d4c86f003213bc38e87030d4614842d486c710cd1a8e35188668e070064381886e8e3b17c42ed85d715f21d0a363c56f10be216c36388628e07156443546f38be21cda371c56f10e221d443c86c78f6a1b32351c6a310d11a962f9897e8d47006443785590e6621ac2de868d90ca202c41f8ac310b119de464881710962b0c43c45598bde156232bc7610fc623bc46e88971172120c329c56f11dd189e2b788d8886710cc40245df8b7a00621e9c45508290eee25b83d30776100a2d5c6e70d9a22622d4c5bb0031120e1a184390d9a177c372853b0a7216a223fc8d3117210dc47787e30f3e1d8444b834306d60fc42c189bd129211fc24186a50d461b6449a8933098e1b3410587ac8677003419d413f81760ab422e813e829f17ec28d851d00920acc0ba8463020612fc509814f0b55184e0ba84630206284c0a7832a8c130d0c13e827b014206344bc45a9928e1024207812308f5148e4b6846f043a04ac0334501874e1dc2249c36f1249119e0a2814f020510ce45488b9122620f21c6c71d15a502363e9808d0f750cee00780110d190ba6433885f12de216a172c8a111321b3444341fb875207ea00cc01911e216a447685e90bce220c468823311d10abe2ed85d705be1d0c1e283bf0eca106a00cc33b11b600644744021928e1bca00cc5a911e20064010865f0aa20abc00f886d12d22612157c60510da0a9e32985da8043008447885a914620b9c113c3a31365008600c85a911e218142eb401991c616a4476856f003220ec01088f10676148c15785370cbe1544172822708a6105c56e8a4701660e341a4846f0e060a9c23e85e310da0bcc1f04227916e197c08c8537092e200c3ef879b0eba13bc4538aa1044e08cc4414227814e18241a2856f05d21af437286f9091627942cb8227049e18a41fa863485d30a74053894712ce244c02f847a85cb12344c2886c855f23c42d4833b0a46017436385010bb9095e31386a0812f07dc07b402191d2238c2d488ed0ade006441d87df0f361d7419d85250a4623c4172825711a213bc1748a65116e10cc29b854f0cbe04640b782af086a116c45389c906de0dc4436810d08ce269405088550c12008435e86e5085224944f24021868a1b6426481950042184c06980970cae263408386bf02720f5638885e2855f0b9447888e305d210cc32f816f0aa214dc45b833b0b521494291825714ca23b42b782af008a13bc0828103014202e445388f3139221b43048363130a0cf41c983d508a3) (ReplayFast.packedGroup 6 0xfc4221837d0a6e14e429d80a30db625ec01f40a38d9e1bec2cd824b00ea121c24288f904da18da03ac7110df61b3c18b84a2807f110c1a183f109e21b6c35986730d4e24cc3328385031e0d9c20484791466177431486210596181c051803e8013053402f88b5116215bc3b282bb00b600244098ab3108d00861d18af102810026444800913fa148c4594009915a222403a871102b6121423e81d10df61b3c34988b5116215bc3c187c303ae058c23c82cf094a08bc3fa829d00120082117c521071d075e4568485090e22d445884f10ade27843c187c30e8218dc2cd85970932126c29d8685133e148c17c87f5053a0c7a0adc8b5116215bc3e8884682832a443a34075916a22c427887c30e821b6c33486730d8e01d4409829b0326094404281db028218ac31089ab005901d644481d10a4201d40a3838e80eb22b43e187410fea27f4305405f8eca053415d805b00ea056c3a88791119610dc24085a903ae206412884ff00be08bc36786fb0462111c4c985750ae6093a117c3430326240a02fc81909fe09440c9829b090216a421b87d30f221d4411786930d9e111c11885750ae6093c26486d70dbe1b844c589530ca219ac33c81db067e00b4053813700be102a19fc81905361f4c3c887510c3e188431a862b02ba0b3430e424f8a761634049815d094508c638886fb09fe0944240841f0bc6166c4cd82f90a76267a117c4ff04a2064c14d86db0cd219cc042822f03b6029c01683e70c41075e46584810b5210dc3c8875103a2075c1f884fd04621b3c37d8711088e128c0ae83170aea15cc049824f0a76264a18bc5e3062e166a118c3430db61acc35386bf151a103c1c28a5b014a00fc30f8607031e24ca0ebc8cb0902223c46f85230ffa082c067884e82b70064484807509e21d940a682bb086e06c40ad8231090215bc2d4858303ae1b3c54a81508463257c4a7897483af13c436d866912ea075c3d3829b0461075e33f84f1086e12042b789c906de0dc41338809053609440c984f1086e1b6c35986690ce608bc36581db014e2ae20adc76500ea13c421b81b1029a0aec0ad81d70d9e12042b785a90b062a5439c815083af10dc27886db0d4e1afc3738975011a0f440eb898d0eb627941b78925041b16f442141d786d619920adc76500ea13c421b81b1029a0aec02d815b0d9e075c29184810ade16a454a81510c2e082c3904021853a13c42ca85970932092c010420b886e00a453a842883af1bec27884370362163c04584810b521d540a8415b86f613c436d86bf12ea056c2918481131a15bc35f843709e21b9c1e881d109c616f40eb8a170cda022a0ebc6e7086e182c249415b8b1e12043eb86bf086e10a437384f109c60dbc27283d10db625d44928a2280eb1d940a688e104d201d440e819309ea056c2d28a8f1265056e14d82bb119e09a42d484370fb61d64470815b0d261b3c38883cf0bc6075c106853d07660ee41e641d789ea064c14d8437068e1d8c36b86df0dc20b344c589530cd619e42138a0b135613843158ab903ad056e27a81930fb61d6436d867f0dce13341fa833f0ee501d60a682bb0eca233c13485a9086e23843ed875903a21eb434986cf0e22239c0ad87d50b9a224c213834300ea1af436086d9128e1aa42638933151a0e04105862282b7053415d826911c20b943cb8759119e016c1bd83cf0bc615dc291880102ca282452482cd02b5148e29081470a450f3e2de83ce8f5b10dc3ed87590cfe1afc3ccc42706e20dbc3b9c26714dd1d960a688991142227444f88a50ade120427888730f7e1cf409e87110cfe1b9c3ad83f506de2844133c2f7051e186209ec7d1142100860b280a700421284326802901de04f4133460b8d66193c339860a836300cc01780311531016e41e814d0362234c45c88e5115222143b0879f0fc6194c46e88ef0a1210dc27885a9139205441b8836f0d7e1b9c02d89e5124a289a0bfc3a913f1054621b84f113920dc436786fb0e22111c172841f0c6a1f04314414d803205342f7890e829b053400c88eb074e11cc086838c829b00640bf8495029a05440a988eb07c2292c1d4872303aa2a0c2c2809e82ff20f408480191172234c47288a9110a14244758a27086e1f8c3b082f7123e29b4383817f0e921c442f1856d0e5e01844c24749851e19fc35f82f50f3a0a1454984268e370e9c38d838c8e6f04442374731875207fc03b472788be14542e9471d88c6284a366c82510de17c43dc886885d317ec22f83ff0ba6246c4fd401990da1b3400c88250d4a21ba00cc8670d9a20942de885f10ba218c21b88590f661cc400c847d107e1c7443585ed0ade0bdc2f187110d7e1b9c4c6899d05d2109c3f6837106de051c492880b09f2139238ec55910dd16c629b85b08d9b06fc436428b854a0a2a2f4c5f1144109ae15885210ba5085e2d2889683bb117c2fd851b0ba60ffc36e85b709ae003c10b81dd035506fe43386cd037e123c248847d10be1ef4381822510ba09ac42c886f0be2175c2ed822105de046409785e910b6169436086e90e1e21ac2b789be8e1f150c43445e98a6e17c43d987310ee6117c38684c110d60f942f4856f10d2152443284f10b2a1bec37b86db0dce250c26386c707ea107c51f42b78ba616f415b470d88be2a1a182c45f07fe03f406dc04713f500de2ff83c102ea)))) (q (q (q (ReplayFast.packedGroup 6 0x178c1b882f700010276004803f000a1b3c37d8711003a17ac21b80910902107c1728a17139206c41b886390d3e032c20780a10b7a027442140cb800a120401f843713920dbc37d800909860cf42bc80eb11ce224c29188ee812317ac044c4810f990006037862f09ca198c32481c30002035a014c5090f9900760e8843700be029c14e816501121abc35c89351316190433c80d114d6007401480ef0196010430f860709ca06044d5408980be059414e80a703a210dc26180890d821b14374864101a20242044c43712be0744261805f014e0a740b28913151a11dc19e80eb05760f2c04486eb0ca203bc0438041028218843a98a3309320824134408982ca0a7405381d1086e130c0688141004603bc350864d0c8a259c04485bd14d61ebc240848b05ca1852075c553012a23aa044c29d13d625744d582cd032d017e37984810f9a04ea002c03f0012006433f86bf0dce001402f80eb101a13e4044888081d721e40a6887910e203ac23282b5028e263406489af0e6e05f2075c8790fde12040128a3680bf21e421b87b70e6a209c240898d0fba109c1b1805f101a06d42de8841052203540dc80d305060bf4151405f90e21454064805f0fde03ac044c5531109017e0678a36800b1afc01f800900be162c0028831086e12044c687dd084e032441483630a2a041c27c8089100d041e2c586e7020e16f44e841078d7e20c424087dd1052145421b842706c62634064808981d616f42e740058032242402f800509f200fc35f867f0d6610dc4af80890f4e1204213837106de099c404409192262a3407784770281022601f86bf086e017c00284f709de162c0048091011212044c6842701920d8c10680eb856a011423289af072e0e640be835500fe1012048c03f086e017c00284f709f21afc32786b30012130c044813b014e0a740b28913151a03bc23b814109021d4a044c437051e1afc33f8481154a137c2134005800a016e4848018800b00fc02f858b05761afc004805b029a130c00286bf086e29ac359895f081a1b9c06886690112202404880a3053609440da847701d600b4483840e805b187c314802d0322076a075c6e70ce6130c06880230d42023c02c40a38b7a1eba048c6e7101206d4128829b0d7e10dc53586b312be19a426184091482034408e81390c0e1844028815d0c3e192401680d703b20d940754089886e1acc4af86e70cfe0a3c4f5808903722a92044c7a70145001635f843714d61acc4af86e70c9e029c14e8165122600a454680ef08ee032c068814d028206d4002405b807e1afc0a685bd001200fc02f858b086e1acc4af813d00b60aec044808d9086148c42840898d7e10dc53586b312be103437386a70cfe130c17a89eb011211dc048840f0142027404680a389020bdc3a4409d856a01140a3846508de027408040918dce27ac06884070046001434e80d30c76195408340898dce27ac14785170d7e10dc53586b312be19fc261840914820cf40688139000a022452e80a30dee0c4c4a180910c3104f60e884370dce1afc32786b3098604f4053829d02ca244c54680ef08ee03440a0814d890216920a0c04104ae008a09ec6b3086e257c35f867f0f461204213837106de099c09dc5bd0fd504e6303869d000a15e41f789b50e0104762618005036a27ac40440d186de138a051c673144a092204ac50f149d021608682c880bf002402f88390aa620f202fc009007e017c467855311a5017e35f867f0d6610dc4af805f0aa61f6c134879880bf1acc21b895f00b71afc33f87e30a12109c2de837106de099c42b403f8012228401f805b0e2215bc439889d00be00fa02dc009007e016c2b788a080b7002401f88731152016c45084f9102213a4443858b010a02544fe4085913a228427c881100be1c5c30d87150da613a444384810b1620ac3bf873d010a1fcc04ac523114502162f6829d02ca128c2c98321063e0b3416782fb0ce1017e240813c80b721cc373867f114220ac3df873d0b7a21141fa84e306de099a01fc8a50aa622a2004c14d057600243d5876d0e5220d4416882b1062209c419883909e210dc51e8481139200fc367878902a100fe1b783710e521eac35f86e7131a27944928a14801305343b2800911aa21ec46483250c4e236401f87110fa2213201fc8af086e1f3c3a688d50cfe1afc213837106de099c42640098eca053415d800910fa21d443c87350eee1edc440875709e2120421b803f101a064c02d86cf0df61c4422385e3010a14ec04a80a908f2103425086b9023a017a04ac193086e12044e4836f06e218ac31886290d160b4404a88f9088a06dc11686e50dda060c4b38a430c0d025609d8139131a1b0436286e90c662a7a042c43709e20d1c2ca85970dae1b7c114824d1316254c4c6840d0276267a02dc4f1086e12044e4836f06e21b6c35986bf0dce1b1c04286cb081a263422281b50c5a23e4068860e807f002443a887d029a2204278876510f210dc3ab848113920dbc1b886a30f6e1cd415d805b03a200fc36786fb0e22111c2f1887f0a461fbc05381410146165c29d86310d160b4404a8a36814708a40518252828311e40b084a0814713c40ca86c7040e1b8402fc67904e900fe3db87350d7e1b9c4c689e5124a28da004c765029a0aec02d805f0e821f0c3c188b1115a22d4278856f0012) (ReplayFast.packedGroup 6 0x135c0d2805312b2019c57189f7021a0c0c26583a7004e11d2000c009116600240008019000a22e2009c34f022a2ba2002c559000a010400285590121002600080090ab2021c4754009810e23ac004805f0002006416f850d0b7a032c24082bb010e228c21b88d7002e004c35d853713c62b040c6819d030e09742d589d3078a0f0c1798a55061a0274040871106f21b6c35f808d099213bc1c884650729017e043805f11d5027624080b0811b109c26487d509e213f4447405f8032000416f8087011a044c07b8a7b1502084402f85d8811b006400082df010e0024046809d021a2b040d6821f0d75032e4658677119d02c628585e2813b29ec163806500c21c942e1408d80320b7c1c381a300b629ec35d83c5077e0444235808d0e45021e00c8001010e02740ff80cd138615ec0078111058e2bac137409d8002021c00480190b7a033407180cb0226168404e80d301ce02c449140e792220e8c54840e38032000404380cd0b7a0aac11180cb0b4203641c389110a8a0e8c56840d98226034c06c827903aa261206cc113013e038c48f40d3815a036404f40cb8032000404380cd0b7a15640658706819b15f40fe89c281970ea400080870032292c065402982122214014885681970044186838d00c62ba2058c11304de09dc1d1809f01c611d204ec725035a087407b408780120064000808703fe02740c580b10b7a073411f82410ac502c600c838705b60b7434a878d1309027600c80010012021c0488199158d02460ff801305be274c28682c7021a197c56083510e31021e00c80010b7a0104048808704f60a0415680c1058e0b140fe87950619021e13782db0746021c3838113011e11d40138a2e8123006404881ad0e4a087c10e83510585024600c81a3010e1c1c089808f130a009c24a8a2f03aa0e8c137408f925615aa043c3a9010e15ac1e28a6d149602363c98494810f0ea44d9404185be1ee4020805f8b8e09ea020c041035a087c1a889768083068c35d854f0d19008e2aa89808043018c03085668013006400080090046008428785bd00be010400b81a10d6e018c16e810d04ba0b140fc830d00fe0eb452a404180be010402d405f80c206a435b405b84de019c0868a7a8083155426a83bd00b500860208019000200242de88a91212008442b40238032000400485bd0046143c04a8541154e135c0d0805f15d209bc08a830d03aa247c03b405f8746016e1a7896a8047000400c803f001216f4020885700a62ba4179802300b60a34484802110e6229440887f3053e2aa4347405b84de2ba4488827d0352030412e806703fa02c4186873108e5008e156802280a7152c113403f8a2e069a011c26f122209f40d480b700cd008621b860311ca2214329850900521c4435f80250256201428a82ad13e500762a5825c801300142de82df0d761cfc2ae855f021a09744b08a8103f2248418640058a921aea001c4db00ba135a000c001117200040048019116615244b681fb00422542000c009007e000441a887d0032010400188e50ada154c28585490a5e0e8c4aa4003919623942a988e1109e12042d484370fa61e443a8808905ee0a3c38887130e2a1c5c35986730cfe1afc4e086d30c360bd43ce8285084e111c10280d30c5a00140dd824b0c1e000c19989d8800b1f4c3a8862d084e1e44049899f06da0f2c24f860f00060c6400d400386360c7c165849d0b321772000c0090032000400188d3003200240008003110a00fc21b801900120004001856d0ca6142428788eb13fe02542a0803b154e135c47b853109960d6c3b385bd0e6e215c0a382971009000e2b685530a161524001852f0a62261c0fb81ff0d2d000601f8009003200044428879086e154c440848110fe000c43884f71439000e2a4851509aa0d544aa400180b6001438880090082000c0048041000200fc011805309f60072029c37b0aa6147c00e40418212154c15d4023800a1c440208001000a1c4401f80090032008c044805309f22022029c7110df61b3c349805300be120437d808b086e1b3c34985a9010e0a740b2820b094629240178617019a0fa431b8597132e0c82043c7110df61f9c4cd85e300ea14dc3ff82f307ca277c1aa8ade80bf1ce43bd880f0fe20a6c4cd82510902107c17281650b3616a455d899e80a7022c21b84c301ce202414d899b04a2120420f82e5088e166c2d483e9036201bc31a86f10a7e014c04786670059000600080050e22149c001c4810bc60bdc50a40018012001438880190002000c27b809d004601060148a268047154c13483cf0bc5000e00080050e221b3c349803f0012023402f85eb0046059414e80a703a210dc26180030d5e1ae44c5864114d60f2c09b80ef010e010430f86250c6a1bbc282824b05f20c7a011c165053a029c21b80cf02ae082c32589011316032c215400383a2130c240891308ee2a3421b840d12be059414e80a7142e008c07781410006271c3a940238c9a192c4b3898b0ea6008c3508aaf00b1000e02081410c3e1884001836f0c8618ac27582cd0016070a046c009000a1c44048808c8197137c2128286811b289c2a985bd0119000601f801d000102762f28109121e0aea00ec43709022872000c03f0012074400287110df61b3c00e80e70bd602743578935131610dc5358481131a107c2138a1705ca)) (q (ReplayFast.packedGroup 6 0x24e42fd83c10b7a026448f80c301c205b408483f90b6a16bc12f8569020f2b5c1ce814081870264058810907f204e42d74099891e124408440918bf614740d78403008500d600085fb0b7a143c1e0804301fa02441fe8959006a04d450c403587fa25642ab85a702e6043401a8132812316bc2aa855712b205cc0868133097a13041958adb01860264247809081fb17ec158832f01f9033605f80011272045408380cd11d504ee16282c3021a044c3928ac0822b000405f8939027604541fc80c7099504562fd81148293087c2e14115822a118c25b41478dfe1c1400b800f02830dd4185413b891e124426540fb9152237444b883d104203ec40241098d86037c19d86d5038203ec32c4107821202fc0008939020e04de2de8040821302fc00089390bf6147420180430212123c24884cb04b204dc15585d303da129c12085b4826f02fc00089390bf616f428e84030212123c24884cb04b2010c083813b05e61d3c0a4823b0dc61b440f4821f00ce043409b413b927217ec12c851d02821b8c368814704260b240fe8a9a8213000405f85fb0a3a100c021813b04b2053415581ed03de07140d1891f0211053605f813b04b201f400085fb0a3a100c02185bd020e24e40a6874f02921b8c36881e9043e26142b4414d817e04ec00085fb0a3a100c021893904b214740a086e30da211bc0a3c10d00ce004c0f8414180fa020411e83eb05920b0c0f4810d143d04ee00080bf0bf6147420189390276132c1fc8114827b004c161413b818e000209cc547130904de16382cb10ae04ae45c88a9107a12cc4024121923e03840aa81690425047611b85b4820f02fc0008939020e124424784cb11d615045534115897a049c2374107820e02fa084cad700f1041e287846f021a155c26a898708d503de00880f6817f000405f80cb837e1b32062c25515ed02fe00080c50bfe125c33a80bf000203142ff8675019623aa07fc491091e214c07bc00d001e1bd2077c3c1056605d42318a130a2e0122069c2b302ea1c72065c001018a17fc0298959019618fc15489e7066e06a4132827d00ce04b419840cb818a032c029895900021244247800515ea261c2348301058e003c0fb80d281cf17fc1598612818b03bc47580cb08fa03bc2de80e70002123c1bb84910be2176c2eb82cb05c60b7c4a883bf15221e0406280f708c6283c23982bd057e0ec437a800f00460ad412285d303c6040207bc8a3039620da077c0e70002125c05f80eb8be20022073c5bd00020354065847d14fa1c4435f88b91152085c47240d58be224f2065c001092e027405f800101aa17fc237846b021a261c06585c90775032e06584d5077e019a071c2b302ea118c07f402d94da247c565802d08d90356000809d092e02fc000809d0b7a1cdc47580d5061a28ec06cc54d13090356029891f15c62ba4536870707c2043439d8a1f14ad034e29586968197136410f84d4817f02fc45440c782222b6a05fc8e511ba173432b88e4816302c4088891f07c201da058c07d00fe05fa04ec5f10bb6175c33a82e312a20f0c49384bd096e2b3423181768123044c006809f010e04c4063408d821a021e2cf82c680bf239441e88851042074c42b405b8b6e16bc11c8262808322a446e88970686048201dc85910162194559883e800316ec00040398a3e238440c8503111d008e43f88d70a16214446f8ab3103500661478284802708841784009854e175a002c9b3005a11ca000c0050002006433d88b8800b0004004855b11ca0004004855b11520004004855b11a6004c00082a900320b4c13e80090bfa0cdc31f80050ab610dc011803b058e030437e8038807728343924023886e0aa4169855b004600e646e8039112d008e15482d304fa18fc37e80c1058e008c392403989e61822009c0010012156c47280010012156c00285bd1152004c46940238bfa098428e82b10c1a1c6c4c2846f00ca01842a382d502222a9c2db8331007210042278178802710dc2fe883d11ba1d8428480230dfa225c095834309e61af40908a1d0db2098428e856d0b62131a004c00900021a9447285bd0002002435280bf000a22a4154801905a609f431f88dd0a1223bc42b865309e211fc01d80130e4a208416181b905e61f6201dc0c1100a23f401282f30d7e0f52011c7e310ae008c40240098012000433d8018801302fc00288a911a6239441e88dd0ec214243f1879f11de194c2c188970b7a215c01188050012004c4104023804a1af436289670c821802009c147045d001600080190646001431f82d3034206a4011850f0b7a17f419b801314f6016c08985550e5a13542d7834f00f61622009c1a9034200ec04a854100261c1c06c84ca804700041918019000a18fc0d482a905a609f447582d300a62b8c1db83030602132c1d38472800b00040028323003223ac2878323007602542a08aa709ae0104238876700460d2c4ac80f709961c1c1818aec808317f42878261071228ac2db400580020c8c4758001064622a40008323000a2392016c10d0e750016000832311a616f442b865311de1e7c3f185090ec220f405f8009000a2082004c437052206e427c878509ca28744e480cf01aa1b9437586ed0dd20dc44a386d30cd61c4c2068447147218d4016824d0c51001600083230032145c002873b05ae043450082c6800b) (ReplayFast.packedGroup 6 0x236a02fca1302f604b420b4053815e1062021c0070829010615785db000e1d7c20d403f86d606e414c80cf122e1ec201ec927152100d62dc8004805b07dc2a385308047120449d8088802717ec28e8402800b16ec000c0010196000401a800500261bf428d8305091e177a009c001000a17fc01a845f04d6004c31f82d305520cdc1328727066209f4392817501820b1a009c001000a17fc33a803508be004c18183010996008624783f7096d004e00080050bfe00d422f826b0cf6004c01085610046123c24884cb005a00dc02e85cb065225641e384c1073e12aa01bc5ff08be09ac1e080da805b0fec2578959018a02340334023800a00042ff803508be19ec00980210ac20ec448f8af312b211bc1618111021a020c0338ad505121c1c01b84ca80430014000867b107a22a42de88570086008423e848f099607f44c180e505860b2416589f101c629fc45c4021800200d4002845f0bfe2bcc57a4013800200142ff803508be09ac28a83c1008e004c010848f092227ec1fd84af12b20cb41618235041e144a010c45f0bfe14541358af312b211bc03982c3021a0d2c3b380671322295a009c05315e90016000803508be00142fd851b07fe16f4010801305d2123c1bf4021804612440a284be8027004c000803508be001428d85fb0ba624e41ff802d07ae123c24889fb0042146c0f084cb0b6a16dc11e8a9b027900b62fd83d7091e12440ee8557021a1c3409782c48027000401a80050a3617ec2de83ff00260f5c24880238e9e04741864013800200d422f80050a3617ec2e9893907fe010c1eb848f13f6004c010c2b701f21c32009c51b03c2132c2be85b4800b000400285bd0026008447585f11281008600080eb00460084016826f0ad6018404b8148805b0e8c566874f061a08ec29a402380a600842a6825d03fa14ac566830c802716f40098005004604ec16f8ac48047001400080d5004623aa012c4f91335008e0298ae880270014000803508be14842de82ab0ba600fc2f8801311d600840118243046e08fc11d81e70a6a068c1d1856a8047031c186402194760d4418684911309004e0028001006a117c29082ab0ba617c445485bd08be148415585d30be223ac290845f0556174c2f888b910ae2ba40218065130a2aac23e802d0045001601a8001000a16f40098021007a17c42ed85d712a20af449540138b7a001417980350002125c0098024807b2394477885700be2084329868109f206e437484e4804b22e445487610fc6221442b883d100a00f4501843b059e0b3433e894708660ed44be402188be011415a8467061a02040164005800200d40028013004223aa011ca7d0e221afc01288048043000401a8005002600840fe85bd00820b2c1614005804201f404085bd000a00d40008023158a00b622f8521008a100c15a89fb096a284a011c5bd000a000401a85f1001227b40114021800200d401080130b7a117c01684cb091e0fdc03882c5024e12e2038c2cb0083215c01ec88505ee04aa01bc3f706e62b3c283402d802601c2010c5bd000a00d40008021158a0004290804508060ad40f5839b139e073a010c5f1013a002407f401388be17c42ed82e312a20fec4b84005800200d422f851501aa00dc0028047056e004c04089fb095a247c01e4013800a00dc00080d5006a145400985bd039a0214265848f123e0102009c00101aa00b2002c00101aa004c47581fd004200144c18078800b0ea400240218f4a1caa009c035000216f401b80d50a2a00b404284cb091e247c04880950336008400984d903120d540f98066812b275c04840138042004a048c8fb069601ea042c0d500e312440888120805b010c265848f0059010e24880b0806f000406a80350a2a00dc0638043010201c401e80150226021c54182c905e2018c1d680c2807b02440fc82c3059200f4086801309ad01c604081fd010a09040388983012101c603889e8812328b41a58078810b07f42b14071807a077a021c5150b7a035406381cd0996123c48f80410bd22aac265402d874e00b2020c04300e201cc1a5835509a6010403d4073826a1362038c13509ad010e02184d909aa008450f404386960d5403d803d09ae01060f98566807b1d9c0428a1e806f16f428a800108be011420182b5006e01f450984b1123e0394187403783d6073c0cd81890a3207ba01ac0010196000405f85fb019a00d431f82d3055209f401b82ff007a010402180c1058e1c9428e80fc80830f04073851d009100f62fd82a9006e0bfc18182d30c7e03bc0d081a9018229ec2398987012900de16988fd065605d40604035819a02fc0008939006a0c0c17f8301006e02440204037800217ec28780ef008603f401b848f013200f201bc037038100f61fc848f0b6a0c9c25e40378d86266436a80710cb21c2c06f80cf0876029c149803d037203b201ac0bf000224e40668073010201f401b8035012203ea061c2bf08e500d612d80010bf6143c01a893f047a168a039c0bf000224e406680730186024409b40c3800216f428783c1008603f42388589091e02661ed846a80e702fc0008939019a00d40488049018616f408a80d30132247c070816d021201cc54d81470b460194083407387f217ec039805d15ae12f41ba817307c6019a069c14f0922034a08acae115e9030e00080350122))) (q (q (ReplayFast.packedGroup 6 0x1f0c3ef87c7009e01d408b85f10f9602cc3db843f0145013e3ef812b009d01ae2dd87de80d3106c1ac87430501014610a807e809b1f7c095804d009f00143e3404d8fc601343e585f102561154097404d8fc604143ed85e700d201ac027806d009a014409580930fc604143ed856f09f2022c37d86e7134e028a097c0430f8d04ae2dc87de821f043c56d412986061dd2047c01d011e07dc163412792c6019a090c10d021102de26b819b034a02da08bc0090f1d044e04d82c682170c0451a83a315e9038e071800281f3292c24a846a81eb0874098806681c7066c0d28067006a11ba06fc417082a02e432f834c819714c429983db075501f63d085868087010c00240158ac215ac030821f042a0884140886f0586032c07182c706be1da403e80890d0e005206dc2c301030c24183800e80b7146c2fd83ff01be020403283c500b5020606f808101b6117c28d85fb0ba60ffc38684b701f205ac0b889ef01c2003c19a86dd0aae0d8206fc5fb07fe117c28d85d301b62a5c07c84c08103036c22f851b0bf6174c1ff8081083203d454b40818bf6146c2dd85b901b6117c2e983ff0102038407a891481032a2404083df1345036e1ff85fb0a36117c02385b90b76037a042c5f101b60f4c0398084816317c41e985db01620f143a141098212021c237847307b2003a084c111124503262fd84550ba50126015886c807f135c0d481a1016d00ae2dc81130b7a00aa01dc0c9085d00ae085880b107e00ac433803b14a6216c024803f0fd900ae433810b101620fc015886b104a03bc084403f807e045a077c56f09f203ba08fc45d0f91042e2dd885f0216009c431410b8b7a20fc3818859021610fc3f641098e06216201dc02b10d621bc43088670ade16f4089878f0be2218c059885910ce20fc01d81090b761fb421f885e81b717c422a80da822f16ec42f4113800a2182085c86102130014083870310de017622e877d056a01d40508415082e2b2432f809905de017410c857103de0114531410792960012077c29b1561009e4378869004e02c4436402790da197c2f885db0262009c43040e58262197a06cc3ed070902fe05282728177139c0de405f8dfa017a011c5eb004502d627886c681671ccc03a4077816a01da055c0ab00ed02be05780768137044c03b4089813601da00ac015022d00d60858076804f034c01a401d803a1524437401d8a9a1cec086801d011200d40138abd01a602dc059875f00f5009e06c873b021a009a044c54911e1009e23988ff0a560b244e68153082e10c424a401d8e7604342a6801d0a5611d42a6873b021a152c137808703aa009c007401d803a2bba013c0270a961a32029c5b90212117402988c30efa022402e80750cbe23ba044c8ef08ba230c3be8053020e16e4044807480a7117420a404981760ab402480bf00a616ec09f8359153a04a413f405381de0ab422e89b10286014c22680e4823b298c3bc85910a5d04564c48004820f23bc2dc810702130014461410788ca1054050835312a221aa050c45d00ea105c05c80108107020c46940998262087413c82ee8083105420b80b9008101d6460803d91d621a408280350cf600f42f285f1121221fc04c8435089611642dc88e71166237c4488a290a16120427b8a7100e9026646088eb10d219ec43f8007007a17c44848035020a105420b833d1376028408681130222291c0bd8041020e16ec2dc88e711ae22cc46f8099112226bc2de80e4820f20dc47388d71036064c27f84cd05362512020c3590e7e255201ec0350086176c22e8951007a0102082c98f0bde243c387409f813e01da080c5f1080503fe0a9849481fb150450c40fb8af615f400740f78f52292a077c45d055a02ec08040898cbe26cc1de808914c503b600388c681d70b0416240e3858e0b0c0a5830c816f11544ca8417148a029e059807680f707fc1634079916e200c220889480ef01dc03d8079001d00361a48414800f25042f8800d014e001c2de80350b7622ac45d8849087e1fda056c0e70cbd029e4a086bb05be171c05383c50b8a105203fc415082e0f141db400d85be176c16f82ad04fa02dc54e8035015a038c13d8187042217cc2de80eb00fa080c32f800d00ce01fc2f783a1137214ba075c117010e0c34162400d80f601e403b800c81c70b7c07140078be6001c43b40e7817a105a071c96513a5001e2f980e30d7603ac00380e681d71aec2f98417017a039e32f887e81c700d443b40118cbe1772007c167001b038c53b8011001e003438380f701d61972071c5bb092e1254008800f001a1c1c32d80f70cba02444c240e188be146c54540cd80c207dc115409986d61ed43ad405f88ba01144f682b500be01fc03e89fb0b5a113c04c81ee8107033445c404b8106012c0f240df93f627bc25b40db882a175c2ed83c505cd035626783d281a7115420b40cd900a221421f885681970b1c161814b0e9d031642482f710ed030e54185850589014e22e8052818314e455b400795b202f403180070e86174413e40bf817a0ab422e87e5020902c62f885d6814f09f448880bd043e019a04ec1310e7d02660c281ce812f022c4af85970b2a047c31b4095912a0d0c46d40858bb602142eb40918aa21342046c19f09ad022639f80670bba087426b408593c629ca039c74b0bb501c644a88ed09fa) (ReplayFast.packedGroup 6 0x8a05dc111004502de24880228167123c01140b1891a008a056c3a70045029e1d4802281470e8c01140a188a6049a04fc46d004500060008a06813b00042764071800201c203cc00100f102560008094812f0004100409380020e2a048c0010a21023e0008aa0811b0004530408b8002299a044c00105710216000881e810700043ae407f8002220a03ec0010c0901de00088e880eb0004476406f80022252036c001116d01ae00088a680d3000441d40638002200a02fc00111b50176000852480b7000447a40598002238a029c41b00d20d642698ae6809f15240d08ae706b21b22023c06308ae02e420e80df06b9003600680468033003400c404d92b60062023c415082e0d4c0538066807f01a420984da8073000442a403382d60374081400587e6001435640318e6600c416c88c502420042018c73310d900ae0c684cc804700044624021804219840e1401980ee105a009c77d0cbd001e47880018002231c08285bb0002004c4fa808b0b7a16e403a8a7910c2001c45f88ab105e230c2b7802b0e6621dc06280230fa210f4388888b0cfe1b9c5298019117a108c3ad402b820a00044618861000e20bc2dd88ab0b7222fc0098a7913ea022c2de889b086e19ec011c56f0e8a21dc062828f0fa2008c388836f06e219fc01f40138026011c119807480270134000889b00b2004c000808b0b7616f443b88ab018a011c2f8804f005620bc077881513da1fdc01c84b28057000402385f10061004e0098001009a00cc43b889b00021fdc04582f7000200ac25988c700730b2c556402b800220bc076802a806716ec00088aa802716ec00088ab0002013444d8001111600e402c801300a615bc000849700b61d1401988bc80b7000428b8101118d016600085b9117d00e6000808b0b7616e402c8053007222fc43b82f7115620542b781b9052a24b44ee4059820a231a026c04d020a011a026c047009a115420b85f10162175c2ed80e50109013622a8047082e17c42ed809d0bad011e00088c680870134060402f805e025a01fc04d0c3100f602680ba806f01341334035805e013431b4033809a120a016c04d08f500a6017804d11f10086017804d0c710076026802f0c690056017804d00dd00160268058800701343154001807a000c01480210b7216ec555800108aa0f4c0698005003a039c00a81fb136601dc1d18067033a01f40fa40158b7a0f140338221043e09ec1548014803b000c01480210b7216ec555800107a6034c002802b018e003c0fe89cd003a0f140338221011e2b8c34382430ee100762dc85bb15560004063800f03fa0084069800503f626cc51d89f7021614c41d180c301ea01f40444003805200842dc85bb155600041e980d3000a007406a8359016e000c01f876701ea14c42c389f710dd00862dd85b9000211541e98021003a0354522835901fa02dc01f8767008500862dd85b90002115401680130a3a032401082ab0ed500b62dd85b9000211541e9802d0efa00dc01989b6805b16ec2dc800107a62aac5448455008e03843b58a6301ce292c07d871e805316ec2dc800100521164016803500ea258c02d85bd022a020a02dc0ad15cd00b62dd85b9000200a422c896300ea016c01680350b7600a4045805d11a6180c44288b913da10fc402405d8b7216f42dd8001005200d4016852100be020a016c0350b7616e4000802908b2258c03a8a530b7a00b4562805b80560234036402d8b7616e4000802908b2105c01a807514a60414015802d01f604443ca80c2806b16ec2dc8001005211644b1807514a602cc01a802b12b2105c0498109148e146c08f4035816600a403a886f0b7616e4000845905521a240598a53012500a603a80290b7616e4000801d000601ac0fd891901f20e8c033805b017a068402e803508a211ba02dc5bb0b720004014801d00d6246407c83a303f6000c02d8067035600ac4c2810d01fe0f82035c029003a000c108819f043a2414089802a805316ec048809f00d615ec07c8091013e01ac07d856d00fe16ec2de85b90a5a00ac09488e51172237444b802913421ac2035c09f012200ac016c5bb0b72000401689c5021a11cc084813100d5027e03f88ea812301fc475807f0b72234c2dd88b90002022c048845d100a10fc442886f012716ec2dc8001012601941d18473130a26cc07c878d07ba0f14497841b0e120222049c5bb0b722bd41808303001e14041d38ab4812301fc2dd85b90002105408e8a63156901fe2dd85b90002041403a81170b8a105453189b308e6154403f408b805616f442b808b109202361718120811716f442b808b109204142dc80750cbe26ca045c5bd10ae212403a83a300db0244033406b8836105c22c8a6280b7038c0d2819b08a211a403380a7013d010e065853101f6043c04680f6806700cc07d403780261bf402d403388c617ec082816b0976124446340318f722302017c79b005e16e43c8402f8f3600bc2dd8782805f1e1c3cd84dd005e1e7c002c00508aa17c402140218bf60014069845507fe1c34010812d006e25c2017c02f0d821ba40358031006615bc275402f8f1612040178033085d01ae3cb81050f3d017601a809e809f230c08288c4809b1f8c09587df009a1e9c02787c7016601d408b806b0f46041c050845d00ba25442ea841701be2bc4057406b80d6)) (q (ReplayFast.packedGroup 6 0x9c03b803f013a020c03f807500be01b400f801100d2000c38887130e2e1b6c33f86e71382186c007805b00b2138c4f280d107ea0d8c0d9803700720014034805f00fe0004146829d0116018c04280450192012c19e8957098e14dc2994005810601b4373805901a201fc034867f07ea00dc01c807513ca06cc27183630db602d435f8673000201ac1bd8497001619bc0148005048e09440428013054a011406481e5067a00aa009c06d011e004a007c02300ed002e17c824b024a165c29d8004800701a4000806b00be01d403f808300ee00fc04e802300b60164001828d053a02440458063010a1184022803300160f2424483f506e2020400786eb051618f401d400b813a00fc03b828d0122118402280330016022c011805b06f6125c00080150dca138c4f28363036603244ab80c701da02cc32f8a2e802b107c36c89670029002e112800b05c9005605a828f051a005400e80290cc61aac02a82cf01520fcc13a818d031e070c4f286e70df6166c123831503ca178c0e4800b88fa023400740038046016420f8083092e002c24483af07ea0dc43e886e50dd61b9c4e486d9128e259c31e86fb087602d421780410cde000c016864701ae02fc052827108220c4426285968017020c011805906f6125c01e867d0d221b9437c84e313ca034401b801b05f2092c0058125059a001200dc41f06f6125c00e802f0bc60bcc4bb80350dc219e43378043004a165c00d8020806b0074355837b092e02d4014805502320fcc32f80670b360fec05183c704a20cf40108181099900be00e85e10842011c01a802f00ae1ad448e8028808f19bc4a6811a807b107c36c894712ce02d4337802904960b9400286fb0dce138c0688421007a01061a28539098d00f60168a41007900160658004805300a400e800300860d144e54011802201da00fc07500ee15bc011805880230b7c35d80110aa2030400f808703aa02cc007401b8622006a01ac6ab006900fe03b8047007e01dc02480178082005c02680b1018a023405382e103ee02ec007809b0586090c3b740418aa2013201fc00100d601bc036843900be025403a8083092e00fc02c856f0d621a6c372853b0a72251c20480e5081d00fe03b80270047010401f80b701660334011800f05c60304043404d8162005c06280a30182019a01fc5810afe013401f402f808600ba026c0b7001d011e00c8026800b00142cd4041807e033400f403f8b0215fc00780bb013e028c2948954806b010c1f980350b39008e32f80aa803f031c05180a712a2019c07380c100f500662a480f50bba03dc0518950802f02c406340138916018a000c013000202742fa809280270004049804d01390006024800100ee002403e85430bba2544006c0a30046007c05d80fa8003038c00085c10002006400b804908a610541a48353082e0d5c4a885dd001a004c05785bf009e02b4028821f04360fdc05980c70972037407980f10732071c02e400d882a0d4c0068a47009d006600b800100920064020803e803301b403a806f00be006422b8915082a02e42df833d00e601642b786990a6e01dc2ee834d00c1006602980470bba278c00c404188ae010201fc93d00a625b42ee803f01821cfa028c5dd00a2036a023c00900a602240084019803201941e2841b148e24dc075401980ce085416380db148e00643f0400180ee011c00084570092004e069801312a9011e00080770092115c020800908ae037c02380110cbe01864a880a301f225cc05740018002005c2298077082e0034024404f92a202b454285dc801b291c027813105c224dc006404f802201ec030800c8003038c000404d927221a2000c017012e013c00b80690072018c037807900da280c067867d0d021a0c33f89670d5218f434980e100ee00044b680530091000600b806900ea01bc03f8083000201c402f809905960c74138804d01d20d0406c40998022176c024808981da030453189a9018900fe062803f1351014e4a880fd124e1d2c52f8022809f11240588a470189013618d831d02b203fa01fc02313aa031200cc0c301dd005e081801900ee00fc02785dd002225b42a8854f017a0a0413e82a1035a005c3f0403f8a86177200cc04d157e01dc026803f08a6006402982eb05da0282029c011017a0a0413e8199011100fe03b87b9009a00fc02980bd00220b7c3a180a301a9014e20b841b0952298c063404d809a01dc027c07d0f71013603b8543020100fe03b896d0a92014c02782df0e86026401f804c82070b7c02441018d760122070c48901c103fe0af803481fb03e45238023018a0ef44d440f9882e106c25483bd018d02b62b28067082e04c42ee408d815a031a00fc0c1003e1cbc04d401f814e14ba000c01f0002001c2fb80f8803f001c00f800101fa17e404640fd800e03e600f85d681ef28d400780b7018d02ae29780a300cd007e00f80aa81c30da421640ab80720384034401f8002001c03b80490cbe007c0b780c100f604cc05580a7004503d605680ef8166031a076c0c10045039e04d80c481cb048c01640e392720122070c29300c5037619c8a50811b023402440d5818e16cc01140d388b6258a065c5970766166a064c461008a0e4c1cb83fb07ee012c4a880da804711cc01140c788d6008a062c46f0045026e04d802281870e9401140c1821a) (ReplayFast.packedGroup 1 0x700ee00c4024800100ee150c006807707060006000807d00ee0024024400181c60124000801900ed00060138077002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h60 h61 h62 h63 h110 h122 h123
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4028,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1051 u69 69),Z2059,Z3310⟩,⟨⟨(R u71 Z313 71),Z4098,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1320 u89 89) u122 122),(R u63 Z2388 63),Z3577⟩,⟨Z577,Z1562,Z2663,Z3831⟩,⟨(R u1 Z795 1),Z1823,Z2845,Z3958⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4046 u62 62),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1103 70),Z2175,Z3352⟩,⟨⟨Z421,Z4117,Z421,Z421⟩,Z1403,Z2458,Z3641⟩,⟨(R u6 Z650 6),Z1613,Z2693,Z3903⟩,⟨Z880,Z1884,Z2890,(R Z3976 u62 62)⟩⟩,⟨⟨⟨Z163,Z4064,Z163,Z163⟩,(R u71 Z1155 71),Z2232,Z3403⟩,⟨⟨Z469,(R (R Z4135 u45 45) u53 53),Z469,Z469⟩,Z1468,(R Z2487 u110 110),Z3721⟩,⟨(R u71 Z714 71),Z1705,Z2780,Z3919⟩,⟨Z916,(R u70 Z1944 70),(R u123 (R u121 Z3041 121) 123),Z3994⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z4081 u29 29) u45 45),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1207,Z2267,Z3501⟩,⟨⟨Z524,Z4154,Z524,Z524⟩,Z1516,Z2613,Z3783⟩,⟨Z752,Z1744,Z2800,(R Z3935 u62 62)⟩,⟨Z994,(R u71 Z2004 71),(R u63 (R u61 Z3227 61) 63),(R Z4010 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4033,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1073 6),(R (R Z2138 u41 41) u58 58),Z3318⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4103,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u123 Z1366 123),(R u63 Z2399 63),Z3602⟩,⟨Z610,Z1572,Z2675,Z3868⟩,⟨(R u65 Z830 65),Z1836,(R Z2858 u127 127),(R Z3962 u45 45)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4051,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1118 7),(R (R Z2193 u41 41) u59 59),Z3372⟩,⟨⟨Z440,(R Z4121 u62 62),Z440,Z440⟩,Z1414,Z2467,Z3656⟩,⟨(R u70 Z664 70),Z1635,Z2729,Z3907⟩,⟨Z889,Z1895,Z2902,Z3982⟩⟩,⟨⟨⟨Z189,(R Z4068 u45 45),Z189,Z189⟩,Z1170,Z2250,Z3427⟩,⟨⟨Z474,Z4140,Z474,Z474⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2563 u49 49) u58 58),Z3756⟩,⟨(R u71 Z723 71),Z1721,Z2784,Z3923⟩,⟨Z929,Z1958,(R u123 Z3086 123),(R Z3998 u45 45)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z4085 u29 29) u53 53),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1214,Z2317,Z3510⟩,⟨⟨Z538,(R (R Z4159 u53 53) u60 60),Z538,Z538⟩,Z1523,(R Z2619 u59 59),Z3789⟩,⟨Z769,Z1751,Z2804,Z3944⟩,⟨Z1000,Z2019,(R u63 Z3273 63),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1089 70),(R (R Z2142 u41 41) u58 58),Z3323⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4108 u53 53),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1377,Z2412,Z3615⟩,⟨Z622,Z1589,Z2685,Z3883⟩,⟨Z856,Z1846,Z2875,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1129 7),(R u123 Z2202 123),Z3378⟩,⟨⟨Z453,Z4126,Z453,Z453⟩,Z1419,Z2471,Z3708⟩,⟨(R u70 Z676 70),Z1639,(R (R Z2748 u113 113) u125 125),(R Z3911 u29 29)⟩,⟨Z897,(R u6 Z1920 6),Z2907,Z3986⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4072 u53 53),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1181,Z2258,Z3437⟩,⟨⟨Z487,(R Z4144 u60 60),Z487,Z487⟩,(R (R Z1505 u29 29) u62 62),Z2583,Z3761⟩,⟨(R u71 Z730 71),Z1727,Z2788,Z3927⟩,⟨Z951,(R u7 Z1978 7),Z3097,Z4002⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4090,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1292 u25 25) u58 58),(R (R Z2326 u110 110) u125 125),Z3564⟩,⟨⟨Z564,(R (R Z4165 u60 60) u62 62),Z564,Z564⟩,Z1533,Z2648,Z3816⟩,⟨Z778,Z1763,Z2813,Z3950⟩,⟨Z1032,Z2028,Z3302,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1097 70),(R (R Z2167 u105 105) u122 122),Z3337⟩,⟨⟨(R u65 Z396 65),Z4113,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1383,Z2437,Z3619⟩,⟨Z633,Z1601,Z2689,Z3897⟩,⟨Z873,Z1850,Z2883,Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4059,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1146 71),Z2225,Z3385⟩,⟨⟨Z460,(R Z4130 u62 62),Z460,Z460⟩,Z1426,(R Z2483 u110 110),Z3715⟩,⟨(R u7 Z700 7),(R u65 Z1679 65),Z2765,Z3915⟩,⟨Z907,(R u6 Z1925 6),(R u123 (R u121 Z3027 121) 123),Z3990⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4077 u29 29),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1196,Z2263,Z3470⟩,⟨⟨Z501,Z4149,Z501,Z501⟩,Z1511,(R (R Z2591 u113 113) u122 122),Z3776⟩,⟨Z745,Z1736,Z2793,Z3931⟩,⟨Z976,(R u71 Z1999 71),(R (R Z3206 u122 122) u125 125),(R Z4006 u53 53)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4094,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1312,Z2342,Z3570⟩,⟨Z570,(R u63 Z1543 63),Z2654,Z3827⟩,⟨Z787,Z1798,(R u63 Z2824 63),Z3954⟩,⟨Z1041,Z2045,Z3306,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4029 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1053 u69 69),Z2060,(R Z3314 u127 127)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4099 u60 60),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1344 u25 25) u59 59),Z2389,Z3578⟩,⟨Z578,Z1563,Z2666,Z3854⟩,⟨(R (R Z814 u25 25) u49 49),Z1824,(R Z2853 u127 127),Z3959⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4048,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1105,Z2179,Z3353⟩,⟨⟨Z424,(R Z4118 u53 53),Z424,Z424⟩,Z1408,Z2460,Z3652⟩,⟨(R u6 Z651 6),Z1617,Z2694,Z3904⟩,⟨Z882,Z1886,Z2892,Z3979⟩⟩,⟨⟨⟨Z164,Z4065,Z164,Z164⟩,(R u71 Z1156 71),Z2234,Z3405⟩,⟨⟨Z471,(R Z4136 u45 45),Z471,Z471⟩,(R (R Z1476 u89 89) u125 125),Z2541,Z3722⟩,⟨(R u71 Z717 71),Z1707,Z2781,Z3920⟩,⟨Z919,(R u70 Z1947 70),(R u123 Z3083 123),Z3995⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4082 u29 29),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1210,Z2268,Z3505⟩,⟨⟨Z525,(R Z4155 u60 60),Z525,Z525⟩,Z1517,(R (R Z2615 u49 49) u59 59),Z3784⟩,⟨Z755,Z1746,Z2801,(R Z3936 u62 62)⟩,⟨Z996,Z2005,(R u63 (R Z3236 u59 59) 63),(R Z4011 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4034 u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1076 6),(R Z2139 u41 41),Z3319⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4104 u45 45),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1369 u89 89),(R u63 Z2401 63),Z3603⟩,⟨Z613,(R Z1584 u127 127),Z2676,Z3875⟩,⟨(R (R Z840 u89 89) u113 113),Z1839,Z2859,Z3963⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4052,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1120 7),(R (R Z2194 u41 41) u59 59),Z3373⟩,⟨⟨Z448,(R Z4123 u45 45),Z448,Z448⟩,Z1416,Z2468,Z3689⟩,⟨(R u70 Z667 70),Z1636,Z2736,Z3908⟩,⟨Z892,(R Z1900 u69 69),Z2904,Z3983⟩⟩,⟨⟨⟨Z190,Z4069,Z190,Z190⟩,Z1172,Z2252,Z3432⟩,⟨⟨Z478,Z4141,Z478,Z478⟩,Z1481,(R Z2564 u49 49),Z3758⟩,⟨(R u71 Z726 71),Z1722,Z2785,Z3924⟩,⟨Z937,(R u7 Z1965 7),(R u123 Z3087 123),Z3999⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4086 u29 29),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1269,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3515⟩,⟨⟨Z550,(R (R Z4160 u53 53) u62 62),Z550,Z550⟩,Z1525,(R (R Z2620 u49 49) u59 59),Z3791⟩,⟨Z772,Z1754,Z2805,Z3946⟩,⟨Z1001,Z2022,(R u63 Z3274 63),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),Z2158,Z3327⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4109,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1378,Z2419,Z3616⟩,⟨Z625,Z1590,Z2686,Z3884⟩,⟨Z860,Z1847,Z2878,Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4056,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1130 7),Z2214,Z3380⟩,⟨⟨Z454,(R Z4127 u53 53),Z454,Z454⟩,Z1420,Z2479,Z3710⟩,⟨(R Z682 u110 110),(R u1 Z1644 1),(R (R Z2751 u113 113) u125 125),(R Z3912 u29 29)⟩,⟨Z898,(R u6 Z1921 6),Z2909,(R Z3987 u29 29)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4073,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1184,Z2260,Z3439⟩,⟨⟨Z490,(R Z4145 u62 62),Z490,Z490⟩,Z1508,Z2586,Z3762⟩,⟨(R u71 Z732 71),Z1730,Z2790,Z3928⟩,⟨Z957,(R u71 Z1988 71),(R Z3104 u122 122),Z4003⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4091,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1293 u25 25) u58 58),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3566⟩,⟨Z565,Z1534,Z2650,Z3817⟩,⟨Z781,Z1773,(R u63 Z2814 63),(R Z3951 u29 29)⟩,⟨Z1035,Z2033,Z3303,Z4021⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4043 u53 53),Z35,Z35⟩,(R u70 Z1099 70),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3339⟩,⟨⟨(R u65 Z399 65),(R Z4114 u45 45),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1386,Z2444,Z3620⟩,⟨(R u6 Z644 6),Z1609,Z2690,Z3900⟩,⟨Z875,Z1851,Z2884,(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4060 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1150 71),Z2227,Z3386⟩,⟨⟨Z463,(R Z4132 u45 45),Z463,Z463⟩,Z1456,(R Z2484 u110 110),Z3716⟩,⟨(R u7 Z703 7),(R (R Z1687 u105 105) u113 113),Z2766,Z3916⟩,⟨Z909,(R u70 Z1935 70),(R u123 (R u121 Z3028 121) 123),Z3991⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4078 u29 29),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1198,Z2264,Z3486⟩,⟨⟨Z503,(R Z4150 u60 60),Z503,Z503⟩,Z1512,(R (R Z2592 u113 113) u122 122),Z3778⟩,⟨Z746,Z1741,Z2794,Z3932⟩,⟨Z977,(R u71 Z2000 71),(R (R (R Z3207 u110 110) u122 122) u125 125),Z4007⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4095,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2353 u45 45) u62 62),Z3572⟩,⟨Z574,(R u63 Z1544 63),Z2657,Z3828⟩,⟨Z789,Z1799,Z2835,Z3955⟩,⟨Z1043,Z2048,Z3307,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4030 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1069 6),Z2061,(R Z3315 u127 127)⟩,⟨⟨Z315,(R Z4100 u62 62),Z315,Z315⟩,(R (R Z1345 u25 25) u59 59),(R u63 Z2390 63),Z3579⟩,⟨Z579,Z1565,(R Z2673 u60 60),Z3861⟩,⟨(R u65 Z821 65),Z1825,(R Z2854 u127 127),Z3960⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4049 u29 29),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1110,Z2188,Z3357⟩,⟨⟨Z431,Z4119,Z431,Z431⟩,Z1409,Z2461,Z3653⟩,⟨(R u6 Z653 6),Z1618,Z2695,Z3905⟩,⟨Z884,Z1889,Z2897,Z3980⟩⟩,⟨⟨⟨Z187,Z4066,Z187,Z187⟩,Z1158,Z2236,Z3410⟩,⟨⟨Z472,(R (R Z4137 u45 45) u60 60),Z472,Z472⟩,(R (R Z1477 u89 89) u125 125),Z2560,Z3724⟩,⟨(R u71 Z720 71),Z1710,Z2782,(R Z3921 u45 45)⟩,⟨Z925,(R u70 Z1950 70),(R u123 Z3084 123),Z3996⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4083 u29 29),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1212,Z2269,Z3508⟩,⟨⟨Z526,(R Z4156 u62 62),Z526,Z526⟩,Z1520,(R (R Z2616 u49 49) u59 59),Z3786⟩,⟨Z758,Z1748,Z2802,Z3940⟩,⟨Z998,Z2011,Z3264,(R Z4012 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1077 6),(R (R Z2140 u41 41) u58 58),Z3320⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4105,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1375,Z2409,Z3613⟩,⟨Z616,(R Z1585 u127 127),Z2681,Z3880⟩,⟨Z845,Z1841,Z2862,Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4053,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1124 7),(R Z2195 u59 59),Z3375⟩,⟨⟨Z450,Z4124,Z450,Z450⟩,Z1417,Z2469,Z3696⟩,⟨(R u70 Z670 70),Z1637,Z2742,Z3909⟩,⟨Z894,(R Z1901 u69 69),Z2905,Z3984⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4070,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1176,Z2253,Z3433⟩,⟨⟨Z481,(R Z4142 u53 53),Z481,Z481⟩,Z1492,(R (R Z2565 u49 49) u58 58),Z3759⟩,⟨(R u71 Z727 71),Z1724,Z2786,Z3925⟩,⟨Z949,(R u7 Z1976 7),(R u123 Z3088 123),Z4000⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z4087 u29 29) u60 60),(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1290 u25 25),(R (R Z2324 u105 105) u110 110),Z3546⟩,⟨⟨Z551,(R Z4162 u60 60),Z551,Z551⟩,Z1526,(R u123 Z2625 123),Z3792⟩,⟨Z775,Z1757,Z2806,Z3947⟩,⟨Z1002,Z2023,Z3284,(R Z4018 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4039 u45 45),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3328⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4110 u60 60),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1380,(R Z2433 u127 127),Z3617⟩,⟨(R Z627 u69 69),Z1592,Z2687,Z3885⟩,⟨Z863,Z1848,Z2880,(R Z3970 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4057,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1139 71),Z2223,Z3382⟩,⟨⟨Z457,Z4128,Z457,Z457⟩,Z1421,Z2481,Z3712⟩,⟨(R u7 Z694 7),(R u65 Z1670 65),(R (R Z2752 u113 113) u125 125),Z3913⟩,⟨Z902,(R u6 Z1923 6),Z2910,(R Z3988 u29 29)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4074 u60 60),(R u6 Z262 6),(R u6 Z262 6)⟩,Z1191,Z2261,Z3441⟩,⟨⟨Z493,Z4147,Z493,Z493⟩,Z1509,(R (R Z2588 u113 113) u122 122),Z3763⟩,⟨Z735,Z1731,Z2791,(R Z3929 u53 53)⟩,⟨Z973,(R u71 Z1993 71),Z3199,Z4004⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4092,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1294 u25 25) u58 58),(R (R Z2328 u105 105) u125 125),Z3568⟩,⟨Z567,Z1540,Z2651,Z3823⟩,⟨Z784,Z1796,(R u63 Z2815 63),(R Z3952 u29 29)⟩,⟨Z1037,Z2034,Z3304,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4044,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1100 70),(R (R Z2169 u110 110) u122 122),Z3341⟩,⟨⟨(R u65 Z405 65),Z4115,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1387,Z2450,Z3632⟩,⟨(R u6 Z647 6),Z1610,Z2691,Z3901⟩,⟨Z876,Z1880,Z2885,(R Z3974 u60 60)⟩⟩,⟨⟨⟨Z161,(R Z4061 u62 62),Z161,Z161⟩,(R u71 Z1152 71),Z2228,Z3388⟩,⟨⟨Z466,(R Z4133 u45 45),Z466,Z466⟩,Z1457,(R Z2485 u110 110),Z3718⟩,⟨(R u7 Z704 7),Z1693,(R (R Z2777 u53 53) u62 62),Z3917⟩,⟨Z911,(R u70 Z1938 70),(R u123 (R u121 Z3029 121) 123),Z3992⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4079 u29 29),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1202,Z2265,Z3496⟩,⟨⟨Z506,(R Z4151 u62 62),Z506,Z506⟩,Z1513,Z2594,Z3780⟩,⟨Z749,Z1742,Z2796,(R Z3933 u60 60)⟩,⟨Z988,(R u71 Z2002 71),(R (R (R Z3209 u110 110) u122 122) u125 125),Z4008⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4096,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1318 u89 89) u122 122),Z2382,Z3574⟩,⟨Z575,(R u63 Z1552 63),Z2659,Z3829⟩,⟨Z790,Z1803,Z2836,Z3956⟩,⟨Z1045,Z2051,Z3308,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4032,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1071 6),Z2135,Z3317⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4102,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1346 u25 25) u59 59),(R u63 Z2392 63),Z3598⟩,⟨(R (R (R Z604 u5 5) u29 29) u45 45),Z1571,Z2674,Z3866⟩,⟨(R u65 Z824 65),Z1828,(R Z2857 u127 127),(R Z3961 u45 45)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4050,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1116 7),(R (R Z2191 u41 41) u59 59),Z3359⟩,⟨⟨Z437,(R Z4120 u60 60),Z437,Z437⟩,Z1412,Z2466,Z3654⟩,⟨(R u70 Z661 70),Z1621,Z2696,Z3906⟩,⟨Z886,Z1892,Z2901,Z3981⟩⟩,⟨⟨⟨Z188,Z4067,Z188,Z188⟩,Z1163,Z2238,Z3424⟩,⟨⟨Z473,(R (R Z4138 u45 45) u62 62),Z473,Z473⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2562 u49 49) u58 58),Z3749⟩,⟨(R u71 Z721 71),Z1716,Z2783,(R Z3922 u45 45)⟩,⟨Z926,(R Z1952 u110 110),(R u123 Z3085 123),(R Z3997 u45 45)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4084 u29 29),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1213,Z2271,Z3509⟩,⟨⟨Z527,(R Z4158 u53 53),Z527,Z527⟩,Z1522,(R (R Z2618 u49 49) u59 59),Z3787⟩,⟨Z760,Z1749,Z2803,Z3942⟩,⟨Z999,Z2016,(R u63 Z3272 63),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1086 70),(R (R Z2141 u41 41) u58 58),Z3321⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4107,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1376,Z2410,Z3614⟩,⟨Z619,(R Z1586 u127 127),Z2684,Z3881⟩,⟨Z854,Z1842,Z2869,Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4054 u45 45),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1127 7),(R (R Z2196 u41 41) u59 59),Z3376⟩,⟨⟨Z451,Z4125,Z451,Z451⟩,Z1418,Z2470,Z3707⟩,⟨(R u70 Z673 70),Z1638,(R (R Z2747 u113 113) u125 125),Z3910⟩,⟨Z896,(R u6 Z1918 6),Z2906,Z3985⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4071,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1178,Z2255,Z3434⟩,⟨⟨Z484,Z4143,Z484,Z484⟩,Z1493,Z2579,Z3760⟩,⟨(R u71 Z729 71),Z1725,Z2787,Z3926⟩,⟨Z950,(R u7 Z1977 7),Z3095,Z4001⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z4088 u29 29) u62 62),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1291 u25 25) u58 58),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3563⟩,⟨⟨Z553,(R Z4163 u62 62),Z553,Z553⟩,Z1528,Z2647,Z3799⟩,⟨Z777,Z1760,(R u63 Z2811 63),Z3948⟩,⟨Z1003,Z2025,Z3301,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4040,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3335⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z4111 u62 62),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1381,Z2435,Z3618⟩,⟨(R Z628 u69 69),Z1595,Z2688,Z3886⟩,⟨Z868,Z1849,Z2881,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4058 u53 53),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1144 71),Z2224,Z3384⟩,⟨⟨Z459,(R Z4129 u60 60),Z459,Z459⟩,Z1422,(R Z2482 u110 110),Z3713⟩,⟨(R u7 Z695 7),(R u65 Z1673 65),Z2753,Z3914⟩,⟨Z905,(R u6 Z1924 6),Z2911,Z3989⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4075 u62 62),(R u6 Z263 6),(R u6 Z263 6)⟩,Z1194,Z2262,Z3446⟩,⟨⟨Z495,(R Z4148 u53 53),Z495,Z495⟩,Z1510,(R (R Z2589 u113 113) u122 122),Z3775⟩,⟨Z739,Z1733,Z2792,(R Z3930 u53 53)⟩,⟨Z975,(R u71 Z1997 71),(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4005 u53 53)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4093 u45 45),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1307,Z2340,Z3569⟩,⟨Z569,(R u63 Z1541 63),Z2653,Z3826⟩,⟨Z786,Z1797,(R u63 Z2823 63),Z3953⟩,⟨Z1039,Z2042,Z3305,(R Z4023 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4045 u60 60),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1102 70),Z2170,Z3351⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4116,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1392,Z2456,Z3635⟩,⟨(R u6 Z648 6),Z1612,Z2692,Z3902⟩,⟨Z878,Z1883,Z2886,(R Z3975 u62 62)⟩⟩,⟨⟨⟨Z162,(R Z4063 u29 29),Z162,Z162⟩,(R u71 Z1153 71),Z2230,Z3390⟩,⟨⟨Z468,(R Z4134 u45 45),Z468,Z468⟩,Z1462,Z2486,Z3719⟩,⟨(R u7 Z706 7),Z1701,(R (R Z2778 u53 53) u62 62),Z3918⟩,⟨Z913,(R u70 Z1941 70),(R u123 (R u121 Z3040 121) 123),Z3993⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4080 u29 29),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1204,Z2266,Z3498⟩,⟨⟨Z521,(R Z4153 u53 53),Z521,Z521⟩,Z1514,Z2604,Z3782⟩,⟨Z751,Z1743,Z2797,(R Z3934 u60 60)⟩,⟨Z992,(R u71 Z2003 71),(R (R Z3210 u110 110) u122 122),(R Z4009 u60 60)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4097 u53 53),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1319 u89 89) u122 122),Z2387,Z3575⟩,⟨Z576,Z1561,Z2660,Z3830⟩,⟨Z792,Z1820,Z2844,Z3957⟩,⟨Z1048,Z2054,Z3309,(R Z4027 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
