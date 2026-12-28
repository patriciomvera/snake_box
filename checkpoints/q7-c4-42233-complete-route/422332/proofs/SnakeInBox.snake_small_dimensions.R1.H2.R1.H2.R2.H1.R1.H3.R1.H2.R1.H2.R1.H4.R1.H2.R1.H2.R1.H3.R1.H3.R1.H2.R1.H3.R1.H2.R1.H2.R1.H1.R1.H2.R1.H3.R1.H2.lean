import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2468324 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 109964048269376) (lf 548871) (lf 548871)) (lf 7181017131) (lf 14027432133) (lf 8892402629997261095088)) (node (lf 1433735) (lf 132504104607913) (lf 8120901705) (lf 9482770506747171569856)) (node (lf 88520954929301) (lf 4228276267) (lf 1843297) (lf 1105925)) (node (lf 106113677893785) (lf 141300197744817) (lf 7315742797) (lf 12080021521))) (node (node (node (lf 565253) (lf 128657491050586) (lf 565253) (lf 565253)) (lf 3984766962290204688420) (lf 1695947) (lf 8121147447)) (node (lf 1543675923) (lf 33538661720085) (lf 136903761928345) (lf 3260685)) (node (lf 10404368998033204142098) (lf 35738221977645) (lf 876643) (lf 13422362629)) (node (lf 29139809902627) (lf 565315) (lf 139104396091597) (lf 16643981329))) (node (node (node (lf 79791760605864921497911300) (lf 139654083887216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243499) (lf 132506252353743) (lf 139104127525053)) (node (lf 3556974613) (lf 101717107859607) (lf 6241869853) (lf 3195163)) (node (lf 10805813397) (lf 1135012671898615964) (lf 16040648871) (lf 1187847)) (node (lf 10846928735012546469894) (lf 1646665) (lf 16175194347) (lf 138548666662936))) (node (node (lf 1417373) (lf 35737416622121) (lf 6241853509) (lf 141304358969585)) (node (lf 10268893331) (lf 136901614297241) (lf 1135028616763637916) (lf 3178813)) (node (lf 1302683) (lf 106115691372703) (lf 1117024664621220008) (lf 15033171975)) (node (lf 26391030841380) (lf 58829979607107) (lf 62129856946257) (lf 119858847760436)))) (node (node (node (node (lf 1597573) (lf 131954281152576) (lf 1597573) (lf 1597573)) (lf 129204361715875) (lf 15906611405) (lf 974947)) (node (lf 1695919) (lf 3691421747) (lf 53332287234073) (lf 3187075)) (node (lf 88520954912905) (lf 32988704620570) (lf 53332488618016) (lf 1089553)) (node (lf 8264866511433774596240) (lf 9445602264933595480224) (lf 7584194637) (lf 12885426193))) (node (node (node (lf 1613957) (lf 139652607492186) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 1958095) (lf 16712016089)) (node (lf 1812127763) (lf 270245118056103956) (lf 50583642456138) (lf 3211535)) (node (lf 119857371898002) (lf 68723839311901) (lf 7315677253) (lf 15033171973)) (node (lf 3020234789) (lf 630853) (lf 1080994218401956012) (lf 17046683665))) (node (node (lf 7379454313395251101828) (lf 11879702699) (lf 132506252353737) (lf 69826908110910)) (node (lf 99516071190675) (lf 101167352037526) (lf 8389402717) (lf 3277089)) (node (lf 14832607389) (lf 4362592303) (lf 130857454583974) (lf 11274616839)) (node (lf 11342766243) (lf 396360752573235208) (lf 17114734831) (lf 105564391079976))) (node (node (lf 253969) (lf 62126769446957) (lf 50583441129492) (lf 141304358772929)) (node (lf 100615985488019) (lf 101716973658265) (lf 15101288607) (lf 3178833)) (node (lf 1318945) (lf 140200551833775) (lf 495455339820105802) (lf 16107044871)) (node (lf 97318121824421) (lf 129207314768067) (lf 62129655382064) (lf 136351522422836)))) (node (node (node (node (lf 1335443) (lf 119860189937736) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 7449747535) (lf 811059)) (node (lf 270353) (lf 450611) (lf 16711950553) (lf 3293443)) (node (lf 7969822190145161576596) (lf 4362575917) (lf 15101305041) (lf 11274616837)) (node (lf 2617548835) (lf 13356277955) (lf 8389501005) (lf 14630469649))) (node (node (node (lf 581639) (lf 138553498501216) (lf 581639) (lf 581639)) (lf 12684992677) (lf 62128917192783) (lf 68726792364093)) (node (lf 10403094675) (lf 846777897163456660) (lf 120960977551514) (lf 3326223)) (node (lf 6241361947) (lf 106115557138605) (lf 7248560196) (lf 16107044869)) (node (lf 99517145063587) (lf 1630279) (lf 69826572574827) (lf 100065759117336))) (node (node (lf 630789) (lf 11745452199) (lf 745555) (lf 17249067247)) (node (lf 810733705035423876) (lf 101717107974313) (lf 8389369933) (lf 3309863)) (node (lf 4228128799) (lf 69823350956079) (lf 16175145129) (lf 12214255623)) (node (lf 11745419427) (lf 8560262142083443769540) (lf 140203907735727) (lf 128654135607336))) (node (node (lf 647175) (lf 106114751783085) (lf 1777863) (lf 141304224686305)) (node (lf 6715326495144419672198) (lf 136902151184553) (lf 17114603727) (lf 3342701)) (node (lf 53328528777241) (lf 1581121) (lf 130857723322538) (lf 16912449543)) (node (lf 128105521225897) (lf 5436448837) (lf 141303419347177) (lf 109963377180726)))) (node (node (node (node (lf 1089541) (lf 136352864600136) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 14027448519) (lf 2039989)) (node (lf 1319057) (lf 417811) (lf 16711884953) (lf 3227913)) (node (lf 1269787) (lf 4094074909) (lf 15101206689) (lf 12214255621)) (node (lf 11476967587) (lf 4899512387) (lf 132507057873101) (lf 15704342545))) (node (node (node (lf 1630343) (lf 138554169589866) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 62128917192777) (lf 17249050861)) (node (lf 1677893651) (lf 531454995955236886) (lf 68725987057755) (lf 3211543)) (node (lf 4093878293) (lf 139101174472861) (lf 7248314404) (lf 16912449541)) (node (lf 1368103) (lf 13893181639) (lf 69826572574767) (lf 123155503644696))) (node (node (lf 1417361) (lf 16040452263) (lf 6107586579) (lf 140754603065534)) (node (lf 10256524826167014998022) (lf 106115288719513) (lf 139103053766813) (lf 3309867)) (node (lf 10805829783) (lf 8523341855) (lf 136905372803273) (lf 13422362631)) (node (lf 1384489) (lf 8560262142083443769480) (lf 17114718415) (lf 139649252048936))) (node (node (lf 1302673) (lf 132504104607919) (lf 1777753) (lf 141303956250817)) (node (lf 396334361072549908) (lf 9150449853405299277976) (lf 1794207) (lf 3252619)) (node (lf 87046200935750735069642768) (lf 35738289045536) (lf 1941613) (lf 10200743953)) (node (lf 8560118005452542083208) (lf 7315497029) (lf 141303419314353) (lf 131953610063926))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 119859653066816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7181000739) (lf 15906513101) (lf 9445818464107209818288)) (node (lf 1695879) (lf 7084346957107568115856) (lf 5973286937) (lf 9482770506746634698944)) (node (lf 84122774184073) (lf 4228276251) (lf 53332555735073) (lf 1089543)) (node (lf 123708011454621) (lf 7121298999747529801888) (lf 7315742765) (lf 12080783412))) (node (node (node (lf 1122437) (lf 131956025983066) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 16040714443) (lf 8523800631)) (node (lf 1812111379) (lf 32988906012708) (lf 1117015867454455960) (lf 3293453)) (node (lf 120407194820755) (lf 35738221977629) (lf 811075) (lf 13422862408)) (node (lf 2751766563) (lf 5167980613) (lf 139104396091565) (lf 16644186232))) (node (node (node (lf 110512261243017) (lf 138555109113976) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 123709085556937) (lf 1153060608667254972)) (node (lf 3557007381) (lf 105015642742935) (lf 68725718605901) (lf 3277083)) (node (lf 12684894365) (lf 1135011022027194524) (lf 15973810374) (lf 1105937)) (node (lf 10846928735012479320070) (lf 44535120437257) (lf 140203907735787) (lf 139648178307096))) (node (node (lf 1679517) (lf 62126769446959) (lf 5973254165) (lf 141304358969569)) (node (lf 100615985504407) (lf 106115288703145) (lf 1135030266232406172) (lf 3350935)) (node (lf 12819095703) (lf 140200686117047) (lf 1925227) (lf 15033491552)) (node (lf 22542538801160) (lf 12175328513094859710530) (lf 62129789829200) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 136352327729216) (lf 1204359) (lf 1204359)) (lf 95669055742114) (lf 1695823) (lf 974931)) (node (lf 927837191354318982) (lf 434227) (lf 66526963769369) (lf 3195139)) (node (lf 101715631349897) (lf 34088216248346) (lf 53332220182560) (lf 1187973)) (node (lf 8265006124671624773776) (lf 9445602264933327044768) (lf 7584194605) (lf 12886089792))) (node (node (node (lf 73735) (lf 128657893703776) (lf 73735) (lf 73735)) (lf 11879686309) (lf 1712209) (lf 16712016057)) (node (lf 5570256915) (lf 32988905898004) (lf 50583642456090) (lf 3244303)) (node (lf 1286173) (lf 68723570810925) (lf 7315677221) (lf 15033475168)) (node (lf 3557105701) (lf 112713432342723) (lf 1135037413930401964) (lf 17046839422))) (node (node (lf 237585) (lf 11879702695) (lf 8265082710607389065360) (lf 8523792446)) (node (lf 99516339658901) (lf 855785096552431766) (lf 6510321693) (lf 3227941)) (node (lf 8117414157133615939732) (lf 4362592287) (lf 15973531814) (lf 11275395112)) (node (lf 100617059377319) (lf 396360752573218824) (lf 16175194319) (lf 109962437656616))) (node (node (lf 385041) (lf 62126769446953) (lf 48384015106068) (lf 141304224751857)) (node (lf 10671546515) (lf 136901614280873) (lf 1843407) (lf 3211601)) (node (lf 53328528793625) (lf 140200551833759) (lf 495455339820105770) (lf 16107233392)) (node (lf 97318121824393) (lf 981897982156300482) (lf 132507192107185) (lf 138550545711156)))) (node (node (node (node (lf 1597587) (lf 123158724870216) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 7449731147) (lf 679987)) (node (lf 401425) (lf 3691405347) (lf 15101272217) (lf 3350935)) (node (lf 7969822186296669536392) (lf 4362575901) (lf 17248821469) (lf 11275378728)) (node (lf 2885984291) (lf 13624729795) (lf 8389500973) (lf 14630920282))) (node (node (node (lf 1122439) (lf 139653010145376) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 53331750395977) (lf 8389492828)) (node (lf 84672462880915) (lf 1499191) (lf 1810525) (lf 3178773)) (node (lf 2214830101) (lf 106115557138589) (lf 7248560164) (lf 16107217008)) (node (lf 99517413499043) (lf 13490512067) (lf 62129856929871) (lf 105563317338136))) (node (node (lf 630829) (lf 12819226795) (lf 680003) (lf 141304358887615)) (node (lf 1237015) (lf 101717107974297) (lf 8389369885) (lf 3162411)) (node (lf 2080595991) (lf 69823350956063) (lf 16712016073) (lf 12214919222)) (node (lf 12282290339) (lf 7969930299079227113608) (lf 17114718443) (lf 131952670539816))) (node (node (lf 385055) (lf 132503030849709) (lf 14564253847) (lf 141304224686273)) (node (lf 1253401) (lf 136902151184537) (lf 17114603679) (lf 3285391)) (node (lf 53330676293661) (lf 35738356162593) (lf 1071986469458493610) (lf 16912539772)) (node (lf 6789194545579406164104) (lf 6241787981) (lf 132507057856721) (lf 119858981978166)))) (node (node (node (node (lf 73733) (lf 138551887888456) (lf 73733) (lf 73733)) (lf 4094009381) (lf 1712335) (lf 2072757)) (node (lf 1450129) (lf 1482805) (lf 136904298930377) (lf 3178765)) (node (lf 6107144219) (lf 8389107765) (lf 123709890896033) (lf 12214902838)) (node (lf 11476983971) (lf 4899512387) (lf 132507057873069) (lf 15704662122))) (node (node (node (lf 40134926082057) (lf 139653681234026) (lf 40134926082057) (lf 40134926082057)) (lf 3288719403) (lf 101553310987325458780586000) (lf 17249050813)) (node (lf 3556941843) (lf 531458844581478422) (lf 53332555816989) (lf 3227927)) (node (lf 6241361941) (lf 139100905971885) (lf 16040927431) (lf 16912523388)) (node (lf 30239321546787) (lf 1646791) (lf 69826438324303) (lf 128653061865496))) (node (node (lf 1679505) (lf 16040583343) (lf 6241804357) (lf 141304359002353)) (node (lf 10256632915856606773254) (lf 136902151184567) (lf 139103322218701) (lf 3211569)) (node (lf 12819112095) (lf 69823216672815) (lf 136905372803241) (lf 13422878792)) (node (lf 26940786663461) (lf 8560262142083443753096) (lf 17114718383) (lf 100067638165556))) (node (node (lf 1433745) (lf 106114751766697) (lf 6510288969) (lf 141303956119745)) (node (lf 396330512580509704) (lf 4228358195) (lf 2089167) (lf 3187075)) (node (lf 87046201075363972919820304) (lf 35738154827808) (lf 7584194667) (lf 10201735192)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 132506789224625) (lf 136351656640566))))) (node (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 10994736874783114616866) (lf 14832738501) (lf 9445818464106941382832)) (node (lf 1433759) (lf 8855234388183685070992) (lf 8120901657) (lf 9482761497348356702400)) (node (lf 101715094462613) (lf 34088887402538) (lf 53332488683600) (lf 1106053)) (node (lf 123708011454617) (lf 9445602264933595545776) (lf 68726792478797) (lf 12214255633))) (node (node (node (lf 1220741) (lf 136354072559706) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 1695943) (lf 2039929)) (node (lf 3422724115) (lf 32988906012692) (lf 1794139) (lf 3326221)) (node (lf 86871888846994) (lf 68723839311925) (lf 811043) (lf 14630469637)) (node (lf 3557072931) (lf 5167980613) (lf 1135039063399416012) (lf 16912449553))) (node (node (node (lf 6198790635083801870468) (lf 139654620758136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468967) (lf 132505178579145) (lf 2089087)) (node (lf 83417800140907063963435012) (lf 104465954168998) (lf 68725718605853) (lf 3178785)) (node (lf 12684861589) (lf 1564735) (lf 15973810342) (lf 10200743943)) (node (lf 96218610196643) (lf 396360752573235268) (lf 132507192090831) (lf 98967321215016))) (node (node (lf 1679533) (lf 35737416605737) (lf 6241689621) (lf 141304358969537)) (node (lf 10671562903) (lf 106115288703129) (lf 1843419) (lf 3162443)) (node (lf 1302679) (lf 140200686117039) (lf 61030211084331) (lf 15704342535)) (node (lf 26391030841352) (lf 129207314784459) (lf 62129789829168) (lf 128654940913716)))) (node (node (node (node (lf 1335431) (lf 138551351017536) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 5436465227) (lf 974899)) (node (lf 1187857) (lf 3557187619) (lf 66526426767385) (lf 3219847)) (node (lf 6789122479188201341064) (lf 1548349) (lf 436899747296051232) (lf 10200743941)) (node (lf 8265006124671624741008) (lf 9445602263833815416992) (lf 68727060930637) (lf 13422362641))) (node (node (node (lf 188423) (lf 131956428636256) (lf 188423) (lf 188423)) (lf 12685025453) (lf 62127843434573) (lf 1153058409375531192)) (node (lf 3025491222364862709779) (lf 12416622757) (lf 50033282596890) (lf 3260687)) (node (lf 2214830107) (lf 68723570810909) (lf 6644342821) (lf 15704342533)) (node (lf 3557138469) (lf 112163408068740) (lf 1135039063399170220) (lf 92369177608216))) (node (node (lf 368657) (lf 12819243183) (lf 8855378520966094717072) (lf 8523726910)) (node (lf 810731505810817156) (lf 104465886920854) (lf 68725987057741) (lf 3211559)) (node (lf 2214846491) (lf 8523358271) (lf 16712081641) (lf 12080021511)) (node (lf 11745435815) (lf 128106595147913) (lf 16175194287) (lf 119858042454056))) (node (node (lf 647185) (lf 91882494582086001678942224) (lf 50583038361620) (lf 141304224751841)) (node (lf 12282159251) (lf 136901614280857) (lf 2089185) (lf 3342673)) (node (lf 53330676293663) (lf 1144019871287591070) (lf 131407546245323) (lf 16643981319)) (node (lf 128104984289447) (lf 1679437) (lf 141303419363561) (lf 139650057355316)))) (node (node (node (node (lf 1597603) (lf 128656283091016) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 7449731143) (lf 64877763379250)) (node (lf 663569) (lf 3691405331) (lf 16711885001) (lf 3178761)) (node (lf 7969822190145161576584) (lf 8389140541) (lf 15101304993) (lf 12080021509)) (node (lf 3422855203) (lf 111063963566275) (lf 110016824881924623630434348) (lf 15033171985))) (node (node (node (lf 1237127) (lf 131957099724906) (lf 1237127) (lf 1237127)) (lf 15906349229) (lf 62127843418185) (lf 8389492796)) (node (lf 1220629) (lf 531458844581576742) (lf 6510321755) (lf 3277077)) (node (lf 4093911069) (lf 139101174472885) (lf 6577225764) (lf 16643981317)) (node (lf 774711505958748292) (lf 13490512067) (lf 62129856929839) (lf 109961363914776))) (node (node (lf 9887797121271134814212) (lf 16040452267) (lf 679955) (lf 17249067199)) (node (lf 30238247673875) (lf 136901614297269) (lf 139103322218715) (lf 3195179)) (node (lf 4228112411) (lf 8523341879) (lf 16712016041) (lf 12885426183)) (node (lf 12282355879) (lf 8560226109437932765320) (lf 16040943823) (lf 136350717116456))) (node (node (lf 647199) (lf 106114751783081) (lf 1630359) (lf 141304224555201)) (node (lf 48930482233367) (lf 136901614182553) (lf 1794255) (lf 3309935)) (node (lf 53330676293657) (lf 35738289143856) (lf 129758144315562) (lf 17046683655)) (node (lf 8560118009301034123428) (lf 7315529805) (lf 132507057856689) (lf 123157516910646)))) (node (node (node (node (lf 172037) (lf 139651399532616) (lf 172037) (lf 172037)) (lf 7315234853) (lf 16040730831) (lf 16913465524)) (node (lf 1712273) (lf 33538661834773) (lf 123709622395033) (lf 3195149)) (node (lf 6107160603) (lf 8389107757) (lf 123709622460577) (lf 12885426181)) (node (lf 93469629776035) (lf 5167947843) (lf 139104127639757) (lf 16107044881))) (node (node (node (lf 79790579942186610048679940) (lf 136355548954736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719399) (lf 101553901350691461298487312) (lf 141304224653533)) (node (lf 29139004497941) (lf 4353710854812276670486) (lf 6241869901) (lf 3277079)) (node (lf 6241624093) (lf 139100905971869) (lf 16040927399) (lf 17046683653)) (node (lf 30239724216359) (lf 1630403) (lf 69826438324271) (lf 131951596797976))) (node (node (lf 1286277) (lf 8781505959783715651750) (lf 6241804309) (lf 141304359002337)) (node (lf 87421443301523) (lf 101717107875993) (lf 139103322218653) (lf 3244337)) (node (lf 1319071) (lf 69823216672799) (lf 132506789159081) (lf 14630469639)) (node (lf 26940786663433) (lf 1663051) (lf 9372026984762365821102) (lf 105565196386356))) (node (node (lf 1695889) (lf 132503030833321) (lf 8120967257) (lf 141303419248833)) (node (lf 396334361072549896) (lf 4228358187) (lf 2089119) (lf 3219847)) (node (lf 106113677910169) (lf 106115691421881) (lf 68727060930667) (lf 11274616849)) (node (lf 8560118009301034107016) (lf 14027432139) (lf 9445818464107210014928) (lf 138550679928886))))) (node (node (node (node (node (lf 1335429) (lf 128655746220096) (lf 1335429) (lf 1335429)) (lf 129204227498147) (lf 15906480325) (lf 9445818463007429755056)) (node (lf 1695903) (lf 8855301943827497320592) (lf 66526963769417) (lf 3162371)) (node (lf 88520954929289) (lf 34088887402522) (lf 53332488683552) (lf 1187845)) (node (lf 7084274890716363292816) (lf 9445602264933595545760) (lf 8389533805) (lf 12215001142))) (node (node (node (lf 1351813) (lf 138553095848026) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 16040714439) (lf 17249018041)) (node (lf 5570207763) (lf 29140413874196) (lf 51133398278171) (lf 3162383)) (node (lf 119857371906203) (lf 68723839311917) (lf 7181459523) (lf 14630821978)) (node (lf 29140078370853) (lf 598085) (lf 1135039063399415980) (lf 16912621692))) (node (node (node (lf 7379382255801213173892) (lf 139654889193596) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449600047) (lf 132506252353741) (lf 8523792494)) (node (lf 86321931657363) (lf 104465954168982) (lf 6510321741) (lf 3211553)) (node (lf 14832345237) (lf 4362592311) (lf 15570878630) (lf 10201653272)) (node (lf 100616656707747) (lf 396356904081195016) (lf 132507192090799) (lf 100066832859176))) (node (node (lf 918828892453732484) (lf 62125695672361) (lf 50583441129540) (lf 141304358904001)) (node (lf 12282175639) (lf 136902151184565) (lf 15101288655) (lf 3260747)) (node (lf 1564831) (lf 140200686117023) (lf 61030076801099) (lf 15704580202)) (node (lf 26391030824968) (lf 129207314800843) (lf 62129789599792) (lf 131953475846196)))) (node (node (node (node (lf 1597575) (lf 139650862661696) (lf 1597575) (lf 1597575)) (lf 3288703019) (lf 5436465223) (lf 811091)) (node (lf 139273) (lf 3557187603) (lf 15101272265) (lf 3227907)) (node (lf 7969714099905612644488) (lf 4362575925) (lf 15101305049) (lf 10201636888)) (node (lf 1335331) (lf 5033730115) (lf 68727060930605) (lf 13422960712))) (node (node (node (lf 319495) (lf 136354475212896) (lf 319495) (lf 319495)) (lf 15906250925) (lf 53331750412361) (lf 2072701)) (node (lf 10134659219) (lf 12148056213) (lf 14832853195) (lf 3293455)) (node (lf 4093878299) (lf 95509714830349899516968988) (lf 7315431461) (lf 15704563818)) (node (lf 88253503491431971867082756) (lf 112163609419908) (lf 1957999) (lf 98966247473176))) (node (node (lf 630801) (lf 16040468655) (lf 8855446076609906966672) (lf 69826908110910)) (node (lf 810733704834072708) (lf 106115288719541) (lf 68725987057693) (lf 3227943)) (node (lf 2214846487) (lf 69823350956087) (lf 16175145161) (lf 12080701492)) (node (lf 12282306727) (lf 128107668906181) (lf 140203907735759) (lf 123156577386536))) (node (node (lf 253959) (lf 91882494649641645491191824) (lf 50583441014804) (lf 141304224751809)) (node (lf 12282224791) (lf 106115288604825) (lf 1843359) (lf 3318163)) (node (lf 35736342732825) (lf 1144019320927797406) (lf 130857723322570) (lf 16644104312)) (node (lf 128105521160357) (lf 5167996997) (lf 132507192074417) (lf 105565330604086)))) (node (node (node (node (lf 873787397950718084) (lf 131954818023496) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 14027448523) (lf 2072825)) (node (lf 1187977) (lf 417827) (lf 14564270233) (lf 3211529)) (node (lf 7969822190145161560200) (lf 4094074925) (lf 15101272273) (lf 12080685108)) (node (lf 11208532131) (lf 1613893) (lf 139104396091627) (lf 15033573472))) (node (node (node (lf 1368199) (lf 136355146301546) (lf 1368199) (lf 1368199)) (lf 8707709976289488486564) (lf 62128917192781) (lf 8389361724)) (node (lf 29138736029715) (lf 531458844581576726) (lf 53332555817037) (lf 3162391)) (node (lf 6241394717) (lf 139101174472877) (lf 59380205125668) (lf 16644087928)) (node (lf 810742502000967812) (lf 13893181639) (lf 69826572574799) (lf 119856968712216))) (node (node (lf 1286289) (lf 12819226791) (lf 6107586627) (lf 17114718399)) (node (lf 30238650343447) (lf 106115288719529) (lf 139103053766861) (lf 3260715)) (node (lf 4228112407) (lf 8523341871) (lf 15638012073) (lf 12886007872)) (node (lf 6715398561535624495238) (lf 8560262138234951729288) (lf 16040943791) (lf 138549740404776))) (node (node (lf 9961593105864873607174) (lf 132503030849705) (lf 14497136790) (lf 141303956250849)) (node (lf 18143619751945) (lf 9150449853405433594024) (lf 2089179) (lf 3342703)) (node (lf 87045020344130017658339344) (lf 35738289143840) (lf 130857655943338) (lf 17046757502)) (node (lf 8560081976655523119240) (lf 6241755205) (lf 132507057660081) (lf 128655075131446)))) (node (node (node (node (lf 303109) (lf 123159932829786) (lf 303109) (lf 303109)) (lf 7315365933) (lf 13893198023) (lf 8523817079)) (node (lf 1204243) (lf 29140480991253) (lf 136904298930329) (lf 3244301)) (node (lf 6107127827) (lf 8389107741) (lf 9445746396616225063072) (lf 12885991488)) (node (lf 1351717) (lf 5167947843) (lf 139104127639725) (lf 16107315312))) (node (node (node (lf 79791760533807327459983364) (lf 138554572243056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449485359) (lf 132505178595529) (lf 16980484317)) (node (lf 1946361877) (lf 105015777091751) (lf 8389369947) (lf 3162395)) (node (lf 10537361557) (lf 864795044384964764) (lf 15637995687) (lf 17046741118)) (node (lf 10846892702916925472774) (lf 1695943) (lf 13503521126143666798638) (lf 136349643374616))) (node (node (lf 1417349) (lf 1450033) (lf 5570600981) (lf 141304359002305)) (node (lf 100615582834835) (lf 136901614297257) (lf 1008927827197264028) (lf 3260721)) (node (lf 12819095707) (lf 106115691372719) (lf 136904835670185) (lf 14630838362)) (node (lf 26940786647049) (lf 58829979639883) (lf 1974385) (lf 109963242962996))) (node (node (lf 1302663) (lf 132504104607917) (lf 6510288921) (lf 9482770506747171700960)) (node (lf 396334361072533512) (lf 4228358171) (lf 1144037465285836958) (lf 57349)) (node (lf 123708011454623) (lf 141300197744825) (lf 8389501035) (lf 11275477032)) (node (lf 1400875) (lf 15906480331) (lf 9445818464107210014896) (lf 139650191573046))))))
set_option maxRecDepth 524288 in
private def p2468324 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6e30f89448d131eac25987410e0e0234323864b0b5e091c2dd89570f4611f4283815100ee1a9c344869b0c7a153c3c78521123a0e9c43988f308de087409980548c7b027404d86050c7a18024abc09d013619ac4aac54d0c09254e3d584e30a1e1e5c02d805709be12bc25989490f1e25343d1861f121e1e6c31f856f0b5e191a4a8c0c1129f186c3c1494d813a025c1dd8553092a0f624a5c0c1054d252623d84390a09143e271850f128b185c3d148a78c321e0a320c1ab0545143e3d584e50f26114428788a70f06251c3c589490f0e0a2430f84e50f26144c27184b3013602644a2864110ee0e224a4c4b3129625243bd494b8132025c07382d90229252624288fc928b187c22884a90c2a191c1ee85670b5e25124a3c61f128125162b7879a914f144c27187ab114e1e1c30f809b01321ac4325878b068a0cd41c4494381ce0452453c61f0c960d1430f8099114e1e2c4a0c34d0c95138e02d805709c61394270493f82ea141a49ec26b03c924ee04e809b0b86165c301493984d6179249bc3a708cd24d604d809705be239a499c1d30a9524c60e98546925f1484299492d8872178a495c4390bd124a604d8097039e07ca493c3a50a6124961a382b6924715fc31a4921877a0e5248fc45308aa217248ec5210b020ea4298491b8e821c1c04680b9017e217248cc5210af614c205ec16f017a03e2345c6fd0d15219e14882b88d1b1a341d088668d531aa403b4915813a026c02d80590b921a1c2d58600920f0a2415b48f5817a0a9231dc30f06ed0dfe23c88f506fe18ec3c5487b85160c3c1514687813a026c32d887a8c771e6c290861b0f06185c3d1809d013618ec30f86210f561e1c34385330af215ec3cf89070cb6181a343c5210136025c0cf81ab0efe073c48c463b8f36148404d80970d0e067c0d5863b0efe245448cc1f70aa2155c3cf878f122f15ec47949158372073c3c38911868e0ad2343c521013a025c43985330a6a1e3c2bd83970f3e241c1dd83d48c770a243c386130136025c0cf81ab053e1dfc23581cf03ee0e9c2ab878e86ff23d430d87830c2e1e8c3cd87410e0e02341bf830d0c760a2c48887ab0c3e148430a82a505461154229845f018606940d680030a621a1c2c0868912271a6c02a49118a422444489865892230a2c04d80990cae0e2c15282a3018206ac3bd82ef0efd0dfe3cd837f11e9241e2a785510f1e1dfc0d5887286ff244430d86170f061e8c04d8099122a0dfc1c6865f0ce61eac2d8879e86ff16bc290809d01360dfc48987ab0b621e7c30186050af2153c4834915868a14843c187a310d61eac489c3630f0e0a2c310887109ee1e4a488c6170f46026c04c83890cbe19cc3d5879f0c3e243e2d88646921b0c6c31b490b839e238a484c57f0c65241e479878e91eb1e9c3cd857f11ea24163cb8903899218ca480c31b0c6923fe24887a290bf1a2442f48f58f361e9c24788f50f1d23f6060846891f70d8c1c548f9864a18da47bc0c1054923d6290857f11e70e9c29848f1869a1932477c60d11db0304475c1ab054d1b9637d86e491d30b5c473c1cf03f5222619c888891cb17340e8854491c70b5c16248cf877e233a470c4050759237e2e6860489b300ec07f44d789b2135a46ec3b90a85236e307887291b3220c38a48d78a9e151246ac0d31169225644a871891a70a041c248d181a622a624b88a8838f071c16448cf8b96150a466c1b90a9523260e982c8917f06e42a2489f8e6a186438a86170e720c6c00f801d05551ac631186b08e43220c3904895803e007445f4721913e1cd43908719112a1c74069871511220d8c39e889d8c3e21de1a2864a8e431c8438a88c90e7a21dc44e84ed0e51232e17188a4913b008400e889c9193227c39a88c78c4223161aa864a8d630d3c325469380ee1a4c35848c386360c1a459c4390a15227e390889f11652306309846a913f124444f87289167034c00f801d112a1c7430c88b30e2a1c6445fc289054d22563908895003a006c0ba80fe912b225439448b385b622ca390c0d30e4122f62d086069157168445548bb86c6224245cc1cf0a8922de1dd8542916b073c44348b38e0e1c0423b82c9058e059c21288b184ae022a457c50b115b1044323472188f222a42418720912b225427287249157168c03348a9877611da35fc6fb0d7d1b0637e86c0914f0cd41678386914b0a041c548a385aa0b1a450c3150c6d227e010801d0c2e1ce444ec4c908dd226e16b82ca9133172432c4897839e0b2244ac021003a21f2449c28b054d224616782c6911f0a4415a488d861e0c12445c2f1050207ea444c33700cd221e16882c8910b12e431b46cf8df21b3a441c28b1103007c00e82a690ff0eec2a3487d88a211aa43dc5c90c0921e62a7854890ef186c39c46d78d861bcc36b487585160c6c1514873874e14d2438c4510c2921a621388688ad714842bd856a90df07242aa854690db17042bb486b8c3e1922434c25b0115213e427800290cf1a2c001485b800606b442d44d789ae019a432c5710aee08d41ff806690c7125c23b46a98d521a7602a868d0d39218634480bb10bf1a1c001485d8006216e02a86870df61a6a42cc59f0b3a019a42bc62306aa192242ac58710a70c9431a4851874e204a427c0770d161bf4354484d8d5201da425c119016a02ca424c0e708ed) (q (ReplayFast.packedGroup 6 0x185c4e9880b1446289650487be944712d42288a189443114c22a885e943f131c5064a1d8a6a117c15349e985161f5c3e686170faa11f422889e89437039c0884a1988fe23f250bc0c10f59116622c868e8de3104c35445958b2a01543784a15918a1f1a509c30f054928460cf887a941f12dc506c4330a09282e0b4838894130b64503c0e7058d281618b8a03834e0a8a500c1e703ca06440e149ff869a200a4fec26b06e927ee1ac83570d51088618682a2840306a41888265040208824fcc439079127de04a80910a151e4e3c9800f0016003437149f58e4a1d743c887cd13e706ac4f749f185161852110c58304411b4e0bb83e30da61b224f7c28b0c2a0a9c4bc85230a4a030c05d831710be244c4f6c4c713d70ea4233412d88a212d42828507115a1a843648177025a12aa4f4c7490e221df430f864b06b20d5c4f3c4b50c2a11a425584a90a46149428280a3081a213a4f2c507115e131c35449e3861e1d4a4f0c4fb09fa003a4efc41b084a0f624eec347062a0dd239ac735105e1db43d0883d0f7e141c282817102d6276e21b84310d5127662bf87f693af00ec0f349d584aa09640ce41d183a2152a4e9c7fb0eee21124e8c9ab0add273e2a78542939b10942108394939700e401a8476939320ac25c8820938f192c4c7c777131d27162bf883a93871ddc3fc890f0fed270637d89bf8a4214c24ccc5870afe20d23bbc623118917b62f685f10add1dce3b98777090e12343dc47779026122c3da4773905e1efc24488188093025c024476f81da0b1a3b5c285045e1d9e11185708ec71b8c25c870a8ebf00e401b854a8eb715bc11485ac8eaf06ac43a4753851619023a7c34706e908a62b782290aed1d2e0ba837a802f1ccc00b47478e3e1d3a3a1c71b0e951c9e39d87468e171cac3a147018e6e1c0237ec73f0df91bee39786fa8df31c8c37c46f38e2e1bca377c70f0ddd1b9e38986e68dc71c9c371408b8e16022a36fc7090dbd00ce01180328dab006436a4705804e2662024c023009101160118044808f008c023403f811e00fa01ec08f007901060478040807f00ac01f403d805600f2020c02b0081022e382808a801f003c045400d801a022a005c00b0115005e3b580168e9f1d5c00b474b8ea6005a3a3c773002d1d0e3b180168e031dbc00b46fd8eee005a37dc767002d1be63ad80168de71d3c00b46ef8e8e005a373c74b002d1b8e3af80168dbf1d0c00b40818102005a03fc07f002d00e601c8016806f00dc00b40338066005a36ac701002d020e0418016806b00d400b40558dc6015203bc6ef00ed000e37780028d431bcc35046918de61a42369c6f30dcd1b2e37986de8d1f1be434746bb8df21b2a35bc6f90d751a6637c86988d5f1bf436a46ad8df61b4a352c6fb0d6d01de35780768d431ab403b40558d4a015234fc69f00a91a46350805480071a44001468f8d1e000a4dec52110e122be30f88ae9377187c323435d8c460d724c1c2d91305036601680d884df024c137426d812609b20bbc09102ed05ee048817a82f302440bc41af803e06ba06dc02d01b506fe01781be838300bc0e041c3805e070a21dc095087500fe00d803e807b006c01e443d812a10f2020c01b0081031600e80c4933308944cc497f813a25fa34dc4990d3524ee32d893a926b155449a48e180522382024c0330091112e04e844a889f0274227444d813a1132066c0250199033e01280ce850b026c142428381360a0a0c3c099030d063604c818c808b00cc02240478066011a0c4c099031121a601c886881e300d407841d7806e075a068c02501a10a1e04d8286831702640c543ad80520eb21d7c029075d06de01381b6836b009c0da49b982ea0dda4dbc043022926d61df854a936706041c649b18852106c302441d8bfe107430349af8776123c1e849ad8086045a4d5c5990b36019a353c6a700ed26a6267832d0c6d0916123824505690d761ae864a934f04ec15249a5883e15ba351c0550dde1a8a4d1c60f0a6126862be86348a3b1474303499f8bfe100c302499d8d2e1a2e345800293370c3405a82a4933306640db4997897218ca4cac49508ed264e20183d28abf157c31645a78af215c22d2c5a500ca169a4c8c1cf0589263e1a687ee931b074c166498b899e18dc09a850693131f3c416883304d60d341ba44dd89b613740334987896a138a4c2c16706d9260e1b080e3058d260618a880692ff100c225497d85222442458c037116125ee23d8451126d1a9e37d86a692f30a2c151497784d617a24bac67b0f16186447c878292af0d144ab49698cce25a24aec35512ba0d1c3d5865f0f1525ce1d8896c92e30e9c237496f85de0e0a4b6c3a707892496148892492d7027404d85790afe18042e0879a92d322843c549678076078a4b2c48108cd258e1a6864892c315ec49746ab8d5601da4afc0b501a604324aec09b01320d141a3838b0f15256e2be863292b315ec299495781a60ada4a9c665013602641b182db071524fe3cd85c30c0523ee2c386328d37026404b80e705c20452344c09b0132197c47d463d8872121c282450f85120a8a271c48b127d137e1cb83d2895f016c02b84af09da13dc26f44af89c6016c02b850f0f2e137c25789530f3e1a242cb809d013618f42e086028c7b18f42cb85ed0add18f62e0863c8d131eac34d86890f35) (ReplayFast.packedGroup 6 0xf22543c64b06ae0d6431b86330a0a28f418e83f50d512a16325863705fe12aa4dcc3fd0895161618a89b885f71f8c3e282fb0fd216143254a578f06002c007800d0de516161a687dd06aa1f6c16d8345099218dc186838702d2161423f85068b0b0d343ee83550fb6295c3d742fb8fc6132423e86370c66228451e830d063a0c7c3ee85850c9216bc3c0874d0e2a23ec54182fb0fcd2a0e46d83a70b22068c48f84668b0b15e423e84c90f021d3438a834506b20d5c426869d0b1a16141fa83f90fce1f94286846702d2297c1c4818f04fe09e410585278b8215c20a9c52700022a0c3e781530f992a0e3ab8000950316dc323415389722432054c153015204820abc15702a203f253fc00d0dcd28360068700899b13345064a7d84fe181a53dc42f0a151c8600e801b0e4203ea53cc0e70225289616c8a2494ef0f2c3c64a73869a0d5c1ac845f0d3a1b1c539884c94eb117c34e4a73915a05dc28545278002149c538ca4f1065149e0008527149e0a2c18d8635060a19242bc856503fe16bc2b8882a8553030c1544a6f851628bc15280bb0241149e293800094db15643164a69893218b2293c527149e1f3a293c35706b2129452787610e521e54145831b121a18d422f8979145e0a941fd81a101761174489869f0d1e185435f86ad0a4e04841028308949f132448643ef8f7e01de504880a800300041f787ed0fd601dc30b87e8946314843f246f58fca16c43f340778fc61f1403b864a873b0e9c1e342fb8dc21f7a109c3a714be119a03bc47d0fd61e043a68715068a0d641aa8357069a1f6c3ee8a090f5e084c03b81a3035203da109c7830e2e22b432385050b5e16dc2dd84b30fce1f942cb856f07ca222432140f788fa1a9c426856701ee297c23440f7817e02e4489839d0d1501de1a687dd06aa1f6c1ab8359068a11f43c0874d0e2a129417d8a090f5e03dc32385af042611a423584cb074e1f7c03b85b70fce1b862a788b680ef213403b8a470a121b4437a82991461084e30785350426116c51e42138d561adc42686c10c1e184c22a853301b603e40b88a470242084c18440f788fa1e043a68715017201c4284884d115e22b432380f70b5e10540f183c903721f7c346c3bb0a95142619786150a6a0a5c346432f8a4a148c34542fb869a1f741aa87db06ae0d641a2847d0fd61e043a68715061a0bec52787af0c8e0cbc37084690c2a12cc26585210c861f942cb87e70b6e01dc28486d10dea28c2370c60f0a6614d410f845b0a0e141409a88ad148d0cbe05f80b900e2185429285230d16217c36686e114d20cba535c45501b529a610b821f14cf07842998a638a4a070a1f7c3ef14c529961fb846a94c720cc3e78a6313c62012531c1ab05161d4c18682a701821ee4325834506aa1fd4527c2d9070a097c0f081b901ce0b2a1f7c3ef0fae211c52788930f8129862b38a1914bf114c22a868a912706ac060889294bb1a9c42686ab0d1e244c2b3839c94b715c42a28a598336082a527c7d7149e295252bc2f3093229643164a4f8fae293c42182f314ae192a52cc0e708ee14fc1644a57868a0d5450387fc949f293c52ac9e31019293e39c87a508be0dc43b880f30c960d5c1ac8a2f13c90fbe00083ef149d294e18789b8949f1f6452786171089294640783470ffd293e3d487750e7a27ba526c0e71151292e0e984f5140929060e983bf140928fe3fd8a25868a281a1f7c61714820fbc0d58a4b1449279623e8a3f02ee2792525c28b110229144f78a49805600bc0f14a45811e024c0f34a258c960d141aa81ab144928c630a85210a4a070c2df826703c128963fd828b054e030451248db874e236c23344d788fa29121f7c28b0efa1c443a487d508fa0fbc3be87110e9211f40d68647145e0dc4145864b068a0d641ab89e5147e05a40bb80c1054a0c341c484d70c86291c2db85bb1461291e353884d1226159c1d4846e89af1d2438987110efe1df425984d70a0a09fc4ed87d2948b1a9c355884d1226159c1ce8a430d1d290630b8a3b1482202c3c487550e3a27be23e828b03560fbe1f789ee9487115405d8468873b114c1ce846694830c3c4bc81ab147528fe36286c70d4e159c51ec8ad0a0928ee4a087c88d371e1c34d877a94730e9c29c46d782421b5c1024a37900e16c44044a3582a60ada519c30f02da0dda518c7d10b2e1f4a517c28b0632289e06182a4941705741c44a05801e002c01b4509909a01dc34e86f50b7e162421b85390bd20fdc12f8a0b0a1127d621989e780760f2a369c3bd0a950c0e0d58538800300043f687e30e2a1d343c087eb0fc2185c3f4847d096a1144255864b023a0d5c18189e680030004369882f0f9e207c22887950e521d8414581ab0c2a117c15385230a4a148406180bb1056217c48984bd0752119c29c84810b12204c41689f38776153c4f4c5c10a851b4e000861710610006000873d0eea1ea43ec88471052114430b884508fa27ca000c001144d159e26584c70d39117e1458a04800327a423e800108fa0a2c0d589f507df0a9c038c60f08be14d2000c64b069a0d5c1ac89f70c8e0a2c22884b5144604b430a84a908ce11a4283800100e2159c1f780c30da5289e51388271086192c3bb8345069a288c3fe880d0f8228b616d8a06945706840d3891e944f289c514c6171049289e325834d068a))) (q (ReplayFast.packedGroup 6 0x1ade0d589608d3312441f744d98c2e20fa07bc0f7147603dc00084d90faa1f4c3e5804906e21d243be8501142a0acc50087ad091a23d4325864714920d642db86a70d561b1435b817b074e030407c8a6b08d5136607b8001142a191c389877f0b5e0eec2a581d503a60c6627784eb140903de00080f70d3203dc00084d906312a662bc8302951300ac01781ab03c529d604a8a9894930d5c54b49d38356291226cc0010c96191c2db804908be0a2c4408a2f0356224c5328a450d3a27ec4e98a010e890fbe04c809d095e147a18cc83d102e1e743b483710092140432587770c8e0d641ab87f914021ef447a848d07de1a9c35586c50d6e136207bc0f7063128b641f8a8910190c6653a8a890e3a1e243aa845f0c96191c2db8753063229944fd475b87d61d6a07bc0f7000229245164a8d80aa1bb208dc4ad0952047c08d84bd10b90aa6145831905512186430891294cb0ea42c4830294930a2c440864b0c8e16dc0d58a45054e01c405d8a490a122a32516c83d107e192c399879f068a0d543fc8a2d0f7a061424e82d9070e0cdc44484dd0886147a516c64711ea117c3ce87310ed20a2c5168a8d13f6030424282a70342297c5328468945b16bc1aa87f9068a1ccc3cf840b0b7620d41dd854b0ea607540e9830d0ed628140bf838881ef000407b8a2d0d312a7e1d186c9897a119a34cc50114ea2a24405871f0f161a643d9864b0c8e271c1a285af0d92039c16681d509de2902364c5610a851a664a087890eaa200432587770c8e0d641ab85b70d421af4364869894eb25044044a2d8cea28b2531c6c902f528b640d883f10861e943b883710092140432587770c8e0d641ab87fd0b6e1a8435e86c90d321f04500c18505b2124c4a14699891a23d426cc17b09b103de000864b069a0d5c1aa835907820a2c3238a0110121c743c487550b6e2a3435586990d9e117c0d58753063227ec07b8589007e14cc53181e29403191c1ab835506b20d141e086750ee21e9441f87fd0b6e2a3435586990d9e28b43e0803f030a0b64500825f07060c343a94a2d8e721e943b8828b14ea03de0d58589054e14cc05b832e800300044f787e301ee289451686790fba2a7626488a0952f16e432444cf899e0c7c31b4a2d93de1fb432589ef0fda191c4f787ed06aa1f6c1a287c50fc603dc51280010c5e1a0c3f38a97145a1ebc2448a9b0b6e10e43c0874d0e2a279c47d83a5099e27ea54dc31d0b1f163c31a4a978fbe192c1a283550fb60b6c32387830e2e16bc2a985450a86074c0ea83b507722a5c01b4a2581ee18bc4f787ed0002289433f4a67863a18d2512c7e90fc6289438a8781090e1d344c584c9150d289632387df0a9e16bc45b40f793de1fac30b80f684cf05d41bc40f793de1fb407b864b069a1f743d78355144903de4f787e90fc61fb400080f712821f7207bc7eb0ce61f9c3e2847d0f021d3438a87770c96191c1ac83570b6e213435586cf04ce03dc2b381a30a4a14142f0853284cf099c2c581a914cd289651287da93df01dc53889ee94df114425449ef80ee211c30b89ee94ab16242c586990d3d27be03b87d90f521dd439e883313de21124c4c45108cd19be0b9813b0a0d19ae18d828b11ed01de000807714aa19ac53788308cd719bc3358805061e262252aca4f14a92a6604985e693b702544ed4a5580ee2954539c6170fad295603b80010c2e29cc52a4a8f8aa622da539c679107e1ce43d287710c961ddc32383450ffa29cc2d78a99151e206a54cc7a70e76154c2a18545076a0ee40e981d50e4e2a5e50280e9058d2a5621c85e6951f191c2db8a8d152a252253ac8f514e92a261a6830f13f929ce16d866f0ff92796527882e80ef01dc4f28a6f8eae1f3a4f2ca4f00ed10de21b850491fb12ec47e49a78a4220da26cc03b09b203f405b80da91fb046c255488380760f1a360c50b07e6141a1f7c03b1511054e0ea854a825b0a2c1f74077851601dc3e787770c960d141a6880511da1fd450487b880ef000403b864b06b20d5c1a681530efa1d243e687d508a212d423e88fd0259054e449864b02a612d426584c70e4a1d743c8882508fa29ca0a9c64b069a0d5c1ac877702a620943b687a10ff61efc096847b149a20620a9c47d13ee2a3a03bc001094a054c325864706b20d5c1a680770fae1df438887490f9219cc3e985b7109a1b042b38317051625e45378211061101de449807687df0c644d340778c961ddc26583ef0ff601dc3df43ef8c960d341ab8359068a1ddc23e845f110627dc4f283ef0ea12a5622f856693a70d543a88a8c8e6b0c3c1834077868a0d3403b43ef8eaa28243a241538002054c3bb89d30f8e1e1423e83ef151d054e145800102a6192c1ac8357069a0fbc3eb877d0e221d243ea87c908fa030433987d3145e0a94282831713b50fbe325834d06ae0d641f78843101619cc22f847f01e61cd2549c1a1054d0fbe23f82fb147a0fba47ac28b063223d2548c28b11d50fbe060847f0516117c44182a7034203dc016802b01f5054e0a987ad0c960d141a68a090f91054e000864b069a0d140a989f70c960d341a283ef151f192c1a6835706b2117c517888313ca141c28287710eaa05dc33986c70ed210dc34e42fb812a0244286415388fa0fba000c00102a60bec3f64a8d86b20d5c4264a8b91f61f9a544c8ad082a) (q (ReplayFast.packedGroup 6 0x4dc34e86db04da076c51c40f58012001c0028b050e021d8c38f8b030e361884567847906520ddc1ba80f50e121c0c00c8219163604dc1fd869f12261aec28182bb056a053c308829505261a3c1cd8535035e077c13083cb078e103c35345038e122c6c1fd80190ec61c7c5818acf08f20ca41ba821906ee04dc34e86eb0db62c5411e826d03ba0e9c1e583c70a062c76207843c96371d8c38f8b030012001c002832906ea086407a871708a6164458546318e3600240038005160a1c043108b03111d114e0048007000a2c1438087630e3e2c0c38d8621159e11e419483770e121c0c00c83a708de119c099861308aa114c038869f056a064434743298e3600240038005160a1c043108acf08f22c0c07a87170ec61c7c38487030032186c3938329064e2c74318859112262c6c1d3846f08ce184c0388a2103220ad258dc7630e3e0014003800901ea1c5c30d8727163a18c45828701159e1be458d872b09c6125c3874b1d800a001c00480f50e2e186c39386330ec61c7c0028007001203d438b861b0e4e0c9c194871b160a1c043108acf08f22c0c384870300321324268872b0d3e2c6c3918b1711e618442928523056e02843474b1b891e2b3a58ac009000e00145678b150e562c6c24786f896370014003800916361c9c2c38b050e021d8c38f871b159e11e458186210e121c0c00c8b1d11e6184429285230c6a23ec15b8329064e1344050885c963b161c58b4b1b81ea2c6630d8716962f0e9c479860f08d52c560048007000a03d438b8aed1617186c3934aed899223ea567c0f50e2e1c6c5768621159d2bb638d82910ec61c7c38d834715d92c1607a86190e2d2bf625f863695db03d438b8acf0e360adc06980f50e2e1d8c38f805d004a008c0048007000a186c3938afd0e56132455f84e315d92bf607a8717000a001c004861b0e4e1c6c15b80d315b60024003800508a212fc5748481090a1be4454870e95b713943714acd88a212fc2344a9584d62a52501c321140518f619082a3042708541ba40f596161c3c3b1871f0e3600240038005042612643808621068e0c3c31d816901e9084e3b18b0b0e1e2b3410980e500ba008c0128abf021d084e3b1871f0e36084c358873e84271d8c56680050012001c27b86e30e561c7c25a82130e6e185c58242138ec61c7c566872b000a002400384f70dc601740c58b0b0e1e12d423e850508562b6c391863d0e66084c5824adb80520094011849715fa043a109c7630e3e2b3402e818b0e36002400380050c2e196c56d87010cb218841a2830f01eb2b343958b0b0e360a243b1871f0e12006415b82a3054a0ddc1ba80f5042a02840b685670d72036207acacd0e561d8c38f871b06ee05b4585870f05121c0c01280230012001c00c800501a603d40878499092e1c0439186211486036435c82a3056a06441094b13899223e2588c4ed0e7d2b362768acc961f09442b84a278646289a31dc3470c752c362d8864896171d8c38f871b05122c2618788f6960f064442e4b0591f21c9a581c7630e3e0d1c38d4971890625c2536c67914d927062d8856a8e5f002400380050e5e15fc4e0458f8b761a9a195c32b0b1d2c0601480230892123c1ed4aff87720f52469c67311a52bf623a83d295f7124c0874af78aa207da567c6190e6d29de012802314ed1d8e3b18acd8e7e1ddc38d4763959a00140038009159e2bdc32c86690cce005c27b8005000e0024393876311f52b3e57b865f159d2bde27e8af695f303045564af78bb617640454a33869628ca57ac3590c9504d61bc813506e92bce27b83ea95e3072c1af82ca95df06b419082a281eb05a40698025004611e407a8aed821e1c3a575c34f05692ba6571863295cf0c0c0d58ae588ca0a9a571c6150a52119a570c54f0df124be0d5892e95bf06ac2994add82d20dda56dc5d10b9e022a56cc54504960a0a56bc5430a8e17340eb4ac783561c24381801914ca2b1c4394ad58a46149442f4ad380be008c01381f903fa092c1434ad188aa114c42d4acf8cb22b3627e84fb06ca022a565c025004629e2564c49507760f5a563c523158b149442e474f84d61d3a561c3a907422172560c025004605f4071810c957f05740c54abd835a24ba2d5c06300c216aa55dc55907b50cf619d833d00cd2ae622483d8956f112428f45e784d6179a55ac32902de0dea559c53315631844151418782ba061a385c797001a002c385485b834a216a557c525051a1852556c31b05492aae15b824305712aa60e782df03f12a9e05b828f05492a961cd885c95470034007803494ef061408b48818b821512284c54f0bf90d5e04a808f14ed070e07b8753069a0d5c1aa85df062e0a2c0d58881054e2a2405d80710a12070c30a4a7388a212aa137c27f0c05070e29286cd0db6070c13781e082f71ae436380db02f603e207bc0f7142a29ca550c3050423064c108820494e70c6c51687d294d701245004a3b818203ea516c5870c6928762c385e8943708b41424a158eae03da4b0c8f70f7d1b162b28648898b061436244c3898613144fd46c585b2286a07bc0f70d8a29ca3b5c26306e91b1607b86c50c2e28b2226c51f08361132362c0f70002185c36284d88e77287430a46c58f4e1cec33d864b0eee191c48783450ffa16bc41c82db058a07543b5838b070a060c1a1822710c9) (ReplayFast.packedGroup 6 0x153c56c834083bf002400380050e4e009c07a81ed0e2e0b3c38f82d10dce248c37d825f04d61ccc2e086350af2077c1a086f883bf002400380050e4e009c07a81ed0e2e0b3c38f82d10dce09ac0ee81df0a5e279c1e3840f0b220aec38480190c6e13242698a8d087907760048007000a1c9c01380f503da1c5c16886e712461bec31a85790b0e1ccc2e0832704be077429a8341074e1c8a1a0c02701ea07b438b82cf0e3e153c300842b08921cac0ba84c90a1907760048007000a009c07a81ed0e2e0b4437389230df618d42c387330b820c9c12f85790a5218dc264872b03ba078c01d86f90a9e112430041dd837207742a585450762153c1e38722864f0024003800513ae078437c81b911ad0aee0048007000a009c07a81ed0e2e0b3c38f82bb0e4e164c193863485770024003800501ea009c0f6871705a21b9c167871f04ca022c100874b06ea1bec3958345069a1cfc2e9865d0cb108f62a888b883db009c07a8009000e001406081ed0e8e0b5c54886e683db03040bd80c103da0aec11e846a857706ac30982a6847b07b41b88027053603cc0ec82f90012001c00283a70df2154c0148023159107b638980c10e1200a40118009000e006400281ed054e289c0d2823d07520e9c34e86f90d2e155c02083bb01fe0f5c0ba848f0e5508f62358ae1134507b606087090032184c23583a9074e0e841a08695122601040b780fe82f70c840d682aa826f09940d481e081c70e9c441408b861e1c5c0048007000a0c54585405d81de0b32013c0e3004e155c04540278012001c00286e7026e005c02e8587004a009c47d8635061a0ac43798adf0c222b9a09bc009000e001437380e30a9e01740718025004e1d5c38b82b10a062c04395405d8012001c00287270c361bcc02e86170e0204dc377828b011623b4373408b81ea008c013823c80bb038c02e85530e6d017602e817b0e7e186c071861f0116155c000417b81ea0d8c0bd8165058d022e02e8675000e0014004861b0de603d4045836102fe0b141c3838b061a07b43a986e68117038c247861f00ba19d4071887701ea00a401182c7058a11d427583d301161464125838a826f038c02e80f5158205ec15d813682f703d41b1865f058a196412c8a76826f186c39f861f0db5038e3918009000e001407a8025004e038c56586ef026e1cac0bd87170c360ac4393830d0c6e12fc56d417b8e560e9c0048007000a0304235845115b504de1d387090e0600240038019000a04dc393861b0de6030458b846f08d60fec265860f15a221ca09bc0250012001c00280270992140c4b882b101821bca071c7230012001c00280e30e0203d451682c7058a034c07780e70dde128c2808b11074e01741b880250012001c0028027026e1c5c30d82b10e4e0c3439786e30c6a022c2bc8259161d04de30f83a701ea0acc384801901822c5c237846b01f20fec307845502a204dc439817b035a1a72516c009000e0014380805d01ea0d141b1873f0e37187c32546e38012001c00284f50dc6114425f846681c7038c3918007000a002430c86f30e361b9c1d38009000e00142a688eb0606005c06180bb0b162b1a475c1ab11d6184443940e381ea008c0138acf0e4600940048007000a009c0718a2d0e2e186c1588727061a18d449185790df603d402f80070b8215142b881d5041528b639180e3074e06ac0048007000a0c0c29a85790a421bec2e089e90a8a0ec40dc83c503c22186215825f0c01038e0048007000a038c00b45e78736148c29a43418e060064147828d10bd038e0128009000e001401383a701c60c0c38b861b05621c9c194c30d0c69038e1d38009000e00142c3858b0e4e186c37981ab10e6183c23580bb01862b1a02ec0250012001c002802700ba005c071872310c21c5c158861b061a28b439340e38e3e002400380050652017400b8ad30dce0eec014802307aa10ac2f385af0a85017638f8007000a002402e86f3061e0a2c07a88610df22bdc1a082c7058a278c15287130182072c071870e86831c7c003800500120174379830f0652008c01383450ea61c4c0fe825f06e9017602f805d004a009c1a04af7865200a4011843f15fd2186194871f01ea008c0138861159f08f438946dd82ea03e2194c05f00ba009401383290db9038e071808a86531c7c1948733159e15443894ae18e121c0c00c846b08de184c51083fb144e244a567c009000e0014570886183561c243818019074e21cc46d83030c1e1844292852307f611ac5138a0310c10ca60048007000a1c7c19489e30dcd0ca62ef80f500be008c013832895530d1452946db800e001400486f30db627ba53bc42901151d8e389871b81ea008c013855515511b7638b83418c360d0415846db81ea18c607388968a07140c02f805d0c5e0d0a281c30d0012001c002861b0e4e114e26486368653073c4c8828703e50aee24e8a7682a305443254287849a0a1a11ec1cf03f10646121823d06e903d60048007000a2c0c3b1871f06520ddc07a86f9159e1d8c38f8009000e001424b848f0dde05d439540f58ec61c7c581832906ea2c5407a8631047a114c15d83a50a7206440ed81bf04da1b3c36e4453865218c40dc87630e3e2c0c1ba825f162a1ccc011802704ca2bdc38942bb8ec61c7c581832906ea03d4318823d06ee2c54384801908a6)))) (q (q (ReplayFast.packedGroup 6 0x235a038c8a30f4601f403d8079099e295c30f832b0c8a27bc03887770f0d01c61ad878b11461e8c30f86b915ea01f403d8079099e295c14580710ef61d0404d8097011a016438382d711d224a42ab8551033e06dc3c7879f054e179c0c78a49016e213a35cc09b012e1ddc32387870b6e23a42a8879e80e30d6c3c5807d00f601e42678a5711da0a2c07988a30f46187c19587970e82023438389570f0e0d744aa82ef0efe06ac15380c3017601c430a832f0d721b1c06c8177155622bc426495591461e8c03e807b00f2133c52b835b0f160a2c30f809b0132025c4aa819f03561dfc0f981b9056a0ae41a280d30706266c0864957899e228c3d1861f06560d6c3c586450132025c02c805705b2039c08680cf002228940db892892ab0a2404d8099012e143c153830d016a0e0c4ab810c91db228c47687a292a316bc42b44cf8656186c3d387970992228c3d1847d11461e8c19587970c3e1d040468707099e2a1a4a6c30d0c6d228e19587970c2e1e9c4aa89028d37268c233435b86b6259449a877f06b60acc4b2869b114625342d7832b0f2e2a3c3c7803b074e279c1e3843907621e7c2a68542929b0acc19587970d3612244a848ed865611f43cb48a386e2191403d807912c6183430f87a306da0cac3cb835b05661a6c4a6878f091224d43bf803b02ea228c06980fc914701ec03c807d114623b452b49558b0e1e7c2a6896a8de312e448446998b16244a261c61b0c2e28921f7c09b012e07f40cb81fa86b71ac43c343358d4e2a6c261831e865b00ec49e432b865601ec03c807d08a213943c9432b8d32124c196897512aa1e2c27687ab0d320cd43d38099012e01ec03c807d07de19ec33e87a30f3e280427287870f2612fc23480b50656045a196c97512aa1e2c19a87a709da1eac34c809700f601e403e847907de19ec33e87a30f3e1204272878f14021e4c3c384bf08a22744195c61f0e82023403d80790e0e01f41728a5706ba18dc19584a90c8e0d6c19686f093a3027404c8097022e045405a847509be11b24bac3350f4e134431983350b221e9a1d1c4d10746119a4aac4ed0f5625544b2c9470f45255627687ab069a13b43d5869901e62554311869a92ab13b432587aa815f026404b8057022e045405780ce8dc7098c371485b813a026c2e489548d330cd43d3807b00f201f442d87a309ca1e4c25f869892a325343c74699866a1e9c4ba869890b71dec24283350f4e1d04046807b00f21c1c03e84ed09ca1eac3c9861f097e114423484670c8e0e8442d491b8c1e148c292891b08d523fe1d388f30e2e18d431985390a461494268821b1235230618a8634866b0cd433687a30cba274219ac6990f460cd42bc83ef0926123c3bd878f12a21c5a19ac3ef11fe13b427283ef08f21eac30f84af0c860c3404e809b00f601e403e87930926123c32586470ef61e3c12385af074e180c460879f0f06259419a83530f15281630f896293a319d43c587ab069a1c6c3d54965874e187c3a0808d0e0e1144323846b12ca16dc05f80b9097a2134197869d0b1623ca460c8f70182230210cc21906e9272e2bf85329357161c298493f897e18ca493c09d013615e42bf893e92230a34549435b86b62a5a475c5350c220a9a455c2810bfd163619c81dc8ad315ec2b4431f8c6618dc2c6831f1225222612d836f010e17720a4c4090292019a22cc45708b12196224854f0f0e0eec4d78865075a101c44484eb09de1c8a444c5cd0a92092c3004865802a150c2a385cd0631216e2548a730c96104c0aa80a3048e1aac426868f065e216614b86148ec715443afc1cd0a891d2e2c889268e7f13ec399873789fa1c8a399c65f0e5f176c395c3650cb11c8e3c3800d0016003c3a1471f901a24443fe471789022c5a389c4490cfa147a387c021003e14e2384c52b15611c0e1aa8857056a16bc46646ef8ef60034007800b0ddd1bce14482b48dcf05cc265850686fb0c341a2809b012e0df41b18787051625e431082b5033e06ac0dc81f30efd1b8e13486a88db70dfc19ec5d3116d0016002833c8633001418c452f800a2a8a294c0051481140e0028a0489bb00145254081800a020222ac00513a101fe002807e806b001401a4083800a020a01bc005006d103e00289ca8073001401c4341800a137216ac00513550aee00288aa83db00144444067800a019a0efc00510c907760028858808303040ba801902f603fc5308697008103d6002875e804b001401240298ba6152a012c5af0ebd008e1d483a110b500660d2828d054d002606088ea800f156c316400581ea00240038005003200a438b802305aa0b4c38084850ddd008e0148717003211e407a80250046002400380050c321c042428a790e1d00a600c847901ea00a401280230012001c00281dd0e021204242847d0df21c3c39580e7021e0eec28c83d283bb1d8c0048007000a185c3ab8726804f06e409b4019800a002400380f5004e006438782d30de60b7437381ab05b221ec38f408b8ba6196200cc01903da2c6202fc65b0cb100660f687170032009c07a82cf01161c7a00cc005000e002439382bb004e03d40f6871705a21b9c167871f0e12006449186fb03ba077c55a874b0c6a161c2c8852f00be1a7439186eb064f00ec4f38b1d078d017e07a802703da1c5c16882cf00be15e42c387330b82) (q (ReplayFast.packedGroup 6 0x70e0ec81c2867f191450a4023803e008a196c28b155903de14d80f68657007c51540778c8a01da194c5210ad10bde3118aea85d311ec50f42958a42245a107c5cd0ec506f616b8af081eb094452c40af80ae0034005800f0e8d027646e809b80ae002c007800d01e902660e787d4812f015c458408d801a140a03ec30f0a1d01ee1aa888e80f312e4282407181ce0b4c164405b8c3e2a0202cc0b501fd015e451805b0ef61e8c04686210f0e01c43d58057013a197c3c5807b00f201f40de805b0ef61e8c04686210f0e039c02b80710f56027404c8097022a0dfc31c8058811b01c43d58057013a016c3bd808d01361e1c14a8639015e0dfc073805980f6016416382c90ca6083a04dc0710f56015c04e865f0f160d1c04d4199833206d204dc09b0efe023402d877b0132025c03d807900fa0a5452b828903560adc4af82a6852b186c04e409b80e21eac02b809d0cbe1e2c046809b012e257414882b5037207cc0cf887b129d023603887ab00ae027432f878b00b61dec19587970132025c03d807900fa0ca43c38291068e0adc06982f70efe0ba452b830f0c760a940b980b5021e0a54046878e85ef076430d82f68653016c3bd807b00f201f40dec2d305ba295c4f1877e811b1e8c195879708fa015c03887ab013a196c3cf805b011a1c1c1d38439079606f452a803c852b01c43d585570db504de2c38900813b02743d38587052902763cf87a7067e015c03889690f55015e02d877b0136026404e87a7026e015c19682e506520e32196c32d0f150cfe19584c90f2d0cb609b88c0852b0cac48240578f4e04dc03d807900fa295c02b88530f15015e03e807b00f2295c3d3805b0ef6015c17787570efd015e04d809900b2015c1a1838c813b1e8c3a0808d00f601e4383807d095e02743cf82950f1e186c52b832d0efe06ac532833f06fa1e1c144850f054e0c3405d80c30c8615e429c8533062e0e84562437d80b61dec03887ab05b21a2219fc07d00f601e452b89e30f150cb630d805b0ef60cb417782dd0f0e01f403d807914ae1e2c257805900ae0df419f864286fb0a24513857914260cac3cb847d0e82023438380bb06fa1a6c1d483a10046143c299832115890df605d832b0f2e1d040468707098e119429c8531035a0694291885c865b186c02d877b092e02ba14ac7a306561e5c243809d0f3e10e4257805b0e82023403d80790e0e01f430d8a57074e0f2c0de85790b16190c186870910e606ac0d2803d0d2a1a5c510856708cd06f61d3805b0e821c1c47983030e2e1494291803d0176267204ec0710f56027404d807b00f201f449d879b0d0e17242a886030efe15e430d892f14ad04de03887ab0b0e249c3cf405b826e1e0c35c832b0f2e016c3c781bd0a9e2bb43cf41bd80b61e3c03887ab013a025c45b85c90ba61e7c3cd837f099e24620b8c015075904de03887ab026e174c02d878f116e155c449877e826f016c3c780710f56027404b879b0a4204dc3bf8557122a1e7c2bd853106fe133a09bc05b0f1e06ac29080710f56027404d86b70a661e7c2bc85c90a9e180207cc2890571016e07c80710f56016402d81370f3e05c43d182950f160cb43bf8555037a1e9c2d6837d0f360f0e290839b874e26aa1bec07b00b2174c52d429582e21e8c1be82950efd0df604d809700b2155417883ef03fa18640db42959126229a107ca590ae106f64a2817186561e5c09b879f087203e403887ab02e2083c3c5865f052a178c2d78659068a0d8c0de429580fa01ec03c80710f5612bc32f861b14ae15e42bd86430f360df4045420f86561e5c09b879f087212240ba850a837b1e1c310888e82e31e9c09b879f0b0e23fa09bc0710f5605c43d181bd0cb61e9c09b877f0aa225ac47f4137837a01c43d586670f160cac3cb81750cb61e9c24480f9007604dc07f832b0f2e12243a0808d0e0e02fc2648a830c6506f603887ab0b920cac3cb848901f2027404d86050c0615442bc877f0076078c0d488f3074e27d448d41718cc2216a07cc0f90f0e0cac3cb84df0f1e12240dc83c30a9615141d885850aa21dfc0dd81bd00760f241e3842f08660e6c107817101f9083e3a0808d0e0e035c06a884e82e30cac3cb848900761d04046870702d605c4426869d0d1606a406a829513ae03ec10b820f01460c222c2c4df0f1e0cac3cb84890f3e10e40dc83c312e6152a1e1c0710f56137c3c7832b0f2e16bc2e485d30f3e1e6c121c439038315ec2f140f986561e5c26f878f00e21eac07c87a312a624d43c5877f038216bc2e48a950f3d070626f878f01f21e8c49a877f00760cac3cb84890372152c2a283b10a9a27e43cf40f981f201f403d807903821e2c0dc80710f560d8c16282cf1126295a0e0c4df0f1e03e401d81d90c4a0cac3cb8489037203cc1b8817501fa034c16682c9068a0be41bb83150d7103e63bf81b900e21eac07c878b06c6238a07cc07d00f601e43bf858514ae137c3c782b306561e5c24481b90e821c1c0ba88af059a034c07c80fd017a02dc46b824303821b34367832f06561e5c04687070a161b041e1869f035a14d246bc32b14a61e5a457c32b15521e5a2c2c0710f560cac3cb81b905a20b141a283630f16161435cc61b0f4d137e0dc83bb00e21eac1ad879f013a025c2a585d30f360dfc26f8918899f0e5c1ed435b8b92) (ReplayFast.packedGroup 6 0x20cc1e785430852003c27c8973930e20a21e7c7c3106614f42718973079e273425a809b09f220a2251c61f01be229c0b38975012e0b0c0ea84dd10520ab44b684770a86187c3e184eb1066122c312860b09460f3c4e684b50dfa11a442584aa92eb187c45382ad12da152a4b9c625094525b60b3842904b62566005800f0df90ab60e982ad116a253c23a843d0a950ab60e9862512b225b41df8475059a0b240b382ac92db074c498854b087a26340b289570ac1256630f88a703a618241dd89310a96153c2148841087a26340b285030d4b25744ea883b033e256221ec42902ce096c00642ad801a094c156819c81b7084c13281e680eb00ec03a837503ca275c10d8b0680eb09ac132891300aa1a9437680db00ea10f24b5c361012e0b3c1af8503059125a60e986fc92cb0b0c4ab854a92bf211c4a787d9058a152c16785af12ae25744078841133224e24aec5d70baa140a4abc5cb0b9a140a4aac6050bfa08bc141495383ca0f2412f842b0c09229e27e88a68d771aec34f494f85a22642453c4ed114d24ee1de83bf001600e2453c93b129e22ec1b480df09f613dc453870b015e1bbc4c38792929f24ec16681d5128b13ec0464943878e2c741e5493b924e24ec23a854a927703b40ea84fb0a5d24d601d80fa925f15140ea809c9253155c2a440df81ce037a493c5d90bb6140a06fc0df124e0b4c16481d503a6229c01b40df85a6037c16482c7124e0dac27d8096924f0b4c503807101ce07540e781d3122e00dc0648a4d016601240af810d09ba0db448dc181024d245e30f81d501ce182c1de847708f2124c0b38833012e137448ac9cd10520e5c25a8466920b0bbc0c2811091ff092c142458f8b7a163a476c3670cb123760388a07130613ac04b48d786660cc403348b1845203d20c3c1870a3d22be1358266866b187c524864b00b60d6419a458d8412003217bc5db0cb1086610f82188427086c1094293852606ec17b405780ae16320a4c0570291001602b80048633015c18c452f80ae14ba294c0570a51137602b84dc88ab015c22a400d80ae0032005c0570015003e02b800e914f015c4f0434180ae0d0216ac05705a90aee02b82ba83db015c0f6404580ae0112023c057008d21a602b886880cf015c03341df80ae077a0eec05703b9228e15182a70a6a04e41fc869e90ff17241ad85430772025a42dc2dd1285213e29089ca8f5708c40db47a785ba281a3d1c057001e2832380c0570e0213f427d800a8e03015c27e84fb001a2784380479f90820d3c404479b80ae07742b8479780ae003c53f448980ae0b242a384890a89096612c81d6800f0bc433c80068f1f107c1c983ea8f1715542a247878aae21fa3c1c0ed05991dfe2bc893e8ef712044b647078b0a1fa4383889d0fd91d8e2ab89de8e8319f4455470789f6059c52b82530cae1c1c3f285770ae20ffc04b854b07262bca383c7070fb60a442c287e90c421d0436d470786d60da452b4435852221c21d2c435074a0f122aec55d0c0d1b6e29086148a2b14541c446b984fe0e322f9c5f30b9a1ae22f9c6db0a9e1f7c2f985790b2e1f94315c52111e517ce2c287e90db6153c3ef8481074e17cc30182790d7117ce02b85f3088e07b432184b309aa18aa36dc7050af2150c46786e1077a1f7c1d386db137e1f92382c0570bfe17f413f8447068207b432146db80ae165c2b785fd07fa0fac0f684d50c851b3e07a886c8cbf1704111c5450ae217fc11180f48c7713242bc8632882f105c4dc462b88ce11443f0462791f61faa15ec35505220af22c2c6190cbe185c3f58a8b0b0a186436d85c10fc9161630c86db0fca185c3f587070af2161c2b785710d9e1f9c210858514ae0594313863b0fb60b1c31582db05be17fc330c223050518ee30c86610eee1fb2313c6190db61f9438385790ade10842c28a5702ca185c3f585870fce1b3c33087ed0c4e19e416387dd0d621f6a2c2c6190db61f9438385790ae21c1430b87eb0b0e1f9c330863b04a209242c280010ab617fc31381f48b0b186430b87eb0e0e161c3f385790d9e19843f6863b0db61f9433b85848e0f186430b87eb0cbe18ca344c1cb11c5198634486610e0d1d0622884f70fc11b3e0b386190db61f942b785710842094c52b46898c3213b43f1865f0fce2a3c4a487de8ca705b44ed463b8c32185c3f586090ca61a243f686590cc218ec3f346898c16197c30c86170fd62a3c3ef83a70e821f9c34486cf0fc611ec23347418c1226aa329c6090c32185c3f58653151e15343ef839b0fcd1c1e2a686530cb11c0e2bf89be824707240fc40eb81d6048c05946dd8c32000236dc6190cbe185c48487ea8d9f186435cc4ef09d6295a344c6190c461f6c2a681d50a89197e30c86170fd6132432f46878992242232fc7e3097e13943f0465382ce15142a18425012d18ee1cd8a8f0fbd161602b86190eee25043ed87dd05b60b14128824b070a0e2c0a181de8ad3156424d83d08a1f0a443ed450380ae002c29744df899212fc40f418d81821b720c5c18b031a05040218112899f015c006800f00161c9a257c3d707b210041d6448982c621a2217c259011b015c04643ef80ae13f44f0800d00161c8c01b803505990df6148837c83870a6c0e1433f83b20cfa07bc64501ed01de14d807686ff160c55e411b88a2046a1bec6230e05))) (q (ReplayFast.packedGroup 6 0x1fbc27b87f30fea188402c861f0ffe1cfc3fe81770ff207ce2c3899683df187c31080590ffe05dc3fc87c704d608240f9865d0fea07bc49587f109ee1fcc11c87510e32182c17b87f704d6080447e89770ca60de217bc5db0776152c12882e98c7215c20f7c5db0ff215e42bd87f70ae209440f741f380b218840bb87f90ffa161c0f942098c4201640d0861f05ee1ffa0f9c62100b223043fe41a18c3e188402c87ff0bb605dc12b81a103df1a3431285610a89068612b861f0c4201643ff85db03420164310861f0ffe176c12983a70c4201640bb87f90c1207ba0f8c587118107be48c85310b4e1fda0d0c7f1031f0eec49441778c3e188402c87ff0b9205dc27684fd09f613dc0c687f5012e1fcc128805f0ffa265c2bc857113b1063627e894482ef187c31080590ffe06340bb818e831b016430f86210ffe17240c6818f89da1fd20c6c54b00b218841dd87f1090e182c49b4177896a13dc3f9405980b218840b7c4fb02de195432883ef013f0754166809f08ea07420b7c4fb09fa05bc32c8369013505be27d85db0cae0fba0a3c2c30a95017e2e8805e823309d40f940db839e1e1a066c475059902f61de8038813f027c1668783124e02de3698034815b121424087b4813f0dac02e40598c3e02b4407809f01ce03bc3e1805903aa023427a84eb1052261c4194059813e187c07380ad00b2189405b881d07761e1c2a582f901b60b1205bc09f0c3e03b407387c301de034c02c87ed015a203c3128609091a02dc06683bf077a140c37e82c505f2083c42080bd02321a942a24119831e0ec424687750f521cf429d81f104ba08241d2883b061e0dfc48c8aa71549033630f80590fda02b4407809f016e187c04f80ef01da152c4ab88410852140c4ae883b0b5e151c07380ad00b2189416282f903de275448c832912be1bf205bc0ed01de04641df83bd028e1bf204fc61f016e11dc1de809f059a059c1df80590fda02b44078147019a1bf20a3c00d04a628440ce40cd868a183418782a510960c1a04fc61f016e11dc1dd881d077a01643f681d503a614a418c86fd02c220cc04f80b3090e02d406640b780b2187c05680b702571fb440789e30fb102de30f80b708e601643f680ad101e183444b82dd01bf2c243e140b780b2187c3f680ad101e02dc06980e70f8604ac3ec81cf0f0e151c2a5881d0aa2037c420412b88f2187c095881d018224d2095c4790c3e123c0c68832816f187c05b87d9039e0b3408cc54b01b710f44b640b780b2187c3f680ad13c6203a056c0db0c3e02dc0e787d9015a153c40e80590c3e1fb40d5860910e5036e02c861f016e074c0ea80ad119e02344c187c3063213e441988290fda182c25a8a18816f02b405b861f01b6046409589590b9a152a095c0b70b96152a08cc54b0b96173400640db81de0d8416640b78c3e1dd43d480590fda1cf43068609077e0ef41dd881d019e242c3ec80db02de0b343c182d901a603bc29786fd0f86255c13c818f091a097449a8209016e20ec0d585e706fe14cc34788a2819f0efc06740db8c3e0eec40e80590fda0ef41d887750f521cf40dc81d503a614a429f85410dfa260c04f87c3091a00ec4b389530342069c339867d078e0f24423883307e226a455240cf86c20d7c434809a815b187c42080ad019e187c06d80e701de1f0c08c87d9039e242c3c3835f103a14bc1df80df0a95036e30f83cf0fb204643e182d90592036c503411980b2187c47787ec819f187c02c87ed01da0f3c3ec80cf11de1f0a067c0ed079e0f8c05980130022293416c89830092046408684dd123503363ba87a90c1a182c06640ad8c3e21043ba87a900b21fb4306860b016a051c419847d015a027c066c46908d60a9c152813d004502b605a861f00b203340678a4d0256207421c861f01e611f41b887750f5201643f6873d0c1a182c1c787d908d211ac488845f05d2142c2b3839912261b1c42f8177029e0534056438f85b218c20a3c61f00b218340a38675108e0e3c06682ad81ce0ab21c7c7ed071e2be43e14147828e03b41c783cf01a201840a0814507c60a141c4836109d6002a1f1c1d506be1e0a0a3c0cd019e2934249818500c6051c22643cf85ae225a1c7c0ed055b293416c8a01112e01220b7c2c9058a03bc1af8965077e140a08cc2c901da1bf206fc0ef12ba0a5441d40db922e25a203ac24d0c05016630f80df114e1f0c15683cf07620efc2388475077a0eec20788b5103a1f6401d8059068a059c4b5880f094620cc272861f105200ec246809f0eea1ea439e8621078e0f2406d83f1023202cc05a893501fe05bc1cc807482330fc4306860b0232049c18584ad02560e3c20689130dca217c10183e2894712340ba84e3078e119407f405988ea22d43ec83bb103a00ec24683bd08e2103c166889103aa0c644078529106605d40b0805901650f3e30f88a7055a037c3e1860b09460f3c37e80ed0f0611dc44881d5063211e44078833122a002c0b084f9016620a405a84b508d1245627a8972879f0f3c0b2861f114e128c4a787d9122a13ac00781d5058a152c16785af12ae25744078841107624e62bd893892bf0e5c1ee8394922b187c45383cf02ca037c3e184a31066245400781d50c36257a48ac48b0c3e182c27a8914879f187c45382ad0946037c3e182cd08ee22440ea880f0632) (q (ReplayFast.packedGroup 6 0x21e24dbc2ef136d2b060b589da957b148441c4ab78cce1cba55ac7f512fa20124b7c17d12dd2ac641b857f10852ab60e685488ebf175c3af4aab839e0b7c554c48913212a9e2eb8576954b223c3fc48e591ca0032551c4250852150a125c24f0496151212ac25104aa151254bc7bd0fa6002440b4a95945a19ec24d83d90abe011220fc423083e24ca434c42f012e21a42a24a9384b61772548c2f1039a09d40fa4a8d903a1fb43ec80090f852a2e2aa81cd0a8d10be2a3842f0a852a1e211841f0a85109e2a284270a8d127e33b855b093d147633b855b0a3a127c023472d846606da2d6c06300c216b2354c72d0eca1e6435441a781ce0b840d38a069507181c2fe824f05052a063e087eb0fae002440d4a7f8afe1f9253cc0ef0a0529de31b86350afe27e223fc47b08fe1ed2539c3d907ae10042274a6d905a204c14a882a808311fc02045e5944e1f9a0e3c0e7038d0ebe20383ae834f025c164403f8d2a244c01f81a703cd0a8e0b6850a84c7098c2f2417982f20a8a2afc2f10abd299e24d8ab68a3b0bc428e800692ff18144bf85fe89430bcc2508a6c917b117415246f98016003c00686f8888b111445e4a618186132c2344a5b818611a218fca9b063d17ce33a85f2813f0da404f4935891a24d203bc50100ed29662e984f7011613ec27e80970a96026c129857707c60ffc3c749f793ee2a1a52ac0590c29147633e851c94a3016443845f38c3617ca0e1c6450385027e2ed809e80ef016403b49078cd214521f7c4fb07dd0cfe14d833e8597020c16548dd85a62372382c67d0e0921fe2a7887e8b47016448344738b4611ca386c28b0e19131624984c48ad311242b4452983aa14a24d5c673135508262768208829308d40a4437b8122024c1bd4a4b82da141a35dc6bb102620043ef8a530f690e3e1a6838e883b181c20e844a893f127c520c2f50c5928b633d849f05e618b228ec28103f607f40cb87ab036e0e34119851c945703044b84a278af61f92352c84710621f0440687eb0d4a294a512c3a710390db61f1836c943f0d1c5294179818605e21b3c36506ce1e8a50ac7dd12961eca36bc37506ee08ec0a686d6933b0fdc4ce4a13815e0d1c3914a1187ce08a2506c6330c6e161c18a8808941709ec1c149f992a620e24fac3690cb10806100869e93df194c4a9857f11821a1c40249e78c4218d24f0c0e1006905e605d8022829f053c0bc49d78fc6122c3d749d59062122c3e041c588ca14c208cc1c50231068651081a110bd27461248602939b059c50549ab8b460cdc321470b801e1c2a34bc697135510561a2834d06aa202c20a87fa91a70c3c1ba474b85161f8a20ac1ed05ae234a208c41508221dea1d1c74b0c1e0e8a48fc46f08ce030c48f49cb8b26299a4d5c03d079526a617781850719268e048809306f11e5e0058796933b0fec2984199844a06624cdc1ab109d25ae1d980388e8f25ac16344d389a6134448942cb80fe1d1c04082cf0595263e18d828b0609245e48b88449303132440945cf8b9e180a3d1c00b0f45245623e891492eb263c52849738a360e224b6c7e511f2201a4b4c95b0df5259612a82510a95246e1f8891b107d257e21485dc92b313243fa491b9072206c48d883092a71324415494591fe152a494c57b123716c449649178ff60d3c40549158902204a32ac5d10cce1952488c4250852152a461c83f0b62211a45ac79f0ff1229e19289a0914715fc403489b83aa0b1244bc5870605212e41f84c910591e0e31086368e7f18dc31989810afa228440446bb869a2002165c08d0a060b2a184c0f70fcd00de01a803711350906057894102ed08161848307048208120d7c6bb035d1cde235813b08cd1cd614887fa8e4305fc389470d86360c222c6c58d0ae11bf61a387fc8a1f0a2c28740b182c202c237ac5cd04f204fa26ec1d509b91b96417847f0f7d1b4e1aa87fc8d4b0d344064657869a201a32ac2790c05194e31b8909130108de129824d046d18e60b1850286df021c1b7415f82c6057c059807e8c430c6c18a87dc80eb096c03a436f81120dba239c27f08e5187e02c840d10890f1e42283c70fa9183637a87ec8bcf1fa414583068a830164000453b8e421c32297c28b0e6912b649d850308ed128e41d881d108e0f0c42044738ce6180a092c83b12322102058c0b1024910f64cc8634881f120440a43f193320fc2206c0590c461fea1f8c8390af620fa1f1c25b04a615c21e3c33f0fd104fe33e8602824b04fc09243998516230a1c7c8090fce20b452987bc86d7148429a43298c66132440242bd8c460af2104c4ef09d605de006895880b301643108176824706c409141a1853218520bbc1770c3e1ffc27d8736831f0e6c3fe41778c4201640bb87f90c3e1ffc2ed84f70fe606840e6818f0fe208243fa82f78872121c25a85048343187c31080590ffe05dc3fc81a10fde1cfc3fe858700b2188430f87ff09ee1fcc10487f503421fbc39f89970ff907be12885768343188402c81a10c3e1ffc2ed86590c4201640bb83710412187c3ff86250d0a07bc3fb86390bb615c412885450a960eec2b041ef8c3e188402c87ff02ee1fe43e382090fea07bc27b87f304721d4438c860b0c1215ec4bb853303520d2c47e89da8413188402c861f09da1ffa0f7c61f0c4201643ff84ed0c42016430f87ff03de) (ReplayFast.packedGroup 6 0x11dc07681650dbe1b1c008861b03ae2594041895d0ae1075e01281d71221020e1f8861f1386020c23085728ddf11e42f689568dbf153c36a46c788f217b423b80ad0d8e011436f840713251b7e0098165075a186c1e985a5083625743ad4233846606d236acaa3085d1b1e008861b0b4a11e42f6847702ca25742a1854b0aae073418c8772815f174c05780288bdb0eec056c0ad0f7e120c40c44d387fe1e3c26945738c66211a0f4c5d50bae00920adc57302b60e1413a81e90a8a109c2ee415b82b60dbc4344573871a0e1c0f488890a8915b62d8883c8103154414081f480ff01fc04040838c3e270c09240818106020401244d38ada150a13ec4d3106609f42bc8597108e2c04319441987fa15ba13ec5c10aa209f42fe84d30ade1b8420b427d8aa2170420c85970ae2220413e806501e909f62a884190b2e17042b8856f11022a1c2b984d300ce09f430086e1137115ce03080f48833211c2698681083215e441985c1041e265c41485ed1066265c414844b89f2009220cc5510502140c26985c10c02150c20c86e10895140e2e080650b3218041fe850289a721142698059097a154433e888103721a643ff45038a0615ca269c5c10aa2134c2a246298b32111c2fe44d3897a134c140827d0b8218a42cb8aea8c53097c3ff880f13ba211a269c5510b82267c3028441041e009426985c10aee18a44f444d38aa217042ff859b09a518a6274878e8a0703d444044cf934a152a25ec1cf0aa22202256c1ab0512252a232c2f314d1108625f8824877317342e58024859716bc11e42a18cea07b41c342478b96108448888b110d909061dc89ce831719a4397417789f613f41dd8aad0049053e1698a0681f3172437040af81ea15da04dc04301ce216c0ae818a811b00b401780f90ea100e632382470c9500de2a6855501ed00ce17788a4802f200c4f187cc801f0e9c3da400d93be29ca005c00f006605dc005800d007200dc00b84f70f26023401484bf12d100960198177001a002c00784f70f2600e404680290df6009426784bf121100960128797001a003c0058039011a00cc0bb80290df600dc00b86b7015d00de01981770b92026a019c033095a1e8c012879700b2003c006800b006e0d140e1835514ae0b2c3a14037895a1c6c3d14033895a1e8c02c887912c5009601b8177001a003c00584f70f2600cc25f8727004a02be30d8a56804b2c1401b817709ee1e4c228802508d60e9c58186f8804b00dc0bb84f70f2600cc260800f001a002c36a86df097a090401280af095a1e8c281828b0c7a1a7436385a3097e1c9c25a870b0cba12cc0608465029e0ddc18682a10c8615e429c4503806e05dc27b879308a212b43d181d900b2003c006800b0e86221c1458628806700dc0bb84f70f2611441208025015e0764582800f001a002c01985030e461d0c443828b061e23dc23486ef016a0b7456e810c8e4700dc0bb84f70f26114425687a300b20a44314c6290c29090601283450a0602341668a12806f009425687a30c8a01641204025804a05dc01b872310f2215a01bc4ad0f4600940bb800f001a002c44e803690f316bc04d4025811a13dc3c980250e1612b43d18059001a003c0058039005218a443c801712fe1c9c30d8a57160f0a2c438497f897225a243cc28110f2199c2a885c912fd009625687a300b2003c006800b041200943234b03811a1e1a314c00d001e002c01c808d0052148437d44ad895a18a4581488b8ab6222a55cc49b0ab22ae2582c479095b00342564b03801a003c0058039011a151a580c4c9108d2bfe3dc8989104d1c7e38f82910ff92be623a8165085d2bde24a83bb0aa6255e55186b5885e059423b425984b2151a0cec8a90dc203944ab415f857e0d1443d830f0516067c18282a503fe02d40ce815e8abf19ec24d855e87f31e4427b87a8853b114457e863308ce087c09c83f912261a4435a8af7018a0a7456a861495ef02945744ad792b21ff2555c39115ad282e290880682c721440b18466938b27643fe49ad938a211a4b5c8270afe208246fcacd08d61ee61d3881a8ec71fcc1a788028d3325d4447424b8496237a200c5890d310f5e2a088448363137c41384b51061058e23f881309061ee2091c28914a104662aa8aaa81bb125c021876301ba26dc0be804305de044c064811912d6037423b41198362046400640dd892e0bbc021855715ee03744ef850281bb155c17780430246125c06e816302fa01fc4d683b501960f641eb840111ae282c0334af7839a09d40fd485d89be18da070c0a50272217205bc0e1016d29c606f862d0c2e161442382df0cf619dc175c80f10aa210216fc6170b0a29c442340df85be0bc440782eb0fda1ffc14482f501bd2bce30b884695e324043ed47678b361d9c2ff48878a06023444346fb801e002c00686fa917f22fc15a49f58ba227d2575c0f50ae12b9e450880a95370e5c2374a11890a11f43dc417982f2119a2f6c3e710da28442f684d381ea151218fca9b09a60c7a0cdc19b03ad2b8602c86da92d3003c4b44adb8486206a56cc1c9084d2b4e1d3846a95a30e9c40c4a9d905e2a744214acf905620142bf88c095970a543ef488794ae221c3cb4969801600344b4475f8aaa1d7a3c1c4c90f052b2629089f0955b155c5564ac790561f8c35b87ce958b23cc40b48798b92))))) (q (q (q (ReplayFast.packedGroup 6 0xda40b3800a86d30d14244862f03aa0da44d68545133218bc18cc71b0a9a2ac20b4c48902d2246c0a984eb09de002a160c933063105a63178169156205ae30c8a4f14fd05a60b4862f02d626b427b896b0972194a0b5c2ab090e01640b488a3091218bc0a98969131600e4266864b12d60d4c25c8a3d0afd05a624489330556266431783cf01a603bc073807f118211fc11e854b02a6153435c81b905820b0c0058ab10076102c02c848d03ca03ec07e825f02d204cc1c583830cfa199c186891b135a18dc0b583fb12af00e42bf43cf891226642bc862f079e0d141b08363083626b438d8ab10a9a19e42fe43cf912229fc15583cf058e0b3435c82d9037223040d58966891318bc4cc85c9135a122455885498b5e26ea244c99907720e0630c8a7f09de293c48d43198a92075418c42ab91f226642a783bb12620aac0778956855718bc2bc89990702036c2a783bb149a0114460847708f2123c24a891b1562132427188a31122141453f842b01820aaa1c0c54f077624c40b383b90a9207541618097132a0c64244843f09f61a041c086008b9f199c2e7496989f213d40124957877211fc03f49298772002c13c85fe91cb0ef41df80ef11ca01fa318c2dd0c61164e23b80e50da915fe2bf85930d51246e2bf882a920b127438948f98afe20521b0c35f06c20092460c57f0f751a5e33e88d7070e0e140c1827f00cd1a561488ae08a73199c2e4841b0bf912262a7843f0bf911be4898401035a14e21f9c48905890e7e02983fb07e60e7c1818696807b0e9c240860f0a6a23cc0d581ad034a288434a891307f60fd423783cb018200f2459c5c111021d9c07a48b186a6192a385c70b116d03c61dd80f0914b14b4572409d889219f412583b9013922260e7890b05ae12223d5c1a50f562aba443c18505b20e2a43cc58b035228e2437c07103960c62190c58b064206b455945078b720d44324415182a2141a14ec29d1599026e16e8497013521a614780bb054d1eae30786130e751b4636881be873f0cbc2998531034a0e7a078c48f01e1038600e80e08f3f188c15a469985661a6200ac0151555105630b841482df0acc0b7472d89021cb2057c5d3015d1e5e27b8a708253121c45940ed8ba615ba03fc0ed00fd031e063807e8193032403f4013802604a23c5c4850edf0304235473f896a292a396c451153d1c8e48280488d77069c3de444d83061132068c0d10fb51a9622888028cc70d141c3432991820ca2304cb011065177630d87e688b711f423442298c1e18cc22d8530815f08a4057444b851218520d3c61715ee069c40b844b14b220d41f8862a889718643f3883f034e13dc41186650cc62024416841d897223e20d3c6190fce069c2258555083a28b441641a7817a1fe442081a70f3e192a225c84106130c240d3c059107a210431187f9089602f617084991092069c3b780bc834f126442483bf02ce069a067c0cf06c21b52225c059107a186402c883d1082112c3f386230ff2046454b40bd817a11d44c6455f82ce21a2225c05915ee20f220ec5010c2e20fc127c84b121906de0b9850a82b71cb40db8065083903463ee834f0fd900460688011039a1e2a008c55500220bd40ad84f9004a139c467824e81a303440ad801105ea1554272824f89ee185c3418a6882b700442aa84f7145a12645388007023203ac3048623138503ae39188b6802300441078555119e112a068c4f907710046008861909ca185c27b89ef0d49004612780110c32155427b85dd02b613d40688a910895034617880110c3215543d581b700c20344075886903120e0a0adc2f10aaa19ec2af80470232056c0fe45dd84ea155427c8aa300490e3e248862c82b71eac0ad424f849e00542aa80bd08fe2a2c3cb8546849f01fc43784e50776185c27b855515b207242a285dd049e16bc30c84a3008e246c0fd82f10e7e0e3c4a982950d750e3e404838f108118263fb87f90fea24a43f8447f877a150a0c7c6090c461fc40c787f8801f11fc50c800f08cd21b64028a190f651e8e3d1882a90b720343e087fd0fd6287c418473f8e7e20fc41c8adb10611ed656587e68dcb12d451186e5052a1ed23d1c7bb1042288c3f24797831a257a3c1c80d0f0620123b9c4db03d91d6e30c87e08e871fcc3e687e1095a1eda397c28b0f8902ce059807e80bf017c142472782ce1962074c28b0fd900d607480348e4712542a9870b877610a435a46fb830a19f41c644dd80e2260c26e46b98afe1f42345c05901ed171e1a083370d71109e0c2849d0a3d096612c854287ab141c5608504864719d432142ab95360f52142c4f1055509361c3838d049a0a12155c4f30049057e2a881cf02be0b342a280ef0771057e15583230b8a0b5c40787ed039e1544213815f10d117160e7855115510c8e0e7855105a212244a742ab8aa2073c1de854682f717142e38024803305ec153801905560a3c1918ac28aeb14940df439f8d160e7c34e44238ae2108c2ba46f98baa26d2377c5710aee0ffc1f5439b8c1e1144411882707362042372c97b102d1b7e27e80248bdb2b9c4214165877a03c627586b481071b1c05685ed08f211dc0b284e509d613b4041802501e21b540a9854f0b5e175c549889b059e1b7c42288f110151b7e24289bb0f851b1e50886e483af161c49f4083815a1bbc2ab84790bda) (q (ReplayFast.packedGroup 6 0xc6c42a830991ee1aea176c55111550bae48684c90f2a0bac3d0832d01821de414d81a70eae1df20d3c555093e28b40d3858713cd0bae18d828b117a0b9e48080590516185418d8708829309e433e81850df60e2c0a48074853b211c25f884500b21ea439e877505390b8623e8a4308ce298456142db813a0f5a149c61b0fd9095642088470b0e18242b941bf837e211c4078609114106fe30d81be8497149442c4209886207be2d981c0837f20cc3f683d701d2203c18788f70f860a9405d880f108a28bc43d847d03b20c3c02c88410f521cf43ba8321034a008c09281ef098e159c48986cd15aa14c42bc820904960b740df424b83b2203c4c881bf8ffe1a640c881be8413059c1b641ef8d36162448f418781ce0b340ea817789de0092085c7cd067e1f8204ec2df013a210433b8af7103a1f64248854d0b0a06ac43988cf02ca148441d85c1110218a427283eb03de082204ec25515e500562a9849b002a11242508a95008a02741da83db11c21c82030c67b000100562ac86770892018400a8065080e2a0a00ac06102ee126c2ac86770c5a0054533810b15720e441d6401580c2126c2ac86770c5a05dc170801511c101860bb849b0ab219dc31684490c2e15a455d810b0a3e10940c3824b12aa00942e084e909c201842d58a82830f01942048a8282ef112433b85590936011455c83db0722061c1d640d585d603540bb82f305b62bdc17882e709b20fd414987430c2e2a0418c8309091212da175c0d502ee0bcc16d82f105ce0fd427687c30ffe1fb425687d882ef0f242d788b70792035430b85af07ea128c33282eb0c59035626c83f50c2e161406a883b101e229c42340d582ee0f2417685850c3216bc2a183bf151e151427b84ed09fa05ac57c8529039a01241e180d502290f0e3a18a6d0dca1e8a176c5af07920bae238854282ef186417584ed0c2e13dc0d882ed0a7216bc1e181770f6a29b41cd800e87870bb430b82eb09ee13b430c853909b20f240228ac707860eec24a800c85d70fd430b82eb0b090bb630b82ed07ea101417587ec880b0bd4176853909b213dc276853f100a10143e4453f85ea0bb429c84d90a7e1fac35b87d68a7f14e426c857d05da0bd405e86210a7e27f445387c48a7f0d1c578453987ea20ec27686190a72185c41c453989ee27244b644d98c32185c41f87e70cd61aea1fac53907ea136229cc5b10c2e20e41fac6450c321834005890087df208c2d888208793185c1f783c907de13dc29c88c30aaa0fd229cc3ef0a721394415453990720fc428089530c650fbe1f788391042075c41a43ef87e2154c1f78abd11e6206a266c6190fd50fbe1f784ed07e2154c4818a6c896f1adc3f144898972256a1f7c55507de0fd62d887d313360fd21f7c5550fb2210435b83ee878710143eb83c30f951016244840509721adc3f0448d900612e4406448992b6101635b87ea87eb18643f343ef8c3218321e4c553052713dc00887d90c2e289430c83c884cb124430c826109921f3c3a587e306361902130c4df04ca0982133c75f12d10996107896884c318bc4258255826e1612100c55711cd06ee4438387045a23fc16241419162163c32341398aae22e2089c2550cc2180206bc58b0a6503560898141157d034606a80d10fd6188457e40d18f5e1f6c3ee87c501ae1f9c06884ed0fc60d1c45740d18b0a03443f440d781aa16143f487db0fba1f1406b80d18fda034438d40d780b21ebc3c087150e9a13b432d87e314b21f944be81bb09c61a5425b84bb08b2080206ac5850fd21f143ed87dd0fc213dc3f683ef0b5e03443d787810e2a1d3414984e50fc6275c45782670fce099437087df007605d413380fd01fe0ddc53d826101aa035c09c8a5c87df1914068886a85d70bac42343cf907e270441c43c9908e1fb444b8840838f071c4374381897e1fca1b4c25b0c710d762ec802486331f1433587ac86131eec33587e485570d8450342398c8a0c220e1c4bf0539061e0318447080a061a0b5c4fb0dbd055e224855c813f11042e740798c461b72005c62f001627144cc8157133218bc03c8ab10a9a002c4e2809f135a188c1aa861914fe15140dc86f2813f18bc03c8ab109da05ac48d407980f218bc04f89ad0c5e13dc4b584bf0ca501e6317800b138a01e44cc81578b9225444d6407982ae18bc00589c500f2246c27988c7135901e603c89990af218bc0e1809f135a13dc333896b0bfa12e40b4c42b0a09055e03c89990af218bc0b481568387266424386e111f105a633385391251027e317800b118e271203cc62f00f205a4012809f09fa26b204fc62f013d05a6275891b0c5e26642a788f9090e102c02c800b138a262c0b484fb135905a62c8835d12ad01e6317807902af26b404fc00b0eee271203cc9990a9e23e4317857909ee19544b5842b09da246c2438078801718bc0058157135a0acc04f83ee82af05a4005815701de0b340e786b90a7e0c641d8848905560e0407782cd037226642bc862f1562016411c88c1029e070c53f4239891a00ec0f288610791055e18c800b02d20efc1d882ab133218bc2948025059a08e406988e501ce15342a888c115621ae4246803b00b224d41e480fd02ae0fd445683ce8633002c0b489990c5e0da429482cd063223921e7c1330afd0da61c0862f0e362ac2005c169077e) (ReplayFast.packedGroup 6 0x1dd401682bc80f702343a680910eb213b43b084f70eba03ac2a7876903e601ea075c4ed01d61d82048c08d0e9a024427b875d08a201b404a876c811b01b43b6805902de023207fc75909020e72075c33d0eca13dc3ae861b0de21dc2063c5570776125c2c94095890224da048c4f70eba12fc03dc61b0ee101b6036874515ee1d64015802d0c321d342418a3a80db01b424c86190e9a01ec544874880f71554520406d8c2e1dc403d87690cf218643aa874d00da1d7404887490127099c00840918c32023e544874c80db01b420e876080f71dc42c3806d12061d82036c6770cda19ec3b487710eaa215430c874c80d719641f1816a809f0bfc325400f80d60bc430b804f0232186404e875f0aaa03ac0078465093219e42c983bd077e0094072817d022a04442af806d031e191a036c5af0a8a07240f580c712de077c1138342801f1554075806b0c321d7c023806d077e009403d84f9001d021e0d3858480f71474043400f89de185c2c281b10736003c0b1406d8aaa185c02781190b0a02743af85470a8606e42ea80250d6a124427c828b00f60c6c036407b85162174036c6d30f3e1ff2035c55500d6150c2ea86b509221264036406b80d61d7c1df802509de01b608c86170c32161442d8261121901ae027875f0aaa0bd40368545039201ac23f893b093213e4072816102ba02cc08a80c703d61154281878e80d701ac49d406d8b821754012806b8c2e126431684ef0d05013e3af816a809b13444f5404b80da1e5403587a5009612fc27287908097013c3d0804b0efa155403687950c321e0403587a5009a03c43bc807b0f19013602787a1145a01343c4406d80d61e9402787a10a0207f4036407b809e1e84515858480db01ac3d2804f0f42012c3be806d0f12132400388fb0f3901b603587a5009e1e8430c8b130f0101ae173804f80da0164027878500d606e403d87a880db01ac025877d039a0634035c18700961e1c3be404f80da1e24035804f0f0101b6025877d05ae26441b187a906c20d1402c804b0efa024c04a81cf00da1e7453a85e9161a16bc2bc84cf0f3101b616b85c480d7012c3be806d011e01ac3c480dd01fe1e32035c08f012602440358378811f1de4036804b0efa023c04888d501f903fe0478095074e0f2a036c06d090a1de2036c04b0efa0b440e3847d0f2901ae1a2814e80d319f41408649068a232c1c2817f061a05ec0058634809f0c3c1bd404b85d6012c108404d864a0dea025c04d009e01a4035806d0096056c30d87a501fe02d416f86a9159a1a1c3c884e50f2903fe17d83030ef20b7c026806d009e01ac025806902b61aa4047809101fe002c13e852103890c0e026806d009e01ac025806902b61aa4181878905ca186c15887a5061a248a181c15b05f60dec4d1830d05620b4c13e8785097e0d3c1fc42df82b60b7c17dc61b0f490b7e026806d009e01ac02580690d52002c4df8461121109f6005863283fb11e43ca826505f5056e13e87a5012602540fe8093011e056c16f42eb833e2912173c6170f410b7e0f281b91101088e2e085970445056e0ad827d8c3608464e9878082b7024c04a87a502b6153c0feca1d0f39056e0ad87a1030f1e3424083a706ad056e2c2854d0aa6185c3ce878d0f4a161c1d3830282ab03bc4ae413f8a9625741644131813a09f2096c17f0a3605ec09f40df88fa20ca055c27b00cd027616f8617013a210424880aa813b18643f6884705be02742aa8855101e19ec24880df013902ae16f809d0cee0c62043c2f10cf20a042ad888b0c3207f40cb815a80e70cfc0d3807305ce2112039c2e7034e01cc480831b0c6e0fec43a821d003e0bac145876d10160d344c78399032604c4489852b02aa069c4f28087034e04dc41e833f0772187c1c882c10a521512043c1a706360a2c4b081a713ca021c43a81a7067e01cc480831b0c6e202c1a6898f073204c429581930eda02ac10881870c3d02ae19f8073010a2612039c2e710ea0c6c31b812d0156263c0c981ab00e5093e0678a08842321d400f8901063618dc1fd821d05d6244c145815594421852039c901063618dc1fd8875043a007c175869f034e04dc41e876d033e0cfc14587d50a560f2412780730c2902ae1c782e7034e0d543fd82d906aa28fa039c8751202087418d863707f60bac00f86a30db21a44361828b12460814055812100e6055410843c98c3e0b5c0e78080871f0b9c1c743c3803e1a4434f852b0d861a3c30a845702410e460d38875035615443ea438f834e0c6c1458960821b0434088849d0091093e18d863712020a2c127838e842308444c7438f8a5618521b6c6690ba60cb219fc31b0c6e13dc0d3842105cf0b9c18d8637051622f2196c65906ca0a12184c4f7067d093e253845903261c320d3c24f034e0c6c1848afd10510c662ad80df81be18b2184c24f0c5e13b4196424f834e13dc04e85550f2e093c27b809d0022155423889e8849f04dc42041a78632069c09b824f0cf20c6409b8309049f18bc127430985160c6c09b830906320c6c317890114ee15e432f4319834e19ec18d828b063204dc1c783098a9a0c2218cc2f105e60db20d3c319063618bc145829b0f060a943ab80c10f92069c3d9436d86360a2c1528757142d0cfe317832d8362243218cc853069a15e44c781ff0632149c00543198516))) (q (ReplayFast.packedGroup 6 0x10b40f740a1800e209402c80a1128220a2050c823014213b440f40a1800e2094187828b0bbe0164039887b054a209c4a08a33105208dc3f9834712fa249431e837514a6076c0c880a101b209b436586bc846f196c4fa816a83cf0524285406b8cb601aa093c98b024d01ae2cb85c300d5059624781648037006c00f81e6838b040c0e241658776153c498816500fe11da115c2ef136507e6167844708820d8434b411988921c4c05ec4730681024e3f280c10f75018605082b6806f15c43308602802b008400e846c801f2bdc0074011906206c44bd400f801e046430c80bd1501003e00784990021003e0fc88470ffa188c00a800f0fad00562c281d9002207e442387fd0c46278c40682f30536018401b862c802313343fe87c1095a1f5c049881b0f8203040fc84830f7221f400a400f8b0a0a240078011157a21c400a4227832e14d20a3c35f028e0d842ea895e80ab0154376419b84a2066a0fccaf703f107ee50d838683f3206c276883108f613dc0d88afe83d702ec06181ea8007000c368407983f208ac0fd4007800e1f3430c87e10c2e1d5c413401580f2207c04e8625044e208c5148677104e005440189ff062a18643f0885306ea15e4005825f046d00563ad8227104601e400a881e844f18643f08137044e209a11bc54d0b8217fa00ac0070f9a00542a68811145a00243db422f8b6e042206ac47b126d01e628080d50fe60274003807881ab001c3e680bd0f6e224c2c240078c2e08bc41381b10aaa001c178867b04ca18b2003c22f036213b4003809d02320352003c22f104e099411781b109da027408c80070fe61ac440140d5801e1fcc3b180d50c461922117c5850c2e209c18d86170c6e209a113c625145108963998700842b07b419142118baa15da0d9c129125605b40d9420781aa15b441b41fd840e019a083c117020d07ae08880dc8097040c06e402b8056012c1e141e58056012c170403d8056012c01e41e38056012c1cf41c38056012c0e141df809611ba0a0c02b009605020e6c04b0801072601583d48033012c015801881c300ac02580e0838f00ac0258ac2835f012c0d74179809600ac0bc41c580960c7a0dac04b0b2900fe025803e836700ac02586e2834300ac0d040418056012c02041a7809600ac48f419780562b520c7c02b0096163a0c6c04b00560cd2011c02b0096008a08dc02b0096046a0c3c02b14bd06060158a2082ff012c2b3417780560cba0b8c02b0096135a0b1c04b0056291a0b0c02b00960caa0adc04b005627ea0a4c02b13b5049e01589f6800700ac001411780561a3a088c02b10bd0426015804b1099041e015804b0d55040e025802b0d4d0406015804b0d2503fe015804b0d4103f6025869080ab012c02a40fb80961a7a075c04b0d390376025891281670eec27b84ed02d61ccc2ed80f912ca06c40598aa70ae20f742bc863314de209a059c1b107e218cc3fe882710720246148808f88a22b82006c00d09da013e00682e50062186c02784e507760df4047400d809e186c075800d06660cc41dd8291061a06c402c8637104e20c4228847d01222b8c3bb85730052174c07a81de801b0eec17280b305620034032861b092e037431280fb08ee040c07e80ff095e153c126867f0ca207440b540fd87560f4c1fe83948167003403280dd036a065c15780eb092e0b9407e80b3115211d4493854a81fb05f407281108167244427f400d81d6125c080800d077602cc0be84ff01fa277a059c3bb092e11dc1dd80eb0202003424b80dd05ca039427f89df0836040c1e882b1022e0b94158822b06de0e0a006c49705ca13ec0b584fd06ca05240c0806704e20e14333844f001a0ecc23a8127016604241d683da81670ac40d980b2801b125c23b8107001905260b5836509f6125c06e82e5070e0e0c3338271089e019c0658111056211d41e8811782e206d2080c04f0202060403381170302019c172816b04e20d941c28651077609c4172849700b203ec23b822501a609740dc8866822f05f4075861b092e0b9402c86250a9e095433f84ff0c960edc1a280fb04560e1207dc0fb0561040630d849705ca189408083b3076e0f3407f8115022e0394065802500ce09c40d98383071a08dc1b285f10cfd0406075861b01ba0b94079810102d60d941c3838302921944138894482030164312810102920d143258829106611f414e4149870e17e41c1410180b2189412a867f0cc6192a075c19d01d503fe06489e1022103f6083847681f7040423b40eb8c36013c27b877704a9024630a86371579023e414884700df075c420404f811e1fcc037861b0ffa024431b845100b213b4255804f0ffd024630d87fd0702023e272806f8fea186c3fe806f15da1fe2037c7f500de240a03dc451096a116a037c9f313b101b61c6822f049900c624e81850e2611240a4802f89d605da016c185120900ae037874900f61dd4017802d00561d6406d808e805701b43b68481005600c41ce408f857a1d42046c3b9125d01be047804b011a1d44015802f03c6067c0f2821500da01bc01686ff01221d54167861b0ee203ac3ae84dd01061d1407d80fd017e02d4158830d11ae18dc1f684c90d22298a075c07b0eea01b43b6805908a212fc542409180f61dd4015802f00da1db4018893d069a1da443585af0dc203fa046c02f00f6) (q (ReplayFast.packedGroup 6 0x1ec23e84b5014a138c25486e7018a0f84359824b022101ae03587ea803f184c07f801f0fce01343f283df03a5007e21880ff0c26184409e87dd01da14cc2f489770bc6065413484130952267400f40ed81fe177c30985790bca03b41ee81d3896a12a200fc4bb003d045e00b8116829f12d404a413d817a04f43f387e301fe03f40f987ea80e3074c1f9405180e2095c0a7403f80a200fa171c61111490b8622888de8027129400940078962001a16fc4f9000d0b462748006858b139c00342b789ca001a157c4d5000d0a861f38006853b13d400341e387d2001a0bcc3e5000d00fe1fb81e28037006c01f402182f20a9200cc0210031004625280108537018c2264297848e270a0f5c247138d007600e81ea838f19d42e341af8042071a00fc01f035d0a1e1af8688850b155c444426d859e1d1a120c5cb0481099e25a897a84cb0594432420193aa064a098c04d026101e620781ee8087010c2ab81cf040201e41438990839700bc0e580e705ba0b22112c9e110c5003e0078224837f003c0df4263801e1cd2130c00f134d097e00785ec8107003c04140ad801e02b212ec00f0d8d096e0078ad084a7003c5584251801e0d9a126c00f122d091e007840c8477003c30f4237801e179a114c00f078d02660078098843b003c17c421b801e1f52102c00f105d07ee007880a83df003c41b41e7801e1fea0edc00f10790716007867e8363003c34041a5801e18720c9c00f108506460078684831f003c40c4183801e1fa20aec00f0f7d05660078560829b07dc1778046829306f41af88910001051e07788c881c3003c54e409b8fd612e43f1404d81c2170c2b8804d04a205aa035c4f7000e188444283090fc5013603584ed009a0d6c0a384f70135051e27b80070022206a070c4f70b3629642f884d30d9e2202026c00f00d6013405e880a809b02f402c84ed09ee2014406848d0d4a092c23e846708a611a40268ae907420c74070413789ee059c142809704a600a455383930ddd04ce060807a8203040437b4129890a119c23480bf038d042e0fd838a810f1f944f187d0801f185c043800e81ff13dc00340a1896a201204ec1590311019604e884480c316d41314017814a0182003c0170fc2186c03280070141028e307852d08d501ce1db8024802f005c003c007104e028c039400781fa001c41280a300ca016408588230ce603fc27f8001050215444d840ff8ce603f4414816702ba04a414080ff071504a607e8007104a028c0328540821703f44148007104a028c02c85df0216177c07e882902520fbc0598148825303f40038825137620a207ec73302d502ce0e786f906c2242a051c0a3104202cc41185c102662adc333824711da1e4a059c0fd0fe604a4032861b0362001c41280fd103e02cc4a48810826703f43f981298eee20a207ec16f1052186c4138065000e03f4363812882430eec1be40f5831e215a05ec66702d6174439540a38ac6186c032882709be09f2050c8271006026e0d888a0802f005c401406589da20a40328803000e251c4124065800e209427688290a920192034c5eb0cfa168415d81ed03060e2412d816708520092032c065104e01a4039c0730fc101960508065104619f405180bd013614642fb8388817b028c03288230cfa028403487e1017a190c2bc8597057620840c1852107120a0456f87cc81470194411867d00d21f8418681ed088e168430182810ea61f3204dc4470cfa1c1410a85fb12e5019603285df000e209404d83ef1375026e04d8827014219d432c882880cb026c41386750bbe0284003882500d21f8402c832d1052042c14580ff0146018c03284db0b3a1e6c32181ff01ea0c3447187f306aa0c1207fc2d7029102ae2018418814719d40f682a1070a060c05540a189da03fc414409b80d204dc3f0406980d204f441440698136208c33e814d000e209402c81330fe607e4051828100d20282051c14d02661fcc04d85010146051c40840a3814603f43db87cd0e4a0e9c09083a308d61cdc19380b903171ba4375819701d623cc10e853480d30b8c034409b83161fcc00388250136231c414418b800e20940a6809b1052016432582cf000e209402c8725068a0d6444d8891014e102c53c413d8cd2062c279835d0659026e0a6809b06da208204dc007104a016439289a1123214844278909027a086c4ce80dd01360e8414b81a0829b186c413414982661fca0a3c645059e123c0b283bb08ee00bc0a3889a8267001c46388248253001c412862f00b21c9440f81b1024d04860038825024203fc1b1882882430b3c16288910372034c4b38935033e02d422e894d056103fe003889d104903f6003882500b2039c0a788bb068a192c41440a3800e209423e80a3103d03662218426814f29240e240a3800e20942408485102200ac3db40a18aa21812034c5af00d1026e2c38007104a016429082290c2900ae46e800c802f0dc405189ff105213b440f80a3068e1fcc1a4834b000e2094145830f054a21ec050837100b21c9400b81a5035a026c0998373029217a40e685890a561ab430a857b040a029c015409b903e0dc400388250e4a04a406c809b1021036633781e68137207c00388250916026c3db40a3861e0ddc14582a5026602841ba863d10f61c94182852f03260534051823b0dae048436180fd01fe) (ReplayFast.packedGroup 6 0x60c144861b0306165c0fd85c10ae207fc446421d8256068e130823b04c621c415b412b8112068c30d85970ce217042b888b30aa207ac09541a392ea08ec15b871b0ffe20ec22882910db506862288ac8811302240d081530346022412680650476192411d85af043a186c11441a3811206840a981a30fde203c0908088834702240d0822b02a7068c0a9422b928e02240d080590ffe25f40dc81c18d1a068e2eb802e82a70eec0a9802e834302240be806503f6081c478417d82fa06844078841107604940e08397085626bc49c85570fb10686420883b101e0f0428085af0b6608743ec8841107614842bd873d00b2049429983a10752068c0d08976843b0eec10e41a188760684374421d955a00ba108c5b1140905f602c817c82b7148c00e4089811201940fd834d02b5072e187828b0219056e04481fb0c36060c187806504b6076c4fe821b056e084405681cb02b508460c184510422072c109c76f02b90846032815b8d62079a044c089144a210440e84810e7a0adc0fb845115a61cdc30d87ed01d2077c05d819714a102264a3880100b21c6c4ba864706b201644048a49068a0e9c240871d0b6e040c15b81f708a202240ad81df10f21f744a787c883ef11441d486c8839f073c0ac40ab83ba02aa0ecc2b50c2a22fc2ba81d902b107d602c8963047e234c2ee4135902e016411f8245026a18443098095102e1cc44398ac5133a084c0da4101820216fa0cac1950e35074e1a4876a836f016436d882a823f06dc402404385ba010a001c11f000506de1a68832832b0d34420414b883e0842009c013029505f64a08a370c8d024e049846a808b0eec24785cd0a9e112423f8aad03a20f64112804482e718ac0c7416d832601ec41841678bea17c41c2403382fa059c019416b83c615ba08ec17d023905a633a81450ee6109c22181ec82af16e411740998baa0262055c0ab0add051633a89a90c8609ec1a040ab82f2019a045c0ab0115050e33a82af0c8502a614082bb0ce602a2097c185092603d42cf812e80af19d40ee8057045609d401740f5830a169433a80f50b52100c045412f868219d4045829b0806019a08ec0e5092e26da07ac27b046a26a2054c33904550266150856e811719d41a0851e800b001404540898982119a02fc89b00bd01d616681d5005d017e53c82c6800b0014129405d804a0ee40a94005815215e404b86710c860c3402f800504620cec11681830ea6086c04c81570aa207d40fb82dd008d00162bc80a9012e19c404f86430112017c186805d088e019c0028143028a060c145807501ea0436320821a81eb060c07a899106d208f207ac28b023901d60c1828b0892063c03a80f50592043408ec2dd11ee0572086c04915f6087207ac1830132073c15f810d019b00240ae4075859a0b1c0e7821d0092145c087405d8af2025c338805f00ea180c30383b90a7a059c02e4075812e01d413b802e80eb15e404b809f0ce2017c54182830bde01d40ea80cd02a5022604484410b96180c2fe822d0aa20a0a054c0970a22144c2bc802f09de094c1a082730772180a04fc09700be15e4129867d005e0d7c13c809f0a2a190a04fc1ed088e1bd202fc2530152025c045826303ce07bc15b805f013d030e05e823a80bf0d141aa805f00c9027e2c18581113e15e4061830b060a04bc08e830d01ba027c07a8064813f19f4321834104fe027c12889068187030c05e80648187159442b40a983f605a40c1830f03ce098c0f7816b01fe08ec2c0858301520a940c140a983060c3c1a3889f0186037435f8925015208da0b5c09702d2060c22881e704c2112c276823a82d3186c129414d84b210bc077826c81030a040a68080827b08ec126864881d7294c318815c8033132c061801908d90346102825d08f606740c7409783de094c045809701a203ac05840ed85be0a7401240eb81d6019409e85af0a4215e40768137020e086c0d586e104b614d209ec0eb00ca03b4326806481db0d340fd834501da086c504889302b904de10281fb14a6278c0ae86310435035652680d5031d03ae03285830b0215e411d81e706aa186c362818303ce0d5444f81eb0c9e16bc2dd85bd020e086c0d582a901d6042451a830a820f19cc17640ed85ae0a043398345082a0e2c03187a7058e03bc0c440d1851602c630d8182800f02c4003404b82e605b4025409784a6022c32d820501a211ec27d818f0b921964393809706b50346129808b0b92196c10285790cb203fc25a865b02d605a403a408b83de15ec0ed406b8cb6226200fc01f09da1f8a030c5d30cba13c409b808a803f01843ef806b027a060c2ab801f00b20eec0b787db01a222a404dc0d301ca0ae449388cc80d701843ef801f0306016407f833d146221c2030c0610af203fc04d87e50306121c09e87dd0e2a265c3f58a0f00d61f9c32d8707113101ae2438439036e03b2030c1070306121c09e85010a0a10ac03580610fce196c44c807502d5041e25a80fe80c301840c140ed836616cc496409b809a060c3f3806185ee03fa00fc50101da1f9c07f801f0136189a00fc01f0ba601843ef8a59067a0eec2ab802902de066c174406184ce03fa00fc0ed003e04f43ee80ff0fca1f9c513818300c2184429981950e2a246414c847d07421cfc08340ed8c2604f40c187dd00b21c5407f804d0fca)))) (q (q (ReplayFast.packedGroup 6 0x155c521801f0fb100e6021846a803b006c00b861b00b2007415680b302a605640678039076203dc3d787c501c61f7a01cc2c102aa01d200ec2b70c36016446c801d08a207dc01c80a5008203dc3bb804b00461fc2025c3a715a6010e0ef80bb032d010628786148073186c010c7770fb5007615b84510ff2005c30d87e70512016400e85a3056a034c0dc81c1102e0e9c23580b501821ef40c284930e46043a00ec3550ff1006e01c80410036186c010801700861f94025801d1029012e1d38ad3012602d4262404380b216c4586856b06022b8200dc61b0042006a020c2970073210441d861b0fda049435b8a250fb2008e24785570e15008622882b6803f1fb439e805901d2117c30a819701b9006e3f3801b1069007600b82850d15006e1458ae0803308843214017802e186c020801b040a007412e847b031e0674102825d003e076c23d818f01fe11440fd889f02de031c0f3821b051206ac532801914060a9c43480dd08c6089a00ec0170082006c30d801f003a196c03585c90e4e03fc102826710fe063a00ec0ff040a12d422881fb014a288c1338a4308ce05740c7801d0086072a00ec02300fa079a00dc01702de186c02080170072006c025801f0512245412e847900b20eec04d8476803703fc228804d003e03fc05280b100b201dc40280a10fde288c03d826710da290c233828903ee2abc40083a10042007408880c7042e006c3e440778162016455780770c2a0a243fa87f9096a0c840f240778c2201640fb8aef155e148c00e80a3054d00e602080770096010412e89150072061a03bc01701fe186c020801f08a2016405280770c2a282c22880590c2a149429181b703ee2bbc00e807a80ef02c4144803f0fed0106276801680730164468892480070a440e9874f00060c1a00bc039002e01dc0fd80410c36060c1878086811327cc0c74087851612f40864077802e00e40208059010e12f4261404b88fa1fd2020c1eb0072005c043813100ed00e601c8017010e034401c808703f60104305861b0096060c0328205069a03ac000404b8c160194126864a808300e40f78017010e025c032804b048e186c0c1804102ba0304477846b0436036c12d404b8072098430d89f1030501060ce8172807f00fc1bf852100b21eac04440398072186c3f68087101e20cc23e86e7002e012c23e86e70e7a184c01e881d033a1f0c0ba894b00821b040b0404b9076148402c8aaf0c2a0a4414787ff02be012c3ec40898302185414781af08d60a7c1b540538a42160c02940778c360b6a025c37f035606bc1b5403983d6251c4038087100a016432380390b76012a029c1a90a6500fe48e80be804f18c400040178c36005c0c18017010e06fc0fd834d002e07ec04381bf0d62079c00b8087026d005e04381bf1376009c01f8087002e20240df85b70b72012e30d87dd0e3a016457a8077051628bc3d5863102e206b450a4027802e1fbc0438777037d005e02c8087037e258c01f8017010e06fc080861b0b7216dc23e80270b1616242f082a302ae236402540278b7216dc2d7847d0e1e1b9c38d83530206022409e805303661f7c06d868d004e1f12080c017010e06fc01f847d0d621c6430d80890fb502c644a87148097012c0bf850c802f016404381bf12c600fc02c80b10ac6021c0df85af002e04d440b8411116204041a881f4826b1a340ea8a4d0f7a261c076411f835a007200bc03f08fa16bc39880b100b2158c31788b50ff2047c0dc854b0d1a0ec440b877b002e10cc10c86e70369047e45a8aa4802f16bc39883c1026a005a01fc087037e00fc08f886a807f16bc043882d100a050409c8851122a204c01f85e1078a0ec42a581cf0a8504e6346813903721f3c13581e10356186c3f1403f89020e9c34d88f30e2e186c30786110a4a148c09d87e315de1e2c00e80bb007d0506043882d037e16e42d788050e5201643fa834f028206e42a5868d0762204c3bd85e1002d05060438ab4802f01641e0871711e6005c307861102ee1b340ec413d8dce03742638436816305040ed81ef010e08140df82070486063c0fd813d069a29340ae8a530161061e23e88048283021c0a08087037e061c02c805b1162141c08486af042206520a0c1bf0282061e02c871d100a28dc4038809041215ac57a8a490c920c041018109030e2b820cac657045a186c3f24141832a06fa095c90f0fc9022619080590a0e22c402d87ab021205c40c38a60810f084c043808902560594056861b0c62060c0a0821a8427021c044812b056e11441118165031e05041d3821b0c62084a111c087016105064f181fa810f050411584810112021c30d812b0ce212f4111854f0fbe20044f187ca845b0a2c1878aa110f508ae044812b010e186c2b186710bbe18bc25e82230a9e251c38e87dd0f92200451781ab08be002451c88db10d200fc0da421d923a0dfc51781ff83020372043c0870283203c095808902be1f644f18292818b06ac228852115c20a34147837f0a6a02940d740bf86fe0372052c4510982296a043c12b01120adc30d8087100e1f74290828b14a1021e0b285df0a0202fc2288059010e14844f880a4817f0d34165886a80ab02fc02a40a588a201643f28a310f8a1f7c48e81410c2a0e9c2408ad30d661ba439b80a5064e0312095c0890256093410e81e70c36) (q (ReplayFast.packedGroup 6 0x1a600081c480c300040d8405580021ff2029c0010325012e000880c808700040c8403f80021f0201ec001107d00ee00088308073000442340378002206a016c0010b49009e00087d680470004011402580020164011c90f107100862bc800b0b8215c42b780210a9e105c4e88036804315c43b385ff04920a0a00ec5510af2002c2e08740803311242a78112802f1124284401380b2070a007c00103490026140855111d1000630d801701fa000402c81830012076c00e821b001e008400c400f800208ec02c800f02ba0ab400b400f800201640c1801d11de086a004c61b002e0004061800900b2003c102860b01aa12d401c8a088013000402c815d000201640c1801d0436003c1028a23001200cc0c7400f800201640c180170186007410d81650092063c50080cc8003186c00780130002008c03080268047003c00981830026076c00e821b00331adc0f7400f802e000433a801d001e165c00c87c50e5e00b4000802308a2005c2cb86750c86085418683ed0f5627c44bc82a50a46047a00cc00f002e00042cb8675004a0064016c773068209fc096838907c600ba00cc017051606ac2cb8675003100962f98016801f003c130802500020b441dc81ef000a1b840b94025960e060a007c01d001e1f4438887c50a421eac10e89f0801f003c0008017004a1f943d58a2f0356117c4bc8869061a06bc54c8142804b1484012828b03561cea007c01d001e00b43e8803f0f8900b6000800f00760acc28780910fca00f423c802d00f100f60d584510f5627c40fb845f02b60a9a016c017030a19d401684490a9e04641a0806914f900ee01d87e5095a1eea01dc2b30a1e26f2007c001003a005c0078185007a00ec3e3403d8002005c0078185003a00f401d87f6807b003c000803d0342005c0c287db05b212040e3802d0fbd00f60628017030a00743ed803b85b2071c0168a6a801f007400787d10a4211443978a54801f003c3f288930f75003e00781a10f5d003e2ef80010a0209940074025802e17cc000400f815a014c46c80c50fbe114448e83a70076250c02a846a8003186c012800f000100960098025000300740004039853a0d82019c2410a9e0eec16f842e804f00741144023802e165c157814313560b4419c817b0155003e0078016803b007401180170502030c2a880db0079008e30d8022804b02f400b4023803a154400b82810ce6008c1dd844503da27341dc8605155a10fc0124023804e00e400b801d0ce6008c054810700660ee201fc5210245008e48a80170502154401e80230082114401f80430fc6053c3ef404382461fd409987b08073005c00e82810aa200f401180fd00ca096c04f826103ce0d5401c4041841e03b201fc521102a0e9c049403d85ae18c402388e68073154444781b90a6e067c0404027803a083c0174023802e19cc2e0859705d9007630d8027003a00e400b8023030a04bc249814509de07b419b81e9011500e600980270046060c15b825b08a20574056876e803b004c0f781db003a036c01c401d8026009c00e81a280730a540c74027802e03f400981db00ca008410381ef040a090c0c78183002608140638557077605745118042804300840098183004e00e4009821b002e00f45268159049d00f600988ef02b900e60098228804f004c010823b0451008600b80b30026060c00981e7051208ec10281db113e0084063818f04b611ec3d58027145e183c0c081cd0a61009e30a89ed14c200e2010c0130476081444f815d04ba0304511806b031e096c3d588eb12e211ac51781ad098e07fa009c013003b03f400b40138c3600743f68841002e00f401080131076049435b8a25004e1f62009c01d002600f402082da807b004c02c80010026007401080df10821fb43ff828910661cf4517803f007a29544f6804a807f031c40e4021803a004c16d8021003a1f0c3f688f5007e01ae2ab83bb00870b7c36a403f8e7a289440e803d0f15008600e87c30fda004c5118832803f0d8402f401d8c36008411c8021008620d43f38013105a007c06d801c8043186c010402b85560664211814b0465009e0738027023a06f40394027892e2122010c021003e004c02c80268043004c015802104ba01d402c8af500b6292446c8a2f00d600fc3dd407580b204aa010c25d0e5220ac01087e280d70a2c51780c111ee0c5c0b1405785fa2c32021c01f008302cc00b402b803e004c02c80170166000200fc01f0eee1fe200fc61b003d0086517803e803f004c46c801f00b21ddc3ed8a2f14922bd402d87ab02e20c5c0d68978803f1ddc3fa401d88fa1cc402c8817007e1eac1bf891d074e132c0d3401b83c62482009c01d0036005c24287c3090220740c284790cea007c010802f00261dcc1a0863f04e20f8c1c44013802e00bc04281850cea03640f68215056e077403683bb115207a40e8810500260892010c01d003611e424287c30902207400f87d9002e00ac3f688410d6e20ea00fc01702d2015c07a401d803a005c33a801f0042061416c84eb06c206ea010c01b003a007c0418059090a03dc3d7401f802e0a1c017401d80b2007430d80f70041007600d848509021ddc3d880c70fe1006e00e80170036186c00f82ad0166054c546401f803a0adc30d87ed014a07dc3ff828908a2210439e80590c2a00e451282e301e2) (ReplayFast.packedGroup 5 0x2cc00a836d016224fc13380b4802b00340eb802d1081004e006877f001a02f400380150026114425f801b012a207200dc00f097e114401888c7010624dc3f84015801e170400682cf002619f40fc826f0dea15bc2b8820b028e107c2c64013800e245449f84bf0c6e087c22880150152004a006c02100360032016c8c70ff1006e15b800f0042001c02c80ff00820ebc00d802f02b2024c01682cf10ee0b1c038807e805f03fc059802e8083008402c8040805b01640164041809e03fc017c2b7005b024c01788c50c66161c3fc4021805a010415b80ff00c20084194402d800e00b402185790c6603fc15b808b118e01f2021c00f0082170407f856f0ae205ac0bc81990336152c1d880450106010c463881d0fb2289444187c2808b003c46b82e50562032406581fc80871fc43e380e30f6100be462807c805b003c07f8059059e013c2bc859905aa18cc46b8063011621dc0b388cf00bd001e003802f005a03fc27680ac805f00b4003802f14b213b4021402d808a00bc1dd806f005901160178007008a05f4022802d000e02b2022c02d005e001c0a980ba805b00bc003800d856e2834194858700ed001e003816f01fe0eec006808d01fe174c014802b927e066c2d3400d81fe155c19e808c800f01143bf8045005e00b40078007001a0262003c02f008a025c2bc8059050a18cc2598635061a001c0078285059e0adc049806910ee01b404e8890800f003c167802b05560ac41508006808b011402b808d897e09f202bc059005e011415b809304fa10f403b895300ae2702022c08d008a00bc1dd806f80de0df40514045808a023404cc2b7001e020c017853b00b2024c1dd837d12b21fd43fc8151147a029a046c00f008a020c29d804f005e01640a98093127e029405a404f801e0b3c04c801e808b003c526804e8033170400c8570805f0234022802e811b03e404689f313dd023605f89f304fa022c3bb8958806b003c2a782cf00e227a4120808d076a00d413640bf801e153c16780710776036c00788cf029902ee50684b9105a07c440240b58b0e20b2058c81703e6204a056c00b0c6612e456740ab801e061417284930229018e00782cf00c61a5c162836081471c640c687f88063003c07982e500621ddc3f88719014502a6242805908a212fc566824b017204a2052c4b9024d028e2408012800300040b640a18002038204fc0010df9026e0008200802300040084097800216b2049c00104a9024600083ce8117000430440878002097a042c00105c1020600087b880fb000456b407b80022af203cc00113f101de000884a80eb000438f407380021ce2035c0011071))) (q (q (ReplayFast.packedGroup 4 0x11441dd8055052203fc0398615049601ec29185d30d1a02bc0cd83dd0ae2025c1ff8067041a046a006c0ff0aae0cf4047806a8013001c000816f00b203fc026807b086a0152000c0070072004c02c8007007200540038039001200f40008025004202cc0ac4001800e00e400d800d000e002401e803900b2114401180db004e0164524805b15ea00040844023807a01ac03d8091161a0c0430a400188a201cc0a98a4d0076000404d803f096a23f405c81c902ee06a406b400d800e00e4006801b82420152006c0070012016401c8015007a016401c8023009e025c00782cf01b60eec15b800d149a0b7c09f8069058606240ea810a8013001c01c8059001200564a0804a8013001c01c8015006e006c0088009118e0152004c037010212042288737010a099c39682ad010200dc2ef8073007e011c05c8009004e062c193401b856e00dc2408081007201640098037001a039c077803f008e0024013888307620a7402e4015800e00e405f80138eee0152006c14901d9001e006827d097e001c006827d056e002c4c0862b00f100360068013000e016425f88a113961c7440080a90902070a009c0070026003400d8159004200542e9802b0a89005600980070036056400a8021801e0b3c03880cf1122017c03f85d508fd006e0038013001a) (ReplayFast.packedGroup 3 0xa006c001000a00d40c780030022099c1024003856e000400180a103f5000e00080ff000608ec0f388c500c9000e00680030002004c102803304b61c0c0f7863b009d005605580d30579004e000805280230034001400f8106003a006c2cf001d002e169800e801315e400c800a800f003c50380511309000e275801e8003001c0008009001a004c01b816f00aa0a4407f80590022012c03a809f08a205bc02a803d00b2012c0dc829101fe01cc30a824b00f6148c001802906260c441d883a501f6045c569401181fe016443880ff00f60db40084013890200da006c007001200040b780550522003407f800700b2)) (q (ReplayFast.packedGroup 2 0x2433e801704b6000c25f800b002600040028009003a17042bc867d002e01240268065000e079c055801501ca06e437c858d016d00260008005000608141338088800f004c001893f0026000400681fb000a05bc25e80a10012096c0038013000612fc005c00f1311001e0058006801b004c0068011927e) (ReplayFast.packedGroup 1 0x30026161c49f8003002600042c382b712060812001c0030002076a001c0010026001400184bf010d001600980110002004c00285c10af2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468324 : (runProg 6 (evenMask 217) (s2468324,get4 s2468324 0) p2468324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h29 h42 h50 h52 h61 h64 h107 h111 h115 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u114 := (R u50 Z2541 50)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2468324 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4090,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u29 Z1013 29),(R u70 Z1944 70),Z2908⟩,⟨(R u71 Z309 71),Z1207,(R u42 Z2237 42),Z3313⟩,⟨Z554,(R u29 Z1439 29),Z2435,Z3896⟩,⟨Z777,Z1622,(R u50 Z2759 50),Z3983⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4135,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1079 u150 150),(R u111 (R u71 Z1999 71) 111),(R u57 Z3003 57)⟩,⟨(R u1 Z370 1),Z1286,Z2269,Z3376⟩,⟨(R Z602 u5 5),Z1492,(R u57 (R u50 Z2493 50) 57),Z3915⟩,⟨Z847,(R u50 (R u42 Z1701 42) 50),Z2793,Z4009⟩⟩,⟨⟨⟨Z164,Z4164,Z164,Z164⟩,(R u7 Z1124 7),Z2045,Z3204⟩,⟨(R u42 Z437 42),Z1356,(R u42 Z2336 42),Z3443⟩,⟨(R u70 Z670 70),(R Z1531 u93 93),(R u115 Z2639 115),Z3940⟩,⟨(R Z923 u51 51),Z1799,(R u115 Z2833 115),Z4030⟩⟩,⟨⟨(R u70 Z277 70),Z1168,(R u42 Z2128 42),Z3295⟩,⟨(R u107 Z504 107),Z1411,(R Z2380 u106 106),Z3598⟩,⟨(R u111 (R u71 Z727 71) 111),Z1566,(R Z2699 u114 114),Z3963⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z1869,Z2862,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4098,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1043,(R u70 Z1951 70),(R u57 Z2920 57)⟩,⟨(R u71 Z313 71),(R u57 Z1220 57),Z2241,Z3318⟩,⟨Z564,(R (R (R u29 Z1453 29) u61 61) u157 157),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3901⟩,⟨Z787,Z1637,(R u50 Z2765 50),Z3989⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4139,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),(R u111 (R u71 Z2004 71) 111),(R u122 Z3092 122)⟩,⟨(R u1 Z379 1),(R (R Z1294 u58 58) u154 154),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3384⟩,⟨(R (R Z632 u69 69) u93 93),Z1497,(R u50 Z2547 50),Z3923⟩,⟨(R u50 Z858 50),(R u50 (R u42 Z1710 42) 50),(R Z2802 u114 114),Z4013⟩⟩,⟨⟨Z190,(R u71 Z1139 71),Z2054,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨Z450,(R (R Z1372 u89 89) u123 123),(R u42 Z2341 42),Z3472⟩,⟨(R u70 Z679 70),(R u29 Z1536 29),(R (R u115 Z2645 115) u123 123),Z3945⟩,⟨(R u115 Z928 115),(R (R Z1824 u52 52) u164 164),(R u115 Z2837 115),Z4035⟩⟩,⟨⟨(R u7 Z285 7),Z1178,(R (R (R u42 Z2140 42) u58 58) u170 170),Z3300⟩,⟨Z512,Z1415,(R u111 Z2412 111),Z3689⟩,⟨Z739,Z1578,(R (R Z2721 u61 61) u181 181),Z3971⟩,⟨Z978,Z1895,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),(R u7 Z1968 7),(R u57 Z2927 57)⟩,⟨(R u7 (R u6 Z317 6) 7),(R u57 (R u29 Z1229 29) 57),(R u107 Z2255 107),Z3325⟩,⟨Z576,(R u29 Z1483 29),(R u111 Z2463 111),Z3905⟩,⟨(R u1 Z795 1),(R u65 Z1670 65),(R u50 Z2770 50),Z3997⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4145,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1100 70),Z2019,Z3178⟩,⟨(R u65 Z399 65),(R Z1316 u89 89),(R (R Z2327 u105 105) u125 125),Z3390⟩,⟨(R u6 Z642 6),Z1518,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3931⟩,⟨Z873,Z1746,Z2808,Z4017⟩⟩,⟨⟨(R u6 Z260 6),(R u71 Z1148 71),(R u57 (R u42 Z2070 42) 57),(R u111 Z3245 111)⟩,⟨(R Z473 u106 106),Z1403,(R u42 Z2346 42),Z3505⟩,⟨(R u7 Z694 7),Z1543,(R u115 Z2680 115),Z3949⟩,⟨(R u115 Z937 115),Z1846,Z2841,Z4043⟩⟩,⟨⟨(R u7 Z294 7),Z1191,(R u111 (R u107 Z2201 107) 111),Z3304⟩,⟨Z521,Z1419,(R u111 Z2416 111),Z3817⟩,⟨Z752,Z1587,(R (R Z2748 u113 113) u125 125),Z3975⟩,⟨Z995,(R u6 Z1918 6),Z2896,Z4065⟩⟩⟩,⟨⟨⟨⟨Z35,Z4110,Z35,Z35⟩,(R u6 Z1073 6),(R u71 Z1991 71),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u71 (R u70 Z343 70) 71),(R u57 (R u29 Z1235 29) 57),(R u107 Z2259 107),Z3353⟩,⟨Z580,(R u29 Z1487 29),(R u111 Z2470 111),Z3909⟩,⟨(R u65 Z824 65),(R u42 Z1695 42),Z2782,Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4160,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1110,Z2028,(R u122 Z3195 122)⟩,⟨(R u42 Z425 42),(R (R Z1346 u28 28) u155 155),Z2332,Z3424⟩,⟨(R u6 Z650 6),Z1523,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3935⟩,⟨Z898,(R u115 Z1778 115),Z2815,Z4024⟩⟩,⟨⟨(R u70 Z272 70),(R u71 Z1155 71),(R u57 Z2083 57),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z496 u43 43),Z1407,Z2365,Z3524⟩,⟨(R u71 Z717 71),(R u29 Z1550 29),Z2690,Z3955⟩,⟨Z951,Z1850,(R u115 Z2849 115),Z4047⟩⟩,⟨⟨(R u71 Z301 71),Z1198,Z2223,Z3308⟩,⟨(R (R Z550 u28 28) u140 140),Z1427,(R u111 (R u107 Z2421 107) 111),Z3854⟩,⟨Z761,(R (R (R Z1612 u28 28) u64 64) u160 160),Z2753,Z3979⟩,⟨Z1001,(R u6 Z1924 6),Z2903,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4093,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u29 Z1022 29),(R u70 Z1947 70),Z2909⟩,⟨(R u71 Z310 71),Z1210,(R u42 Z2238 42),Z3314⟩,⟨Z555,(R u29 Z1440 29),Z2450,Z3897⟩,⟨Z781,Z1634,(R u50 Z2760 50),Z3984⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4136,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),(R u71 Z2000 71),(R u57 Z3012 57)⟩,⟨(R u1 Z373 1),(R (R (R Z1291 u28 28) u58 58) u154 154),(R Z2275 u106 106),Z3378⟩,⟨Z619,Z1493,(R u57 (R u50 Z2496 50) 57),Z3916⟩,⟨(R u50 Z849 50),(R u42 Z1704 42),Z2794,Z4010⟩⟩,⟨⟨⟨Z187,Z4165,Z187,Z187⟩,(R u7 Z1127 7),Z2048,(R Z3208 u125 125)⟩,⟨(R u42 Z440 42),Z1365,Z2337,Z3446⟩,⟨(R u70 Z673 70),(R Z1532 u93 93),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3941⟩,⟨(R Z924 u51 51),Z1812,Z2834,Z4031⟩⟩,⟨⟨(R u70 Z278 70),Z1172,(R u42 Z2132 42),Z3296⟩,⟨Z506,Z1412,(R Z2381 u106 106),Z3613⟩,⟨(R u71 Z729 71),Z1567,Z2700,Z3964⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R Z1875 u5 5),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4099,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1051 u69 69) u93 93),Z1958,(R u57 Z2921 57)⟩,⟨(R u71 (R Z314 u69 69) 71),(R u57 (R u29 Z1223 29) 57),Z2242,Z3319⟩,⟨Z570,(R (R (R u29 Z1454 29) u61 61) u157 157),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3902⟩,⟨Z789,Z1638,(R u50 Z2766 50),Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4142,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1095 70),Z2011,(R u122 Z3093 122)⟩,⟨(R u1 Z386 1),(R (R (R Z1295 u28 28) u58 58) u154 154),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3385⟩,⟨Z633,Z1499,(R u50 Z2548 50),Z3924⟩,⟨(R u50 Z860 50),Z1720,(R Z2804 u114 114),Z4014⟩⟩,⟨⟨(R u6 Z255 6),(R u71 Z1142 71),Z2059,(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191)⟩,⟨Z459,(R Z1373 u123 123),(R u42 Z2342 42),Z3491⟩,⟨Z682,(R u29 Z1537 29),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3946⟩,⟨Z929,(R (R Z1825 u52 52) u164 164),(R u115 Z2838 115),Z4036⟩⟩,⟨⟨(R u7 Z286 7),Z1181,(R (R (R u42 Z2141 42) u58 58) u170 170),Z3301⟩,⟨(R u107 Z513 107),Z1416,(R u111 (R u107 Z2413 107) 111),Z3690⟩,⟨Z746,Z1579,(R (R Z2722 u61 61) u181 181),Z3972⟩,⟨Z983,(R Z1900 u69 69),Z2889,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4105,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1067 6),(R u7 Z1974 7),(R u57 Z2928 57)⟩,⟨(R u7 (R u6 Z318 6) 7),(R u57 Z1231 57),(R u107 Z2256 107),Z3328⟩,⟨Z577,(R u29 Z1484 29),(R u111 Z2464 111),Z3906⟩,⟨(R u1 Z798 1),(R u65 Z1679 65),(R u50 Z2771 50),Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4146,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1102 70),Z2022,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z417 u89 89) u105 105),Z1322,Z2329,Z3412⟩,⟨(R u6 Z644 6),Z1519,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3932⟩,⟨Z876,(R u107 Z1774 107),Z2809,Z4019⟩⟩,⟨⟨(R u6 Z263 6),(R u71 Z1150 71),(R u57 (R u42 Z2072 42) 57),Z3246⟩,⟨Z474,Z1404,(R u42 Z2348 42),Z3517⟩,⟨(R u7 Z697 7),Z1544,(R u115 Z2681 115),Z3950⟩,⟨(R u115 Z939 115),Z1847,(R u115 Z2843 115),Z4044⟩⟩,⟨⟨(R u7 Z295 7),Z1193,(R u107 Z2205 107),Z3305⟩,⟨Z527,Z1420,(R u111 Z2418 111),Z3823⟩,⟨Z755,Z1595,(R Z2750 u125 125),Z3976⟩,⟨Z998,(R u6 Z1920 6),Z2897,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4111,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1074 6),(R u111 (R u71 Z1993 71) 111),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1269,Z2266,Z3372⟩,⟨(R u29 Z590 29),(R u29 Z1488 29),Z2476,Z3910⟩,⟨(R u65 Z830 65),(R u50 Z1696 50),Z2783,Z4006⟩⟩,⟨⟨⟨Z161,Z4161,Z161,Z161⟩,(R u7 Z1113 7),Z2033,(R u122 Z3197 122)⟩,⟨(R u42 Z431 42),(R (R Z1347 u28 28) u155 155),Z2333,Z3425⟩,⟨(R u6 Z651 6),Z1525,(R u115 Z2626 115),Z3936⟩,⟨Z900,(R u115 (R u107 Z1780 107) 115),Z2820,Z4027⟩⟩,⟨⟨(R u70 Z273 70),(R u71 Z1156 71),(R u42 Z2122 42),Z3292⟩,⟨(R Z500 u43 43),Z1408,Z2369,Z3546⟩,⟨(R u71 Z720 71),Z1552,Z2691,Z3956⟩,⟨Z952,Z1851,(R u115 Z2850 115),Z4048⟩⟩,⟨⟨(R u71 Z302 71),Z1200,(R u42 Z2234 42),Z3309⟩,⟨(R (R Z551 u28 28) u140 140),(R u29 Z1429 29),(R u111 (R u107 Z2425 107) 111),Z3866⟩,⟨Z763,(R (R (R Z1613 u28 28) u64 64) u160 160),(R u50 Z2754 50),Z3980⟩,⟨Z1002,(R u6 Z1925 6),Z2904,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4094,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1027 u5 5),(R u70 Z1949 70),Z2910⟩,⟨(R u71 Z311 71),Z1212,(R u42 Z2239 42),Z3316⟩,⟨Z556,(R (R (R u29 Z1450 29) u61 61) u157 157),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3898⟩,⟨Z784,Z1635,Z2761,Z3985⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4137,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),(R u111 (R u71 Z2002 71) 111),Z3052⟩,⟨(R u1 Z376 1),(R (R (R Z1292 u28 28) u58 58) u154 154),Z2276,Z3380⟩,⟨(R (R Z627 u69 69) u93 93),Z1494,(R u57 (R u50 Z2497 50) 57),Z3921⟩,⟨(R u50 Z854 50),(R u50 Z1705 50),(R Z2800 u114 114),Z4011⟩⟩,⟨⟨⟨Z188,Z4166,Z188,Z188⟩,(R u7 Z1129 7),Z2049,Z3211⟩,⟨Z442,(R (R Z1370 u89 89) u123 123),Z2339,Z3469⟩,⟨(R u70 Z676 70),Z1534,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3943⟩,⟨Z925,(R (R Z1820 u52 52) u164 164),Z2835,Z4032⟩⟩,⟨⟨(R u70 Z279 70),Z1174,(R u42 Z2135 42),Z3297⟩,⟨(R u107 Z507 107),Z1413,(R u111 (R u107 Z2409 107) 111),Z3661⟩,⟨(R u111 (R u71 Z730 71) 111),Z1569,Z2704,Z3969⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z1886,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,(R u7 Z1962 7),(R u57 Z2922 57)⟩,⟨Z315,(R u57 Z1225 57),Z2243,Z3320⟩,⟨Z574,Z1481,(R (R Z2461 u64 64) u176 176),Z3903⟩,⟨Z790,Z1639,Z2767,Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4143,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1097 70),Z2014,(R Z3103 u123 123)⟩,⟨(R Z391 u137 137),(R u122 Z1310 122),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3386⟩,⟨(R u6 Z635 6),Z1500,(R u50 Z2551 50),Z3929⟩,⟨(R u50 Z863 50),(R (R Z1744 u106 106) u114 114),(R Z2805 u114 114),Z4015⟩⟩,⟨⟨(R u6 Z256 6),(R u71 Z1144 71),Z2060,(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191)⟩,⟨(R Z471 u106 106),(R (R Z1374 u89 89) u123 123),Z2343,Z3500⟩,⟨(R u7 Z688 7),(R u29 Z1538 29),(R u115 Z2678 115),Z3947⟩,⟨(R u115 Z931 115),Z1835,(R u115 Z2839 115),Z4039⟩⟩,⟨⟨(R u7 Z287 7),Z1186,(R (R (R u42 Z2142 42) u58 58) u170 170),Z3302⟩,⟨(R u107 Z516 107),Z1417,(R u111 (R u107 Z2414 107) 111),Z3696⟩,⟨Z749,(R Z1584 u93 93),Z2729,Z3973⟩,⟨Z984,Z1905,Z2890,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4108,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),(R u7 Z1977 7),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨(R u7 (R u6 Z319 6) 7),(R u57 Z1232 57),(R u107 Z2257 107),Z3351⟩,⟨Z578,(R u29 Z1485 29),(R u111 Z2465 111),Z3907⟩,⟨(R u1 Z800 1),(R (R Z1687 u105 105) u113 113),Z2777,Z3999⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1103 70),Z2023,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z421,(R (R Z1344 u28 28) u155 155),(R u42 Z2330 42),Z3417⟩,⟨(R u6 Z647 6),Z1520,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3933⟩,⟨(R Z894 u114 114),(R u115 Z1775 115),Z2810,Z4020⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u71 Z1152 71),(R u57 (R u42 Z2074 42) 57),(R u111 Z3247 111)⟩,⟨Z477,Z1405,Z2358,Z3519⟩,⟨(R u7 Z700 7),(R u29 Z1547 29),(R u115 Z2682 115),Z3953⟩,⟨(R u115 Z942 115),Z1848,(R u115 Z2844 115),Z4045⟩⟩,⟨⟨(R u7 Z296 7),Z1194,(R u111 (R u107 Z2214 107) 111),Z3306⟩,⟨Z534,Z1421,(R u111 (R u107 Z2419 107) 111),Z3824⟩,⟨Z758,(R (R (R Z1609 u28 28) u64 64) u160 160),(R (R Z2751 u113 113) u125 125),Z3977⟩,⟨Z999,(R u6 Z1921 6),Z2898,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4112,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1076 6),(R u71 Z1994 71),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1275,Z2267,Z3373⟩,⟨(R u29 Z596 29),(R u29 Z1490 29),Z2479,Z3913⟩,⟨(R (R Z840 u89 89) u113 113),(R u42 Z1698 42),Z2787,Z4007⟩⟩,⟨⟨⟨Z162,Z4162,Z162,Z162⟩,(R u7 Z1116 7),Z2035,Z3198⟩,⟨Z433,(R Z1348 u155 155),(R u42 Z2334 42),Z3427⟩,⟨(R u6 Z653 6),Z1526,(R u115 Z2627 115),Z3937⟩,⟨Z903,(R u115 (R u107 Z1786 107) 115),Z2821,Z4028⟩⟩,⟨⟨(R u70 Z274 70),Z1158,(R u42 Z2124 42),Z3293⟩,⟨Z501,Z1409,Z2371,Z3547⟩,⟨(R u111 (R u71 Z721 71) 111),Z1553,Z2692,Z3961⟩,⟨Z957,Z1852,Z2856,Z4050⟩⟩,⟨⟨(R u71 Z303 71),Z1202,(R u42 Z2235 42),Z3310⟩,⟨(R (R Z552 u28 28) u140 140),(R u29 Z1430 29),(R u111 (R u107 Z2427 107) 111),Z3868⟩,⟨Z771,Z1614,Z2755,Z3981⟩,⟨Z1003,(R u70 Z1935 70),Z2906,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4097,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1037,(R u70 Z1950 70),Z2911⟩,⟨(R u71 Z312 71),Z1213,Z2240,Z3317⟩,⟨Z558,(R (R (R u29 Z1451 29) u61 61) u157 157),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3900⟩,⟨Z786,Z1636,(R u50 Z2764 50),Z3986⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4138,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),(R u71 Z2003 71),(R u122 Z3091 122)⟩,⟨(R u1 Z377 1),(R (R (R Z1293 u28 28) u58 58) u154 154),Z2283,Z3382⟩,⟨(R (R Z630 u69 69) u93 93),Z1496,(R u57 Z2505 57),Z3922⟩,⟨Z856,(R u50 (R u42 Z1707 42) 50),(R Z2801 u114 114),Z4012⟩⟩,⟨⟨⟨Z189,Z4167,Z189,Z189⟩,(R u7 Z1130 7),Z2051,(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191)⟩,⟨Z448,(R (R Z1371 u89 89) u123 123),(R u42 Z2340 42),Z3470⟩,⟨(R u70 Z677 70),(R u29 Z1535 29),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3944⟩,⟨Z926,(R (R Z1823 u52 52) u164 164),Z2836,Z4033⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1176,(R (R (R u42 Z2138 42) u58 58) u170 170),Z3299⟩,⟨(R u107 Z510 107),Z1414,(R u111 Z2410 111),Z3666⟩,⟨(R u111 (R u71 Z732 71) 111),Z1570,Z2712,Z3970⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z1892,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4101,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1060 6),(R u7 Z1965 7),(R u57 Z2926 57)⟩,⟨(R u7 (R u6 Z316 6) 7),(R u57 Z1226 57),(R u107 Z2254 107),Z3321⟩,⟨Z575,(R u29 Z1482 29),(R u111 Z2462 111),Z3904⟩,⟨Z792,(R u1 Z1647 1),Z2768,Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4144,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1099 70),Z2016,Z3158⟩,⟨(R u65 Z396 65),(R u122 Z1315 122),(R u111 Z2304 111),Z3388⟩,⟨(R u6 Z641 6),Z1507,(R u50 Z2560 50),Z3930⟩,⟨Z866,(R (R Z1745 u106 106) u114 114),Z2806,Z4016⟩⟩,⟨⟨(R u6 Z257 6),(R u71 Z1146 71),Z2061,(R (R (R Z3237 u47 47) u61 61) u191 191)⟩,⟨(R Z472 u106 106),Z1402,Z2345,Z3501⟩,⟨(R u7 Z691 7),Z1541,(R u115 Z2679 115),Z3948⟩,⟨(R u115 Z933 115),Z1839,Z2840,Z4040⟩⟩,⟨⟨(R u7 Z292 7),Z1187,(R (R (R u42 Z2143 42) u58 58) u170 170),Z3303⟩,⟨(R u107 Z519 107),Z1418,(R u111 (R u107 Z2415 107) 111),Z3756⟩,⟨Z751,(R Z1586 u93 93),(R (R Z2747 u113 113) u125 125),Z3974⟩,⟨Z992,(R u6 Z1912 6),Z2892,Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4109,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1071 6),(R u71 Z1988 71),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u71 (R u70 Z342 70) 71),(R u57 (R u29 Z1234 29) 57),(R u107 Z2258 107),Z3352⟩,⟨Z579,(R u29 Z1486 29),(R u111 Z2466 111),Z3908⟩,⟨(R u65 Z821 65),Z1693,Z2781,Z4000⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4159,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1105,Z2025,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z424,(R (R Z1345 u28 28) u155 155),Z2331,Z3422⟩,⟨(R u6 Z648 6),Z1522,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3934⟩,⟨(R Z896 u114 114),(R u107 Z1777 107),Z2814,Z4023⟩⟩,⟨⟨(R u70 Z271 70),(R u71 Z1153 71),(R u57 Z2081 57),(R u111 Z3257 111)⟩,⟨Z480,Z1406,Z2363,Z3522⟩,⟨(R u7 Z703 7),(R u29 Z1549 29),(R u115 Z2683 115),Z3954⟩,⟨Z945,Z1849,(R u115 Z2845 115),Z4046⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1196,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3307⟩,⟨Z538,Z1423,(R u111 (R u107 Z2420 107) 111),Z3825⟩,⟨Z760,(R (R (R Z1610 u28 28) u64 64) u160 160),(R (R Z2752 u113 113) u125 125),Z3978⟩,⟨Z1000,(R u6 Z1923 6),Z2901,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4132,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),(R u71 Z1997 71),(R u57 Z3000 57)⟩,⟨Z368,Z1277,Z2268,Z3375⟩,⟨(R u29 Z599 29),(R u29 Z1491 29),Z2487,Z3914⟩,⟨Z845,(R u50 Z1699 50),Z2788,Z4008⟩⟩,⟨⟨⟨Z163,Z4163,Z163,Z163⟩,(R u7 Z1120 7),Z2043,(R u122 Z3201 122)⟩,⟨(R u42 Z434 42),Z1353,(R u42 Z2335 42),Z3441⟩,⟨(R u70 Z664 70),(R Z1528 u93 93),(R u115 Z2630 115),Z3938⟩,⟨(R Z921 u51 51),(R u115 (R u107 Z1789 107) 115),(R Z2829 u51 51),Z4029⟩⟩,⟨⟨(R u70 Z275 70),Z1163,(R u42 Z2126 42),Z3294⟩,⟨Z503,Z1410,(R Z2377 u106 106),Z3548⟩,⟨(R u71 Z726 71),Z1565,Z2693,Z3962⟩,⟨Z963,Z1866,Z2859,Z4051⟩⟩,⟨⟨(R u71 Z308 71),Z1204,(R u42 Z2236 42),Z3311⟩,⟨(R (R Z553 u28 28) u140 140),(R u29 Z1431 29),(R u111 Z2432 111),Z3895⟩,⟨Z775,Z1620,(R u50 Z2758 50),Z3982⟩,⟨Z1004,(R u70 Z1941 70),Z2907,Z4076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468324 ok2468324)
