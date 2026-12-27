import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3162371) (lf 155655) (lf 155655)) (node (lf 101716168335525) (lf 126458467762266) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 140202833862815)) (node (node (lf 663569) (lf 14362386518) (lf 663569) (lf 663569)) (lf 132503030849709) (lf 129206509461699) (lf 7449927719)) (node (node (lf 101715631349909) (lf 14228267092) (lf 101715631349909) (lf 101715631349909)) (lf 101717107974313) (lf 51133264076821) (lf 139104127590605)) (node (node (lf 87045020344130017658339344) (lf 105565330604086) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244511) (lf 122610379350219) (lf 2089175))) (node (node (node (lf 1122437) (lf 3227925) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 128658296356966) (lf 102816082665643) (lf 102816082665643)) (lf 8412634141899923931268) (lf 53332690051105)) (node (node (lf 46732801187861) (lf 10201653272) (lf 46732801187861) (lf 46732801187861)) (lf 31339638579221) (lf 14832771277) (lf 843817)) (node (node (lf 102814874558611) (lf 17046683665) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559979) (lf 52232775721043) (lf 69826438324271)) (node (node (lf 8265006124671490523280) (lf 119859250413626) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691372703) (lf 68725987057749) (lf 8255266875))) (node (node (node (lf 237585) (lf 3350935) (lf 237585) (lf 237585)) (lf 11879686315) (lf 7896134315035445444742) (lf 141302345474265)) (node (node (lf 47830836387863) (lf 14362402902) (lf 47830836387863) (lf 47830836387863)) (lf 34638441930775) (lf 16040730831) (lf 131407411765419)) (node (node (lf 6241361941) (lf 138548666662936) (lf 6241361941) (lf 6241361941)) (lf 68723570860061) (lf 48934106603593) (lf 140203773485263)) (node (node (lf 125905692565667) (lf 131954281152576) (lf 125905692565667) (lf 125905692565667)) (lf 9371806279240076607646) (lf 123709890928845) (lf 1153060608667254972))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (lf 7449600047) (lf 114912455598217) (lf 106993846205060452603936802)) (node (node (lf 7896026202252887867526) (lf 17046757502) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3825655861) (lf 132506252353743) (lf 68726792429613)) (node (node (lf 4228112407) (lf 139649252048936) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 103971162662587912732344344) (lf 132507191877809)) (node (node (lf 100617059377319) (lf 125358553464916) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744817) (lf 69825498701855) (lf 1153061708313116862)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 101716705222821) (lf 139652607492186) (lf 101716705222821) (lf 101716705222821)) (lf 97926681079912863791333380) (lf 140202699612367)) (node (node (lf 1712273) (lf 15301640197) (lf 1712273) (lf 1712273)) (lf 106114751766697) (lf 1053955576194228418) (lf 16040911015)) (node (node (lf 119309428072601) (lf 15033171985) (lf 119309428072601) (lf 119309428072601)) (lf 101717107875993) (lf 414377900465750036) (lf 8855504637150434525356)) (node (node (lf 106113677910173) (lf 119858981978166) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956063) (lf 999920078253801626) (lf 1761463))) (node (node (node (lf 73735) (lf 3277079) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 131957099724906) (lf 129205167038635) (lf 129205167038635)) (lf 56630687899719) (lf 436900846807679008)) (node (node (lf 117108257235091) (lf 12080701492) (lf 117108257235091) (lf 117108257235091)) (lf 270246767524986900) (lf 15906611405) (lf 827465)) (node (node (lf 120407194820755) (lf 100065759117336) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637226) (lf 396364601467912214) (lf 132507192090855)) (node (node (lf 11476967587) (lf 128655343566906) (lf 11476967587) (lf 11476967587)) (lf 105015911309487) (lf 68725718556749) (lf 68727664902204))) (node (node (node (lf 630813) (lf 3211601) (lf 630813) (lf 630813)) (lf 11879686309) (lf 1646665) (lf 141302345441489)) (node (node (lf 84023517438318590189256710) (lf 15033491552) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 279253966913847318) (lf 14966972615) (lf 129758144315562)) (node (node (lf 14832345243) (lf 102265856147496) (lf 14832345243) (lf 14832345243)) (lf 68723839311901) (lf 6510288983) (lf 8855513644349823500462)) (node (node (lf 125906229469349) (lf 117661166649416) (lf 125906229469349) (lf 125906229469349)) (lf 35738222010401) (lf 139103322218653) (lf 69827176546366))) (node (node (node (lf 1433745) (lf 11274616837) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 936859236700815496) (lf 7315693637)) (node (node (lf 31338296188951) (lf 11275477032) (lf 31338296188951) (lf 31338296188951)) (lf 3825655849) (lf 132506252353737) (lf 132507057873101)) (node (node (lf 10805829783) (lf 109963242962996) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 123709622509769) (lf 1153054011731837136)) (node (node (lf 127005338427555) (lf 138552693194836) (lf 127005338427555) (lf 127005338427555)) (lf 106115557105825) (lf 69825364451359) (lf 141304358904033)))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 1597575) (lf 1597575)) (node (lf 828759099802173604) (lf 131956428636256) (lf 828759099802173604) (lf 828759099802173604)) (lf 117111747289283) (lf 9371954918371161194702)) (node (node (lf 10134659219) (lf 15704342533) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 7315529805) (lf 7584145509)) (node (node (lf 7969822186296669536392) (lf 15435874321) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288604825) (lf 121510330671253) (lf 1957999)) (node (node (lf 123708011454623) (lf 128655075131446) (lf 123708011454623) (lf 123708011454623)) (lf 69823216672815) (lf 122060489179290) (lf 8523849851))) (node (node (node (lf 1122439) (lf 3326241) (lf 1122439) (lf 1122439)) (node (lf 129205167022243) (lf 139654083887216) (lf 129205167022243) (lf 129205167022243)) (lf 118210990497987) (lf 141302345490653)) (node (node (lf 99516339658901) (lf 12483354682) (lf 99516339658901) (lf 99516339658901)) (lf 103916265447573) (lf 6376005711) (lf 925737)) (node (node (lf 981871590655615122) (lf 116558433779736) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466155389082) (lf 14967054551) (lf 140203907735783)) (node (node (lf 29139809902627) (lf 109964048269376) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866527) (lf 123709890977997) (lf 141304224653533))) (node (node (node (lf 1679505) (lf 3277149) (lf 1679505) (lf 1679505)) (lf 15906218149) (lf 3246987285079943315464) (lf 8302034753247350751392)) (node (node (lf 100615985504407) (lf 15436144742) (lf 100615985504407) (lf 100615985504407)) (lf 12416639143) (lf 1712209) (lf 68727060930667)) (node (node (lf 12684861589) (lf 117659019165736) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 53332287332425) (lf 1974385)) (node (node (lf 8412526040113556504708) (lf 126457259802696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 292766964886405152) (lf 9298167940976811278492) (lf 17249067231))) (node (node (node (lf 1695879) (lf 12214255621) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 1663051) (lf 15839568068)) (node (node (lf 3246879176145877778440) (lf 12215001142) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 4362543157) (lf 5839167571) (lf 130307900350637)) (node (node (lf 12819095707) (lf 123157382692916) (lf 12819095707) (lf 12819095707)) (lf 7084401006900703232156) (lf 123709622493337) (lf 1153054011731607728)) (node (node (lf 8486322021408760414342) (lf 125358687682646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7121298999747529801888) (lf 123710025195735) (lf 141304224686273)))) (node (node (node (node (lf 873787397950718084) (lf 3244303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828759099802157192) (lf 128658162139236) (lf 828759099802157192) (lf 828759099802157192)) (lf 125907840344261) (lf 9371954918370892693662)) (node (node (lf 1220629) (lf 17046683653) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 13758980293) (lf 925799)) (node (node (lf 50031738740763) (lf 16107044881) (lf 50031738740763) (lf 50031738740763)) (lf 864792845495894168) (lf 118761551593620) (lf 69826572574799)) (node (node (lf 123708011454617) (lf 105565599039546) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405487) (lf 68725718605909) (lf 8523833451))) (node (node (node (lf 110512261243017) (lf 3178801) (lf 110512261243017) (lf 110512261243017)) (lf 1053944578930204834) (lf 127008023060679) (lf 141302345490641)) (node (node (lf 6641530511650192507012) (lf 13422878792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101167217803412) (lf 7449862223) (lf 4501501009324950700106)) (node (node (lf 2214830101) (lf 125354526933016) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 14430036119) (lf 140203907735727)) (node (node (lf 95119098552483) (lf 123158187999296) (lf 95119098552483) (lf 95119098552483)) (lf 9371810785588751548590) (lf 139103053766869) (lf 140754468831452))) (node (node (node (lf 1679517) (lf 3342701) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 119311039013063) (lf 9445746396616225063072)) (node (node (lf 118208171532435) (lf 16107233392) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552431766) (lf 123709085573325) (lf 68727060930661)) (node (node (lf 1302559) (lf 126455112319016) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 5973385241) (lf 132507192107217)) (node (node (lf 88859811084653856798556166) (lf 139651399532616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691389105) (lf 53332690034775) (lf 17114718431))) (node (node (node (lf 927837191354318982) (lf 13422862408) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 120410282221763) (lf 129757741613220)) (node (node (lf 101715631349911) (lf 12886089792) (lf 101715631349911) (lf 101715631349911)) (lf 4362543145) (lf 6107586627) (lf 132507057823949)) (node (node (lf 14966841503) (lf 131953475846196) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 1008925627905638552) (lf 1007667)) (node (node (lf 26940786663461) (lf 138552827412566) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933327044768) (lf 123710025162959) (lf 1157564759124345024))))) (node (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 92919941079177) (lf 128657491050586) (lf 92919941079177) (lf 92919941079177)) (lf 13624729795) (lf 122610245099727)) (node (node (lf 1187977) (lf 14630821978) (lf 1187977) (lf 1187977)) (lf 106114751783081) (lf 129207314800843) (lf 6912794663)) (node (node (lf 119307817394325) (lf 14362001425) (lf 119307817394325) (lf 119307817394325)) (lf 101717107974297) (lf 414379549934633028) (lf 139104127590573)) (node (node (lf 87046200935750735069642768) (lf 109963377180726) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823350956091) (lf 122610379350171) (lf 2089143))) (node (node (node (lf 1220741) (lf 3277077) (lf 1220741) (lf 1220741)) (node (lf 129204361732267) (lf 131956831289446) (lf 129204361732267) (lf 129204361732267)) (lf 8412670172895966150788) (lf 436900847076180048)) (node (node (lf 83418980732527781374738436) (lf 11274616839) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 29140480991253) (lf 15906513101) (lf 6912811049)) (node (node (lf 120407060603027) (lf 17046839422) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559963) (lf 52232775720983) (lf 69826438291535)) (node (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (lf 140200686117047) (lf 53332555767837) (lf 8255135803))) (node (node (node (lf 368657) (lf 3195205) (lf 368657) (lf 368657)) (lf 11611234469) (lf 8486430125394151096454) (lf 141302345474257)) (node (node (lf 47832447000599) (lf 14630469639) (lf 47832447000599) (lf 47832447000599)) (lf 279253966913945638) (lf 13893198023) (lf 130857723322570)) (node (node (lf 10805813403) (lf 139648178307096) (lf 10805813403) (lf 10805813403)) (lf 35738221977645) (lf 5973401685) (lf 140203773485231)) (node (node (lf 125906229436579) (lf 138551351017536) (lf 125906229436579) (lf 125906229436579)) (lf 1581121) (lf 139103322218709) (lf 2089087))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (lf 11879702699) (lf 119310502109321) (lf 1876069)) (node (node (lf 7896026205551489900678) (lf 10200743953) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953558569) (lf 123709085556937) (lf 110016382146554406048989228)) (node (node (lf 6375596055) (lf 100067638165556) (lf 6375596055) (lf 6375596055)) (lf 106115557138605) (lf 123709622509781) (lf 141303419347153)) (node (node (lf 127005338443943) (lf 126458065109076) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744801) (lf 69825364451415) (lf 141304359002353)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 125359358771296) (lf 97318121808009) (lf 97318121808009)) (lf 112713432342723) (lf 140202699612319)) (node (node (lf 1543675923) (lf 15301910628) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 1053962173398221003) (lf 131407143297191)) (node (node (lf 6789122479188201341064) (lf 15033573472) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703145) (lf 121510599237829) (lf 9298240007368015970476)) (node (node (lf 123705863954589) (lf 123157516910646) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705591) (lf 122060556427418) (lf 139653413519542))) (node (node (node (lf 188423) (lf 3293463) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 138554169589866) (lf 102816082649251) (lf 102816082649251)) (lf 56630687948871) (lf 436899747296051232)) (node (node (lf 99516339626131) (lf 12214255623) (lf 99516339626131) (lf 99516339626131)) (lf 252230719546621972) (lf 8707854109071898132676) (lf 827433)) (node (node (lf 120409073901723) (lf 102264782405656) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637210) (lf 423386749323493398) (lf 140203907735787)) (node (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (lf 105015911309471) (lf 68725718556701) (lf 68727664771132))) (node (node (node (lf 9887797121271134814212) (lf 3342673) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12685025453) (lf 4899528773) (lf 141302345441441)) (node (node (lf 87421443301523) (lf 15301640199) (lf 87421443301523) (lf 87421443301523)) (lf 279253416822489110) (lf 16040714439) (lf 130857655943338)) (node (node (lf 10805813397) (lf 105564391079976) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 53332287348761) (lf 9372026984762365821102)) (node (node (lf 125906229502117) (lf 119860189937736) (lf 125906229502117) (lf 125906229502117)) (lf 292768064666533936) (lf 139103053717709) (lf 69827176415294))) (node (node (node (lf 1695889) (lf 11275378728) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 972888033719779464) (lf 7315693605)) (node (node (lf 48930482233367) (lf 12080021521) (lf 48930482233367) (lf 48930482233367)) (lf 3825655833) (lf 8265082710607389065360) (lf 132507057873069)) (node (node (lf 12819112095) (lf 116560312827956) (lf 12819112095) (lf 12819112095)) (lf 139101174472861) (lf 123709622509721) (lf 1153054011731837104)) (node (node (lf 127005875298467) (lf 139652204838996) (lf 127005875298467) (lf 127005875298467)) (lf 141300197728433) (lf 69825364418639) (lf 141304358904001)))) (node (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (node (lf 792726454291169416) (lf 138553498501216) (lf 792726454291169416) (lf 792726454291169416)) (lf 125907840311491) (lf 8265145767599913156766)) (node (node (lf 10403094675) (lf 15704563818) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 6241755205) (lf 843877)) (node (node (lf 7969822190145161576584) (lf 15436226662) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864792845495992488) (lf 120960776315076) (lf 62129856929895)) (node (node (lf 106113677893785) (lf 131953610063926) (lf 106113677893785) (lf 106113677893785)) (lf 69823216672799) (lf 1810525) (lf 8389615723))) (node (node (node (lf 1237127) (lf 3178789) (lf 1237127) (lf 1237127)) (node (lf 837765199746654370) (lf 139654889193596) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007083520195) (lf 123710025179345)) (node (node (lf 117108525703317) (lf 12885426183) (lf 117108525703317) (lf 117108525703317)) (lf 103915996881045) (lf 7449747535) (lf 7583899689)) (node (node (lf 981886983952629915) (lf 117657945423896) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 14564384919) (lf 132507192058063)) (node (node (lf 29140078370853) (lf 116561118134336) (lf 29140078370853) (lf 29140078370853)) (lf 140200551833775) (lf 139103322218715) (lf 141304224653501))) (node (node (node (lf 1286277) (lf 3318163) (lf 1286277) (lf 1286277)) (lf 15906349229) (lf 114912455614661) (lf 9445746397716005191840)) (node (node (lf 118208171548823) (lf 15704342535) (lf 118208171548823) (lf 118208171548823)) (lf 12416639127) (lf 62128917192777) (lf 68726792478821)) (node (node (lf 14832345237) (lf 119858042454056) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 6510288981) (lf 7584211053)) (node (node (lf 1368103) (lf 128656283091016) (lf 1368103) (lf 1368103)) (lf 106115691421881) (lf 9298154428528259072156) (lf 17249067199))) (node (node (node (lf 1433759) (lf 12214902838) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 113813212455107) (lf 15839568036)) (node (node (lf 88520954929301) (lf 12482723857) (lf 88520954929301) (lf 88520954929301)) (lf 31339638497305) (lf 6107603027) (lf 139104127639757)) (node (node (lf 14966579355) (lf 125356405981236) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401697964) (lf 119311307448473) (lf 1153054011597390000)) (node (node (lf 8486322024707362447494) (lf 126458199326806) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9445602264933595545776) (lf 123710025195727) (lf 141304224555201)))) (node (node (node (node (lf 172037) (lf 3260687) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 131956697071716) (lf 1400875) (lf 1400875)) (lf 125908377215173) (lf 9371950412022486253726)) (node (node (lf 46732801122323) (lf 17046741118) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 14832738507) (lf 7584145481)) (node (node (lf 87421711769747) (lf 16107315312) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 120960574849172) (lf 69826572574767)) (node (node (lf 7084274890716363292816) (lf 109963645616186) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405471) (lf 68725718605901) (lf 8523833435))) (node (node (node (lf 6198790635083801870468) (lf 3277117) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 118211393151171) (lf 123710025113761)) (node (node (lf 7822122132367603810436) (lf 14227767303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366241058964) (lf 14027448523) (lf 131407546245323)) (node (node (lf 4093911069) (lf 126454038577176) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 999917878962077846) (lf 140203773485287)) (node (node (lf 99517145063587) (lf 125357211287616) (lf 99517145063587) (lf 99517145063587)) (lf 9371810785588751548574) (lf 121510733455517) (lf 140754468831420))) (node (node (node (lf 1679533) (lf 3285391) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 114912455614601) (lf 6913040483)) (node (node (lf 118209782145171) (lf 16912449543) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 132505178595533) (lf 68727060930637)) (node (node (lf 2214846487) (lf 128654135607336) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 6510288969) (lf 132507192107185)) (node (node (lf 96218610196643) (lf 117661971955796) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389089) (lf 69825498701915) (lf 17114718399))) (node (node (node (lf 139273) (lf 14227767301) (lf 139273) (lf 139273)) (lf 62126769446953) (lf 129206375243971) (lf 1892455)) (node (node (lf 119307817394327) (lf 13422362641) (lf 119307817394327) (lf 119307817394327)) (lf 4362543129) (lf 6107586579) (lf 132507057823917)) (node (node (lf 8191210140627843104918) (lf 138550545711156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808193998979228) (lf 977398781112287384) (lf 679987)) (node (node (lf 2751782921) (lf 139652339056726) (lf 2751782921) (lf 2751782921)) (lf 9445602263833815416992) (lf 140202833862871) (lf 1157564759124213952))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716705222823) (lf 131956025983066) (lf 101716705222823) (lf 101716705222823)) (lf 111063963566275) (lf 140202699612375)) (node (node (lf 1319057) (lf 15033171973) (lf 1319057) (lf 1319057)) (lf 132503030849705) (lf 129207314768067) (lf 61029808365607)) (node (node (lf 119307280490633) (lf 14362484822) (lf 119307280490633) (lf 119307280490633)) (lf 106115288719529) (lf 414379549934632980) (lf 9298240007368016167116)) (node (node (lf 87046201075363972919820304) (lf 116560447045686) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823350956087) (lf 121510733373595) (lf 1892567))) (node (node (node (lf 1351813) (lf 3211543) (lf 1351813) (lf 1351813)) (node (lf 102815948431523) (lf 138553901154406) (lf 102815948431523) (lf 102815948431523)) (lf 8412670172896167501956) (lf 436900847076180000)) (node (node (lf 86321931657363) (lf 11275395112) (lf 86321931657363) (lf 86321931657363)) (lf 33538930286613) (lf 14832738501) (lf 925797)) (node (node (lf 120409073885339) (lf 92369177608216) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 423386749323591750) (lf 69826438291503)) (node (node (lf 3422871587) (lf 125356808634426) (lf 3422871587) (lf 3422871587)) (lf 140200686117039) (lf 68725987057741) (lf 2072701))) (node (node (node (lf 630801) (lf 3342661) (lf 630801) (lf 630801)) (lf 12684992683) (lf 8486466157489772093574) (lf 123709890896033)) (node (node (lf 47832447049751) (lf 14630838362) (lf 47832447049751) (lf 47832447049751)) (lf 279253966913945622) (lf 14966972619) (lf 130857723322538)) (node (node (lf 10537361557) (lf 98967321215016) (lf 10537361557) (lf 10537361557)) (lf 35738221977629) (lf 48934106603545) (lf 140203773452495)) (node (node (lf 99517413531813) (lf 139650862661696) (lf 99517413531813) (lf 99517413531813)) (lf 35738356260921) (lf 123709890928797) (lf 69826438225983))) (node (node (node (lf 9961593105864873607174) (lf 1187973) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 972891882211819716) (lf 7315693667)) (node (node (lf 7896026205551422750854) (lf 10201735192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558553) (lf 132505178579145) (lf 132507057873125)) (node (node (lf 6375858207) (lf 102266661453876) (lf 6375858207) (lf 6375858207)) (lf 106115557138589) (lf 119311441764553) (lf 141303419347121)) (node (node (lf 127005875314855) (lf 128657088397396) (lf 127005875314855) (lf 127005875314855)) (lf 106115557171377) (lf 52232909938719) (lf 141304359002337)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 126458870415456) (lf 101716168319113) (lf 101716168319113)) (lf 117111478853827) (lf 140202699579599)) (node (node (lf 5570207763) (lf 15435874309) (lf 5570207763) (lf 5570207763)) (lf 132504104607917) (lf 1053962173398212802) (lf 15503777959)) (node (node (lf 7969714099905612644488) (lf 15301640209) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703129) (lf 121510599237781) (lf 9298226494919463764140)) (node (node (lf 106113677910169) (lf 125356540198966) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705583) (lf 999920078253801626) (lf 729145))) (node (node (node (lf 319495) (lf 3178785) (lf 319495) (lf 319495)) (node (lf 129204361715875) (lf 139653681234026) (lf 129204361715875) (lf 129204361715875)) (lf 98531217785703672605851654) (lf 123710025212121)) (node (node (lf 117108525670547) (lf 12214919222) (lf 117108525670547) (lf 117108525670547)) (lf 270246767524872212) (lf 1695823) (lf 6778593321)) (node (node (lf 120409073868947) (lf 105563317338136) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844155546) (lf 423386199232135190) (lf 132507192090831)) (node (node (lf 93469629776035) (lf 138550948364346) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866551) (lf 105180088500219139439820828) (lf 563017030879117372))) (node (node (node (lf 1286289) (lf 3178841) (lf 1286289) (lf 1286289)) (lf 15906250925) (lf 5436416071) (lf 141302345375905)) (node (node (lf 100615582834835) (lf 15301927012) (lf 100615582834835) (lf 100615582834835)) (lf 12819308727) (lf 16040845519) (lf 1941613)) (node (node (lf 12684894365) (lf 109962437656616) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 5973401673) (lf 9372026984762097385646)) (node (node (lf 6641602578041397330052) (lf 123158724870216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 292768064666533920) (lf 139103053717661) (lf 69826371108926))) (node (node (node (lf 1302663) (lf 12080021509) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 972891882211819656) (lf 486444291670442020)) (node (node (lf 48930482233365) (lf 12080783412) (lf 48930482233365) (lf 48930482233365)) (lf 35737953542185) (lf 8855378520966094717072) (lf 139104127639781)) (node (node (lf 14966595743) (lf 117659824472116) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 119311441666201) (lf 1085498367919390896)) (node (node (lf 6715398561535624495238) (lf 119861129461846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197728417) (lf 69825364418591) (lf 141304358772929)))) (node (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 828755251310133384) (lf 139653010145376) (lf 828755251310133384) (lf 828755251310133384)) (lf 125908377182403) (lf 9371954918371161194654)) (node (node (lf 10403111059) (lf 16107217008) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320592) (lf 7315628109) (lf 6913040457)) (node (node (lf 7969822190145161560200) (lf 15704342545) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 864792845495992472) (lf 990910679573102740) (lf 69826572574827)) (node (node (lf 123705863938201) (lf 138550679928886) (lf 123705863938201) (lf 123705863938201)) (lf 96111964126363120197550110) (lf 53332555817045) (lf 8389615707))) (node (node (node (lf 1368199) (lf 3195173) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 118211393167559) (lf 141302345490649)) (node (node (lf 117110136316053) (lf 12886007872) (lf 117110136316053) (lf 117110136316053)) (lf 103366442524836) (lf 6375989319) (lf 598057)) (node (node (lf 981886983818403986) (lf 119856968712216) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026805) (lf 14967038151) (lf 132507192058031)) (node (node (lf 55528894308389) (lf 117660629778496) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833759) (lf 123709890977949) (lf 141304224522429))) (node (node (node (lf 1679493) (lf 3342687) (lf 1679493) (lf 1679493)) (lf 8707709976289488486564) (lf 119310502125765) (lf 9445746397716005126304)) (node (node (lf 118209782161559) (lf 15704580202) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 101553901283135817486237712) (lf 68726792478797)) (node (node (lf 14832607389) (lf 123156577386536) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 53332287332377) (lf 7584210993)) (node (node (lf 56628540153895) (lf 131954818023496) (lf 56628540153895) (lf 56628540153895)) (lf 106115691421873) (lf 9298167940976408625308) (lf 141304358887615))) (node (node (node (lf 1695903) (lf 12483338298) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 120410416455883) (lf 15369535652)) (node (node (lf 84122774184073) (lf 12483436602) (lf 84122774184073) (lf 84122774184073)) (lf 3825639465) (lf 6107619411) (lf 139104127639725)) (node (node (lf 12819095703) (lf 126455917625396) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697948) (lf 123709622395033) (lf 1007715)) (node (node (lf 8486322024707295297670) (lf 128657222615126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602264933595545760) (lf 140202833862875) (lf 141303419248833)))) (node (node (node (node (lf 303109) (lf 3293455) (lf 303109) (lf 303109)) (node (lf 58827831877675) (lf 138553766936676) (lf 58827831877675) (lf 58827831877675)) (lf 125908377247941) (lf 1843297)) (node (node (lf 46731190542357) (lf 1187975) (lf 46731190542357) (lf 46731190542357)) (lf 3959873587) (lf 15906480331) (lf 7584145449)) (node (node (lf 102815008792731) (lf 16912449553) (lf 102815008792731) (lf 102815008792731)) (lf 4501284810151336230954) (lf 990910679573102740) (lf 69826438324327)) (node (node (lf 8264866511433774596240) (lf 116560715481146) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117051) (lf 68725718605853) (lf 8523833403))) (node (node (node (lf 7379382255801213173892) (lf 3277119) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703013) (lf 127007486173379) (lf 141302345490593)) (node (node (lf 7822230220957683957892) (lf 14228185172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846777897163456660) (lf 14027448519) (lf 131407546245291)) (node (node (lf 6241394717) (lf 128653061865496) (lf 6241394717) (lf 6241394717)) (lf 68723570860085) (lf 1777753) (lf 131407411994831)) (node (node (lf 125905424130211) (lf 126456722931776) (lf 125905424130211) (lf 125905424130211)) (lf 9371810785588751483038) (lf 139103053766861) (lf 140754468700348))) (node (node (node (lf 918828892453732484) (lf 3309935) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243495) (lf 119310502125705) (lf 7181475939)) (node (node (lf 6715326495144419672198) (lf 16912539772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558581) (lf 123709085573321) (lf 68727060930605)) (node (node (lf 4228128799) (lf 131952670539816) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 6510288921) (lf 141303419363537)) (node (node (lf 100616656707747) (lf 119860995244116) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744825) (lf 69825498701911) (lf 17114587327))) (node (node (node (lf 270353) (lf 14228168788) (lf 270353) (lf 270353)) (lf 91882494582086001678942224) (lf 129207314784459) (lf 7449927779)) (node (node (lf 119307280507017) (lf 13422960712) (lf 119307280507017) (lf 119307280507017)) (lf 3825541145) (lf 1744981) (lf 139104396091597)) (node (node (lf 1318945) (lf 139650057355316) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 1008925627905540248) (lf 67076786634802)) (node (node (lf 2751766537) (lf 123159932829786) (lf 2751766537) (lf 2751766537)) (lf 4765294659) (lf 123710025162911) (lf 1157564758318907584))))) (node (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 138553095848026) (lf 97318121824393) (lf 97318121824393)) (lf 1613893) (lf 122610245099679)) (node (node (lf 1450129) (lf 15033475168) (lf 1450129) (lf 1450129)) (lf 132504104607919) (lf 981897982156300482) (lf 16040911047)) (node (node (lf 119309428007061) (lf 14630920282) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719513) (lf 396363501956268052) (lf 9298240007368016167084)) (node (node (lf 88521357631641) (lf 117659958689846) (lf 88521357631641) (lf 88521357631641)) (lf 69823350956079) (lf 122060556427466) (lf 1892535))) (node (node (node (lf 1613957) (lf 3227927) (lf 1613957) (lf 1613957)) (node (lf 129204227498147) (lf 139653412798566) (lf 129204227498147) (lf 129204227498147)) (lf 1630279) (lf 436900847076114464)) (node (node (lf 99516071190675) (lf 12080021511) (lf 99516071190675) (lf 99516071190675)) (lf 270246767524986916) (lf 15906480325) (lf 7584129065)) (node (node (lf 102815008776339) (lf 98966247473176) (lf 102815008776339) (lf 102815008776339)) (lf 105015911211163) (lf 423386749323591702) (lf 110620845065368920025317422)) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (lf 140200686117023) (lf 68725987057693) (lf 68727664902236))) (node (node (node (lf 368669) (lf 3342663) (lf 368669) (lf 368669)) (lf 15906218155) (lf 8486466157489704943750) (lf 141302345474209)) (node (node (lf 84022336846697872777953286) (lf 15033171975) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 252231819058266134) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 12684861595) (lf 100066832859176) (lf 12684861595) (lf 12684861595)) (lf 68723839311925) (lf 53332287348809) (lf 140203773452463)) (node (node (lf 125905692598437) (lf 116561655005256) (lf 125905692598437) (lf 125905692598437)) (lf 35738356228129) (lf 139103322218701) (lf 69827176546398))) (node (node (node (lf 1302673) (lf 10201636888) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 7969930299079227113608) (lf 6778806309)) (node (node (lf 1253401) (lf 11274616849) (lf 1253401) (lf 1253401)) (lf 4362543159) (lf 132506252353741) (lf 139104396091627)) (node (node (lf 10805829787) (lf 105565196386356) (lf 10805829787) (lf 10805829787)) (lf 139101174472885) (lf 119311441764505) (lf 132507057660081)) (node (node (lf 100617059360931) (lf 131955623329876) (lf 100617059360931) (lf 100617059360931)) (lf 141300197728441) (lf 69825364451407) (lf 141304359002305)))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 1335431) (lf 1335431)) (node (lf 6789194545579406164104) (lf 128657893703776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907571876035) (lf 140202699579551)) (node (node (lf 5570224147) (lf 15436128358) (lf 5570224147) (lf 5570224147)) (lf 132504104607913) (lf 5436448837) (lf 130857387475110)) (node (node (lf 7969822190145161576596) (lf 15302008932) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973658265) (lf 119311307415701) (lf 9298240007367613317292)) (node (node (lf 123705863954585) (lf 126456051843126) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705567) (lf 120960977551514) (lf 720952))) (node (node (node (lf 581639) (lf 3277089) (lf 581639) (lf 581639)) (node (lf 129205167055019) (lf 138554572243056) (lf 129205167055019) (lf 129205167055019)) (lf 113812943986883) (lf 123710025212113)) (node (node (lf 117110136283283) (lf 12482723847) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447589) (lf 5436465223) (lf 925769)) (node (node (lf 837756402579759250) (lf 109961363914776) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366643761306) (lf 122610110881991) (lf 132507192090799)) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 123709890978005) (lf 68726725247036))) (node (node (node (lf 1417361) (lf 3277145) (lf 1417361) (lf 1417361)) (lf 12684992677) (lf 4899528713) (lf 9445746397716005191888)) (node (node (lf 118207768879251) (lf 15435874311) (lf 118207768879251) (lf 118207768879251)) (lf 101717107859607) (lf 8781650092566125297862) (lf 62129722712165)) (node (node (lf 14832378013) (lf 116559507521576) (lf 14832378013) (lf 14832378013)) (lf 95507501207548606221221916) (lf 5973401625) (lf 9372022478413690945710)) (node (node (lf 8412490009117514285188) (lf 125357748158536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 292768064398032928) (lf 8265136760400524181660) (lf 17249067247))) (node (node (node (lf 1433735) (lf 12080685108) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 972891882211803272) (lf 130307497435301)) (node (node (lf 3246879172297385738248) (lf 12214255633) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 35737953542169) (lf 8855446076609906966672) (lf 130307900350669)) (node (node (lf 10671579287) (lf 119858847760436) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 123709622493385) (lf 9445818464107209818288)) (node (node (lf 8486285992611741450374) (lf 123159664394326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197695665) (lf 105784551419033653416149022) (lf 141304224686305)))) (node (node (node (node (lf 1597603) (lf 3211535) (lf 1597603) (lf 1597603)) (node (lf 828759099802173576) (lf 126459138850916) (lf 828759099802173576) (lf 828759099802173576)) (lf 117111747322053) (lf 9371954918371161129118)) (node (node (lf 84672462880915) (lf 16912523388) (lf 84672462880915) (lf 84672462880915)) (lf 3691421747) (lf 14027432139) (lf 6913040425)) (node (node (lf 1269787) (lf 15704662122) (lf 1269787) (lf 1269787)) (lf 833265998702641304) (lf 120960776315028) (lf 69826572574823)) (node (node (lf 123708011454621) (lf 139650191573046) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405495) (lf 68725987057755) (lf 8389615675))) (node (node (node (lf 1630343) (lf 3162407) (lf 1630343) (lf 1630343)) (lf 1053944579064430763) (lf 127007486189767) (lf 123710025179297)) (node (node (lf 117110136348821) (lf 13422362631) (lf 117110136348821) (lf 117110136348821)) (lf 103366442524820) (lf 7449731143) (lf 1925227)) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 122609976533143) (lf 140203907735759)) (node (node (lf 88255274378863047984037892) (lf 119859653066816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7084410014100092207262) (lf 121510733455565) (lf 139104127525053))) (node (node (node (lf 1417373) (lf 3309923) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 110514274869385) (lf 9445746397715736690848)) (node (node (lf 100615985488019) (lf 16107044871) (lf 100615985488019) (lf 100615985488019)) (lf 12282290327) (lf 114912858317001) (lf 68726792478765)) (node (node (lf 8117414157133615939732) (lf 125355600674856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 5973385289) (lf 141303419363565)) (node (node (lf 56628540137507) (lf 138551887888456) (lf 56628540137507) (lf 56628540137507)) (lf 106115691421857) (lf 1826911) (lf 141304358756543))) (node (node (node (lf 1695919) (lf 12885991488) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 129206509478091) (lf 129757741613220)) (node (node (lf 119307280507029) (lf 12885426193) (lf 119307280507029) (lf 119307280507029)) (lf 3825639449) (lf 5839151171) (lf 139104396091621)) (node (node (lf 14966579351) (lf 128654940913716) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401632412) (lf 1008925627905638600) (lf 1007699)) (node (node (lf 1384489) (lf 131955757547606) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 123710025195679) (lf 1157564759124345056)))) (node (node (node (node (lf 565253) (lf 3326223) (lf 565253) (lf 565253)) (node (lf 96218878664867) (lf 139653278580836) (lf 96218878664867) (lf 96218878664867)) (lf 7822338331541218279556) (lf 53332690051161)) (node (node (lf 46732801155093) (lf 10200743943) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 14027432133) (lf 843849)) (node (node (lf 120407194837147) (lf 16912621692) (lf 120407194837147) (lf 120407194837147)) (lf 4501284810151336230938) (lf 1761367) (lf 69826438324303)) (node (node (lf 8265006124671624773776) (lf 117660227125306) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691372719) (lf 53332555767885) (lf 8255266907))) (node (node (node (lf 7379454313395251101828) (lf 3309887) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315365933) (lf 127008023044291) (lf 123709890961617)) (node (node (lf 1237015) (lf 14362001415) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 14966989007) (lf 130307900137643)) (node (node (lf 4093878293) (lf 131951596797976) (lf 4093878293) (lf 4093878293)) (lf 68723570860077) (lf 53332287348821) (lf 131407411994799)) (node (node (lf 99517413499043) (lf 128655746220096) (lf 99517413499043) (lf 99517413499043)) (lf 9371810785588483047582) (lf 139103053766813) (lf 139104060407996))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (lf 7449468967) (lf 119311039013061) (lf 7181492323)) (node (node (lf 7895918115861830975622) (lf 17046683655) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772813337) (lf 132505178595529) (lf 68726792429645)) (node (node (lf 6375612447) (lf 138549740404776) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 5973286937) (lf 141303419363505)) (node (node (lf 127004935774371) (lf 123159530176596) (lf 127004935774371) (lf 127004935774371)) (lf 106115691323553) (lf 69825498701903) (lf 140203773386943))) (node (node (node (lf 401425) (lf 14362001413) (lf 401425) (lf 401425)) (lf 106114751783085) (lf 120410416439491) (lf 7449927751)) (node (node (lf 88520954912905) (lf 14227767313) (lf 88520954912905) (lf 88520954912905)) (lf 106115288719541) (lf 48933972369429) (lf 139104396091565)) (node (node (lf 53330676293657) (lf 102266795671606) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244535) (lf 1794139) (lf 2089191)) (node (node (lf 97318121824421) (lf 125358956118106) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 140202833862863) (lf 1157563658807279808))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d433984a70df60172562c6750ce6129c20f4a8989962a2255dc2310d952ace399807895471e1455184030986110403c848909ca099c24e876c9547131c544c27500f12006092812d0256200400c82250456017423a807890030494095847908fe017411080788fab1274123805c8b1b2004507879f0f2627f45098aa30b1a2a244008a0f0faa2a8c3cf858b13f916363ea8aa31002283c3cf89fd0b162004507879314261f542c68799142a0c8c3f0877f0fc62a723eac801141e1e7c4fe87d5024a1e6450a890b15461e4c509888715660d7c02e8abb0f721dfc37e8a9c9577200450787990fa22852559c801141e1e7c4fe87d515461e4c5098a8995121efa3eac801141e1e4c5098799142a221c485879f13fa2a8c4648ab3075e1f4419587b906c20d7c02e849d0b1d16364008a0f0f3228543ec8aa31002283c3cc8a150f26284c3cf89fd1216232456287d51576131c2c683230f792b165518801141e1e7c4fe8ac5098e161a562caa31002283c3cc8a150f26284c3cf89fd1216221c5638ac506c201743e78587159312743dc4ac59002283c3cf89fd12162324194832b04de2b12563c801141e1e4c509879f13fa242c464835f06520cac1108ac5825601e2560c22106592aee1d883af00f12a8e4008a0f0f26284c3cf89fd0b7a242c44385bf00ba0d7c2dc8799142a2a8c19482470f761f9c3f187810efe29963c18a3714c92a8e4008a0f0f26284c3cf89fd0b7a242c44385bf00ba0d7c3cc8a150efe1f4c3dd87030dfe28ea54cc3270b212a5e04c8504900320044ef8a99142a1e0456089ee90032aec5098a97100208a448588871546126c2e6805c95472aec5098a99142a200454b86bf045e08c4114890b1192221c3df87b915460c94190835706c2006402e8477093201e428d87d1012202a40d0817a95332aec5098a97100208bc118822912162324443879b153227f4242848308fa006403c805d025a16fc55f4ac189fa147c55d8a1310022a5c35f82291216221c560835706c2017424d877f0f061ee451b8a0d13161f8c5394ac19576284c4008a970d7e2b043df4ac381320aaa560cabb1426200454b86bf0452242c443849b00ba05245604abb952e200411782310452242c46488870f221e5450a89fd090a120c23e801900f2017455d812d076205541954ac18f761f4c1954abf86562af60bc858a95772a5c400822f0462242c46488870f221e5450a89fd090a2acc00c8ab9825a162a55bc39b06552ad606182c4955707541614aa78186149a54bc801045e08a448588c9110e2a9c54b8a150f221e6c50989fd0256049403c8a8700ba1b0c2de84cd0b0d2a5e5538801045e08a448588c9110e2aac509879513fa04ac0928ab3152e01742c38aaf89521b0a555caaf15561efc3bf86e715392aae5538aaf1216221c0a48a8715561f3c3dd4aab9216221c0a48a870d852a9e555859113fa1e545098aa70d8623244858aaf155616444fe879b142a2a5c1d8832a95572abc400822f04522aac4fe879b142a2ac63ee832a9557242c46488870b1e2acc50a879114262aac2df805c955f2004117890b11920c945578a151562284c3ca89fd0b222ace305860900f12ac65578a151216221c5548ab114221dfc54d4ab18e561b0a557c801064a08a448588870f221e6c50989fd06c20174555c5bd0b1d2a862de805c9003200419788c912162a8450a8aab152e1b2c3628801110e2aa4509879513fa120c03c8aad875e0cc2555caa1142a20041d8833095530d845434aa39216221c242847b13fa1e54509836106be0172550c8011216221c3c88a1315420cbc54cc79114260d8454c4aa18d922a1c1b0832e9003242c46488871542051c400812b153e2a5c50a87911532284c54386c8953f1b143658253093a0172400caa1028e242c44389fd153e1e544004aa1921623244438aa9025604941948aa10d8a1b2c5438483142601e43c88aa2955327f43ca8a1306522a843628aa78dce1bb45454aa584e206b2551c3af14292a860b8890b1192221c13a80790e82131c50a86c90f221e6c50989fd024a2a1a54fc9fd0f362854362872b0e762a765088a9b8d32283254cc90b110e1e443cd8a1313fa0d7c23e805c952f1d0c3a08078952b205c402c04b100a202a400ca87142500164008004952712143644a918d4a2842547c24706512a36292842708092a263cc8a150f7a2a243e8858695131ef43f18a1112160494443849d00ba1c0c5444a8b94222a263528a0a950f1bd4379805c950b120c541c6090b0d2a061a8832a94ff0e2c3e44a7d868e1ea253dc42f08fe101253cc81700c929de14e877c94eb10043614a738f1e1a6417389c094e30c240894a6f816a1462536ca370f1d29965328a6b937a29a634c89c094cb29944c98a6785ce1e3a532c78f14c70b9c530c699131d297e20d8a5d839219d252dc97514b31a644bc4a4d949a290252bc2f1130129365218a4d039229564c08a5385f2251a528c9e3149f1a644f34a4d94860ba417381c91295292e29e8a370a26106c524ca4713de156c4e44a478a9215344e64a45930615344c34a4385b60ad4520ca3f13020bc44b14a3f85c20b9c4b34a3b9476285c51ec699143528ee34986a5144528e64f88549141528de51b89db0a92277a51bc5530a8627ba51ac02301260514097806700b9) (q (ReplayFast.packedGroup 6 0x30862ad878e981f15745e04bc7862602d418c455180a2013460785510bf618142e745519842303c48085d700a201344918c251216173c2c1855112362f1c3738089010e30c438887730f6a30f2620c8ed187f072410c4c3d8f8e1f343ce837d18770cac47a4c318112021c3b887b10ed92f1e04380830aa61e3c16d8c3b121e1aa434986ab11fa244c4748439042e30c45e34c3b8112021c03580690dee1db43c2874e8aa33094607890b0b26154461cc78911e130263cc8c08986f1e643e345519202175c2a9855111fa1a646188c358872244a618c08901061e3c175846d0ada2392155c09f055515462a884d30c4530be14b877c985706d41534c2796ce23c2612c5931202303c2f8890709e6309c476862d184a23e461588f105c230bc472878f0aae30c447e4c338cb61df2618c089010611b421c853712262e3c35088e89857164c61588e5185f15645e14c2b810a020c06a83070225309660785f1120e2404279862d0b260bc46124c27981e17c448389010c6218b4610859309e6309c4788c2d184b30ac6124c2d810e021416d82e715a623e2615c089010a020c3c7855711fa11b42378537080e043404c8508984f02140418ad911f2309c61488e501aa044a614c5591781309e16d8303184b1e3c2ac88e49847013443280d501b602ea56cc087010a2b62610cc0f00a201342ea85f10ba5303e03580671842303c30c4c2192022414607890b0a7e1f443c187dd11e2021c0428bcd07f2307e53388f8983b13c45df4c0f8c5a303a60dc08501060b6c17d811311c930463b887730e621bdc60c8912981f24044828c110b26303c47289050a86021c041878f05b60bdc17e88ed11d2300c10c891303923066349890e977b021c04282db05d62ef2607c543010a020c6074c17836a0aaa608c0bf1202241427885d7182130562a18c1389e2149a607cc0f02192f162a28bc49823150c2934c0f81323012606c7110ed9302e278850298131c543e34507880e141a603c5a10f4d301627885049807021c04182db05d62f22600c29d17ff13c43be4bfd8b2614125fdc4f30a092fe62ca850497ef12242c84bf58fc61eea5f9c7e30f712fc604380830d5608644744bef87062cba5f6c5dd0f8d2fae0618be9853a0b125f3c2ff07f52f963c98be38da61ea253bc7a114ed2f8606180f0952b2a540324bdf852e0b125eec7990e3a2dba5edc087010a0bc41708bbd11f12f661788bd785320cd41534ad78112021c3f18ad6901320240254bd585c21e3a5e9c087010a0b6c17083f1072e23c25e8c3330f552f3e19e87aa979b0b6c3c74bcb873a0fda5e4c217178f07944784bc589e22f0e04f850497830bec3c7480386fa0ca2002c80300092efe2148524977b2ee44784bbb8d4a246a5dcc3a307f12ede04f82a890bb1b443d3472780ca1c9c40e885310b90dd6200849908450dce1ba805706e52bfe3f88bb515da1bf457f4bb58f7a1eec2e68b3297671e443d54b3589ce2cd25d8c305175f079410b4aed86d62bb25d6c4a3093e19c25d3cba71757171c38087b8974f2c045d34ba9832e17243294ba78f721eec2e48aec974b2b242434ba3895201742e4870c9743129420f4b9f894a108a5ccc7350ee11a5e34b87010e062e62356c025004e21e43568b9d8cea222a5cdc6970dfe1bf45cccaa100ba2e5e1b587bc8d2f1ee43dd836915411a5634a89d10d5a256234ac6950d2e25325cac16902ea0fda550c5bf15412e4e26384bb0ee12e4639b84df0ee12e3e188819902252e362ba865697170d9c15b4b898bf2193a559c73515652e1e2a6878e970b1e6c3e54b29829e12a45944b8385e21e3a5c0c5490f1d2dfe3cd8b6696fb076c10a4b7b8f3a1f2a5bcc6cd0ce12dde38887c696eb0e2c5974b73849e01725b8c53d0f1d2dbe1c287c896db1ef43dd82b702a62a1a5b5c38505852da627487290ed12d9e1c287ca907b01941ca881b10b620f25b2c5cb0f7d2d8e0e4867296c3178c5afc3830f952d7637f836d0f752d6e2748adc96b30bdc3c74b57839212ce3728672896312c42594b5586162c4a5a9c43908d92bde1858af696a30d4415a4b4f86160a3c1f8485585d61e3a40fc855100f0194403881e969b0df45974b4b86fa1f2a5a4c3ff08852d1e1ae87be968b04b41984b4386ae1ef25a0c6f900b92cfe1b387bc8e471c8c3e34b3d8dca1db259dc34707992ce620d8670966f1bf43b94b358df21dca599c6fd16512cc61d6832a965f17743e54b2d84e201e2259c4b30f8d2cae2eb87c696531bfc02e4b278e2e1f22592c41b0ce92c8e2e08b21882e144a58fc29d05852c762eb87ca963705e41df4b198f9612e43e44b1786ae0caa58ac7190f8d2c4e14783f896230d741954b0f856619da586c5e30f952c2e20e805c961313c42834b07866e1eaa582c60309061642581c4110a252c06381805c95ff172c3dc4afd873a2a0257dc5db0f952be6274865695ef0a3c1fd4af5890a1642579c01d00360ab2578c5af0b152bbe147821695db0da402e4aeb803a006c1554ae98836170c2894ae786162b960e4821095c7072415a4ae1881e006256fc5970f552b7620d846e95b71bb43dd4ad985fe2b4a56bc7310ee12b563f685690bf6195a569c36707f52b463f383670f752b3e14c833d054d2b3620e850f05760d94565c36300b92b2624d8ac8958f) (ReplayFast.packedGroup 6 0x241c48f8795164e243c2c986a50d26246c4898c978f4e2ee604480870d9a1b4c3b68729122d2c9e3208b27009a01442e98bb90f0a244c647c69f191d32560e48c4d0ce5322e38887c8977314dc0448641010a01340288b270ba2195c5dc8c5b12452ee6593891f120e1e542c987ab066614dc0448641010a01340288b270ba2195c2e98bb911f21fd46454c8f95ba23f25dcc905120e178c29b80890c8202140268051164e17445dc865698770df41c18c3a97730f0c3e18907123e1e540348067009e013403580510f961f1c1be83830e2223d4194832b0262004c00a8235090e1b0c37287f8964f2ee45938c3112352c9e6478641120e1abc47e8c9512461e6c64b85c30fe6240447c8bc9120a3244044808308da10e45938912986b02240418699186a11b25e4c0870106150c3c786990d620b6c1738913179223a264bc6af11fa1904026805115ba173a64ac641120e14dc0448085010601340288c8d1216173c20d8467084e1e044828c9389ea17642a4852499230e1461c4c8f9772190429b8089010a013402886570b9e31bc645c91b190f2b7435788fc990307244764add8112020c56e4c6f8112021c6374c7b8bc63022634cc0912352ee65dc86410a6e0224042808300d20134035805119021ec437686570e96173c63d8c6908de23f263dc41b18f532065dc891b0e22190448380890106322c4898c811246321c48084f30d5e23f42368427087224142a185e30a49321e3cd85c3190d32066408c8b9772190429b8089010a01a4026806b00a219ec3a68c8b0b9e32363f28656991701ac5dc80690cf61d3448d89070b26170c4858b3911fa1e0448285d909a52ee63888641120e14dc044808517721cac4918c8d1916242a646c7ef0cad322e2ed8c898f361f1a5dcc6f70e22241c0448087122e1e7c5dc87310ee6248c3f78c87921631ae2ed87c697731bdc044808700d201ac3a787e30ee51906026805118d62ee448285630ba6190429e856b11ca2b643c74c7f87061f22608c29905512ee64838c6b0c8201340288bb90bc6248c63f8c110ba532164728c838d5e15d447e4c118efe244c60886991235206640c806499031dfc4894c7f920e2ee42f1892318d619042b788fd0112021c63f8c2d985a1dc263fcc5111f931f6214852898a31abc48d4c2d8e622f6e34f8912977314f43c78bb9124631ac320853d120e164c5ed85c312022b64472857511fa13d4281844b0a492b6617d82eb05ee23e44788ad911d92f6e16d8c6b0c820134028891f0ba615c462888e505f623e25dccc6b0c8201340288b711772174c2b888e505f62ef65de88f89773190416d8bdb11da30b44788bb911f20bec472857518f731a447e4c778186304a635c907009a014448585cf0ba231dc2b988fd18d631a44914c6b8ace24142ec857311fa164c635879b0bb21f1c3888c3098f31bdc5fa4c118112021c6084c7798f2248c285890b0a7a31ec2b2890509ea176463b4c7b8f0215f263cc8e50a16242c29e85930bb631e42b288fd16b223b404284d30c4a246c0bf88f90fe20d9c57b86b511d131e648585db0a7a24142be84f518ef02240418525084e11a263ac4f50a4d31ce388876e98e31c743e34c6f8dee1dba636c38b0f9531ae269891a98070bf460188e898d31a7c357891315ae246a633c4f50bb2149a632c015025a2fda62dcc5b0fd61fa448588f90f061e04478890505ce2e0242ec79310b9318616d83f1149931762a9878e98b7246c3bf8c558d32244a624c593160d2ac605f852a8c5b1e543d545518f2a1e9a29bcc61123614dc4828551156223e431688e5010e020c62482eb05fa316a623cc5511d118b662e8ab111f2318448d85510bae164c0428083016a0c3408a862d0ae6311a631c8e5016a0c3408a4c5d98ba23b25e7c797179d317655888f90a6e2414630891b0aa2021c0418c4905c20bd462dc8f111d21a6462acbb11225312604480830f1e1a9429e854d18b6243a558cc5d123e318448d8c490b2601ac0338051009a2c1c47a8c550f4e1eac36686d10666245c63187d90d86121c00a81311561318e2c087d90d853156624859318ba247c58388f518c2246c2a885d7010a020c02788650f2a241c2fa85831216134c60788fd11ca15cc62a87af06660d1c47680b5022a146415d832f061e106c0d481ce98ab15cc04480830db23152583c797160d318662487d10b26312462e8089010e1dc4395891f122e1e4c6274c5f8a9e1e3a62ec5370aa201ac03385b90b86184a624c5370aa201ac03386190b5e186a29bc5370f02312448f89230aa2175c2c98c5f123631743168565188f311c4854c5d98be246c3528c5d121d317e3c88c4f8112021c6274c5d8f22022404380830f4e1b343b9891b0d5e316e56e88fc98b31d3436145378f0218c4485878911e231242a887fb18a614dc3c7853d0aba156c47288fd062223a462bc08901061aac62ac46f0836243a29bc5510f1223c4629878f0aba156c472853711f9314e042808305b60b8417588ed11ca159c05a811498a31e44043808516960fe2627c773189b1b343d34c4b868e1eaa624c55100d6019c2dc85c30c2d311e26988fc8a6f15442b28089010a020c08981150a6e14442334bb9810e02143f38bb8988b106c352890e89a7134c2ad862298870a5c1534c3d86fa0f3a612c0af0575))) (q (q (ReplayFast.packedGroup 6 0x19440b88631016362c6ae4d8f9a06279c69d86a913c21fd44ef855b19d226146788d8d97aa25aa6c5c6d70daa012a69dc9c71a06279c3fa89df0fd627ac1478711117a240469d89e50e3a278c6c4845b0eda360c69881e31aca0ca26c1c2170072343a22dc28f09be0fc46ba81e30d1e116c10b4d759aea01e269dcd0313ce1fd44ef828f0e2222f4480887d1a7635a46c18d8985b60c446c3c9311b0b15743c74d8387e236060c98d0e9a071c4445e890110fa340c141828907d635cc4f587170e2a278c4f286af0d4a271c4f08d7f9af61bbc02e832b0652048411886bf0032352c6bec40f080935ee19482311a961a3c0ff86729a9710dc2198d4a9a071d4c681833306ae27a46b98d799a7a27aa694c4190cf1343637786c3093219c2681cd7313d6354c4ed8d0306220c2c6864d038e2235cc4f5871513ca35dc35289e10d5e271c6a98ce9117a0fc46788d29033225ac6888d029aef35cc3a8890110fa1fdc35289e10dda1efc19486c3093608a402e8149065535d60b3832a9ae71d446b8c77f14a135be0b9832a9adb13d44ed4d6b89ce1952594c7bb16521ef26b4c6e90dd601726b3c2290651205640a80649acb091c11a4d6382fa18aa6b0c5a71abf0d343d54d5d8f521e9c1a6834b0b4a012a6adc26104be0b0a6acc3931aaf17843e54d558abe2d620a0c1410551352e6a580789aa71c5c6914d4b9a960caa408c04b10a620426a8c5e31a9f13d42924d4d82a619426a5c127003135263c98d478da21ea26a2c59713b9350e3b584a30ee134b614b80c31a5935060be862898a7240443e8c529a7f065c1fb4d3d8f221ea268ecd1d07ed34ee36282290eda08bc27284df00ba01e408e832a9a270264154484999a21ef2421c84910c6210a684c0391a12344a69cc3570f7534262ba8199022a34241fa4d378126051405e4d3583520742699c039021534c60d583289a5f1c5c5f64d2d85be0b1a695c7950b2e1e9a684c0911a1134a61f88c3502d20392693c3330f51349612183289a471e144f14d21920221f4199835706aa0d4c15389e900ba06bc3c884190f521b3433c4d1f89c61942629c33306ae0d541a989e900ba1e442728c530f51347668a832a9a37176c6384d1984620ca2687c32b1a2a0fc267ac1af054d33ae2078670991b05a41f68c8c99d3240443e83050f0e1e244f18d0f14a21a4c34f8ceb13c2271c67a8d1112d633a46814d1789d2065c67c4d1582ce050c0ce4ce9851e00e40c982190e0e071c6744d13807206642ba81129a23276c29e8a370a9e24c401c8b8e9a1f0c143c489db0f0e278c16b8a510d261a7c14789e1138e085c67a80391a1b25ac4988d0b8a9e2d62570c1bd15c134261a883550179341e24084049a0b13d44ee4d0396b224c2680c7f519ff13a43b84cfd920221f41fc83f10fe20ccc1aa835313d21ea402e86cd09ca1db267dc6e90d8533e6383877299ef10bc207846a99eb0c146784cf392d633c60e48b5099df11dc240805d00320d54676c121065533ae4f1890110fa294434986a10d3e27844a789c7051e0fc41aa83530e0e33a602e8ce7883219c2672c3310652051c54f4b4185b60b844b5835107e11c1e37d8b408e0b1c1402d870699c729fc3e48ce18706260266fc05900ae1c2266ec5b90f7a0eee2c5858704a6051c564805c87730eec03983b899b70e4c66cc5ed0f95335e22084bd09961db266ac26f0469334e2e685cb00b933462e385c900b9333e02c805b06e1333629f8c0a9997197c3be4cc993520cdc4df4ac5958a331e0138674998b128c2754cc3853a0dfc1614cc1837a19ca65fc29d15552cb601a8b2c997b0a1439c87709977008c01385189973092c1b84cb785320a5c4bf4cb589ea1df2659c65b0cba288240ac861102932c62008488992f008c0a88b32986f008c013851a9863244c6578c191226243c2c9891f0f221a9464b891a9833243c56986410b66242c60c89130d4a246c3bf8c3112461c4439485dd186e245a657c77f124520a603280c71036216c4144cad85320a9a655c113022a02440724ca9852e2ad264ac79319292fb63c88bec994f1e443d34ca58bba30220bfc17f0799327e3ce8a7e992b1b4c3d34c1f8f22312a569c90515a61e2460f4c4f921616bc4804c1f923e1e0449187910b26327c48d8c1f189d314e3668772983f1e1460f4b3d967a243a60fc913193e246c0268051183e1fd465285d4983f307c29e87811246247c3c8864100d2019c2c988f9077e1fec2d789010aae156447e88e5160e23d45e8878112461e443208089010a020c02688650b260cac09686930d4211b448788e90a72325405e810c983f23c464f891b18a61fd460f4c53809a01442ea8c530f1d2b4e4828c9f123619042d985b9121624042a9878911e21e3c043808505b60b9c17088f911da1fc45694ca58d261a7c48788fd0aca323a651c8e501aa23c2650c1c90ced327e3c28c54993b1e643e44c9b8392083a648c31107e1323606e8c35812a0caa5e4c6af15af30d447e46418a6e0224042804d00a2241c3208ad71202173c2e986570fde32343f9891b124623e43cd8bc9120a32443e48717164f1e144894ad7964e243c56b8bba99331e044914ad799362b5c644c78512092b5e64c85c31216241c2ec8c9b18622b5c3888c891245326e4898b27183130ce27a8c329933) (ReplayFast.packedGroup 6 0x21f43498b410e0e2782674c355032e0fea646c6e70f75314e1ab8b2907f530d624186c297c7064c1fd48178e221c744f2837d165e1f2c4ed85db102d2e5626684bf0ee12d063b584c10ee52126241873d0d85205e4ee8483160a0c9c3654801807211b2326c209073a27ac4f38717091b0df422dc7910f91082610489c70d3e278c67489850f0a276c354854d041b33cc4f0420988b6205c480887d19f208241ab835506a627a402e820d051e279c3bf87850d0e27ac3528d0313c2138c20c8469041619d2106c209168212344f5820d13c21a9462989e6841b33e41048353120221f41aa805d08b6106432686870cea2eb410684688c9b2d0467c848d13d608241ab89e9102e0fe46ae820906a225ac674898505c20d4c480887d06aa01745a08cf91a1206442718d0f087215a4232448d8efe33e2104cb4119f2116c45e890110fa1234400828f05060a2410489e70d4a278432688491869193643e8901117a116c67c8b41091a200414789e70d4a278410482890506193461a832b0e021ef434b81490b9d200667c8b41091a0b6c22d8801117a24045598b951ae912364808cf9168233a44c288bd10fa0fcc1fa828f05060a244f386a513c212345f18d09032e064402e80790832138c21b84650ad2343a5f1ccf916820fd41f9877f13d60a3c4f386a513c2205c5f18d5d13d12f8e480887d0f761ef434b8701029e173a5a0ccf908b6240443e8c8d06660d5c1aa835313d201745f189e108322d0468887570ce12d06646845b19f20ccc1f5835713d233a44c283ed16822f8c4f0835112d60a5c3f68d2113d534464f389e906661fdc39d8d4913c92f8e35289e70fd61ca44f589e50f222f8a646cc8d0fd61fc43fa89eb13d233e440b8d5c9a1f22f46bb4c8d99f2279c35289e108b622f4480887d1ae21fcc4008c8d05060a243268c35065234440de8d64986b19346888d0e900333a44c289e70d4a27842468cf9117a0c443c28801186a03826bbc0e31001344637886bd0dde1cf4688832c991b33a44c2848d19f222f41f88199191a35d63c288009ae333a44c289e70d4a27842468cf9117a240443e8d710fee19343d8878514961e3a687c64d1a1e19d268bc039022933e6480887d13c635d468b835506a601745288693051e139467c89e09a2f35d4674898513c6240443e8a510d260a3c4f083f307ee123418889311a2e191a6bacce9130a278c22d890110fa2944349875713c212346ba833306a20d541a9896b00ba0a5c20c8d789aeb278c34989e108b629443ab88bd120221f43264ced838e0862326c6710ce633b420c81c700b9116e40b890110fa116c32689c70d3e278c3bf89eb0d5e1aa44f389e1051e1dac37b870713d20d541fb81971abb1e146814d478bc61f1a326c45b102e33a44c2887d0c9a0d441ab896b13d2351c14783e514a21dfc4f582e10f0a276c6818d0918be24c26a3c64d06ae27a41a9890110fa0d5402e833308b6350c4f38a510efe27ac3c886a513c234ee20c86710d9a1ea2326c45b117a240443e864d051e0a0c14489e714a20cac19486a513c2357411a81df037a1a3c33a84370832344603c811d00b9193622d83f305b60c444988ae107e60b6c1fb89e314a21a4c680876b13c236044ef445b88b60a3c4f3864d0d5e271a687c4190e151936674898508b60a3c4f386a513c21234687887d117a0fac144828312020cac194878514da1fcc6bf82350c9a06f420c86749a1f116c1478a509a07340c4ef4cfd8d7e163a676c6710ce6103c0de8ced0031116e674898508b6271c35786a913ce27843fa89df0ab633ce3c7848d85b60b84679445b920221f46b889eb08b60d5c1aa83e707da0d4c4f4805d0f2233f44f589e90f220ccc4f386a51a8e278222dcd7b091a1fd44ef88bd120221f46c4845a99df15745ac445b86520cac1f88d8308b6050c0f181df0eda35a46b2448d891a0c4449882db1af62b863c28d3a8c9b017438581210ce22b8433946479b0a277a246cce9130a279c35289e119e225ac17083f11af621f445e890106560ca40a18d0f0fe618f432586470c9a06646468cef091a091c385841908ca10e4400cd110f1d1236194832b1a96017420c84ab08ca130c40084330919352e0e3867299df0ca4118822f0452352c6ba8cef099d343e19489011aee343c6c1803903c6077c10c81c7046935ee52887f513be3624674898513c61a4c4f08cf112d60b841f889df14a2240443e8d810eda13946bd4d81920221f438381931b0d35ee1f8876d1af6071c6c0805c9af7086423086789ae31fac6b84d7999ea19e26a3cd0d1a8e2792681cbed13b5205e45e890110fa1c4440b8d03051e0a244f38a510d5e1a943bf89c713c227ac38a89e51aba0d5402e84190dde19c26aecce504620a241418d4b065635ec34786ef040a01746a9c14307e9340e40b87111a060d54480887d06a601746a189e70ea60d5c4f4833314a21dfc6bc4d03902e0fcc16d83111262340c4e38d1d8abe1e3a681c711102e0fcc18889011a06347468089e69a07205c1f987110622340c4f5893105b6354c69dcc5f13b5340e1fb890106561dfc68a8d0114a1205e67489851a06279c14787eb0fe21fd44f589e913be1e4440b83e707da2d0469d8c21138d34ee3888cfc902f340c4f387f513be34ec2ad8bcd1b1d202e3c88d610e3e)) (q (ReplayFast.packedGroup 6 0x1aac4b94db98f1e36de6db82f905e225126dbc94b05ea259a6dacdb505d20bd44b14db5928a0b844a34db385ea1e3a462c335118936c63ce879b134136be3ce8ce09b5b36b46d789fd0bc627ba6d7c5db0bba27b26d6ca1513f617645044dab84461b1a6d4c4bf099211b26d3c37f066e0f2a6d2c23119c9368e3c78a390d5625542a489509b43117c3b64d9f816e0d9415b4d9d9b3a251c17e89289b3b0bac17489249b372644369898c9b3325542ad894c9b2f28542cb8a089b2b287c6c9c6ab12c136460b6819c9b1f1c1c02e841d0ced363613782730359362e1188d690d8936266b486c29b0f1e5c3c989a89b07132426284049b0305dc0714d7f8992111a69bc7950f26280a670cce11a6d35ee1c1838b130133863e58c6d19c135e651686d3143d35de63689931aeb30244c84d5d82e604ba69bc99916ce25fa674cce914521b4c50d4cc7804a331a69ac0730c31185601280230571184630a80750c2134563cb8791135d3426684855b0abe24da684c9cd0aba24ba679c41708cd33c60bb80e4807f020c01f4ce98da21b6450c4cb19416157449c4b17962e27bc2a78936985714640a9851291a314dc2db88d0983b1e543cb89a0974f09043624b178a92157449948e19142152445848cd8026233246ec9710a9225b246cc6c3117a1c3a45cc1a9117123560da8ace91a316042dd88bd00b9233605788c985720adc12781ce918b0a641768c2a9183121420248bd8d86091c36548b984860732171c29d06fe0b8c55548b58fe62e9a2a0c5411839006644a80189163220445c48ad90fa22d2454c8771161229643988ac912f225c45448a1910e229244ec89b1141220e449889c90c721e4431486190de218242fc86710bd216e447885a90af222c42b485390d6214a420c875108120de441883690cb0e5c58b483590ca20d2018c021006101e60128cb0807f008401f403b804200ea01ec021007900460088078801f003c03c400d801a01e200cc8d9003122e64608018916b22f400c48b1916a0062456c8ad003122a646e8018914b232400c48a191c2006244ec8d50031218e45c801890c322a400c485f9142006242dc8d10031215e466801890a7229400c48419162006241bc8c5003120d644e801880df01bc00c406d80da006201bc037003100d601a8018806300c400c407180e20062019c0330031012e420804a90632104418406590a60192415c8531055204e42d8812901f216c407482790be209a410c85f1041207643188349037218441b466190ae1982032c81d00c9204e40d80648097204c025480d901a012a407c80f00952c9634c86a112ba072434f8b2513a9335e254805c959b009c5664aa3806e2a8a594c08516512ea601b8cd697371fc45cd4b758f3a2dd2216c7f3175109f62a48b82819300ac06441b780fe09f20c0c07d0301061603e8184830701f40c140a38036028a00ec01d036d031e01580c683b300b40ec4409805e10b200fc01f0811135604084d4998b1e4453e4cb1848634d2655c30b19e1314e0448cc4969300dc5a44ba1804e2e825cfc027173d111e01b8446888300dc2204445806e1112221c037088500fe018803e89d7022427544ef811213ba276c08909d902e601180b88177008c05d40bd804602f2149c08705250a460438290833702140cd403b806200ea0d0c085034100f6018803c833b02140ce4a89806e2a2206ec03301b9037e01980de81c700cc07140e1806603820f9c03503e507b601a81ec81cb00cc072441f804e107a14ac0870529067e042819e83e300d40f841f5806a07d20f7c03503dd108e01384228843009c2104425804e10920e8c02503a1073e01281ce839b00940e64ab3810a345240bc0231a6d193624c8cb086eb009c1ba46478376071411a43d382aa1754106c05b06f50826104890110fa083440b82db06220f741e989310c9a27a43de87bb16661724323464d902e08241ee820d051e0e744f588bd12020e641cd807906fa19343c28ab31956276a326c209073a27ac40b830b12d60e5c4c28297062224c41ed83dd05b6083445e890107320e6c03c837d13c619344ef84e119e5205e106828f120221f440b89e915c31fc46294817841a0a3c104839d13d622f44808399073601e41be881713c61e1455989db15c232ae3b884e11a12277a570c81713c61e144ed8209073a27ac3c8820d06fa1fd459789de902f08241ce89eb041a22f44808399073601e45708ce9102d2db601c811295c308241ce89eb041a22f44808399073601e43fa881793be19363c8837d102e1f22106c20d05b60c444988ae114a108366ae8209072e2614480839b10fa08344f48b6d12d60b84528878513b62e044ef8cab0f1d08364f38209072e26141cd864d0f0a276c6ba89df041a32ae4ed854f195606644984d7584120e744f58791169935764f38209072e26141cd83dd07c635743c28cab041b1a941064cab93b622f429e854d0a9e271c4988039195535c624185869abb35744ef87f313d2193632689e29abb08241ee89e7072e261430e8a510f0a28dc6c68cf11a431a944f04d118d32278a687c4830d9134263c88b2e9a07066432c4cf98caa193c0cc857a96db0d5c6788b6d0f761ef45a88cdf0952071402e4cf3858a1e3c061853d13b617e432b4ce9917a24041048399073601e41478ce91202) (ReplayFast.packedGroup 6 0x3814637c5b90f721ef463783ba9c9325e438b89749c8f25dc38a89789b731c4464f4c698f7a1eec3818aa0918b25ec4b889450aa61aac476886f12e61a5c6dc46a7948e231450a8a13110e242c4aa879d0d4e277c2dc83bb0bae0bd46344e458e3a283a353c9550d4e26e41768e4389fa38fe6fd8a6c8d4f242c443869714162e6c3538a109c67284438a8a0e918b23147198e3e9c8306ac1194e3f9c22257a71ec79d165d38ee05f85269c6723147198a469c7313c44fd4e37938a0dfc4cb4e3398ba38447198db69c6b17746094e3391d221ac34b895717361a944ae4e318f1228da6e2c2c51ab637140644e2f8962188a716c17d0c4938ae38b89bc9c53286c38a8a189c4f26fc38a89c086730ce40d98cac9bbb089c3624ddb81420aa2462ca47118a1e743d08961146627ac51685b90f7a1ee46ed83330dda0bb47118a1e918b291c4628ddc9c4b05b41fb4e218022003401a4ddd92be0bd46ee4e198de219da6eec78f0d4215245128a358f0a27e2462c31b118a226c491896113d616e417a87bd0f720eec19982531c46287c34b86ed1c320dc2462ca35129e23142ee8cdd9a46276a51acddd05ea37742dc87bd0f72094c1998c37063631a42eb8cdd0b16161c028806b146a388c28d890f0dda1932634cddd0b721ef419987b9186e0c6c7108e231c4a1a5c37686f718d2245a712c5b9186e243c6e78b9b1432302450d4e23836a32b2710c5b90f7a1ee4129837102a2387e5b8851698df0dac5768ac9094e163c637851a9bbb16e461b88e90776175c3e583831296373c5cd8ddd12b53876154878f013214f428b43bb8f7a0eec3dc48c590fa240446289e10d2e2d7c4d948c590fa240446289b317361a9c4f34dcb9b8e16f42df8dca9c372a1c3dd4e19828e05442c7851b1a3713143264c6f81263572523cc6f148e25ac4a289710aa61e3c3508dd11b69291e5238d1b1bf5385e3c28a0c9c2b1e244c54e138e2a327a6f8ca0d0e2e284268dcc6f1a36258470889ea9a3731bc5238dc91a360bd462e8df09c230bd462e4df19a36348e3508d22978716542798bc29b7b31b44c04d1b92be253c4a985db0f8e1c4468d89571be2256c6388e109a37176c3e5838312960df42a98bcd1b792f0e2aa8bc298df31bc68d89551c1b1aac5054dd39ba625ca702cb5f12cd346e7028c6f1b92346c70686ab143a243c44589ff1432176c6e78b5f1375383668d8e051b92257c474886b12a6256c2ed8dcf16be252a68dce05148e372470689531a3638463c289589c1b31bc7068a469c1f24444678a949c1b1aac3508785142d382e35a89ce9c0b3654637ca471bf631bc5238e050bb6254c704c7851c0f1a845004e059c0a291a315c1810c5531be5238c6f1c0b25843c28e038d42289a700c5670a2537fe0d78bd89bf725546eac7851b9b1a845064c6f948e31bc4af8dbb8f0a1a845124c6f9b92375433d87cb0f8e36ec1c187110e3a1bdc63787690ed637ec1468cc71b9937ee43b8ba5137d37566e48b5f1b921e146ea4df78cea19c412881cc9be71bdc3b44deb975a13aa6eac88f122626f457f8dba9b9b334c5d68aed0f812e963768ba519a61ee25d2c7030f76093c12286770d8a1b2420a84c7174936ee3e587c7070637ac604871d1445291e6dd8a471b9a27a4509897b13f237544af4dcd946e37344b08db312f937366d68dc91be637344bb8c6d0f8e258c38e8dd18f0e25d26e6cdad146e37cc6e88dcd12aa0bd45364dcd9b9237346388df69b9b372463687c70e2237dc6048dcd1bf216546fd86f70ed237f626886229bf736cc4ae4df98f0e26126fbcdb312b537c637686c30f721eec5648df09beb06bc33a4df38dda1ee43dd8671094a37c60aa85ce9bdf13c42924a778cbe29da6f6c38b058937ae6f587171452270448d88951b9d37ae4478913137a373c5104a479b76291c509897b13f2378c4af4a47948e251446e8db91bd61ac44bc4deb90de23b457f4a47948e28544b089fb1bc70bd45c04a479b5a3724523890511021f2c63687c70706261c4da8dcf13ea1c743c389f2948f36b46e48de3148e21ac47487cb18da0e0c4a3894b1b9e256c32f8de98f0e25626f3c4150809378e14c8dc9148e32d44a94a4785ea1e3c3588549148e28446f0c41b0dee19c26ddcdbb12e6377c4ab4dbb863636ec6f0897b1bbe257a6f0cde112a2377c4b64de19ba637246f08de31bbe254a6f2c38f071a2a526f1c2991969378632e8ddf11d221ac4ad8dcf1b4736dc6d14ddf85ea368a6eecc0912b9376e44d8923145a373c4e24dd9810201f43144dcf9b8e17342e58dcb950e2bb43dd4dbb9b760df46e58dcf134626744a489651baa267a6ebca0b13e217644ff4dcf9b9e1e8c4ee89fd12a625bc4f68dd58a7e36ca483c9070022003400788369b9f28dc6e789571b6625ca6e7ca371b9e253c6d9896a9b9f373c4a88db312d9373e6e78dd38d5625126e8cdb312a5373e14c84f10efa196c3bf8dcd9b6625626e5cdad1b9637243e58d949b9736b44d78db10f9537263ce87a31411371e3dc87bd06d62a1a6e2c8271031370e0c0880f105d36ee6dd8a370f0637066da878e9b7f25bc2ec896c9b7736546d68a37179a28dc6d88db90f1e36ec4aa895f12ae253c4a98dbd8b2a21ac47487c70e221a944ae86230c4a13440be876907ea0dac5994dbb85ea)))) (q (q (q (ReplayFast.packedGroup 6 0x256c35289570dda1b1410d831c9cf3169473c895d1d0f1abc4a64e798b4a257c0d887f312ba39e42eb8e8712a23a2473f4e8b8f12251a744c569085a21ac47488b49d0f21ac474895f0bc6254c34b8e7e9cf325740d88e791cff1a944ab4dc79b8e17247434e7d8bfa17e47104e798fe6257443588e91cfa30244ad45a58b4a39e2580c7011601224e73f8a0311261a5a742c14b0cb139fe73e86ed1cef009401386768a6f14dc7424e758046009c43e85c30a3914de04280890a6e19625afc5c30a2d16960d885a51cea2d7a2d2c5a51cee1ac473f4e879b8e386c1b48cd09d0b021404486569d07170c3de4e81805e00ac2944e7f945e39fc4fb86a10f0a288a73fc89512360c6c2f18a0518de279c2a18db29cef16940d886b11ced39f656d836b116939de3ce8a2f0f96225448d837d0716264c73b893f033215d418383f506d22bb466884e30cb139ee0c883f68b4b169473cc6b10d6a27525afc6b10f3a2d7c4e046dd8ae216bc2c38651090611f427645a583621b742d28e758d6239dc49f857505ea270419a8e2314361a845118db31cea178c2a18a0516f6279a73bc6a1144636cc2a78e758f0a27da733c56f16f716bc72946dd8f3a1f2c1c185a50d6227022d2c7f30d6228ba1a0c33f068220242d286db0f4d0d062d383410f550cfe19f86dd0f5106c60d8897d12e2399c5bd4e738e22116a5bdcb7b0716258c4a286a11ba139c657589669cdf144c6e1c40109321082411ce690a3506c600081b112c2285417a8c5d1b8506c60008961142a06c44114e6d89e6140a0d8c00112c20bd45198a15036239b43f889c5066a388c50f86f70f1e156c59c89d89cdb00044b08e558d6228c2721c41b01931594289408b8116032271fc1af1585378e2b385169bbf16e428b42f385e62eda6eac41b0a3113de27b85249ac31e2445f4cdd8f12240a656c1110226052c0cf4aeb87062dea46ac4bd09dd21463c389bc904339b42c348058dca19c2051c82101450006402800112aa0bd471f84fd10a10006000880505ea395417b82e11b6a1e743e5838d071e1e244a8854915d5000640280010f3a23546b0400198ba32b440284fd0f3a00046b048239b66154c4114a798dee19ca402c80514f2284c4aa8cdd1bc6377c6ea4de9817e0b126efc9370bae255417a8a1305320c6c7218a1312aa36cc2dc8a4b1bbd378e2eb8de31bab37546d64de381ce16e42c58e690a2e36ee29e8b5899bb25543ce8de9036129e63ce8dbb18da29e44af89951bc61e244fc4a798f3a36ec3e387cb070631b40d88cdd14f2251a736c1730b1d39ae0c08813105d337617a879d1b761f2c0d886b119b939a60a28093017133765c08cdc9c87159c7214e2f93021fc44c94dbb8bba20147178e6912be36ec4fc4e698a7a176c2eb8299063639a44a98e551c8539a62eb82f50d4239a472c8dac9cd30a6418d8e4299bb0e0c66e4e438b7230dc28985170b16161c04c8145012604bc2008499055201d4033833309122a1c3df4cdd871633743f889b50f1235ea0a0c299028138be6d98e550f1d37b63c489b499bb264c3c489f6900b201466e4de98f960e0c4dc87f11b831ac45084cdd92aa390c4ef433b8dda1efa0a0c33b02810c7e19a831e900b1e744028cdd18da251c708898499bb33744a785531b8133762ee8e1119b920163ce81b1100a257c71787cb0f8e0e0c53cc94b0fe22574408c7171bd120167188db28d4f0a746f641b190221a9c18d8d1512fa25c44a281b105fa361230fc0ad02ad12de2b98e52836323ac453886d12e206c42d285a70c3e31b43e587c712c60e3c1c687110f1223744b684b7100a0cfc3d486cd0dc21b5c4b98a7912ed187e2ee861f12da1e246e041b191d6229c43689710f561e9c583833f0682399c63687cb12c60e3c1c681b10f122372733c9450bba25b43c28e658d4225d2731c78912d9231624b84ea82ff0cdc0bf462b91da0034008800f10c112463c289748363231440a81b1105a12443154e618a9227ea6a2c5a11a89397e6d687ca9cbb16645e74e5b93da39663c28a009c9f053c08a4e1d93c61c5c4f348119022258417a8e4f10221a9c6e1cbcf0b260cf44f582991c39204672786a710222554428c2f51b8516b62d6880f10a1370e4ef833d05322f3c2c98e1c90231a9c18d8d151022370c6b08e550f95395e00788529cab38bc6da4dc38636345417a8d618f962f3c30f878e995b0bd43c788239a4628da408c31b0d4e3454408838b128e235417b882307160e341c78aeb928e38bc19e8bcf0f5216943e386cd1ac2251c71788a310d2239c388880b12b61e244a884b7100a1b844ab8a798d8a22e433944b7904a29e4063c4b7011f14ac292808f018d23561c589470f1e208e2a48e04836320140d88a7890231a9c18d8d151c9e0bd40004661851a1dca258c5170673164c5e741b18bbe231425885a51b8618a2046c41b0cf100061c6838f05320cf45e78d610b26169472a8aeb195a0ce415488d50362204440788230f1e187c2ae80a3000602343be80010d42198440587c69cab0cf447f8e23121a1e3c29e855b11f6394e20d85129ca310542894e4f8d4e291c4aa8e4385ea390a726c4b70a49392e2f587229c5f1774702c78912a1291e2d08bce918b177c71746a78636291c353897d10de23b44bd879d118a25ac2dc83bb0bae) (ReplayFast.packedGroup 6 0x5760ae815f0f95068e19e87a880ab150c3c7402790b6009634c801880470c0415c400984ba0022010c1a503460a9a004c2590795001e003853d00121e3a005c35d05750026013886f05b61852003c023004a009c43782b9004221dc0058009000e0154435830f10be30a465d88ac8c5b1664316434389e61664282423d86860a9c11e83ca8d5b0ccc195402790e6009c44086ad110e152443a48678f36176c5b34027804e219c01086ad186e21f4443887710e60b7462e4ddb8ace14626ddc22f066134b63cf877c986f159c65d46ad800e002c00486ad11621e1477e4bfb8aae1e3a5cec26b0d892dee14b82dd1bd12ab613a83be913708bc5564895868e0f2a1a2c3451bb521e638a8c9c8d5b1ab443e854310e621d6010887705ba1e3a356c02710ce15c465d4027804e164c356480f8f962c642f746ad8016002400386db115a36ec5bd4027804221dc0138c2910f9009e677888700160024003802700461ab441b85af1b761452356ccef110e002c0048007004221dc35688970f2a312a356c5c3186d058e0ea8d2c80431ab40118025004221bc1a882ba804300840b143938e3e20520b1c00b0012001c42980558d56331c445405387260b140b187ca804321cc170805300aa008443c880f1842221a407c05500a621cc1708b71004221e4170800b0012001c44d8d1d10bd00860058009000e203c00c8875112a226c42f82e1004e00840058009000e11ac62f88b108721a6442d489b8622388a44ac2e116e121d67748886901f0b840058009000e3b94188887510bd01560298eff113621cc013802100160024003802500aa0a3c44a8887101e218c27482131a0211a4139868b03e9225602a8bd50aba3bcc43340558f22002c004800700321a9402a4875804e00843c78cef0a7a3b8a407c7910d5201564458c4d1ced014e356800b0012001c44b8357101e217c5ce88950fe239d402987bd0b6621d2029c87d013e156443e805300aa1ef45fd85ce9ceb1ef42e1887599de221a430c5b90a35203e0058009000e0c447728b9d00311ab64398eff10ea3b2c40788671136002c0048007112e3bdc43082e11cea317435688869de70c4477246ad83320024003800b1dee2184170838b053a008c01082c5017e042c77983110d5a214a73ac009000e002c77b886105c2226c1c5829d0046008473a800106220b1405f8b71022139d6003800b001222b42b88e74901f002c0048007112e226c1c5829d05d63bec4568ef5110e203c73a4efb800e002400588971dee002c00480070db6218277ac00b0012001c77b8cef10c13b2e43a88731d9621bc77a878f0a7a008c0058009000e009415c8cbb061a3bec43e4ecb853a0cf4170878f05522f3c29e800b0012001c2c9850116f622b2711c0230042388a41dc2e118b9203e2b18eca869f203c41d834e973b009c01286a517393bfe0058009000e1dfc77ec85b004e00943498b9c9d33027c74c4efb8ab2217a77cc35706513bde011802506ce0aea77ac2db05c218544374d5786a20ca21c7c79d071e355a5fdc00b0012001c2c985b317f620da779c023004206642ba810c82770f3c09d83ca9de3078c14182769ddf1fcc3de4eed83c20e7c16c4d5b8722356c3e44eeb845e1b12774c00b0012001c2c985a1186e22b263fc79d18fd3b9e0cc83f89dcb00840128ede9dc7221c274846e9dc305e40b9832c9dbf0a3c10c4edd8b261eaa76dc07508853b661a382a89daf04540888169033d3b5637386c291ab11ac46a846e9da716845834ed1868e1eba63bc53f18ed3b3e262858e9d9b0b9455a4ecb956a2202764c10b1d8f05b40cf4cd7856e0ad43dd87bd0162094466b4ec585fa1e3a761c5630a2d3b0637886ef00b93afe05a82b69d7b016402b870c9d770db41b7805c96e71eec3dc867302aa2dca75cc35f06c2334c02e84a70f713ade274846c9d6b0ffc2234eb3868e0a9a758c149065d3abe123832e9d5b0cac198824506f53aae195824506613aa6195832f04da3592753c16d03353a961818b169d4716343d189a29d43072437886ef056a0ae40a8805c9d3f1e5c74ec58d13453a6e485800f001a228274cc33d05513a5e1868b5081bb05bc06e4e95858a09741634b0b8a2e14640aa8b0a9597367c5654e93807211aa747c41701913a1e00780110065388e0cc81149c0b179c3914b8985ea388a5bdc023004e1472434c4e11711204620e86708dbb139c32c45eb8fde1ee22d6c28d07ed0cfe04880b884370a343b741418362086c258895d02821e743e4833d0f3a1d4c3d4414192ba0cfc2d685d70706252c1c5894712ba228c43488e7067a1e740a082f7124a1e244a885eb0bc6254c36e8e8f129d1b760cc87a912ba1b64368895712b62dec36e414182820e2c4a388a310d2239c74785eb1c091b6e2ac8b588283228c43488e7028116b629e878f05ee24942ba8e86867f25743ce87c7071620444a34141867a1e7430e8bcf0f520cfc36d81410b5a179c6f2433983320ce432944b184361ac474882f5067a0a6415480990962279c5e782f505320cf415485011b653a4629e8db29d1f1e745e7833f0b5616a46f24e8d8332194a177c2ef176d3a26278894e903f16bc28b45ef903e17ba73cc403098611026dec5c90f7916963ce8dbc84371e7414c85a512be257473c894b07060cd43e487110e2a)) (q (ReplayFast.packedGroup 6 0x2f22642c4850b0d2b6629b8c85190e2b64472857511fa1abc48d86f70d52243a643cb710a6d32167a687b8979302147a680891792175c32887f311f2246c6518c8497931fcc47c89231e9a246c034806700d62eec4878f4b070623d4604891706760d7431582f11791320e0448085190619425e4c78f179214f44728c87185224027a6c5b30c813d2e4918bbb121e246c034806700d630243e587cd122e1e743cd87110dda23d448386c50b660cec192858b0c6a320e2f881eb12092f265e48905190607aa5e4c56b1791328e61489010d5e15bc47e4c1b85ce306c17d8ca29e931fc459f4f47814e042a7a2c7e50f793d0e34f88fc993704b41974c4f8c822b4c2a48543189d23b60438085010601a416d810b019a23c40fa82e905ce0b8447488f9193623b27a0cec511c92efe2a68bbe9e7f16643d34f3d8b42329a79ac12d0b1d3cce2d0885c986307d41094bcb810e02145e54bb99a6207b20f5c51f01120214033806b0f863ccc48981eb0a86153c2a4854d1202239448588fd0a6e2b744878c310ca21a9462b861b123623a437187ef11f2247c3c88bb91e6a3ce46788091103d3ce6043808303ca0c2410b4f35810a020c034806700d6044c1878a7d0c5507ae79a88fd1e66244c28f8087010a020c03381eb1202015435a82db180623a44728217022a044c0f28f389e7704540898f398122039279bc6cd0ed907ae79a88fd1e66244c28f8087010a020c033878f0d6a0b6c60181eb11d2085c472801503ca03940894f359e663cd4489851f0112020c028846d08de0ffc211878f03d7021c042808300d2019c03582db1806239408981150122039405a883503d618ac10b82f511d13cd6044808315ba11b42378901084e101c2788089010a14942eb85dd121619442c985029e67147c33d8089010601ac34f8f2d11f93cc605a85169e5f077c1094f2d88da3ad42374f2b8dde104c36184cb08093ca61cb8f27028a2a02793c2ff056d3c96147876a9e470d7419446b98d9e1ae2790c15317423c7e00a80ba9e3b08c43644f1585720ad40a88f149e370ad478cc35906b6017278bc2b9056a19cc33a8151094e3c56129805c9d43244c7508672954b1aec1288aa519c93c4e117832904ea1b12788c32b06620554122805c9e1f0d5409281569e1b12a40aa805c9e173c1c2e48cd116663c261af87ba9e0f1ef43dc836116653c16543836f0f793c0e28d8f018cde0aea77fc4e90ade193a77ec8f1001e003400888a49df71fc4767c28f0ee521663d586218c420f32371c4e90fea1962025c04b10b21b8a75ccecf0b15217e472800f0022003442f42c3852e0b74161471382a202e227bc71312ed0b1627b82c3058a0754061893a89ef27cc65f899e87fb0ff427b4007800e3ae2565c00715953aee0038eba9cfb001c73e4e87800e3a1a580c00716013b060038ec09c37001c70d4dcf800e373a750c0071d412dce0038b729617001c58543bb800e0eea634c00718d1372e0038dca9c43001c7104c6f800e31ba6c7c0071b1d2e960038ba49b17001c6c54da5800e3692037c00700dd36260038d8891a3001c468406d800e01b2019c007006501c60038070806b001c01a4037800e00da594c00716512b860038ae099a7001c6694707800e1c1a668c00719a133960038ce49ad3001c6b44bb5800e2ed25d1c00717452cce0038b3295ff001c57f4697800e1a5a45ac00711692bb60038aec9737001c5cd4aa1800e2a823eac0070fa92b1e0038ac680bb001c02e4a9f800e2a7a543c007150d2aa60038aa89deb129c2104d478f36351a73bc573017139d62b9810c99af12642434cc784960a52450c147025d17ae2e185ea906f1ac435288530392215a401c007006a00cc66387e70fe622744508cd710060b641cb837d0f12210471e88b09007001c66387e7113a39dc00c806d00de22944018841078220dc77a8ef71cea22746dc86c49def090c1194ef586ce335c15a4e759c26220a41bccd706ce0ad40038cd71cee0d9c037883504a20adc711885703922c04149814b07e1200e66b8cc70fce22743f988a11cee00641b38b51056e001c036883510061efc0a98e7506fa20dc59787c911621c5c3c2885a906f001c41a879b106e2a842dc81c5115a214c2a98ee985d21e3a73ac00716220ca409882431541200e73a88030e2a220a66bce771dd20062663c0071cee0d9c0378cc719ae0c2c149824d0f75335e6638367167e001c41a82b5056e09240a98cd319ae02ea779c2510569331e0038367106a3bcc73b80190f762c046634ef39cee00641b38ee507f63ba618586b110a53b961b3814f0f793b8e0a583f69cef39dc18588530fe20d9c3dd86f70d56215a765c14f033939de3f883671cee0a3c14687bb0dee073c15a4e77800e1fc41b38b2907f5326e1858c9a9ceb1bb442b86e71c471a9400c4de98f7a371e0a982b6998f1a9442b4b0d800e2c32401c00700de220c6b28803193932ee2ee8622986f1f943dc4b9d8e521a3a5b0c4e908d112d629484b50a4d2c363f98dc6911f0c1416c488b8e7e3baa443c7a316c1037e0b780de91031d6432a487d81821794609487783de09cc5ce487589ea178c293487389c21da2437c17d1a6521ae2d08ccc8c2b0e2454a425d8f362c32003c007198e222c3498787111d09662788528834b161c0afc4cd0d85) (ReplayFast.packedGroup 6 0x323e2ed85970c452ec606a890b0ab62ec262dc8b90651315e05a851a97a736cc31549238c82243c36686ed12452f2e2ee852a962b004c05c4ad98c82243c36686f71247013448f48f58bbe2c52476c015025d1c8e2b6846e809b013448080d51216168447a8bcb120a1c8c48d80d5121619044878ccd080e1ac452e88e88e470354485804d120223b447a85a117a6248c3f58ad90e452f4e06a890b009a3cf44804bcb809a240406a890b0b42329c64c48ed91da035448588f911ea013448085a10c82243c16d87af06660ad40e482f911d123d6476806b00d2019c31582f111f20354485804d120216845e787af11ea0ccc5e948ed81aa242c0268c5d12011c8e47a87970f4d068e3cb81a2809b0354485806900ce01ac62d862b009a33bc47241eb8bbe1c8a026c04d03d6315c320890f191e06f441a80a911da2f2a647c1eb1226315c04380831c3e0864320890f020e323a70fce3505b62f2e035806900ce316c3158bcb1c3d38d662b80870106086262dcc570c82243c0e48c5b195f02d4640c30f0571316e320890f03d6244c64780d5121623942ae8641121e315c0e48c5b0a1e2f3415c4c5b8c82243c52e8c56809b1904487841518ae2974320890f082a316c28d8513002a07ac489804d017215cc7a14c5b8c82243c20a8c570cea32045e5c593194e3b445e787af124623e447a833318b62f2a0f5c77f03d532260e4854786160ad20f5c0d51216248c64488fd18ae19044878087010601a4033806b0f0a24142a381eb0afa3ce44788bcd043207245ea862a9913315c320890f01aa242c034806700d62b7420d857314ba2394677862a98af23a435a88fd18ae14f42b98f4099070e141614c6397da248a627c54918cd31160d481ce987715cc28b4c2d84621b12601c0d5121614f42a98c4f1e6224025f8c0b505752fa600980bc97770dfc5f44b27861e15cc05a8d1695b30d445e549178fce2cfa320c641164d241e14b82c68c8332bc035806900ce241c31580d5121633bc47289070c8223e4331804f0d5623a41888ad917e1241e32088f9010a020c4838901122e2ec43c7869311fa0b6c4898c0311ca02d42b98114922f03544858085010614f42ae8c62920f035448585531776247c2d08051009a13f42ea864111f2021c0428c3b06a230b406a890b0f2201a4033806b06fa116c3e587110bae176c483858b064e329c64a86cd0d8a245a61dcbbb123e30ec47886930f0e244a61dc0d512161e442d0864111f21f0c043808500d2019c15f83c118720b6c5e883f09873035462e890a985b2f341f84c19861a3afa5ddc64111f2198c60c8f4917752f6e2ee8dee8c83190406a890b0f12241435586930a9223a44898f3917b52b6656c81d0984f14fc71a4bbd8b2e325256cc087010608640d3821695af086410b81a703a1190647882e70c81110e20184428c830354485878f0d26152464489128a6f1b9c3dc40d581aa240456b88fd0ade190404280890ca214dc03580671246320c30d8e53121e2b6421c8b278d26244a56cc0d512022b5c47e856f0112020c2364537811203544808ad711fa15bc041846f0a6e1fa448d80d512022b5c62288fc95af14dc6168ad9123e1e4456b864101aa24040448085164e24142b18b2b0ca12cf61a3829705512c9e5de80d5120207ac2a68c2695af2cf448b8ad71876241461c89230e3a2c9a61dc53703d630b649187e918a12b5e5de80d515ae2402613c57117b72f044724b3d8e22314404480870d522cf25dec53711f21fd4628453781aa240429b853d0ade23f45de8bb111f12ef606a89010a6e2b5e2b888e50a7a2f02320c0d5120216bc32040d581aa2ef4044808500d2019c03584f109e6241456989070ad617c432840d595ae035447c8bbd17b615d45d888fc98471f2c0b085269763021c041806900ce01ac3c7869f0d521ad416d8913121e23a45d8821911e20724170862a97b72b5c06a88f9185a248c5de8ad9123e0214041806900ce01ac29b87f5123607ac5698c83120e16642828099022a0c445a9c6b111d12b5e06a88f9185a248c29e85370fea246c0f5855715ae24121a4c3490b5716ac3d540d5977a03542ba88fd16a62f6a06acc2d12462b6448f83c30f222ef427e8089010a020c027804d03d6241456986510bae308c5b387cb11e20354181810d06f6205c61d4c238bae07ac48284fd010a020c08a81131846309a62ac7910f95306e0428083009a0454089809101792d4e5de8b53120a150c3c78a6705f23d3c4784b53977a0224041856b18362fec5a988fc98830b9c1644c2d985a2ef462087ed11f21fa448d8c5514ce23c43588f4f9e7223a2620c53d0a8630e60448085120a2b4c2fd8650985b2ef429b857511fa31445de85370aea23f4044808718592ef67a789231882239461c854518522ef43c74f4f89fa310429b8c390a3e15ec7a7891b15b2247c3c888e50a8a021c0428c290f1e23e416d83f91a023d4e1be8c8a87231c6c1c8845a988f021c04186990d62311a726c4b91c993d460e182ba9e9f30e447285451e9b1e3c6018c54988330e44728545010e020c7a687f512361a94487878f1d8a2d6416d8c4111d13d364728c2911f12de62038b789e9715643c74c3991ca1564482878f11ca0bac61c4ca38f2e0cdc3d44c8781760aea5e4c71518fd2b6656c87e50fde))) (q (q (ReplayFast.packedGroup 6 0x339264bc04d1ad12ed60268c96974701345da4b9b809a2e8a599c04d16652bfe0268afe8d2f013434b48b5809a22d2576c04d15d92b360268b9a954301345504ac7809a2b323eac04d0fa92a8e0268aa295530134563403b809a00ea01ec04d00792a260268a8880bb013402e4a9f809a2a7a543c04d150d0d3e0268aa8847f08fc1a74fbb8e6610dc3474fb9809a013c0068011001e00dc3474fb78dce1b1a7dac04d0b7616dc02e4fb3829a3afa63ec54d18f92b2e05a8aca9f63093c0e84faf84a20aea7d6c04d19a61c2a7d5c04d03922d8c33a84a71e293ea6518838513813c660268f189597013475f82b915963e9e127815506ed3e96058830d056d3e8e2d087aa9f4318b44a94f9f809a2a1c36248818eae220272bc04d0022395a7cec04d1d761bdc6734f9b82920b927ccc98f1f2f1a644c94d6f82f235ba7cac0150026108c02d81d09f27145c28d856f08413e4602685c10b8a01727c7c5b70b1d3e163bb85dd154d3dfe6f48a330f2a28226f4c7910f36281a54bca2f0f2228c23dbc04d1e0a3dfc54b86ed0dce1edc54386f50292054c2e48f851bd20cbc2c682bb0462073c185830f1f223e3c3528a310f3628127c8c6e70dda3e2a7c7c9bb181e24e27c2cf05152e1b9c3768f851efe36c44d78f8b8efe28ea54bc04d1e0a1eec1b68ebb06ba126c54b8f818d921b0c1378232952f01347c58f850f760d747828f7f1b6226bc75d849b06da33440aa8367002604d436486c304de1d047c48a9703421e043c187d901c205ea54bc04d1f0a1eec1ae8f0506da33444d18f7f1b6226bc75d849b0d861cac7c086c904de021c669899d0aa6164c3bb8f8f152e0ae27c7c30f1f193e2e0268f850f760d747828f7f1b6226bc75d849b1f153e3635889489f130134007800d002221027c2c04d1e0a3dfc7c28ebb0f6e126c7c44f8b8fb61b0a7c4c6c30f4637243bf8a0106361cac34c8f809f0f09b41194f858f463c147bf831b0f761b9c7c08adb1f071a944ff4f8193561e8c5024f7f809a16f42df8ebb1c353c160268f050f7137a6026835d1bd2386a7bec04d0836394c3388675185612a4128805c9ef7130c20184869ef3005c24082349eef013423e805d0b6a047c2c54f75837a36327b9c6530caa15a427642e582de0b927b8c6530ec619427b7c14b03353db60bc81710b153dae092832e9ed31a4c4ba4f678b262eca7b2c71d12ed3d8e17589629ec313a43284f5f88b625ea419c7f51e49206e40d88329ebb066432b4f5b80aa25b27acc0390af13d5e1d383a50c553d5614683fa9e9f05e432a4f4d809a1dac3b4828d09ce334457687c081b303640364f4782ea025a7a1c6cd194d3d060c786569e5737f43b84ef78b26329a776c4bb11893a66065806c9d0f1e445b34e6b8d2225e2720c241052138865b389629c1f013431d81971ad21dba702c593192936be0ef821497b714fc5ed4d77899201426a2c5a119292a96026848508fa0494096805d154a01ba671c791169532a62cc8ca698e3175c6044c6d8f221f1a631c85d12ed311e4b2829d12c530fe24d8488987314fc2ec8622983716442c38149025d301602b85d485cb0254097417f85ca0dfc0bf4c03809a003474344f792f213dc4ba4bd39a8a277c2cc89fc976312ec24b84ee96a712942ea4b2d809a003c008800d112d2b762238ad988d611b424f842295a700e410c49238072085a48fc273009f013402743418f2e0d02258c1f7096105063e1814080030a7c000491b85be32a2489c04d028a0172258c7c30961050614f814080031f0c000490f8f3231c2485c79d1aed24162398f2a92030a6474c48fd80fa39aa47cc88d1c1d23c618d8dae90fb1e7467146b98cba1ae22a2c54510f9204637c881091d3153c76248e58e3a327241ac543180919063cd8e0488871e7463640df860a3bb206ec56316bd03561358e408113130c221408783523bda042c09501b9020e23584bd08dd01ae026800f001a004442d4069809a003c00680111151019e04a80de80a30134596404f801e3882026c04d00d601a4033804f0c560bc4026806b00d2019c027862b01aa242c61c890115a609f4482404d976223f4320890f009a240456e8573106a14f44728ad91e9a246a026c08511d223e4035806900ce013c315804d123e014448d8c3905c2311c478404d809a1b3406a890b0aa613f45d888fd00d601a4033804f0c56022404380830f1e0b6c17082f7042e23c447281e51836244c2b68699120a246c3b9876d0fd61c446314085810a247c06a890b009a1b3441a89010aa601ac0348067009e2f4a41acbb111fa190459c890e810b23e402886b112350146044808715b21fc43b9404f980630fc474804f05f223e2027c641121e01440e1804e80a302145d888fd0c82243c41a840f0c82243c0288670810b300c61f88e905fa239417488f105b6021404180cd1e8d0146027864116a6243a027cc0305b61904487804f00a20ad4339836715b2248c3854c3f98060b6c320890f010e020c61f4c0398061e3a569c51f15a62ec447e86411c86243a79cc38b163d2d4e56c81c916a6246a601c0d51216157460188e498a30d1c621c2dd18852ec6320890f18a203544858bb111f2156c56c806900ce01ac35a88e916c62e0c3154ed18ffa1ee271ac3470c59387e13e862a999b0d9c64cc7f10f75) (ReplayFast.packedGroup 6 0x1cac362513382ea300a898c9910da2264a897c5431815436e86d89faa25b091415d512b8b6a0172894c7872209449e4f484f113f1448e4f2912313d5318e5e78c6312f1449615d82b5060602ea891c8e513c544860a981550575441603a9104a23f21744d4511d903636f288dc99d13d605044b551198ab2150c49946978fce1a5a88bc29d1995445618182b8a22709143644d0f844e343c007510f82ea443a711ce2310ad444619e833712cd443e0b8809700d9443651286a112bd442e4d29109960e26ea811c2752045441e40d82b6a20b01dc1e05103942615244fc51018f060eda87fc07502e219342c850b7851a42da87ec9e521f701544fa50f98d9e1e9a87bc14902e204ba742ce850a2d43d678c82baa1e71e4458e50f186fa39ca877cd71001943b634c8a30a1d72634175893880432ae486685868013008400450e99462439e34c8a26a1cb206c61250e38a9a150c4e34e479c8e25f2870c4990802107a86fc699145d12c64d68a3312be12c44bd50dd90360aea86dc99f028225b218fc299063d436602a89f8a1af0bc402a50d5937e23944de50d393d625f4868c6db1285433e03b83b6a19b19342008070a187430c2c44f659eca25d2865c99512f627e448d8940a193265c170897ca18f26ac862c1a312f1430e84a8516a1830ffc22050bf94561c7451250bd934a42ee35289aaa1730c3c15b4a57801a006251fca3f14ad42de3f8876e8f431e843ce879913511e864d787a1145942560499094a16b361c4d687a1145542ce67487a8a16326ec1a38972a15f1f2c519452f8a5e1102367cce90d9e2872856c271215708ac0d650a9875e0ec400746cf94561b3c51750a7943e42963528a30a13741ec84d50a38d562542850cd150f3a26b284fc7cb0f9241f438b907ea13b09d413686c4a137421c51950998fea1dba82cd05913d5425e0bc81710b1142560a2812ea12706b43c181f2a123279c27889f6a11f2bb43df508d9036422e17f82b4a0db41b44f050898bae2d2a843c7910f3228aa842ca190e3a285a841c7e90c9d420651989f90bba284a837d06f13e141fe50685dd13e541f651889f70bba2842659ccb31432197c50b5079a0f227ea83dc7910f2628b283cca1510d627aa83bc95d0d56286a730ce61142941d63df87b906ae1ff2839ca2f20e31a9450e506f8bba282a836c5a1141541ae15a82bb061e02ea834ca2f20cf1a645125065893e107a831c12502a20cba830cb5910bd417e02e847d1ad13dae78c8f6aa0bb05bc04a80e4a0b7016402d83789ebb1fd47ae50598aa6150c50a85f113f536f60e4830b057922d63f98dbd1169407e007901e8dbb1fd436e5057893e129432c50558506414e1cf83f8a0a32a841b485bf0b6621941cb812b07e60fdc183819ca09f3ae4326858e9a27344c28d504d8b7231a43dc86ed1602051c0a8904b9d72163c326851aa093102c23484970809411e02e881b1ff141160dd8dae971b13a45c650438ade3df2820c5671e6140fe2b3903b016a145c2528cd31d7640f60e282bca07702d46ed503984e207b281bc37508d13fbe3f18feea06b05cc1988d6f048a08d2819c5651ef940c60f082d8a05f18d43188512a05b0a0c1074901920224ea815c0d105b110fe21f8036a05315642ab892ea04f0c2401f810ca04340748105025872e0caa811c2670edd40860bc84cd04ea407e006801111394076266817904ea003a80dc7070ed9406639887eb0fc1405e006803691630044006800f116140563588958a027054c05d501180ba1074289500f960e267a806c2490525402e2b88f910a2d40260e182b8a00f00fc0895005886a14ea801c55317f140064b0897d14ba287a7bbc5f71eed3ffe3978ffd850a1db27fdc26505250e4e39083929ff302c415b4ff786ba2d1c15b80b116650f163c885a10f5601541e28b2e90370d941b1805c83f302cc02e41d98b16161c092847d00b900261a3800907960a9c11e81f903b2206c00e46858f220e1434287c89feb22f406a4d6786be359a7a2c5c31e893fce7f9892d05ce24a27f9c2fb05d62602753c6591d4e193a7f8c7a10f3e26827f7cba31fc23fb63dd87b90b963aea61cc595187108de12282369fd70d9c15a87bb167e094425487089fd306f433a4fe78b8a325a7f2c1bb05693f8e3de87b91fc31bf475d4fdf8d3227ca7eec22d001d3f6e2e18c369fb32c043df4fd7865e05c40984fd586aa0d4c02e4fd38f7e3f461b0835f00b93f3e3de87b906c22c027e6cf0717460d7c6694f078fc63c1a5e3c2b5178e0aea785c7ef1e153f2e4a886ab13e13f264a882f913693f1e2f18bbe8e4f1f2458c87269f8b04c402e817106be3f0e112832895bf15fc60e8ade9f8302a461d4fbf9f7a255c3508a169f7b1a4c35589589e372874786c6ab12bd01360268f0c9e2301347884f15809a3c5278bc04d1e353c2e0268f0a9e0f01347834ec1809a3c5a586c04d1619001e02680069d77013475d4e7d809a39f2580c04d1601224e02688929c3701347604dcf809a386a6e5c04d1b9d2dce0268b729617013458543bb809a0eea634c04d18d136960268dca98df01346374d8f809a363a5d2c04d1749362e0268d8a9b1301346d24d69809a3622007c04d001d0036026800c802301340084ae1809a2b82669c04d19a51c1e026870699a301346684ce5809a)) (q (ReplayFast.packedGroup 6 0x266c2ab899ca5af0be417d8924a5ab164c68952d3815e146a968d2d103962a8419d52d1849e1bb40e18ebb08fa3e028f9d1f312c94b3e0d88f8ca59b17dc2c54a6f8ae629ba965c0cd00654b2629e8a3714de2c5a963c0b105794b164ae92c38d42288a368d13105d22574368895aa58325a41708982a57f25ac1708984997f0e2c1748cbea53702dc94d52bd85ea0bf449352bb8b5e47a295cc78913f54ade7ea9024a56b426c92a52b386a62a3a42ec59310b94ac67da858aa55f04941bd52ad938e16844e652ab8e720a1c13b52a993ae10a44fc52a78e6e1dba952c3ab0752003a951c33104ee04ac00752a1968e072c5504c5b839a093c62d529f9e320caa94ec5930f4d4a6e7da851aa53310c420252978b16161c092847900b94a560968ab91d560cac2c88fb52256055424d85d49cef146c73b851294f729ec0384d3186a634c491652938c9e0fb43285279917249e40e65291861a411a947c00f00220034458854d10c54a363978eeaa25716c4895528b8ad63d72944c4830e5a1b0a943c39924b54a162d78512a507144c28d80b50af94a060e58676a4ff3aac7da525988fe0042602c05b1809493e92c8553249d49f6195832f04da08d293dc24f06f549e6127832ca4ef00440958590a4eb1ce43f052738bba276a6bdcd7b1c6d46c601f91b0a4e33aec90d526f8b5a0172936c64507ed07564a781d5130949ae1258276a2c7458c4d64a758e5629d2934c6d31375499e01b80330a7549967ea832c95830d7c560526393a2155c4f1513f9b320ba489f5261844a0cc292fc5f30bee004292ec98b0b42261290ad215141d496e14383f6a2cb22848b25259938e156c4ef510ba21626928f2d1e50f8d495e1108328a4ab1f2c9218c091f51494e4dd8b67131949460f08276a49f155c4e64a5594aa493617382e91295492e2a689b4a493098c194524784820ca2922c4bf099a1dba921c9bf16ce2642920c821034a467c008523f850648e291ec1511d5948ee0cb86e2a473076c13b523792b21c744ad51478e721fac8a350d1a1a227aa91ac5870b161264092805ca46726441c289be914b00cc01a82db05c20b64452523182560cc2917d0ab03d2003a916c22503593ea67d48992a4571fd467c5229937a0e144c7522793a226c45ee8982a44b480c4f34fc380ba0d4c7e15223844a0172910c2310661349678c8d2521e9487e1a88c18a43b26ec36989bea4370aec08382b4a433003c90bc1db215548562d089e4a427278c2a189f2a423288c4f18a2123422172855d0ab001d483e4e8854d13e5321e1a88e97190d420e2fa9082a41b1b0c8cf874c9a6b01dc69a520ba2d2145a904d169209e1934903c075212931668cf81a518b148168d089e2a35746ac4fc5203945e168450851a1a34228925f7c79d17dd2ece1998bb2a22334543d59111135e259460f8998a4031eac88891ff92ca312c4cc51b7a22246dc4b251fd8f561e9c66486d113562c1c4e051fb836226ba8fcc99d13660e0c89151f78f0e265a8fac71718fd47ce63f8966a3e3289c8f7c6a112c147b650689a3229a26e28acd1590abe153c4e451eb93360e0c4d851e98ae23cc28f2c7cb23ca452a8f3c04f18060b628f2c71d23b1478e2f88586a3c30ae41f282baa3ab206c2a3490b921647544d451df8bae33828eec9ab028225e204ac095006538de71b89aea3b726b44d185a1133947664d383831379475e0bb816f0b1138e671c89eaa32f465c3e351d5981226aa8e9c0b30a2d474602e91cf8166402a0d2c48303494736111827f04a9216e42d86a110a5057e241815ea397268c2ee899ea39325f417889c49c5738ac4e051c786020ad28e2c24b06f1470e8058318a383120c2f98586a37f162c2c786090c9946f6553893ca23344644ed854f126146ee00681232373461402e51b7868e26628dac5f50fd2469c8d9c72b0fc1354e0a38d52a3630c4c0854ee382a23b8a8d7c0ab21b946b64c28a67136546ae4f785a113b546a61f983f706222aca8d3c64d22f218243f04091812200ca818c3012061469618c88c8a34726343528992a3431684506519f8d8609bc364519d8f0e22928cdc2e105ee24a28ccc9a5193e26328cbd1970e2e264c22189aaa32f269c221898ea32b06e4107519383b606b28c8c00d00d6003c8c7c69310ad46360dc81aca31739d40888311033d4626039874ca30f26ac5e78978a30b1d0c11186c4a30704a40365181838a0ad28bfc98d0d22264a8bec691138145ee8a087c6a2f3131c326517786e209147cf517593320e144bf517384861b128b8c1910dc545be7ee86c4a2db06fc0d682b905a207ca8b5c2270d91459e08f812922ce01728b4c58722b6163a8b3cddd00d9459684a82baa2c70dfc4ca4c47996e311a8b0c9f5141e452c597515f871626128aed04f1bbe456e0b99094a2b324cc2a6892ea2af266c2ad89a2a2ab26b41c58994a187162432881672185454e4d28383137545466e18421094a161a8a7c9ad0706270a8a6c71d18fd452e4d48383137d45262dc8b9ea28f0a1c3b75145801a04ba885c37f1375325688587ab192a33228a1c7c92283450438b871514414506511871d145144fe4c1855b131544f64c682e112e544ee11486c8a1ff05e487f513791ca41fa76dc789226e3b6c1df5139810a14ea89bc789077e05d40bc853aa26b) (ReplayFast.packedGroup 6 0x19c4a2ad4550ce5310e19a8c42a8db1ecc6948ebaa8bb51744cf546b893a1c22a34c1cb0ce5519e261846c8d3b1dcc5a084ea8d371a74351869b12b91a764ea869d12995196a3081c90432085414181f4a8c707248e3546183863b02a2fc4a50ce151765db89a8a8b7327c4c54bb78bba243a16fc2df176d516605382b6990307246405457835e310a562c1c3158951568709453a33e514604386c8a89f454c3e442f385320bca766c37f053a3b329adca0b26b628329a7d34f13c14f269e48a248177024c0a280baa89b0adc081909502e20fd2a25c4a909421dcaa24c8170215511e22384689b8f0d946e354458d46255aa21c01528121642940d281288331a49bc8eba8b5716ac9794fe19fc21ef2a1fcf3d141950f665189bca877068c4be5439a3ba28c2a1bc27103e950d650d8717143d462603a9188a86712a4387543193d627ec5e28942a85f466450f4a57801e295aa16c24904960aeaa15c47d0b62161aa14cca31389215e0068856a84f069c01a5109934a41b48844e899d122542a12c7891309457e8af899ca847130c7cd542193f61c744fa541f9eca25f2a0ec9d30e3a2762a0dd085143d50664f2871d13d5505e2d884750b0d5056124824f07ed504e2a189e6a82344ac9e3540f8b720eea9bcc70126f14f8e9f187e0a81b139c40d53e9a7d2403a7cdc5871f361642a05caaf11b14a0655087b1250150262638488a80f146c44b8b01280b2c3c3df540396021efc33b824f06e1008e0e48022a80326fc1738990a7ff26cc9fec0551369433e03a90cea7f73d6c4b553f980ea005423f812f0b214fde17d8926a7eb0cec2c5824f27e7051c02e53f18b661f941dd52dfa5be144a6d2c7e71b494fbe4ce93ed80aa267a9f5c1c5238d4fa603a80730e914f9e4d393e58d3226aa9f1c5af27714f7e70d86bb0b6a4f7a61ac74118694f868958f770b0d4f7e08f8588a7bb065432851bb838e38628c3d16f237601ba8b9c5bb1f6a386c8b98e18a23f318c88f9186a7b7120c45e53d99c364eda9ebca9f048a0dda9eac16b02ea044a883c30b220d2abe23e8aaea7a70a241f8504b8fc6412a9e8c739074a1f829e7cc2b0a3602cc2be53cd87624a5403653cb8df61c1c09292b0a793278c8d09316a78f162c32a93c582ce050c8a253c38b42278a9e0c47500b94efe24d8590a77b18ac19e8f88a7771cac37293b6a773162c28d817121294ede84e86c5010e19da9b1c48326c54a6e373929aa76b325c94453b382e24e829d8c9e90a8627e242bc00f0022215a9d7c2971a2549fe2c1927ea75b485451553978bea4e5a9d5c07500ee1cdc1db87e097ef45140088bf6a7531e0451b53a7832e19529d2c31107f14e8e1d78d8900dd4e862c590950a352106006801110814a6e94d8aa117e549062429240a537015c3958f9f048a2fd244bc057253521064208896a5570e94955539f816242e2807c3a70c161f82454c9f92356403c4da484190822c1c454539d819e00ca9cdc0b318754e1e114938715262272637cb4318dd4e668b4851aa72f16cc1dd5395950e16fc9c9c34f0f794e466778930a71f15742ac89dea71b2ec427784c10d854e2e4b8855d124d4e264b282f712554e1e1148c9aa70b25e49c1c93f19de28429c0c5bd1fa21eea9bfc26b035607d29bec12d00e14dee2b98512a6f316f43dc53778ffa1ef29bac0b3103d4dce54387bea6e326f4178897499fb049467e8f6aa6df1afc0d6536d88ea11e4223536b8aea0c3c05881951a2d4da63df90b901622a1a9b3c1c500b94d966778942a6c722f497e5361941a15244f9535f942615744a0535d941a157449d535b8d2228429acc9e10ab224e2816c1db20594d5e11881aca6ab0bc449353538f1227ca8faca2f138647d44d653518296053415b534f8d22279a9a6c69113ed2ed65da87b8a6971fc43e083fb03262cca9a4c5731e614d1e64b931ea68b16cc3dc4e2582f23892136c26d06554d0e1228a9e9c1f0a1c3978e0ea683094478a504b8b722e8c29b87b916662ed40a3904aa67f13c44c2533d8dfe0da43e0533b893a161a74dc0111d3536ae64b872f1b554ce67ea839907ed4cde00980ba841f0c2c0e2820ea66b175c4875333921e2862998c33505e20f2a997c9a3053225c2996c5b90a2539c67388964a6570a3c18587f510360fca994c6cd03454c1e3759306a64f0d648c05325828a4c8e6e1851aa6431e9c0d191daa63f4a24007872f22dd4c763fa8af6a6370c440cc83faa633121445e5317934e2c1c4de53158fea064457b5313829a1952988c47d1e394c3e23e930d82a601727a3d2951e8e0032985cf6b08fa1b22984c1250b213dae7b5805ca60f0d641458229038a0952982cebb0f79076689581d8a0a32a841469050a6073c7468c930188fa3f5230ac3870c294bfe0f782d8a5fb3ed40ec52fb9faa4bc297ccf1925e14bde374847d09ca105c2db84aa879f01f403f83ce9caf003472b52f589ca12aa979cebb0f7d385670a8a36a5e30cac194812525dd3a763ce8e9c9e53206c1cb8f2906524bbe114805ca5db2a840ec45ab88fa12aa1a6c34d0b554a162b79284988b090c622461586921852975cc7f13494ba63fa92e783322e32972c7ef0f814b8e0b3814303354b8627485690c9d4b7e28d85731cd14b762d78efea5b710c401b5029a05224c42af89c6a5b3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52daaacc77f0c0a17d494187830fba1f4428d85130afa02a4083810314921824305953f07f2556c0079558aab70a0c34d55598c161824a999557804a01aaaaacf8b0fa24132aa9c299066a0bc46895551800e1ef2aa7c129187d55367f9878eaa971abc4e755498f1e551e96095458d5244f212ac28907e2080412a5543945e284c26989d6863f26b418f89c2aa830ebc93f4c91831a3242a9fca410f1d54f635486ab129954ee2198464aa733e6c2448c3f00b20b92a9bc1e30d1d54d687a835904860cba9e6c015025a4f340718ab90a1a025a75aceb50d6554ce304860b00214d8e304874126c554c60068011006154be0cf814b029e145a1a0c815068154b60548518aa57282c49c817f131954a649c898d134a3b344f85527927627cc4d38ecd131d46fe8df851a81733b8c05c55258e7e1b2aa91c5910b0e05249fc55218e623ee2a8fc4a109dd54760398684aa37270c1c28994aa3327dc84885248d0b1a14198550b93e2263448d89388cdb542c4f342a38cda0a8c3be551784521bac362551593aa1c544e94e299c52287a632c12d18ca2ae2a89c68b0ed9083602c820caa23120c39e8abaa77f08941974c65a77e31927a3c26d1e8d543e13a874a8d731c543cc86b8aa1b25cc14b898caa171c544f24e339c662852a84c9e113e2287c8378deeaa0f10cc20788c0aa0b3f541fa541da83a2742957c4c308c94a8e95183290662092c9575503829a0caa547cf19151e1c2aa80c479095553fe1998d3ca88b13842f98771051a0f7c89586548d2b1a54a2289cea9fb34fc3835445a88a285a934c22f19c948ce6cd9233070a49a2a7dc04d151d53e612881d0a52f44ac94b54f79e22162aa7ac247296e0cbaa79c90f12ed53c6372928ca9df2ae41158221252e01baa76c81b06c611f43778f80a9d708a470d86c8a9d3538c338849d00b94cfe99f8986a69b4d344f942df852e0b7aa73c93b127e1a4449c517da2fa26f2a72c15d0799538e33a82510ce1538609592cca9bf45fc4c754dda93604ac94a922100d9526e03980752935536e0e582ba9cd725d47358972a833016402b870e952b09cc3654915a832278a469c89111a6245454a54d99112232c4868a94a9af12a438554d580722b4c10b8079034e3ec419454d3850a53460f0821684db09b419754cf8ee61da41348290a99b16fc59954cb93722d9c4c554c98da625da9d6c7ab1a7a4eb4369906ca98f0a1410b54c583a2523aa61ca0d142e28946a28a20a487490c91487caa487243c92154c18e0e19c2359c46d08d6127c277469b8d36288c4ac86b313a130fe2c88c3f0b1552fe6048a1897bf0b745ef54bd877e0ca2a5dc385193952e62df8aa11602352aa5bc25306f510962538424a72b093c7895381a72a4e02323c647188952d6241858ea967164409285d4a93f5284a4f88b0a423484451254b1a2821f32a50c89b001e42a4a50534fa69e278aa57caaf00b952b637c8ce6a957016402b870aa953015c0e58aa8a94f3c6402e812524f9529679a889ca9473c6478b82b7039602c402e4f6b8dde3daa9bcc35d168e2c043808703024a3dac5888ea904562af655e83bea5431bb495086728d0b3aac11a42ed852e0b74342949883ab253c176898503aa0a5c5b54c6998d24de47e85381a7021ee29d1c3b12941226e9d1812d113552860959221293f01cc305949b279952761d783b100d1526e2429276a7471d0c11793a3090a1b2aa19cc05286552663c88c2e983f26d460f89f8a613120c98493b4a92f426c4f58a15146635e4603534da69a27c2a4ac7970f3a28ca8bed17d1375524e1858faaa9230724a30948f8432085413281f49fc31f8c5ae8aa11fc22fcaa46c2b503964a425bcc5a10f4e2de42814c018f2e30023bac775066e3e8a8ded1bd1321309e05f8c26a917029c0588853160233aa553c939154e2632738ce7112f952263a187eb050e1b943b546858d0a2daaa43c0870d89314e3b88c530ed5521600680112909218e0068011001e218aa42c00f1159520e372909ca903128c277547f8512071c569547d88320172a26c57509d220029dbc6e50fd21cac3f087690d864edc27490e087030e0418f4b3789ca2cdaa03c18d07f1202e390880aa31700e48c5509f8f86427a7e2c0131f894a069409406a2bb16e48ae53df8c3a000281ac17920693e961b28fa4a07f0c3c81f4ba5a09a2e925d5c7ef16ba33447f148b58fe622d45d58aec8c2b1e4430a51918022464267eccfd00b949563e192549e8f04b47a3518b8ae6462a8fec30d2899361e6c391fc992b361c64a4fc59f8a04d2750c1c91d414b7e2dc92dea2bb457499650c38b5e430a81ac07320692a9635f8aa49c1f18f470752098bee4f7a692c05b1a4946be02c91aea04f14449044afb8f362bea7c2d027021d3d363fa8f4c8a97152c7c253758ae24dd29cdc5bb273536ae02b8daaa7471d0c9d1420f8512083a85bc6ff216d415618290549f5b12a47d64ee587c63b92449c7f3112535ee18d8d7aa67b1fc499e53d18fd64f429f8c5f527e128fe14f8a3ea1430bfc5c5452f899214ba7bcc0771ef13c862888f20a0431f0c85047df8fbe408266bc40119ad0136129804c95a70c4456940a18142168c41a547b80fa01fc1e854798dda19caa3bc693137551d62038c0aa8e71b949445471936609f44b5546f8dda) (ReplayFast.packedGroup 6 0x162aa21cced23894f8eab2898e87b70f6c2fa877f0c161824ab49274a78f1f9c6e5527599da1dfc8e2c9d10d5e288a8dac2630d894396191869f0d421b945b1894c9d1b26f45128ca3134d387e3c18efc97831b1c120876c8faf3a6c4588e1f00d10f6e2fa86050efe2924013869f1362299c3c18982804f55943c1898e804b1e040128bc10fda1f5c2d7858715e21dfc1ed93d1004e3a3439b9179278a4f1c9d084e70ec2047c1d3805d07ee0d8c8e24e8d8fda16bc2c393e30fc251143264c538ae23a32013c7ed073a04ac09291b5004d0f6e01287d717821e0c3f685af0b0e2bc43bf93e918a6439484a853d2ac64e8424c91a70c9a206c25d82b707b61952676c6992ab9314e3f685af0b0e2bc41ce812d0fc2469c26387490a26146ca7782690ae20ca41a880b8978300943bf8c5325762f02631c7832a992f068ac8c6313622f044974c63a2b21a7c4de8bc11275314e67687d7004a16bc2c38af118a61fa463184e10c9a4f8c39c93c50ca615c441150e58b5e207c8138512a1071a645144ced8fae00946768c5325761e0c7e1d1592a9933b6578812b0b5e161c3f48c6309ce13842449259075e49d2631c7e915e216bc84186550ae24b8a629c78314821dfc6298c630d322752631c7830efe290434f8c53a41e1e3a5c9c1cb0df619e2012c78100491a6e1448cec804b2e4c01285b718c6206c2dc869b216a1dfc3eb8a491f6a16ec2c98fc327a21fac146869d04a24394629873727672fdc1d38bcd07e5314e3f5877118a6403c25d8c1a9f8741a43d386cd28d21b3a631cb930efe1a6c01285b918c646fc7e152018516071410c51bf9f6a164ca548c949f871dfc01285b91f85361e2688c0c98c7164c6c39068972700942dc869b216a1dfc2db8fb50b262e4c63187eb051a3f0c626869c9f87289434f89d698c742d4900956c972700942dc877f0d36164c9f38c6320d11a6e01285b71f6a1f5c3bf8b93073a0d4c8df8fc30652090c8ea869a9f871dfc3eb80251f6a16dc5c991bf0f063f0a8dfc39d0fd60a343f0873709d64acc3b9518f825a3194a21859109761db4120824b19352e4e52480250b6e3ed45c983ad2a7e3c64524878f2a9a0b6c75f4b938efe1e0ca9f8f191a4a0ca405a822104860904112803d18622f1a1eccfb50efe538c51d40258f0200948df87d70b16161cab5918f0fd61e0c82e93b3204e19348d38b930a2e0f6414783df0afa00fc08553b38fae162c9419261a76647163f5904b0b161f8439b93c52742146c289811f1cd2041c8e2518faad600948df87d70b16161c8c790271b8645e4326849900ea12ec28b857d24c252a4ab3805d0522048c3b6866f22c90c7e4e1899512f626b41bf831eaad71dfc01287d70b16161c092812b2ad6463c3f5839d004f1f84a748026aad7370c01092350e0e550e0e08672a4c3292454743238d261a7c4e740278e6e550a012c781237e1f5c2c585870efe00940138323204e12643c185170afa3f0c880c81b18313f0e524956286471dfc3eb85870b1646fc012802714764e8408f94e8804f0e7455c812502564964013800f08ea3f0a012d1bf0fae161c01287ff0646463c8d390ff22010c8e3bf80250ffe46fc3eb85870b162ae40959259004e003c26387830fc20c8c9308dc3149a49c6524878e804b1f5c2c585870efe009451d956b204e49c46ef4d318d3234c2938c57d093229243c1955902464334a9f81c324e15566580805d0f7e093c33940258fae503c8df858b0b0e1dfc55c81250256536c3e9925906523f4423a806b001e0092a6dc3250faa1efa8dfc7d70b0e01dc326807327421f5c2c380770c9a162c09294e90fae46fc9e88f8aa37f1e043eb858700ee19348c7ca4925062a3e3c1953e8faf2a3c3bf85f50c1246fc2db84eb1f6a16ec30587d70fd60a34a6d87732a6601ac006800f0e0e463a3ebca8f0efe17d430491bf0b6e13ac7da85bb0c0a2924aac87390502314c3b687d7009a1c1c123825104ee1e3c7df82db03c25524aa680b50579556630586092ab146fe547877f0bea182c30491bf2ad3536caac51bf951e1dfc8df86050bea2924ab4956b204e413c20a841d0c161824aac85f50c1213acab787070cde048c0379571028e0aeaab8c78f05b636dc0ed8285042155be39c87d10ed155b650989f912f609f44e1556b8a36144c8b4857d016653a2a6dc7390fd60a1c62951bfaad21f643e88a8f0bea18246f587690df21c1c09294db237d55a654786090bea1dfc3e887d918a6182c34a82852ab301ac34f8862a4c34a0c93055438e724642a6dc609024a05442c7826d2a661222930ca492a7d47f6145821904a21db2854c00f045642a4194511f944a379e3498a1c951f18142fa8a490efe175c7c58a8f0b263ed42db85b91bce550c3c18f9923fa538c813911f1036536a8feca6714d5379e54785831f6a18246f390a924c1379e3bf86050c1211147c58a8f0b02379c30580272a820032547cf8b0c0a17d4524877f151e5564813841d209e145c2be87d10f0655a4ab1881b23f955a6524953f0d36559e1878faaaacb299c4de55639f32557c34c956197aa25d2aafca232abb1a7c4ea555b92ea0cf451251c587ea47141fc4d318d5e2742547cf8b0c1618243bf95552ab2346c20a841d209e3cd4092805d004e0704007822b215234c43398329151e)) (q (ReplayFast.packedGroup 6 0x412c012812d1e6a0ebc195848909ca12748a3820c8173182c30483d9004a08ac20d840d0172013c0078857006e1a4c598806a817300941158417081a02e430586090c0a0f6439c806f290e409c5c985bb1f6a0a040df821f1f5e437413b876d1d8e33c42308e752aa92e4e304860b004a105c206806f290e409c68d841b07b2412c82793490f063574450920b22ca3af415b845f0376451c18c422b8172182c30483d9004a225c1159533009e003c01b9531166211a4272805d17261824305919096631cc434742398e0e2ce2115c0b9112e182c0128a6f033a181496483d904563ed41408c630fd60e941b183f6845702e444b860b004a29bc0ce83d90a3608ac3f58287074a0fe415883f6845702e40128a6f0c0a4b2463140b98c1618241ec80250172106c11588570d265484035422b804a02e4206841b07b2181439c806f045616ec7da85110502087c13b82390efe0e9491f8fbe84733b1c11c955484ef0ecc0f3827684570f6439c80b91a36009420b841b209608ac3f58287074a1dc43b5845f0e1a4acc905422b8c0a08ac389cb1718c508ae05c904f004a10340378d1b0ae608ac90542398ae633c40878e7500720c4a115c0250ae60f6439c860b0c12181482583af2152049411594b706f63b1c951828103ce076c3b6831308c23cea05cc60b0c12181401280b92a66003c31588e1006e54c4235857320c102e630483d9004a39dc7be8675295a538c29e85731f6a146c73487130b1e122400b81cd050a08e43f583a5017108e63048fb50a3639a42c78489002e0f6459882392a9a1ce41d99250966339a4598954c9cef0f6439c8e770b763ed4140950b0fd60e943b5804d07e60fdc6c8810902021462a85c3d91cee1814825877f0f06542aa69c3090072534aa85c5932a15548e8c58313021d542e5209151143a42c450c8a1d0f261eaa8a8c69326c21e3a73bc3d90c12181401285131cee454428d857300ae1c4c0a2858f0912005ca9182390efe542c3f58287074a3b8aa85c7392a160ecc7df9251850a4942a85d50b0d2654a2a91c3af06550f663bf83d9004a399c51d545184a60944612540380723cb29dec95f0db225729d7c31707e10f661ec957d00494d8ea9389bc9f5f01347d752dfa6c64e8c00643db8ae654b21ecc3d907b5475603a84831835386618a821087b70f6c9d78025150a32142c3858b08fa4b7c9a4889725a6144c064805d0a7a4ef4a0193a100da1dfc0df82270f06386484991d52a521a4c9f15403a75e04ac97c839d0efe548a9dec073113604ba96fc3db22e74dec01243dba75e55fc1ed85811f163ed42dd91731c3638643a1945087b755fc9d7877f07b6225c28d916908fa0174ab18a3a87b755fca01860b0c120094289857307b62cb47c4862b10be4ef414c956887b718143bf957f0a3645a496f8bb1275e11f424280251f16560405683db00b95606289857300de3fa48c24f63a3363d8c493557fa806182c30493af11365284a99800d00321dfcabac69900d5500e9d785b910c255d48b4847d0efe500c44b8a8725e5500e9e38a3b2806054419d55758fa24e029d7c025275e16bc2fa856f15e2161caba864d00ea1374261864f0ca211b43f68143033603fc40f5575a75e4a1401253af804a55f4aba93af1f16225ca7494e31f6a161aa94d529137555d601295752afb106c7c55575a75e00947c5957526f555ee0e3821096db0c445b6557980b211e4036812ea6f74dec4115577838619da92bc3af24ad4f3601285650ae6004c9e65575a9c63ed2ab9c3b102563aaa93bc585025649dc00788e0a75f4ebc7da8f8b004a106ca7155718ae63df2aaacb172a994ebe0128f8b0836146c9d788972aaa53a48b455559f164ebc30580251ca615cc20d8897033a4b4c3049555073a0d4465590a9065255c4a998e570d620062ab8c2630fa20fdaaaacf8b0c0a292c0128e530ae6318aa91ce1f14e601aa9d7cf8b004a106c72985730c0a292caaa877f2a464ebaab4c2f71a254ebe3c193af2aa61a64aadca2f12f20cf44d55553aab6269aa91cf8b004a106c28d8e530ae639a42c795230c0a1dfc525826d06661e0c9d7d55312f2264c8cd93aeaaa71a643c78a5b05c2263aa91c60b0c120094a99800d22a2122291ed23d0655542e4ba89bd2aa6269aa43cf1921514b7e2018d7e8927124c2478622a4eb10cc202510b931a442ca85518792f21a944b95185807611a28a8c059082e39da896c0a90a2b15cc28a4a75882e127496f858e90830e943a187e087b7386c8c2402587b6009442085af15e22a14642858708fa49d4395916725fa45443729187290d21061ed802524ea1cacab49571225a21043729473100a52a468686730d8a29d49589187010d44b603a91670b763ed42db8c971bba13ac3b68241049609245498c2500d92106ab892752ad2009439583db22a216ec7da8c971082377403b84832a4601c436380af010e44b2420c84124e9459e64285870b1611f408f8c9722cd55c601292750e5655a4ab786e528e637ac33986c50eda021c14288b8aadf0c8cab74841aad200941ed929b0e5645442c985bb1f6a16dc64b8ddd2ae213ac42087eb0ed155c68c28024a2a332148a893a0aadf1dfcab6c9d12ad71aa450b5487a90e19caab4c02507b61cac97ed51725f9558e0e58e18aabb1b345b148239046) (ReplayFast.packedGroup 6 0xf6c1ec872b22ce0424542802502524d2442f8e9b181e01a2094c0b9150a04241ed83d90e56459c8258b2d001e3ee48778c850c5604a43f587e1073a216c7c493291e4904a605c8a8502120f6c1ec872b22ce18ac3c088b102523a6a084c02507b202e497b822b0b760422115c0b9113601cc1ed858b212a0094115845f8aca145a115c02507b20f6c05c8c850f064f44039822b2aa90f6e1ec80b90e561814304860b08c21fac1ed9533001a003c470845f0b763ed464b861f851a1daa22fc02507b61e0c77e845f0c564d2442a885e88bf1e0c5ea8efc87b70f643f5802525ee1cac14383a507b61dc42dd8ee30a36117c28b44618c161824012861f08c2300c74d800f00d254c4607885f016a15cca97810c8c3f118430586090c0a1f5a230c3d9004a02e497b872b0fa20f6c9cd87830c0a55521edcc9700ba0a043b5431f8eca46d2115cfc127364d1c037412984fa01a2084cc9723710406091861e81f30fdc08083f281730f648258025017203e408493d10fd604a420d840d082e08ac40d831f0b0e16442dd8fb5051a2e441ed93c521ee0fda094c0b907b204243f593d101f2009444b8a6f0f022c5c0948fb50b6e0a341b18b9127660d8c1ce9573025f3b2c1fb412981720f6408487eb004a03e45378781112e4f442c3858b156604a467993b90e6204bc40d926e825f139424e936d0ee611a4147803a8253009453783d90fd64f441ce835102562d3c80c87e107ee496401d87370ec2511a084c7831b4602e407c81090b763ed42db8025025e1034288846307b2412c094873122f21ce439b8591278a2c9c8df910c825303e40848fb5004a04bc28883d90252137c7d7942d0ed904a605c80f9021216ec7da85b7004a04bc206851108c60f6461f846100e61dfc094816700da2c9c0df916d046e0aea230c40d2a7214442db8fb50b76067c5fb8e751f5e0a04230876c88c7009478c878321ea54d4ab982b7038a06fc096819f063200c40198e74825f1e0c01280f914de368a084c0f9017200942c3858b2692042463190270a2e118c3bf90270c9a01d4012841708360f643c1812f06320adc46688a0825f193403b8075025e048c86681bb22c904be02e812f038a0a2c0098c3098c703e40129349017204243c08b17082e008491a8f19037e2f3415a410981f2144c29e80252692318a07cc0b9004a0f6482580f90836103420b810927a21fac3c1822b063e161c2c885bb1f6a0a345c89145278a0f6c87f806d07f240641fb8781046e093c84983111d8d0c7e3f591790c9a137c5c88769051a1c32115c3d90fd64f44012841708363f541ce90190fc2469c39b85870b223ed4095828d10ae46a47de4109863e042407c850b0b7608ac8138025081a106c05c83d90efe1e0c7df80391aba01d426f8cf1284611b26aecc3f2a7233c40b38e748457009407c841701721e0c08485bb1f6a14446c8822b19e2368a115c78307b2412c3c0905d01ca53d48c7410981721e0c01280f908360f642c3864d09861dfc26f87812aaa15cc23680391f7d03e605c83d90456042407c87eb0f0633cc39887371aba16ec7da85b7051a2fdc1d3878129c639dc763cb170f1e44f48cd8f689cef06341fc83111f7d35761ec92610b1533ce1ec87eb004a403c9d085bb1f6a16dc1468b9117ed0f6eaa78bf681f303e418fc7831b45045e349897281f303e47da94e30f06009407c85b70b76042411580b907b601d43bf8fbf16620f6407c904b0b26042485a80b90f02111c2018591022e325418f43db804a15cc1ec8bf71aba0f6c60d4c658d262d6449c4109845602e401283d91cee33cc3f58783073a31943f0873726f616ec7da828d06a655cc1fb90a907e60044a98819d006e04242354e7787b200949e58b3899e71e0c6798da38f025552632c3d9209600949e68c6499e708ac05c802507b215cc67985b718ca36446d14c6598ca04b46ae85909b4702e41ec8025045615cc67987832a7e368c26f846f08ca00e421b8fbe9b4700440078c3f24ce49da6c8c12b07623c42679c5870b162ae409592591aba003c24480372a6213946794d5d89be4aba678c19f0ae6548a598c5731d2508ae1ec80f91f6a02e49e8877f0f061e04a71821f948254fc8a88a3881f345cc05cc02507b2182430580b9001a1ce41158d1b01f202bc5988fb5043e0a047d787eb0ed5087e3c18605043e5552598c417209e3cd4905812300ba0a04a288da0843f02e407c83d920960094115841b082e1824305800d0c0a4d242c9954115960b6c3c78c95220503e611583d90c12182c05c800d0e72087c2dd8fb50b0614441408b310fd60e943b5804d07ee0fcc04b80f91b212cc63c186052aaa087c2dd8ec707b202e4304860b001a3ed4140822b0a16009420d87390c0a2cc43c187d10ee2118479d8b9385b61e3c51c869326c12cc66d1828103c61c4c347825108a61db2389c1e304ef00e4109421f87b2182430580b9001a00941158417209e048c02e8281043e346c39c920b08be1f443b8422b81721814012822b25a602bc5378583012e1e0c6c0422b87b2182430580b9001a1ce4012822b0b763ed414082770fd60e943b5804d07ee0f6c6c842778172181401283db0e2508ae1ec86090c1602e40068739002a087c11587eb050e350c24493988457181401280b9225a1c4a10fc01507b2))) (q (q (ReplayFast.packedGroup 6 0x1a94aa540218042009c01283db27a21e0c3c0842b936a28dc533898687b70f6c010878104550f6e3bf80210f0227ca094c2e114b5008628f877f004a04a451b8027004210ac1ed93d10f064f24529c6630f1e553434f86a105b629045298a6704fe260c532c0392921294e3c782db186226c23ffc9950172270a1edc025004e1dfc215851f146e0f6c3ff851f146e1e0c34c878f1f321a8416d82e1115325747d589788fff147c51b8a0d14461e0c4c7883b12ea1e3c35882db0eeb3eac4ac442b8efe009c010851f004a04a451b87ff1f164f443c1842b0ee9212e17389ba8fff1dfc0128a6e8c0b42542c540218a3e1dfc0128129146e01dc013889b075e181401087ff1096216c338864d094a52ca42dc7070df20494a7b484b80ee162c2c381250c9a53a23ffc0270f064f4444d8775a986182e34986099376299c4c640218252226c28f877f004a28dc51d92110d321a844ae8021138232ac4bc878f05c212ba010c025004e04a43bf889b075e181451d92110d321a844ae8a29145e1e4c90183c318961ffc4bc87e116c607241378f750652013401086748c0b009c28f877f004a28dc1edca5127a21e0c8d643bb9552071c02e427f85ce294a094c0270efe09fc09483bb0d2e29aa1ddc77f004e28ec13fc7390fc60eec13f41298786147c3bf8025146e0f6c09444af8f06264a1edc77f07b63e2c34c86af0d6227444ac84af28820724a3691c70a7f02e44c744af87864dc402a43bb84ce1daca6683ba88c72ec481b43db804a1dfc23189b3159a0f6a231c77f004a0f0c52880251fc2118a13fc7390fc61f8212bc2e718b9009e3058609004e54cc74d860511621dfc70f80c580d60094a42853f001e003402780c500d21a6400c869310ae1e3c35082e11cae18ac1478ae6826f1e3c35082e11cae32ac31540c58a7e299a05cc2e700a901261708054804f1e0c02486050efe009c05c89f30d3227dca448ac0817302e4024889b0c0a00943bf80271b4a0e9451b87430bae1dd406287eb050e52246a1876b1726087a062c4f10786095c83485a10f1e3e6451d82db05c20bac52d94611a1a53b46f78c151d02188c31280c5095e05f447e83f1026e09fc02e47d18d32269a3bac0490efe009c50686990d262844a448a0a817300943bf89e3149e009402480270efe278ca448a64804f00943028a370efe02e4024889b004e0094302804911361e0c215d1ad115210ac4dc8981137a20ec4b386930f1e1a8487282db186110ae9e4878f0d4229045fb90e4804f28dc3c1802714a21a6450889f7138226ac4c98a2f0eea300205cc049253601243bf87431476343437687d116e501260128605146e02e41d2842b0c0a0124230c77f07b101263028025146e02e41d2804908572b3439c87eb050e350c3b58bcd043f0fcc1fc8fd51036094c0a68378809318143bf8025146e02e41e182570bae087c22483db08c2216c48c88d7142248945118c151bde189431180550856056c074880711fa212c02484d490b7216c42fc6991441216e34c8a0d1e662892230c0b90efe1a5c51d43db804a294210fc77f004a175c5288d3113aa150451140b9843e18140128a3701720f6c23088a887b71dfc302802501720f6c10f8a3710be216c572805505b62f0434986a117ee30c64dd894b050a072410c821100720784aa64bf780aa30a41738bf718623b4c4a4892b29a625fa618c95f1282534c4ca4bf792aa24dca69898a978326f461482e705f224ec4c794d312b12b964d9878f14ce0be417d8985129e534c498485f8c0a009410f8a3708c33f8454740b9804a087c05c83db0efe181423089f313ea26d48d589f90f26312c4b6885f15831a4c4f84461804a087c1d783db0c0a1dfc51b860b10b6118442f8a6f00aa0b6c7df82850f06553407280391246480410c826b03b6529c194805905663b22537c9e314cb1a4c4f0485f8c161824a5694a9290e529a42dc02510b6118ea3889de87b700943bf821f10be3f841ed84631142299434f89b113363b4c4eb4a65937a289476989a69143283434f89cc87b71dfc30283db13e6160e34f89c887b7228442f83af004a087c302877f0c161824466805505b651841ed8b4506520cc40378f190b0637ac37c84132a010f6e1d78a3704d6098c3c1954d15ca0f6a466c3232ad92286012877f08c5217e0128605146e217c4b68b831369217e012877f08c6216e02a87d78f06290205cc3af01723c1a231c9e30d3e271a230c739075e04b45a2832b04c63c64272876d009a127479a43db807e15dc79d819f0286540a13dc27b12bd0f664f9822b8d3227da10fc6050efe009453241298f06288c53989928213282c4f8827d137502e655085831581009601283d9017217d43f492dc81730f6405c872b025216ec7da8c9702121fac30f410982523ed41ec80b90e5616ec64b8ddd26320424825821f07b608ac03693d70d8a021c612422b87b600941ec80b90e5604a47da85bb192e08ac2c98109209601a45968b071f110f6e10f802507b202e439581291f6a16ec64b822b1bba4c6408492f720964e8c96f84632a6200dc288850d08d5087e09483d9017216ec64b80250efe1e043c18b39043d08ae26f8483178104a608483db004a0f6405c92f70e562a142c591671f7201ac0949349156608ac3f5881b15ee1a8472b422b8172) (ReplayFast.packedGroup 6 0x943a48a631ace0e743f084c710ba161a6b3c6991379298e012877f0f061d445288a63187f01547ef47498ea21d2461f839d0fc1310e3c08c4291070044006800f110533e64a582fd1259321e3c18c0498871dfc01087e918860f6401087e9004a150c5284c438efe00843f687e914d600843f48c430f1e0b9c2574c438efe1e3c173878314c130fea4288b11c3e29cc0354ae793ca150c4fa47ff8f021dd461f80250efe1e0c51289f913d21ffc76390de94a700842fa83b1025653dc2d8858a8f9f070c33947758f061e0401280210bea1f3c6218c870efe1dd46b38cf914a60e949e887e1132627dc13482731476015435082e112ba2b9c4bc4a538f4a301439c87e104ce1dc42748a530aae150c4e44a5394a60c8a6b3c9db13ce1ce49e887e1235a099c2a6877109d2271a67cc9e313e6288c4c7854327a255923bac77f004a1a644f189f3131e150cab0878f0d4a0b6c1748775142d321e3e780210bea0ebc3f0826f06521ce43c1878118861e9494a8025190e3f541a883530b624a5c2c3806f092e4a4c67c853d0aea359c115c22b13cd359e352878f227a3dd46da4c878f9e00842fa83af0fc21ce43c18781004a321c4f389c11a23264c05c89f6990f1e0c3c08d108a7f278c29f89f2988700842fa877f004a30fc3c1906927a21e043ff89f8987f4fc40104c35a72e00823e7c7810f9d306e614893e8f9f1e0c3bf802500421f943f687e90f9e30161ec8a510a8641a49f18a73130225fc8988ca294e7150c53947cf8f9e1dfc01087e914760ebc01085f50fca4a543f48c0504d60ca460d8673009a094c99d870a983700842fa942718364a5a602c3af004217d43f292950fda01dc6028c1b252e44ac03794ef03864a8a60dc24f24ad30161d780210bea01cc03b90ab00de4a5c92b822124d52f060c693a49533003461f8c1b001a55e424440218f020082541c12b187d10ae37d876c845724fc36d8978818b4e3c4988553126d009e35289a4804303141158021004e10ac3a0860b89064f6c36591d5002608ca215c783004a009c0108a37045610ac305877f15062a645e083a7001e3a6c77e953110761a847ab8e57061652425e0c025146e08ac305842b004e00843bf8a831532216c54e8f9910b620ec34c86a114b633b44ae8b6303920c2c70d867528c246bc2078018953328344c7883b12ea1e3c16d82e91d422562541d485074e216c528442b8c16009421580c5146e1dfc5414a8594ce2652541c02527921e3caa68a410d42559c13f894a8c171e0c012842b018a00843bf860b15060e9c8c84a83804a08ac062842b0efe182c0138a3b10b71fac8d9460b946e182a3c9c1ab03d91a5e0d78c42818b08ac0108027004a1a5c3c180c5293e1d042418a830b22301409294ae818b08ac01380c50fb61e4c2418a990d951e4e06283b1073a00940108a371dfa299ca4e40c5845603143a08c35150a013455792f0818b1a5c013822b29ba00843bf8efd0022031474d4697804e08ac9c092ed0fa6359a115c7830efe1a5c0128a3700421e4c4ed89ef130e27cc115883b12da216c5e08b798d42254242dcee913e51e4e3bf8793085642d434b8025146e008442d8c871d8e3ccc3c78f350d421a7c5bc898b128e25fc5e08a4712c52de62788f8917822de44aa4f8985d60b8416d8db52582249c1478f5992462b4c0d381f49e6b28344c7883b05d225d45e089589e67530c774c7eb0f1e0b6c7df828f0d260c8c4c68b9105d6215c49c83a7280d3b1e512899500aa0ba4170869312be25ec5e08a1c990f008442fc02513c6261434989e110be3ba45e0c28f06162b9c5a9d46103e9217e0128ec690b742d451b8a5109e241a442d8a3b240640643c787a70a061b345e086d090b741a454d8f3310bd1e4e0128027146e10ac34b877f1e6a0e7494a80211f123f047ac87930fd61f8439b8b53190e216c3384c87873a00947f0835115020ca40928647190d2d4e012864d0b22161c0928b529fc31e3caa482db1b6a44f4147869329aa466c4ba47938b420e740128a290f2640641a88a81065204947f090f8a033264c5ea89789eb30e74010802714221fac3f087371eb23a6a7e0c025146e10ac34b877f004e0e7494a80211f7a3f041a88a81065204947f0cc870386072c11a4fc18ea204a63c781291f313ef63a88a3a9f130e740108027144a1a6451787eb0fc21cdc5968f59825653dc61f84790b213cd64c282091dd33ba44a74f07930e0b844b64ec993260b844bc4ec7a57e1e3a6a2c3011f551a5e3c186969783101c65047ff8ffe27a234bc025146e3b1c0128a3708562f0434b8d45132a26044c8925d0f26312c4b1878f2a9a559c13f4d45804a28dc2158bc10d2e01545208ff32ace493234bc697017226544c589911a8a263234bc9b913861a5c4df4ec7930e299c4da46979a8a26ea215c77f08561a5c5668a3a88571e0c2154e7f848608d273ac1c9061e0ad2215c025085634440128a37178239d44c98fe11cef290402a4e759782015452082e71fc22702688c77f004a3f7c68886990a7f14fc4de4259805e00ac12c88be9b4b270405c89929b231abc358894c9abb41dc679c6b11cfd33c61ed8c6395ca286a618ca6f0aa63006506869314152fde4ce855313452f0601291ac8c17182c9e44b9386ea2ec42318f5908c92b9635489d487b7)) (q (ReplayFast.packedGroup 6 0x843fe8cf10b7200842b792851bbe193424c9027028a01d403b8fd129b652f2012c2df026e00945178993116a284409489e70aa61e3c16d82e105d222a2323cfab12b904a6012813705be28bc0108a3114521e642eb85b9116a008448587cb06ae41d41be8b01024a0caa012c2df026e175c0108129116a0092094c5d700420094323813705be175c01086d10d621a6409483670ffe295c3c28a371495295e644895894971e3c1b382db05d651847d5892529160ada3ffc3671b2229746558dbd1a3652e48b44129825228dc3c28a9d0aa62942094c6990d621ffc09485d70f0a30244f28977009227d23ffc021144e2584a4980210f0a27ec4f590c900a91b466ba89968c8f175c010802505be04dc32385d70da21a646048a208da3175c36886af149635d43ff878e949716e43c28a4a8fff0b8417592c12ae2249a3edcc251139191e010899705be04dc36890c912fa0a5c357864713b11b462dc836725021efc68d904f160219bc15d812522d1191e20d86751c7e218216fc5d700420b7c5198a2b181228ba16fc64705be28ea323c1370be216cc3f98b3f0bea191c4c989e70fb627da323c5d70c8e1a94a5f46478042429a2fac7f30b6631ba16fc1370bae00842fa82df146228a44c98a1b0f321aac354895d13aa191c303860308721dd45bb95368c8f008451889e70bae34d44fb844313560d5c0248979061635bc5a886190c8e07140dd8c9b1542529c53d84a7168d17d609b82df0f0a286c35489d50d5625740108a3114521e642eb8d350be918c617582e1127e4d244bc45f58b72008448587cb20ea0df42fa830b16a2191c79145f58b7229d49598708826f175c01081370bae00842fa92b5146517d636886310ffe175c2fa4a4f93d6226e62e8a148c7b26d42a189b28c631b443ff802118d21ff431e86350c7218c42f893790d621abc520889b149e2614529c055130d293e3c7911914a601544da89511392293c4b64a53936625ac4a789c7149f0e1401c8bdf08de02fc68d810d102e163a44dc021108341643c747ff804241342dc87fd0c6a40bc8ae841d209e0494aac46d18bae008409b82df8bae008435282de8beb242c0108997138a416453342dfa97e287a09bca31145227044c9879916cd00965198c091455008609b80210bea009403b87410ffe182a012c13718861b443c180210bea1dfc3c0802505be210444d872b10b6403c1ce948500d622c49db85431dd1226e01085f510821e0c3c0802513ce27dc4c98775074e50ac52787db809225e216fc13718861b443c180210bea1dfc16f8781186a00943ed872b0fc24edc42e93e1076e099c84e87710d9a13a41918e8c90bb1bac5d3876a8fb7279c4fb8a2314e6264a16fcc35004217d416f872b2a2e0762368c1371886009401085f50efe1e043c187510da250ac420885d0fb6226caba8a4f0d32263c4ba82e1187d293e01085f527c20644420877f004a206c1fb83f505120924120824d23c20c348498a93012202ec0bd489b804a35ca42ec0210bea00943a8877f0f021e0c3688841201e55d23ffc4830e8200842fa8abb03b2164498c937c8eeb004452b46d194c2359c52882e7187d181602a89f688c31abc4c142df91361dfca5093a300220034aab41378f0200842fa8c4305be1dfc09b8a2110ba1b448414137804217d462182df026e1b443028460826f310c16f8605026e267c3ff89b5066e298c6a489f68c0b00842fa8c4305be217430286d18e6e51143f0468381860b1c34185288c0b21743c182df0efe04dc5298f970eea1ffc09b82df10ba1e9485a877f14a6293c01085f50f06505c02a82db05c2296440d86050b262a6436887a68c0b01d401085f50c0a0ada54cc7a50b2644ac87c828916a655ea527c025149d294e01085f50f06505c01289e3131e288c2a195610f1e1a9416d82e905d6285c4ac893b28c24474a3280a701624fe4018485d826e00842fa8c4305be1dfc3ff80250f061e949d58c0485bf1e0416f437f8d42256a16fcc430eea0dfc3c1877f10ba22c44f98987136a4fa45bc88b1004206441d3802513b60a3c5aa8bc107ee25b4499833305bd217609b877f0eea310c1bf885c910716d4895885f838e2aa242ec025004217d43c1888310ba217c1d393e90322403c02a82db07f21d841469410910700842fa8011001e2a6242fc0210bea0094a4293e910be44642a692e7138d21764d989bd1302015473b82db249a3eaca3b437f8ffe04dc62187750efe1e0c01280210bea1e941e18c8710ba276c4cf8987066e0dfc17383cd1852299c0be89330aae2e344e4485d804a00842fa87a50786321c42e8543017225fc4c78883278a553434f8b8d1305220e01085f51892162a42ed485235a44642a6818f171a271a09bc7811886294c3ba80210bea04dc441877f144221744df839d0fc21cdc841485d826e1e0c4c8802513ca02e44fa4749880e44ba09bc85d0eea1ffc62187490efe00842fa813714c627041ce87e1098e28ec2c385b122563f549598329048619ca09bc85d0eea1ffc0128c430e921dfc3c18a5300d622c4a428e1f0022003400780690a86006409b8ee890bb1dd43ff802518861d243c18a5310ba298c68889e694c700842fa84e10e6e1da43b8824d225619542c3858b02864f0242ec0251162521405c8e1e8e931dfc01085f514a6) (ReplayFast.packedGroup 6 0x2ddc0538a63001a301440187450e7a426c643d0b320e53096188945916ed2e4e1f482b696ef35cc688805d01ee0c4401c9045172629745bb84331c452e4e20c840b1c452dde07b83110072411452e8e23153200e407b85730aea29742319274900735cc688805d01ee0c4401c904517262ddc05388030866102c23440f785be0d9c6b98a990ada15cc065831100723094144828300ba2ddc053810301ee200c53a921b03fe321c3c583a105b1321e3f383a707e9309616f8311171635cc56981c500ba06ec1888039042e0b7c1b38a99014e040ca138a73190e29d25c9c3670942128c3df4a75881600442178c24913b0a3c49142df953215b42b985750a7a0c4401c82df084e116444e8b9314760a3c53a87830fd632f45aa4a7594ea34d656089f294eb29d45374c6f8d26278a53acc012a1237bc34985dd144d227654c82df08aa0c4401c80a7020631bc52e889d03760acc01b842f0022321c53a8216990f07fc64381f4913b29d456942dfaace2a6416f8103014e35cc69a889d00ee15d4188803914ea085c5aa8ad3034e1e0c1598ad90fee2f9a6b9c0cb062202c40c98d329a6b0c447d580cb00720c440c6810b00e629d45698b550566321e1d08c9096ab0c447ac489d862200e45aa80a7001a2e4c44e8283042e247c51d84e50eda129c2344c6f819600e4188810b050629cc1598ad296ab00e41888c87153215cc0658ad914760724a328ad301be44941ea91e695b30c4401c920100ba0c4401c828f09ca248c234840b00692a660658311007204445c78a9916da029c0c68b5518de321c69a8d731aea35cc63780cb16da063401c8311022202d4ab38c6900222b626bacf2d08d61acc24f920100b935ce0658b6d00720c4408880a715322d54637818d190e34d401b84330022037c796948f28ca071402e84e5147534d629d843124cd31be6378a99007210dc23684d700ba34460e2828915a531be0658039062204440538c6f1937559c51d4c6f862200e414784df042e2b4c23681a7085e00d25aac0391b52032c5b6818d00720c4408880a7171e184c64392db00720c440658b6d031a2e3c3098a9916aa31ba643c1bb205a003a637c0390622032c08880b50f0a1e24a328ad896ab184c00b801101be1e14a47904926cd184e30980210c312b7625485ce95330c440588a7b8326345a107c20f00b9295e0b78b550a0905be27984f113d903de0dd836720d5032e06580f7062200e453d807501a603440c69465164e05bc00b8adc82df03dc1888a7b031a345c0588b2701a6032c068803928ca01d4796816f02ea024452b948f08d60714159840300ba2d3c27184a10946475c19594530f7e2a6253dc2df019603dc1888039016a029c05880f30a66024452b846b085e10c460180e505065342299c017037651845be800f0a6610d456c4a578122102c40d805d051229ea065c0f7062200e463480cb180610dc52b80a70f0e1e1407240cb862200e482280f7019605d40c6806d1a2e10cc058846d08d6127c40d93d300b931a60f18c438506085a61ac437184b135c2344c05a23a106452e4ba78fd62bda5c9c02328c92dde1888b8a81ef03dc16f4b5597a616545034a7b94e6085c1f882d503e929ce03b80730506085c02883f094af0c4401c8d1708da11ac0c9849f113b206c81e805c8a6700cc07283ed8376077410a42df80720c4416f821714f60c4415b803905be085c1f48d170ada15d40858b2705060a3c15c81bb06a2441c5c58fab0efe22741f68c030196295c01943ed886e118c3478711099a3e6c6d68c6d20e50b7e18882b903760adc1a8910717163eac01c81ff05be042c68b82d70aea0fb43bf81e30d121a348248a7314c60f0402783f909ae1fdc23484a71b410fb601c831102160b5c15c81bb0a6601cc0fa42df86220ae40ff81bb056e0d941b18351220e2e2c7d58039033206341eb83ed16aa04448c5856d05be2ddc03b81e104e61e2c01086130fc12dde06a804f09ae2ddc23484cb153e350c85a935b269e41cc2d090f896ef129c3b98a3a85bf00e41889107057206ec0ff8199031a0adc1f68b55022215b41b2918b1f560d8c1a880d50efe1e1c0f186890d1a22740278a9f1a862e4c26b84cf0bae184416f91a318aa0e2c85e4b55807203ec5aa81e30d1a013c26b846c96ab0b5c0fa807704e6350c3598539088e2d4e00a80e48a670c4415b836306a203541b28b8b00722c9c0858d170a660b5c2ba878b03ea008403b82730c262a7c9e88a99a16a41a45e990f894f70c447d58a75851e28ea539c311007200cca138d3307d2085a44ec31100724114539889d086641248834a7386223eac50f803914c62e2c8838a3314e6078c80f84d7086e11b423485750ae615b4203907894e72bbc8524a63819606346994a5788664122525c4c1099a195a3ffc41b18551b4615b8f17016e094402e463197461d5c3df45ab92fe068c4b1450f8a1e05147348a870b5517d63f78efe825316e42e189a10bb6268a012d073004a503c2dc858b0b0e04a42fa8bb10da22844318853d0aba156c2a4932d1bbe24fc4ea89f70c9a130c3ff40f581ea14ea454c785147518c650d85b913261aa44ea86310f1d1ffe29d80f508d91b4636886a514311b463688025281e16e42c58587025217d43528a3b0f0a41bc60446d1804204de3528a1e8253)))) (q (q (q (ReplayFast.packedGroup 6 0x16451989c50e5236243618f7b09022e7401a820503fe048478b86731e2248f44be8f9313d61664625418b8f0e265c394912d051e0a2c14289c505ce39f402e818b009e1e1427089fb18be44c40ca8942831744b414587291cfa01743c38997051e27141738207173a1e144fd90f703161b0c3b391318f1e015429e89eb1f22196273ec6e909ce1da2103c787225a0a3c142828b03be08141038997138a299c3948e7d0ed213a44ec854d0f0a27ea73ec53d192e1d9c0c586570cb239f40bb8f9102a6042c88c512f9b4e26ba896c7290ed61dc427486e5224b287c88ec6a913b1444e039823321f33f541cd83f6a1ef3ddc7bd50ef833215d45b650cd89fa41e285ac7350e66013a854c7f315da0fd2849c9e10d4a279a70cc2771c31420e1208292a0ef02dc02e506b8ade394a830c9bd209b1a844a5504b8dee2d8a0f6c1a703d940de05a902d8ae22d7a067c431019d409e180932719a62d1a80cc79d0f46405e4e28021136d403e7da9398a00b1b346544fed805600b448388aa9fc31f1c13087ca96270c4458948478a9218921b0c847160217241b087bc9fbf1bb45b9c7b90ce212945b943b5876a013a7ebc7bd0b92373a7e0c077077d3ee63c389889f37219c4fd4f99894e144a75bc0b70a2d3a6e2898517094e244a63bc35d1fae3c8a5bfc35d0f761ef456d8b010e06052489081c324f92cb62ed8aea86971b5c1a58d3c91c316a436a8ca69163124c28148ad8ade3ada3bac775108d218e120821290af0d74a314837906e00343c74853851e3402027c00d009d1dd61a78b2c85bb176463b406b85ba2cf201bc5e316fd00c60598195021900667a285c304a630da006c53d001e004400680370062006403586930d3e1a643ba4019801a003c00880370a7a1e144588031251e23842a1846b003222b4352841b10ad1dd63ba885710c611ac236841b09d222b42a98e9a809f0044007800d0062013c3c782db106e01a47cc82f905e201ac429862b0d2608540e48856906f0b6c008800f001a00c4027883700d61a64350877515de214a41bc2db0022003c0068031009e3e6c4298aef042a006441b862b05c246727cdc011001e0034174919c91c3003c008800d006e00c49478eb711c13e66008800f001a299c8ce4bf38dee2fca574c56f15d13e5e02b82291f3d32363f88c8c9f2b3dfc84d8fb50e52545a2a5c61d0a9627e27c4c569087214ea68fc5c11a3d14ce59980b701b9033e2b68039061e034c0678533006d3dd64f585a114653d6680683f09e6b02dc7814c9986ce1bdc64c4f33894a0aec89085110b9d3bf63278657029e066a763c04d02aa3b1a774c04d02aa19dc763c4a50802444c02e4e9d86164c9a746d2412949397e3ca8e5e9cef17742ec8e5f932e00844c44e5780ae174271fcdef1365152e2a589409c4726e4711898a8a97270c2a589949b2f365c5194e39a4ba26522a5ca332102152c5b34e379ae63152711ce9d16cd387e2f18dee9a0b38e4010816f9a0a05bc4ed4da19c6e35ec8ba4d9b9b3626526bccd79146535d64ff8a070da6280a6b9c989070a26da682c16f1a0934464e185991365321e03b8290984b17ec327419f829a059c0cf4c059fa20caa5e9c87d22ea1f225c9c7990f36280a5bbd18100b92cb63de86f519a12b660e5805c953302fc1634a959e0a1efc1b387fc95132f4c5038a130b2a27a2531c5f92009211e3dd87b906be3342414c04d1fd9201e199862c8e8b50a44d7468d81aa2a52204c1770c25000e403884709e2304c292882900061022231d47f28f9095601c831118d2118c29e85730ada15d412a446388da4f54219901684ab095401c831118d2032c3a28a63009e0634231828915a6093c1fd446381961d1401c831118d2298c027839b046605c40bc83a703ca03dc346868908c61b2c2c88dad1216429a531c217042a0a240e847458efe51fc3c38039062231a43a28fb90736298a3a2d47f0f0e00e4401825501ee0c44634950f151211a4203841900ba1d1410b83d514c62b6c1cd8209165a3a6c43588b08e8b013c3a2803495131e1c18880390d162a2410b839b0512298e01c880301ee0c4463480cb078206340ba817902e2042c03680a500ba106433894e91c3612a42c48dad121643243c7425581ee00e41888c6901960f841f1821715a6013c9ea817507360e9c0bc81710a7a15d42b9856d0216021c3fb825503a211643a29427100710cc207846888b301745808ce684ab016c02b81c7017a00547ca8469084e1a2c7cf84890b2236b4a8c86a52a1103de01c831118d2032c1478aef15a6077c027818d01ee200c02b82510486093c0e3825507f64f540ba839b074e1fc43fa85730ada042c05e8f9514c61a2c22c91fc94c71754234875d06fa1b147b69497216a397a401c03901960a3c1888aef15a6077c07b818d00ba07443a294270866103c234880317820fec0ba81510215200e3b186708e8b0c440528a6281ef016402d84e503a21064383951308d1032e1888039019635cc07b8c69208a344402e8745051e2bbc5698803009e063408580a715b210cca13480389ca30d439984a70ed91d1654c8573100635cc688805d019603dc01c831118d215d45bb80a714c600346028d33086e30d423184a71726085c612833306a203543a286c7216a321a3a2cc25066600e407b831118d2) (ReplayFast.packedGroup 6 0x25643488957225635244ad847d1c363162149c3f1248e49241494e1f9c3e401e4ae87871f431a644ac4e7387460e5c4b081411291387e492819920a6387c73985711f220a341fd83f9009a0e8402784e1248a195a739c9250332387c7aa8e73129d3d567aa8cd09ce724940cc8e1f0b2625144af8e7307ea0e5c5e789489ce7257c492819920a6401c02784e11c3e01347d0837d07460f544b08e7321313e86199895f124a06647d083f8a00f249470f819907424d1c1fa83f912be0ccc7d0c24b22563e8270fc19920a6422470f804f074203441fa82d9200e15d42b8803f0216054405e801326971e1c0f7500783321b8c8034e1f92be066427093290cb219544a6853d0ad615c42f985ff12a23a244a7895312c21664281844b1c3d42260cc9053268e013c27086550be617fc266895312c21e6c84490a90dfa3d327aac3691ea94d1e0cc83a12152171c37e87b8a0a70a1c829533b8f062582994c1990aea19628f5c9d513a647ac43c52e58b864b92799cf330ced4b1e18792c6a5ef00843fe9440a5db0d9c96fc7f30f812b763de8add0f7548461b792109b7f25b46df85dd004225f2727c0b11c9d4b767198c9e958b005c56247b383922d8c58087b3258d4b6e148876ca55f4abc1b6836f160230da957c7e5255d4b4e05892d2986f334461b52d386060ada799cf330f7d4ad65ee8984a55f1eec3de870319a14a8e055806ca5371c0ca345297975a533a832c45320c94a062ff9280a52b1334309529395b20ad2947c3f507f6099c14952818c02013a93bc4c902ee013a815c309205543c6396872f009d425e7bb88209f8301d47e047578dca1b9c3948757223d3d4e3498a248eaf1cac39486e70d761cbc396804f212e3d4c0b581710eb61d5c35e86cd06fa43c4513899724ee0b6c94083b9135e0a749428af715562582942d43b135d4a06373872f0d7a1cac396804f02e21aec84b832ea4ef0fec19783b89ea70df438883ab24ee3d4c1d58d150e220df43e489ae9ea70eac1be86cd0e220e8493b9429075634547a952779466408493b50978e221b341be8333009a425c7bf87a924ef1f24519526f8d8a131c364526b8d8a1b2c24e8486a4cf05e40275261894a14626ddc3a91b75496605981550a2d495e03a8077077949364338984a47f0cbc1948171077d48d6a8f8f2ca423337c3dd520387620ebc027460f8c1e013a8f3c32b2566052402e51e1815a01b22f0c5130a2e105c7348fd506550d062f083409573321455c806ca3af205c91e419da6a206728eac231065d0e36392838d0f9146fe60c80b51036105c28c51b98fea4e9a8c6c3a7074a013a7f4c41b1fd1218e0dc8863231946d621991b3881a11928d7c93f0a9e27da808cf91202146ae0b48650a34f463c29e8f7d0f0a45628cec6730ce2072c20e805ca32302dc2e28516a31f1e1488c5181927e15644f3517984a2073a8bacf4f13fd45ce3d38a32a2db27342ed89d8a2cb459492790e323c6276a8b2d24f21c6155c8f189c88e1f032c59f870f1c3633c28aec1df035945161cd83288e7f1cf439f804ea0270e6c0274dbd8d5e2762387c05900ae0d940588dbd0e1d2cfe59f901306ce0c2c14787f116662bdc0a7934aa0270c2c1b382b7167e032c0588b0119e13fae02e85cf05124c6a59fc3670616451459f8b8b056a02ac0e48a8716663faa59fc36706160adc8a2806f20262cfa8a8c94305d6265a8a2c7f30fe201bc3c387852926446421f878f22631a944c9912d85d624fa21fccb1087d3d3e3528a049dbf1a9421fd0eb0f1d10f64a1899713f627ac175805480df0c2c03884a7093a128c25492d300de0d9c15a8ebf037601b493a8405007a10f421f8c69009e4a0c3f981911e9e0fd2037c071094e12a49698a5d061601bc0ef81bb035a231438286bd0a2633c410a845d0d1d2316147821080df01bc03884a714ba1274185806d24ea231405a82b3007a3b7c678406f86160adc15a80af037644b4036c06d00dd44b603884a714ba0c2c75f849d24ea12a428982b7015e0ad40dd8405087e00f4634843d009e44b4678512f905a0612896d3150af901c61858d9f10362dda037c07100de013a73ec5e30885231618582b7220e0134253851a806b23143728a1f006a1e1c4cb912d0d5244bc73e89d8a25b00d43c38997225a2712897c78f0f0a3982462c729118a1e1c4cb8f25138a00d4896c7852259231601a87850f0e265c46287f1138a44b61738e610f1d43de02c8ebb273d231601a8787132e1fec46286e50f0a3984892878f1cfb0bac86480cb1285231601a828f0e521db43c389970f0a1b0c4fd84bb118a03dc4a182eb18bd2e7639486e90eda125c361420593f601544f5418b823e163a01ac787132e062c3fa89c505ce1e144fd803509d2081201ac78513f6062c01a8787132e1fd44e282e70e521db464b86eb0f1e14f42a1854f13d6250c7c891d2840f317c4a140358fea1fbc3b2828b0e5200d402e8787132e271417387850d8627ec24d84990f1e14f42a1851313d508165c389d8806b0a2c3c38997138a0b9c519872900b200d403a8207023a1b0c5ce81d3040a07fc78b8f7712fa28247bf8cd7052e0d1c161837d1e22312c689859913d52e7687b8b9c840f09e44e28787225e265a01ac2790f0e265c4e282e7146644bc142804f10923dfc5048787077e)) (q (ReplayFast.packedGroup 6 0x163c8b2814702861e1c13d86f1090a54947c3826318c21e3a2c6c6f12256470470d81230b1e1aec37686e504f61bbc091912b0b1617dc02780210be2175c3c3858d0156025c07192912ace368452a85f70be2175c01086ad18aa21022c6c58d0d1e078c298458d884e16344bd89f9132a01244f4458d8b1a1af42a18dee8d7b27ac5da8c548b1b27ec4c3936d133d14c688d90db1b6a0152166cfdd2a4909ee35e82cd1c36049401086f10dca14c42f8912b0bee17cc027822f0b1e121435d8ce51b76418c028827b146227ec864883b00da025c07180550b1a27aa41dd0ab037a1ebe358896084f71af429885f70be6386c09286f12256013c2c78485045e1aec67280510dde09b47ea833320c636ec2f882cd0dda1b942eb8ce3145e25ec4ca89c3147e1ab404b806d215606f413d92448d5b27e4071805513d216362b8881e8a6314c441d80210dda0b3435e8e1b0dde1b343d7858d0042175c3568d3d18aa432269ec5d7024a008495b8c5523911ab609286ad02f20ccc136804f160a29b23d7ce1b024a0df435686ed004220ec29886cd0b1b1ea469e87af1eea1632794c14f07ed3ae6910901d1575338e35f8ce3066114c635e8e1b024a1bc4298483b859a1bb435e8e1b024a1bc43778a13107627a4298cfb50b1e3ae435f8331065e418c0bc8b0b0a62184a41dc83b12f533f65ea89949077049441d8995256e33f44e18b0505e2436267ec1251b76013c6b783ab02aa0cc435f818a8d7b386c09286bd23aa05542c546bd9c36049457a86f10dda2ae49e2806d009a054c7a342cd9c3604943788cfd0d7e16443788cfd0d7a386c09286ef1e3209b40108d6f009e2c1416694b5099232ac794912103da3dae347878a99fb3dac98542cd8042057c3778e1b1e324be467e8153056e0b347e053c59572120c2c88149025a0174482806ca783103ca9d53b9833215d43284a638ad2298a63bc15319a616e4057824318ed1dee3bd85530a094e963c38a3aa7370d5c5a187bb212312a41fa83f3029e093402e507d8a3e18742ec939b20f92f9e48b84a90f7512be5f393a50a921e3c16d93b9132612bc065836712ba4b4c15a86ab1436072c22c44af8a3e18742a493a50ae62f9c257907d14621e3c9dc899305b6279c4bc8db312ba1e1c5118a3b28fe11641b58193184e34cc0a9833b121e28a25f3d3a50a922f9c257c78f277212ba5f3c61d274a15cc9128a97145e147c84889e70a9241f43fb878f05b64ee44c985050f56211c04c82a5066605f44bc8be7057a0fd4065900d84ce40329dcc2e905c225740658978a74b4e949d9c9d50d6a25729d2c61d0a3e15dcaaf93b327494ede59f8b62a767557c2a4878f19e20b844bc93a780de2d8a9d2c78713252a6654c8110a747178c29653a1816616ec28b4a97945e1e5454b939b804228129ccc0b522294e5e2cb8ca6a71f0264035434f9b9e0d7c1a78cd30f71373e3de85cd1b9d4e061b782b6a6fb0e741fa537b816a3b5a722ca0d1c8a28529bccdc30c9a12ec01c9466a6db0e2c62a5367a16a1a3a2a5c54b14254d2e4b3838512f939de4c58e77130d3b2e1fd83f302d63b2a9a3c151049e0acc1b8533b8bba18a2924c9bf0f3227128afc9770f3225f2784cd3722be28aa381cfcf19a61c0c7844271972628b43cf8a0883e709c40f952478cf6259c4be8e4916dd49161c283caa3cf05044d3515f8f3e281a3a1c7410e86013a844c5c715d9414e59483faa0a327b459789fca00f254c279894e9fe3016c02b85cf26792ed68af89ea97472e8c2e18bb516bd38b62ed84429a3301d4039874e98b3252414c894497a326dc1c189a0968b025c03648a5874e0fda06bccb30ef900ce06b8032907f3fc44d487a31405099613982650ed520ae0cc87f507f50c963c18d9c819b0a1c1d283f880cb31646da806512921e0c0d84065819a254c62c8955128a0bdc17082f11b6e36d447388a306360e5c3c489510a9217641928ef912be165c312806526750c966da878705b636d46db839718b225543c489510a9203344a9883f105606ac192482b9b6e36d41cb80cd18b20b6c415483f84d60c92415c95512a61e244a8854903de0c9616c8783017e21d44b040cd98b2251417b89251b6e36d416d8021036225241cb8325002603345a282d904d64d2a192cc5912aa00844b08db51b6e25140d88949072e1e244a885dd1a922f441929025024a20ac452895b0f0e00844b0890f12b120ae38389570f0e18663498958864b2f4462c8955004225846da8db7036225243c483331faa0d5c4af8d19064a34f21cac76d07d61da2192c6cd064a11f424c895b0da619c44ab43258d9a00842c3858f1042186425f84cd064a12ac363841d018f256c369895680cb1e442ee8bed165e3f840ae8395107e20ac06380649a331e447d1894e97a3316401089611b6a36dc0d889491a92164c68c895f0f222f446db8c59004206c44a48db5072e387c19488b91c5a129433c8e738f0e3efa716cdb71b6a316401081b112920e5c81281251a92164c4aa896105b61e244a885dd0a9201741468e2d07e1387e254804d23cd34663f89050914b346492088a49a93401c6da4c59928a0bdc4928db71b6a0b6c0cc8e1f0fe61fd43f6895f12ba39cc4b0814112921e244a8829306660d547ea83530f0e256438b8c5912a6178c6364c5992ba) (ReplayFast.packedGroup 6 0x1fbc3738b68804f1e746d890210b664bcc4b2899d0f861e843f987ef133226ac17880270b6651e49fa878f0be20f262a1899e801f1e744d587c30f4236c481085b90792268c586800f0f7e1ee425c802728f210749fa93470c6a2d7a25cc5b910c24cb481785710c92143c2c5400f801e009a1e4cdb120421e743e187a10c3a0f2425c8842854b16e415248438b7226ac3d08843152a4e243c748438156009a25cc61d1b6240842dc89ab0f861e8425c8c3b09d912e62dc80b322d22a1c23e82a4879316e430e853d0aba482c6ef892b08fa02cc54382a5a11e3b4211fc4b904b6205209fc13f07920a9411f44d5803e210c26a4837851e13a442987730dce1bdc37f8b33173646e40cb84cd1c4a0fdc13a88369a932cd437b8aed0ce61f04470c1c719a118565548365258d0d261a488e1101218541c987c899b30e2466c4d3d8d262692697c0210f4133f634989a699c7386c8ce4c8596be170c0598e5116024044aa180a898c300cc08d8b44976b15c428b8e5101512bc60108eda94af13f452b4ac7a10e4eb2287c5b90a1d29c60108e8c947f00849c3438d8f3a0e3218fcf9503e509a6134831e912f049ca8e4845a1ca33b22fac7291ad104b62e185f4815f008482c406d815e01b2090c12100d9046e08d806c824f049c03640db81b601b2052c0a500d902a6054806c814f029c03640bd825a01b2049c09300d9005600a80bc826b005409a4131802a04c2070c01501c1004e00981349083004c09840e58026039241dc9530b32253a418c6db1275208e0be8650903f1a64350895c8ff31bb437290688e1f02cc2e2841b0a391af601c8a708d5b27a43ca89dc8303060441888448c8f05340a191d48c6f546c519458da696258a1b9c017088d04061fd900d07e902b6a1e89a6815702ac3c3800f015a02ac3c483730dca1632055c0ad00421bb4372800f04f607cc70d86cd020202ac31b87a70a7a164c75b92050d32489231bc6e5015a02ac2c6c6f10dde1e3c16d86470d623eac7d044af9eea2852055c101015a003c3c280ab06e728dc524841b259102ae01086ed04f607cc36680ab132e299c4e287a70247003c0108a15015a386c37685931eea225c05b866f158e145a055c0ad0dca1bc4377878f05b60dcc17582e905ce191c05686af28c202b401086ed0dca003c13d81f30de2386c36687a90f4e0ccc2c984af1e7a02ac03695070d5a271a055c12301564d440ab44af937224dc387895486e7264c3588fab128d040601086ed0dca003c13d8a33135a265486f8a2508861e1484040ad812e040413d87870042003c70d83731316268c4b881b105c202b43c7853d27410dce04b81010de21e1c7da86e51c360dcc05993a1187614f42b3878f1e0e4b0452086af095d13b6357899a86e7008413d86e5001e02b48fd81b11f1a4772056c6f102023ed404b800f04f602b40de81df0f0a19d40d6841b0d7e15f490540ad8de209ec08086ad1f6a025c0078e1b00da02b428d851708360b463c2857c82030084376800f0d9a04044be897b12e23cf44b54101801e1bb404b8101142627a42a9878719f90406010800f0dda09ec0f986cd2641025e01086ed0dca003c13d8e1b0d9a025c08086cd0d32278c512943f144d025e080906705a2269c4b289a3012e33bc495409780424e842b3809685a3068c166c69912e9079e5068cef127504068638a2e812f26bc4d18d2f133d003e378912b09da4704169804f0dda025c3728e1b04f60b343568e67001e4dd48ac803d03ce01b409180ad15e2146c40f86350c6e19bc08083730f1e4af416890551a910b4616d948f1b39079e70d86f12256470416882d3009e16340f342d3a256425a168c6bf03163f7204bc6f104f613b4356800f059a44ac0108e1b0dde225c05b866f012e01b4a3082bb0f16051c168936f0b1d025e05b802102463c5404b82d30f1513b637686e504f61bc437786cd09da1af451789ab218a191e16d864705f20bf44e09291127d1af627682db059a1bb4372827b0d9a1a644d38a250d62256475081a314b514c630289e689db008437686e504f607cc37886ef0d9a13b451789ab0f52328caad85311381003e378912b1c36478c2f8800f0b161214305c12300d914c63c79291230113b634c8021059a1bb4512827b134e07cc36687a91946554c4de86b112b20c2c75044b1a8c24a8c15b41f3a92a34544d641e7845a003c01082cd0dda1b9413d86cd0f16079c0d681c30962008468a94390f521a64aa9400f859a1bc4895827b0042386c37786ed0dca1b348f185f123823ddc35f858b001e244c0a381431ee61fe43c484ed0b1a07cc0e1853083e706b486e81f31ff64eba2c6c1bd232513b67b987f9252215ac32884ed0a620c4468b4531896250e49428f8d028239944a242cd8dca09ec2c682cd0c16120c35f86bd0f0a003c0f480210f0e06b40e181bd0a611af630586f11eed182e2c686f1225609ec35e8823107617cc305483b9042003a411c58d0e7a482400746bd845a5492166c58d0de244ac70d91c10d7a062c166800e8d7b1bc489591c11c364dd4733858d002e3ddc35f86bb001e07a435e8513112e208c297868e8d7b19bc0d6458d8de244ac13d8e1b0b1a4dd4356806d024602b45788ec30f0e360404b46ad890a1054807458d8de244ac70d858d00da3214242925f2a0e))) (q (q (ReplayFast.packedGroup 6 0x3adc3078f05018e33a43d2878f14ce3efc16d82f11b363b444d48f75078a3dda4d4c03907da13a42ba944d08de0ffc05392cb0221234e04a921d0c1e3c140638ce91f7e234c3c782db05f60bc475b8ed10ae626a2469c8d30d2628646ac8a390f12025490e88d30f4a35d26acc8d30d26031c6ac8fbe9aeb2f746cd4d598a7a356475b854f1ee61e246ba4ecf886246ca6acc60f1e0a33a42748a19007211bc20684171aea0c246ac80b3015201740ee828b124535d604a80c7210a48cc22d4d5999d2183c782944d007213a43e1809511a6031c68b819511ca017491991fd29a62c9e265874e93532c9c01c80b51f66480476b8f9123d1183e063844921b10e261c494e485bf0c0c75f409591a60c8c30780c711a61a4ca0d8ce91f7e0a3c7678f7320f61e946bc8d591eea3e546cd843f1aea2d542b68ad305be00e41888c5d00ee01cc03c82171e8e014448f92391f621f241c589a9065a3e8404a901d815204427d0c431081a2cc27cacecf1eef1e247b94ecf9ab21e943078d791eee234c6fec693266535d621f82df2279183e6ac8f75018e33a436687a500421fac6ba85970f023dcc2a485d91bfa3b3a306c60d0c1d39963fa828f19b535660638d591f7d357e7c88efe9ab333a43fa88d30d9a0a3c1918cdb89d21dca5dcc59d1abd234e063908e8ec33e4462944ad8f023dca12fc4e1218904ee3c18d9a818f1e94063877f1af1031e2568f75018e48743d287871b360b9c67486cd2466097c3b08f0509d2116c388876d04f204ea3b0c0c7243a1e943c38d9b23c6299a12fc0c70f0e48743d28d9b14ce031c3c39233243a1e4458c916504be234c66c916884bf031c3c3923308b648743d28d9b095a3dd412f82c31da21e147b985430a9e09747a38eb7257635d2256c0c7243a1e943c38d9b1772299a0f6ca672439031e0638f7517721e9467481ed00ea1e1c6cd878f095a3e1c1758f0501ee3ada256c7a519d212b43988d7903da1e1c3548cdb22d1031e3d28ce903da1e1c6cd86cd0fea0644063828f0ee613a42738f0523c61e3c16d82e107f6206c76840c78f4a3e1c3c7853d0f0a031c7b985431e8d169e0c887f50ec2139c87c44ad99d21b342568f750fea418c3b444ad99d21b343d28bb9095a35e43f58f251f0e1e3a256c7a5095a35d45dc861d0f1e07b403a87a50f0e366c67486cd1f0e0bac1478eb70eda03dc77684eb09422082256cbb90f4a33a4366878f1f0e0a3c7ca41ed8f0e33a436687a5216a21cc7ba84ad1aea165c3bf8d790b4e26a480e804f0f0a3dcc6ac8fa11da23c1426f8e651f761db486383ef03da2d4280ecce9216a1b344398f7517721e943bf8d79095a35d41438f958eda13446474bb98a9245a22d3c7a50f0e366c3668ce910e63dd42568e2d1ae912b63668ce910e61e1c01084ad135245a43d28d791eea2dd46cd44ad80421b346748873216a1e943c38d9b17720e6402784ad0f0a3dcc2d38f0509be40747324bb98d9a33a4439878717723b448b48d598f4a366c17090e4977300843668ce910e642d43d287871b360d445408329024a1e147b991ff00ee12b42d38f051f76137c7ca8bb88b4f1e946bc8f7720f63dd47d085a71ab147fe0278613050e0884a77876d0942017288dc12b150135668b28d592235478e2a691698f0a3dca4d4c9a90da626928b2c6df0daa28628a3c4c90986161a88dcfe111a543965c08f74a1bf42d4028868ea1b72e7c327501d87c21db266dc6b512ae1e946cd8ce90d9a1e3c533913d243a336c14793150fea407286cc3232ad5431e674828f1e6d43163f592a68bab01c488381530ba942ae3038603009d425e3b58b410e9d423e50b86d314413b3e7678fbe818f1b34674887303221fd406387730cb2419e1468f90818f33a406384e90d6a3c12831c6cd19d213a478287f51e4a1ad406348738fea42d443990b5009e0a1c3b5505983762312810c4a109d54076a068772a01b42d43b64cdb88920c8c50b8a190daa1b5c486888911963dd43c887a51eee3e842d387c710120e4c66d87871b353e863d28b871f0e15347bb8f750f2233a436687cb0f8e1c44311884709a20f1c35489bb1f2b0a3c3b64f759eea282a469cf9514321b844694f958dae1b4ca6c4f778a3e17747bb4f879e36031c1748e731b353dde8378f758da6283a611c5750dc517b62f68c229ee727d436989f09e8f279436989e09e0b274c36989ce9db70e7c1d0804e9da353244b94eb7927a1b4c49c4ea18fea206c1fa83f3032e3a36146805c8fc34a043f04e6589be1da2452c1911149373e7ae91472501360614587729a5f1bec59c4421894a108261dc54d133d014e170829700a530de1478f250eda1fd47764b698bd20e243e54a9583321fd45894861a3fe26b2421c1a7039920a66e788291e0920fe2748cbc8f43266c34f89a6804f12e401386499a5e20fa25cc9ad03e6008460e4027804e26bc3f280210f4212e466885c71086269456d8649048a093c3a086c91dd2121a421c027135e1f9428790ba8973009c4d787e50f421ee2013cb0d0f4236c42d988430fde003c3df802712ca12e44d292d128f1009e14f8ccf004d210e3d093451b611e8637689a50dce42ea324c021183a26b428786490dda42f2324cfd7186e0914362450f8e5614dc2e48cd126863f5a25cc6a50d261aa44d589a71336) (ReplayFast.packedGroup 6 0x471a67ac4051689220e0108961004215543c38e028c7f16d489594eb0452161424191330661155631f80210aaa289c01090ec8c7f0084550863f13d6317450a80210aaa289c44191ee8c7f00842aa8a271f6a34bc42f89d90d4625822aac021132e2a842aa89c52472285436c8e11146618fc4be8c5d052e0d1c4f585bb19ea2aa291cc021154216bc4f58785161f01544fd485f9f6a16ec42f45558aaa384431fc0210c7e2854550812329523ed4953463f8b26008489585b3039628cc94286728aab00842aa863f11064b744b0463f80422a8452785551f6a16ec55481c724711556010863f128625f497b85550b72048a34dc03d0d351556010897d0c7e250c97b8a1513d6155458752f78b5e008436d89eaa5bb008489587f5051a1bec3b984e925931ad44ec489b9116013a31fc0211136258472a889b247244ac2d785b50fea0664a71828d0df62aa4a0a877310e605d4274863f007e2e8400a810ca47300845508a1523f648e4953cc5d13d54a1636680ab21361e9a91ccfb50b76538c37d835315521054aa18f01848602f4197489b8042226c2dc9238913700844f58aa11e0251fc895889a9e0300844ec802113d62a84780888311353c060108f0095432a84010928512fa4a9c05586cd2972426c866d29d14652a86010928512fa4a9c33981c71542433433852a785ea2582942c2db25ba4b240e58aa1250a4a9c026945ea5934b2415e52dd82a64b740e5805d0952517a96ec2db056a4b260268672a54f4a1478c804d10363e9c339528585b60ada923c99705d22582866c2db00420a7c17b82f5239243244a18961219a27ac91ccfb50b7616bc0e38aa90245433601090cd2256071ca3f8289042227640f291738d3e289a866c407004228cc3c490cc9c232a8401085b913d616cc50a94b925362584708897c956f04ac55b4b0f90aa265a091ca310d4a287c09186cd1da22ce450f8a3314622c3c4f54d97a73a2d12587ca15161e365a807c399233e400623e92fa9da336f45184d9798ba1a643588a2712c229743c390c88247287c0918ed1142a4a145194123943e3b4436c8d97095e3c044ec8b390246400402d84af143e3b442c98d970a263c044ec85730192146c36c849d09463e3c807858720f239a42648cab230941e641086130b0d400633894e30e153b465198a31161f101c587841b1b792c3e83c86990f0a289a36cca31142a27145878f0113b21b649238ed1143e400420d84af13d628cc6959173141241ec0559238a0031e3c17882f920014a1669587a7141241ec05586709da328c478089d9248e3b444e25247942a14f42a989eb1efa04da36ccf01161e28c451986d9143e1b344ec8a15248e27ac91cc6b112c22d8c91c524794661b6450f86cd16713c063578a30961f28c45878dbc98af33a462b4b0fa48e0a7c3fe8a31250a429450f8b0f254e3aec98285cf02a64b247808b630f5d4b263589000a54f287c3808ce6961f106c674851b016e2c0458787c0a50b491c51892f7026d491e5188a15239231744f5878f0d4a14f42ad8a1f248b3df44ec5239a3923172919d3930f71062e0aa8151031612145a2521d8b5e538290bc0a90a31484600b9062a413093c0a8805c8e5f1cbc362822320bd481601b898495bb484456e51ff8b322c1a8fbc4e323c7106423751b382420caa8b4c08700ee335a8b2d4790dda514c3388cd70832103c03b808720c544ce6dd83ab009d07060e0805ca1cb02d415c41b58f4a06d44cb508f89ce423a86ccf130e99431e0548516a183064487c508f8b823a9a842ca9f23a906d64e28a3312c2287c0da8c50a0c71b1436484c7090d405e19483ab0752013a7d9c05b0952533a7cac07700e6186a433c9b110ce260a7bbc789132d3dd603b90c09ee7029c5a24f479a56282a79ac98b25ba2852799c7290d893c169518b449e07198c6ca8693006a289a768c69314ce3ade8fb8a26957f2afc136858b0b1e13140274abf82562afa585c077242d1c864ea869f0f0e288a080c36702020ad21c3c3870e421f2215cc2b903962c2c15b4d9b8bb2177480b4429885226c26accd5919d3334c1b68ce89ab335646bacb01016e0dbc7814d599aea3564a024d758a36356620e92f299d3334c0e582bb19a6072c2e68b010a2219da5bec70316fa334c2dc87b103963cca5becb471e6a2c02307c60f128924063c2896c8c1f249c4b38c2912d61aac4b9954d0d6a4e2c8218968895b1f0c25645e583be218a256c975248e258a0f6c275226504ee0c8804e819f25d4063c90113c5025606380951f7d030627a85e50182149a04ac7a5019e35e43078f75012a15242564095812a1e940678d7903da04ea307cce90c1e3c143d280cf1af2025490e86cd09d21fa465e8d812502357c7a38d590aea2df26acc7a5019e35e4674860f1e0a1fa42748cbd25021b343b48737009e36046af8f47012a487432b818f16fb30a475b48d3861e4dea067c0c71f7e234c7a38d59012a48746148eb7018e32cc3d280cf06120c3c6cd8ed1293214e627f806a819f234c3078f0519d23d1c6ac85531eea13a429e8095243a30a475b803908de150c7b9944d0862108c02d8059018e0034067811117d21e24a6240cf91a63d1c6ac85430a723dca006c431086a00e429e80cf0222044c053818f03762df40064d59812a48744698f471852)) (q (ReplayFast.packedGroup 6 0x3f4203dcb5b11de020403d807d17c13db62b8900b1bb302cc8084b5b81021e3c8458d0b11ce1e24481854f11c6153447d80390a8623fc29e8dd90d261a644868b5b123137666ec89089d830664182857521de00e468b947f01a247dc02e815102a629cc02784dd1b524ee266ec78f010341ec4848ec111ee0b9c4778cdd1d8223dc17388ef21a241ec484807d01023db499d8902a19b1e643e54f6d9d8223dc1738f6ca14b07247814ec1a19a246476088eb05c242944774ec19a16239c86689190d4a24340e482db1d81433683d8909219a23ac17088ef1bb337643c1917b124137666ec8cdd8a9233728bdc5dd19b92e9e3f5836716522e9a866d0cd11c60bac477908b1a16239c16d806300c2017c022804100863eac8b7c69329b1433668588e7019623ec8b7881b0d52433448681c9258d45be68588e7019623ec02c90cd9a16239c354890d0e0e2d8a83dc2db1a16239c83d88ef05c20bac17388eb11c623dc0cc90cd051e1fd454a8a7106fa206c1b384e7123a45bc4908c7321e61952639c4a918e6116a8b7c4e70fea03341d39281009e195425490c4a19b342c47380cb12321abc47d507ba0f6238c17b82fb11d623dc8668d0b11ce018c030805f008a0104021828f0fea1e1c47c8693121a072459a908ca0f7433416d907b11d60bc447b8d0b11ce459e14787f5152a4c5476d50d18f06248283dcd0b11ce434483d8fab1219434668588e71352433648c90a58d32422e3c38910a0f71aa447d505f816a32bc0e2900aa03f0a248ca500f9eaa1b8a7b6c78911dd3c0e1b3908a9a17017c030804300c601040228d0b0d4223e272ac5db22f5384620685129a17010c022805f00c2018c0208d0b0d565362693c8f7068e51ea685cd0b0d6a23ea685c77f0f0e1e1449088ef12060ba469389092086342a693c07d0102152499d4d158f022482687c0950f4d342e02a88fe947f1b9479947db8f0a240a397d4790e5e4a6c376867128a6459424c90e119a64bca397d2a125a1125e39486e70d8a1b0c3b5876910ba098c24b82910c6b2bb4646443d848a3342193c77f124102be21e8757015e3304169c283143d02be0578757050619cc50f42839e064292057caa10eae069419380af12fa10f492087a528a611f451f8a3102461cbc80f909d0506343c02e860b05a61f6c2c585f113f6342c4a1831107f24db431a8d1713b1343e0e38136947f1d5c193945308fa02bc21e8a3f038e4e4a51fc43d006a289c4be8757154249040e8805d0c161f6c68789431a2a28fc3c790c925962d1268ad3872265343e36d8b590d3e27ac29e92448fb7478405290d085a7065c0c99365142902be21e87571542490419387a505a61f6c0e2945308fa206c038805d2546182c2c581570bae02bc0be8197142a12bc31247db95421d5c16981a5087a0c2c92087a50fb6048c397901f233e11f440d82bd239a4a8c02e47db8eae1f6c21e48498d26289a169c43d0eae2a843d282d30fb700d45b1854790be289a169c1bb02460b4c8e087da85a7151c1b182d28fb745bc6c6901e887b258421e8e548e5f460c966443d8eae47c439486c5087a22e43398d94887b47c43ab87290d8611f4362884915424904193881b0fb6015c1468ddd0446013c8c18f6d22ce05dc2fb816d21562d1439783f1014e0bfc21e47dba3e21d5c39486c51542490482f87db2546365455bc1a90ce51f6e394905f0d8611f440d924110921f6c98f860b02ae162c5a281970f0a10223edc05d1036047c0c481568e5f26bc01a872903621b143978ddd2632206c04387da9543155450f8f03154129c6186882a947f27ac05785530aae156450a89d925d2250a3efca150aa627aa3abd3ad0156429a193ca3f0d9a2adc193822f0732349c1944327947e1e9453883271c3e4bec55c847d0dd2163c091925f01790c9e5388a3f0d9a2adc3d2839b203e120c3ab86cb06420c9c8668abe8eaf120c51f87a50eae1f7c091859103b2384405e4a71947e02ac1188a711576343c80f90f12a2228ea2a3c1bb0a8d343e1cd923094e31aec24190131b1128fe51f93031e3a403c1cd8483203d28fe3d28a3f1a1e048a51fca3f278a44ac05e8a7126022afa55bc7a51a2a41ec7bf93af27124f2c55b8f1d14e228fc89553cb8f4a3dfc83d80ab143e34549d79389192e4292708c48526324acc3ef8e110b0d4f26114832ea7133dfc2da9388947f0d4c51f53c5890a490489d912aa75f1e947bf907b1a2a048c9d68d0fa75e4e4a55bc47d1faa01748078ab71a1e28fa9d7c55528e653c4538901f08fa0e6c97d53ad81564e4e7818a1ea71304941aa8abe96a30c2c5a8538781562ce29bdc28900b92c8e2b78b22a6eb01747c88b20a6df29f45194a719e3a29c29b6c9fb0a9a0a7c3c7869f21921e1c513534b8e0e1bec8e753458976335a9a1ce65009a4cce2b786e2a643042c0878575007d4c560cc882b261713845a08771172a01344405305853e0bd403282e11316260454a919aa5f3033494052f7a7a21cdc09d8880a5bb0ffc26752b9898a335c33b52a78042230a942c7f31b9548e614387f5033220ac1fc804d204543b602d80570ba538460108aa18aaa429a42fc693143d155642f80210b5e27ac2aa8aa11107015495c485f910638440108aa1142a048c42f90eca2671a7c4ec50ed80424a9a701c1c90666) (ReplayFast.packedGroup 6 0x23de0e4861491e71e1c45548e78f0a22fa21cc4390ad211b2461c7871fd922eea5687dba9524a4212cc259117e0b243c288ce84b3096445d452b805600bc2958c670bba4a9c46f42c98fb622fc164878111bd0b2647388ab1186227c17582c89187239c45582c905c20b9c17488a71166228c065949306450b26461802d0d26232c47388ab00560b244838385114e524c45948ef83920d9455448eb8df234a2473c7db1ac1230e35088a2913b2a7c11893d68fb7227446f87db118613d4015802f0d321a7c34988d7116e232c47588e70df63a042968c930a86175c4638d5f117523ae01787e91926231a473c69311961a84451869f116e1f6c46182591176023420d81c709ea00bc7408c930a7a231c615901084b3147c12c48e3811a071c669489d8fb6230c27a802b005e4e8a3edc02b005e008446f87db118e15245e547db8a3e1a7c45b87db117609662a182588fb7399c34988ca8b4f1e1445f85430a9222ec82188c68a6b15bc7c88b230a2e196402e80b31edd0f3e4c28543130d0c9e29e8af9205109963058b44823b30743d18a068103438c4e4855713b501fe6df897080fb19c451d407b846208a4093811d08f60172031c07300ea405c91f406195921b0a02fc18d1d322db2022c3eb042e08640ef8fb080872a2462540418086011402f806100c6010403d94d90d26244403e890919ba1f6a03ec043008a017c0308063008201eca6c86a512321a4c48886a911f614d40408d0b11ce13a403e88f70fea214c85a868b0322513447c407d8086011402f806100c6010403d94d90d2624441e7832680f702043c7807b12321abc47d807d122214f43c289030a86434203ec89d00f72d6c47780811a16239c03f8d1511fe01ec47b807d0dee1be4383891d28f6369c1a388f311d6072405b90f480fb01ec47b908b0a6a2d6c040807f00fa169c4908c3d04c9169e03d8e1e84cb1fa413288e30fc101ee8458d0b11ce14d45ad87f50b4e248403d8f2504ca238e398917b03e901ee68588e721161fd42d38921114a23ec68a88ff2696238c03d45a7a116345447f8d0b11ce1fd41478b352306247404087910b4e1bec3838f91032e4ccc47d878f11c7345447f908b0abe4d2c4714a7f8e222cac44045a78fea342c473828f0a6a2d6c4778f2516821dcc388891f0b4e29fc47951838dee2bb49724d15a116342c473853516b6020402a878f1206155c2ac88fb11c6513421c918311ee0f3c68a5183851e214c1398b54a11724248c18cdd11fe240c8e6908a8fff15943ff5183810231728bdc1a70ce545be57687ba9f77170436e4c858ae232127c4cce90a36107475d82ba99bb152466e4e1f879e23da47cc8e311f21e3a486c0bf1f1123e629e854f0cae17f448148a589d232f494088531cca0a3c39b804f032222940268654879f2d6c4778081070a0f3a2f0c28f1c3d14d6031806100be011402080430bc223e47dd88fb0a6a24843c0890301021a4c486878f00aa14f4868cf7d11fd14d629a88f316b623bc040838b2462017c030804300c6010402285e111f23eec47d8b5b0f861e2c86888ff0d3224640408d0b11ce0a3c3c7855922dd4346031806100be011402080430aca43427ddc05f00c2010c0318041008a460a3b0c039062206648778f3b02ee05d43b08289178120de73288371a4f1bf457645e18f0a240c2f088fb0a9a33722f0cb5b11de14d4479877f12420e2c04092311a16239c3c2890319ba153c92288e312323eec07b453599ba17841be80811a16239c031806100be011402080430a7a349c47f85530a86155c2ac8909120623ec471878511f21a6448c84e9289a14d47ae92309a4f020468588e722f61e14481854d0a92153c47d890911c6491482f891911d63eec78580f71a4e24728bdc06300c2017c0228041008623e429e917b0d3e23ea8bdc06300c2017c0228041008643428b7c8e31c3f0c4449145e180c6018402f80450082010c2f088f919ba465429e8d0b11ce45bc34c891916b623bc0408693121a3df447f85530ab224244718f0b2ace45ec48e88eb11ee1e441a38b3d0a021eaa3ecc7d91c3e4bda2f0d1950f0a240c2f0891919ba4916031806100be011402080430a7a150c47f8f7d0d4a53622f0c785120617840408d0b11ce01f466e85490a9e150c48488e311fe3c2c54a905f123a23dc59d88eaa4630f3c47b51cd8ab633728e0c3571686387c3dd519591f602048ca878e80f71e04471807b12054656031806100be011402080430a9a240c3c291838d3e23e28bdcd0b11ce2a5444e45e196b623bc68588e700c6018402f80450082010c66e916f070a23dc8c185e111f6156c2a6855f22f5460e5ad88ef19ba45bc1c288f71a16239c031806100be0114020804311fe154c2a1855922f7242448188e30f0a2a5447c889d8d3224622f0c043008a017c03080630082342c4738cdd0a7a3df4a6c8b5b11de45bc1c288f70bc224242ae854911c6240c188878511f21a4444e89188bc3010c022805f00c2018c0208d0b11ce337429e8f7d29b22d6c477916f070a23dc59180711faa0cac8bd89030f0a23e43488919152a399470f85e0a2f72d6c68588e70a3e153c82e90ef11c545be29e806300c2017c0228041008624843c0877f120623e42a1854d11fe23ec868cf7d22dd422e81988faa0f7048402e4be19592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4065802c846f00a4065830d0f0a0ad411b9290913f3fe402e43efa73a043a11bc1cb1f7d00ae03b91051eb100a6014802b046e0fbc53646698fd60084186835115fa0e743348d53031a04c4420883b814e0ada3dbc26321051e5e60e87aa87df08dc065830d07de1862334c35126f9140ea0989f686c71e3c3558a38805700ac014823714d90ae63db8b92846f15cc8df402b8052032c01587f506c61862015c2b90f2e138c01480cb2652170430c830d0cd20ae43cb84e3107600ac2819329093612a42ba819920ae195c02d839508ca292c93b861b021e08dc3948d7f002e3e0211bc2b3046e3464219868b035a029a41dc30d0a060ae43cb84e3033215d432b932909520d441fa839b009e201e26687688f2f15d440d8c190cd2066401480cb0c321b8c87692908cd31e5c97486688f2f0c342f985f7009e140c334d2bb0052032c30cc61912a21ac44fb461980aa169e4a786b113cd140e2ba819909d248e437144518f22397a15cc575057100a601482e90d561ac44c688bb13250d8e05a8c1906c6402a1f7c7ed03324be4973402b8aea06643fa86e31eba48e41fa8371250244140bc861a8053032c1868029129e00ac29e85430aa625444aa819907de1b8c4ae84510f0a17c44ac86510d22138c4ab881b29191146065802b0a7a00a44a7855312aa06641f786e30572257c186895310761e54228865109c6206c281948d12ad140e4af93bd0f4d11460658953005614f4014894f0aa6255415c895f100e032c014802b0a7a253c2a989550572257c0cc83ef0a862544228896112a6175c2fe85f9009e140c18683f104c6140c4a3832908862522281c795169511463f685fb0ca50fbe015853d019600a44a7855312aa0ae40cc854312a20c341b883ef12c2008456a87ed21da138c40d928e87df032c186802b0a7a00a44a7854312a2154c4aa837112ba0fbc3c285b12256256440d869112ae072c15a43ef819600ac29e8029129e154c4aa82b912be1e44186854312a20dc42c9895321da201c3d393bd12ae0ad415b92910386129424d9299014d0dc62748f5d24720b262fc85fd009d0ae60cc80cb061a1fcc80781008057032c01582c907de0ae44af830d056a06fc0658fa500ba2e2c04c895700521a944ae86fd159a0dc215cc0cb0592251c01484510572169c4a942b98196253c4ab86a512ba0ae428145a781961e144a8877f12c214ae43a82c104b9140e065802112c2329c4ab894f0cd200b4744850288a3032c30c895687df00ac18682b7014e026406582c912ae00ac014894f061a0ad462281cf22f209241b88021152625844ad87990d4a25745388acd12aa257c7c38c0686e3401c4a9894f06e20d0c282895512be164c9764371929e254c8038bf88593032c015830d056a0adc0e181cb014e4a44a56895d0d3225645d68803020a4f02015c02b039b206c065836712be0d444a48797066634ea015c0cb06ce257c40d8333005607344ad42b98b2616844aa82598332308a0e6c9570d4a3efc4ae872909ca1ba41ca402d8f0a3efa015cbe512ad00a6065830d0ae602d490f8c1917162524199881b12be1e5c20b8edd0a39006600c88b3005200ac01688ff11560ba417588a30196227a016c02b0592237c467402b80520b24467802b114600b446381cd11ae1a943c785a71195073601482590ade006445982c9119e0a3c3fa84e910a642d40c89343005f389432b402d805a1e3a015c02904b21aac35888cb11ae2ce445f8d2f0e0e00ac5c088c6805700a400c88b304b215bc7c8923a8053006445982590592233c45b80290056229c037852a80570b2446788c305920dc44674029916e1abc46b88b700521aa44654029916e0b244678029005e19cc33884070572231c2ad802b216a239c0e684d108a10736463855b04b219c420a86731022006445988af0ed21db4479828f07de017425881cc805722dc15c88c70ab600ac12c8671082a19cc40880751bd622bc00c88b304b2239c35a88a3038e01740c488da915f0b24467825910220064459881b1faa0e5445388af0e6206c43c78b5911f10ae616488cf0056096433884150ce6204445b8019116621cc0c882b900ba239c8f088db20163b0c40d889f22b22d6445348e7837a14aa46dd1e10236055a15cc0191166064403a87f504b20a3412794a9038e50541fd8e251db6314c18b402b84b219c4288850b057219cc0d788b70056236c47388af159e229c5b1852a91cf096433885110a160ae440888b7003222cc7ea88e70fea308446342b9803222cc12c82db0572229c17a82f7114623e647c889e91e7071c29548e78592233c12c8673035e204401588db003222cc47388731f22064414694a907f643e445382db159e22ba473c259102222dc00c88b30d3a0a3c295c6b5114500ae00c88b304b200ac473852b167223cc46b87f110222bb4481c69d0f820a3466948f3805609642958b3911e514ae47388c70056096437b88d711e63df445f853d0a5523ce35788b6917f096481988be91cf00ac00c88b51165237e453837185c223ca015c02b119500b616488cf0a92239a015c0191166096457f86a511ad006647f88ab0592233c016802b18820e143bf88de800f15c43f280190b863d1481b851324b2001c1b848ff85921e1c46748fb851e352247cc2c9119e1e1c45582e1114e) (q (ReplayFast.packedGroup 6 0xe4187831f9c9e234a0b3c98705c23df40b3836312a1059e60b816701320c7a0b3cf7d13e2059c2f2c69313e5059e28b8593082e059c02e8cd31f6a053c4fc8e8113d9059e01c89871efa27c40b38e25062226d435289f70516084c12882431e6627d42f287110e6252ec4fd45e58eda114c3474167881a3df44f885e503c6077c01c8e97009e3a64086816716890c7e7be89f1063e179635289f6863f395c4f98039081a105c744805d063e145c2f280a8863f105c4c3829705c23a2402e8e5713e627bc7be840d063e1bfc8a489ed184626d4154833317ea3e6a74bc43709be11b2611c0f709be3bea18fc59305160a7c4fc8c2300420c7c46d87ab136a0ccc19e85e115a6267c0ef8f009d134e8405989ed0a2e164c2e6814f13f23a0668b87950f560d1c18889b4982f261c14b82e11efa27c428c8099182e00e42898c2b166211bc250805d0d2627cc21985e5242d305e60b8950919314f47988ea521ca02d475f9115119214640aa81bf082e0172733c0390612135c02781e11c4a017420b846f0942144a72fca49146e14f43c389f31caf3df456046bd81a21af226bc0390612135c02e8083081a38940ee92cb2039389610a8249042d135e20b84d708dd05b66d484090c2605b40894e1f8612345a6f2c05513d937863c48988875f3dfc78483af1b8b49a43f04dada132138427390c1009d366e3c289ec8e83100c3a04d7595121eaa3a0c43b24190ebe3d28f7f1e1230741d883af009e1d043ca877f0fa6280434989ff1aea35de34c8a969aeb1b9436184bb0ed1358603b80730c25354e24d8d689a93054c9c04d3b831e3a6408649039bc2240a697cb150a3504e607780f1102a04e48974d1595da4b7a299c53325c9240e37b87f110222bb48c189029a171bfc9724cdd8bae16246d64c9382f235da633cc670e820eca643c90f137d3206a1089f298cf46241de4c419dc2185a471c5cd11c530f672187ff11c72c044714b818b862e02611c05b1cad307e1b38b3f0f7d301e187903c97f301b428b4bcb8e7a1b2a5c9c7b123a62a1a5c5d07d13ed2e061b38eee96b749d40364b4b8b961bf420b92f495f302d485c4af196661f04669828d1d952b7605a8c8095b3533c34e8c8709d519e620e86788d47272435189f295ab2d9c4ca4acd80ae10ac1248aa895974e7408643b595b242321d9c3b307692ade9a38676953f1a844a64a938f0e2902541c0b302ad24866748d7491d727e42b18a1291331e1c8a0489183920c044758f168cf31be433c488d9132223438e8890923b29543c7491183762d42484c93b0a9e27ca44bc9390a9e27c2367cf1904d91436349843e820f225c0838017025614342dc90350b151a267e886ff0f7d143601088972136143490e8909020e005c09580730ff61a24855858b2562164c3c28d1912220cbc6b282410d9d244644b868912121434010921d025601cc855858b0b261e1468c92b10ff6426c12582530d9f1dac36787a720d1225e083949b090a20847da82292276094c7704689820e005c09580730d120eac34246898042426c286921d1212041c00b812b00e61a140bc858b0b26343c8408637215d14360838017025601cc1cd850d0d09152e4bb82e1132114361cd8107025612144108f8f1f6a08a493241b5825601cc755832b0d0a062c1bd41078256225c2c585b912124ac40108eab0736041c1148063049e01341be86c50e2206d40d686890a8e116c88f41b5820e04ac44b92b10452162c0108eab0736018c02686c50e220eac2dc890906b2092c127921d02ea0df40398b450a1a02a42a5878515e207d470c860f221a116c0da454b80421e2c2a58f3308b61b6244bc10702f205dc93f89191041041e03a8a8302f249fc410848900b204ac1988897035206ac6b7812b209e144c29e851b02ee05e4083911b016a0ac416c954c820f04ac82785130a36242458a81070ae6041410a88aa921304ac03a890912223aac1988fb5256220840bb89190912225c24e8ab6923304ac1958eab08fa48840c5805c9223244413d8a93248208a47da4911802e2424095951c921304ac0bc92b11212538c0958179256205d487f841504f6550c5a24909825605e42c592b10a22538a483c5f30ae2161c25d865091ff466c15348fd817a163a06cc0d91689202636b86d5101123e60e18e9691e71f9c1ce91c091cf3cc490f80b524c22b2a46fc2b30562086246dc9f900d625b246bcf91101f3e6402e404b9faa0fca020c0410095006600c8041101d04fe020813e847f010400c823e907b0064020883c8693006402083488683006402083408007006402080028bdf010400c85ee8e4f010400c8726872700640208392919f010400c8de49197006447e48c7803201046e240058032001240cc0190082206240ac04100322052409c0190082204a406c0411019202602088089017010400c880a918743c46b448bf92b2255c348895c916f26e46cd89b491671c1c8ce48af983e25b2455d53d1c16255a451c575230912e67c890771f250dc67c88ec2846f00841b387e715b907360cc856d06e21b8a014c2371036032c014802d295a073208ec11d0971073601480cb046e00b43c281cd0d624b0a066c7eb019908de18682b5046e016c01480cb061a228c0e78785083220ec2188405295a127403e48a7831a034c08748a38386) (ReplayFast.packedGroup 6 0x4c6c4ba919b019d0b1601083a5074e013c27087e92502195439b8b650cae0e8c4c7839d1b6212a43c082e9134e0a741be8a250ba6365c0a98975056e0c341624db1874a0e9c02784e10fd21cdc3b44d97853e033c2ba844f8d6a274209cc44f027135c620d856f09d2310423781c70075341e58080b30a3131062b78c239f22394a60bc4d729a6013a5f2c0b115512f8e7e8833b11c251e25e5c31117c52f0617f84e709c23b6c7504baf8ab23b125c5c4e90dc62d9685b8cd096630a3c98d476587e21d941fa4ae38fea0a3ca7e8f248d8f071c04646178c2e1b1a54cc09519892a461c2898494f7063c06881128bf3013c27085f92515005600a939c920f46dc31648e398d2013a45ec5db18d9229e5718a5d0832206a3c9c14b03411a463488a248e83049c19546178906013a135c26b0f2507be0d381ee88cf295430c4453880219c221dc6f928bd0fae5c58a1087c73bb436341f9874e2f020d5c9c105ce264a094caff054a33c207acdc91b6226ba079cdcb278e4a142b38b9301ea06ac66985cb0b721ed40fc80f323f647742c981b11336268c09484d283f308a489d8f9720c612043c290d881eb372c2b38b93278e4a140fc907506ae334c2e585b90eba08a407a80a9273a0ca41f183dd021d03d62b3840d086210ec6ed938d188203d423341ab9b962e4c9e3928520ea07e2079c3111b9603cc3df85130a2e0fac5768411093202a4364945303560842079c31108a64f1c9428dcb0b9a334c2e5875d0f6a0a244538511015210ec3a0804f0c2e42748cf93d31ef603cc29d474181a632440bc853b0f0a1d0221dc43b1a0d229e14483111bb6229c0998d9708021e2436494530f0a4dfc10846b381524e7408844c18166196a229c5b92742482c9b9847d15d907e61528d5d19e20c44065857303f10a969e392850dda51e4338841d082a2bb415290630676090c66941f980724a146e58a3b18d20114229846f236a11b420b8437009e017c0c681df203e07e468b44538982114c21b88d529022d92260cbb10d6613045e58ff50d1d203e2e1815104a6203a012c31f117a00948ac80b3166633c245ec1670b861efa012c1670b8614f4289816711c61fbc18f8025150e02cc1b14025881a129c0b388e30fde0c7c7a2853d19be0d8c3849037015209341288247117a009485e91871476429c0a080ff80723cba012c0a90b861e949df8fc5004a405c8a3890701fe11b245ec7ef1e8a170c26e86390c9a161c45e90bd230e28ec853915d0281238e741816686c7225c35291ae863f059c5748c8522b1059e0b38549063e3704201431f8806059c2a48b17149228dc29e831f06c61c1c706436381663754706431f863e237420182f5146e292459c83629193172c66985b91fa222f67e293be8ebb172c66985b9044e4842345c4e508dd196e1888a7a8807059c2a4853d146e255432d84030a251a260a18b4488072c5c51b84031492105c02e80b302ce152429e88e312a9100e0b3854912aa1a24881853d149228dc32d8e5314162c5c18f88dd0806283c4648a9100723a5c07b89b9068e2f92201c40300b62c5c5248039146e14f43458f7b16624d14236468b8a7a292451b865b1c2214f45248b17007228dc0b385490cb61d7434580a915311a2e02b805b037245ac45e8c97049a23543598eb50d16084a54cc53d146e238e32d85168ebb394c01c8083081a431c02b822722d62f2c64b935a8807016c32d8b17149200e451b853d08061d746d48d708ebb14f45248a37162e196c02d84030d12440c18f88dd02ce152483c84850eba23267298c008ebb152401c853d0a2e026405481b903be1e1c109898b051201ac4dc44039ca61d7483c84890c9a100c598475d8072020c6d493790b0d1a2629e8a49146e196c7298b1700721a249968ddf081a02a43ae937920f236a42c3475d8042015c02d8a87044e37743dc82a5276a3ccc3ae8f2c8d130c7c46e81670a9223244dc82f10a7a292451b865b1ca6282c58b88e30d12283a471c05700b64dcc5438333048a3f44908932f1a26145c20680a88d130c7c0b3854913fa3a8c27a865d00b61df4352932f0d122842464c1670a9227f432d8057267a0da45089373141e1ef43f38c7b1cc1196e0b38549146e2c5c46483110612262c54c8baf0b7227f475184f51492238c505831f11ba26e414b877d0d4a196c32e8667142228345078bd90e52545c4d14baf82ce15244dc8593063e2374727910295330c7c46e81670a922c5c46483111372164c51b8fb519a627f48818ea31895232658b8a49007228dc29e88c91532017420b8c169533308c29e8a49146e2c5c464831f11ba059c2a482891cae2a6401c923500ee135c5aa4a998512016c01c8baf1c4a23544c581d30a220a5c1708a989caf308c58b8a49007214f472b8e9701ed395e0b385491846292458b947f1801308e29e8a49146e2c5c464803902ce152476b85111846397c72b8b31038e06e4505921708663a063498a0c9cbf016c46a4e5785160862727ce9f1895308e524853d00ba305e250846e919302cc0a78d16863f059c2a48b17146e292429e88c912aa00e418780cb063e4d22464ca37162e29240fb88c9162e28dc05a853d0a322c5c524802903ee295451b841b06c5059e58b8a37149214f472f816711ba3cc401480b50a32106c4f890a311a7))) (q (q (ReplayFast.packedGroup 6 0x281c797c8b51f0507be5038bab1409067630a878e82d30bfc76d83f1033a05a403982d90f0e07ba581cb0317f123be0cc85711f7644023cbc2f905f6254c82f89348c2b18540b7879713120b9c17582e9136e24d44a980290332272c7978a05263a23bc6cb4f2f8f2e2624175893502de0b9c4db802915131abc4e5479782de1e5c7ae89ff15120bf4780d49312a53ac634c8a04951324d4797816f0c2a1e5c7ae89ff1d822a223cbc61502de0b6c4db82f905f6254c49a8fab13fe1a9450289a90d52272a30ac6150f2e2e264a98a578d5627fa3cbc61512a60be44db82fd126a27f40b782db14ae0ccc1a887971d6227723cbc5a10f2d2a26780895294af05bc30a895305d2262417c89b705fa24d44fe82db0f4a2e2415b82df013227743c48a568c2b05bc7cb89ff1512262417382eb1f1e26dc49a89cb03921abc30a8a04951305bc7cb89ff1f0e1e945448f9b136e0becab389349f3707248e3833319561e5a7cbc16f0d521a4c4e58a011f723e3e17382eb136e032c49a4f8782de3e1c4e58f8f13120bac49a8add1b2d3e3e0b78f87139635146cb4f8782de3d0449a82eb131235147bdc9ff1ebb1e1c7acc69314013d060658e678ae6234c9a4416f92de0bc417a82e105ee254c49a816f131226dc7a086bd8ae6130435e8e66982f15cc60b46bd831a1af27a0c9891e5f3074787c69f1395366e2b881990072130468f8e2500b91c5e2eb928114121f1c3e5837d152a281438b8c1c82df0b844c4878905c226246cd816f1839366e17b893505c2262417a895305e226dc16d9167140a1a6460e4a03851e20aa0b7c16f13da27743d28a891e1e280c784865f1b353c3e4fe89ed10d61a4c34c840713fe20145024d9b8efa0a8441a48e992a623a449a8d9b05f20bd44db896f1e031ac435a8a051176272a758d0e50ae6382635a89ca97cb27b45f2895305f2366e3c780550a9a277435089cb19c700ac5004be593da2f943c78055184615344ee86fb19c52f9617882e705f625bc4c4893503922f940114c2393da1e3c02a853d02ce15344ee8c231395338e59c89ca97a31e045044a65861e29925c4c5530aba277460c8934808f011c17886a50d321e3c4ff8a010d5e272c01589dd0a86366a023ce0914120c6c07a83c317a231fc19a82f10796096c1e6815d0f1e338c023801917121a8435a805513fe28044e5802b13b9011e7048a0906360f0c5e880f515d631fc19a82f102ba338c1e5823f04b620b441c8019036e153c02381829c13281418d8eb119c627f42fd928113da3824142877f1c0e254a758ca0506363ac40be82f10f1e14f467189fd0fd2195c27489cb1cb71a7c2a68e5a9d630cd417883d104f238243c089ec9c130bc413e878f13fa14f42a6854f0fd2272c49a84e917221dc439c92811e82013a6fbc05513b937264ee86db1269338e67189a1066a0bc43c78c5d0a7a156c4ee89cb05320aa404c8dd513fe1a4c72c4d2f981e24d2671c27d13d930763c38a00875f0ebc60e4b3d967a13fc1764cdd8f1238244a980390f0a0c3c500949116b71a4c4ff4ac3944e0084500484393fe008450f42cf86220294085402b8056106c52e8f7d0ae6410c81987871ec63bba015cf7d0ae6410c20d8675167200ac4088707059e070c0d4877f10862b0c28d804d1d612b0e7349209065d210e0d88f00859f1e1c01588111efa15cc29e841b1b9237da015c77f0f0e40cc7be8b39059e2c0420d94e319a6146c05b8db50dda1c042b9803b1a5e410c33a81af0056183c3fe8fcf188e2b0a015c0b7062e22e40a592091cd2334c197802b23f6122466e890a859f3df42b9803b1a5e410c819841b29c619d459c884303862d6c3bf8ce30dde1fdc05b851b009a053c0a482b7168a0b3c78787870f6e0c6488980e2859f0b3c81c8ffb07ee0c62697d04308362ce44019275097652025adc41b0cea070ca718b391f5a52ac28d94e916b5210e7be85730076106ca7186751672210c6fb88b9002e3c3c7d694ab1a5d3c3e821841b16724e1c787868f086e49aa787c73d29021a1c2344f0192ca24ac67789a29ddf059c3c74daf837a36ba76ec7290ed93b160bb91aa9d6b144c28b841723c20172752c03904261c4c0ef804f1d4702a469d4e9f8d9a1c1c6538d2b0b5602cc0c985931e1e2622744d3a715ba3fca730c28f07e62bdc792816b2169397e34f89829caf1a4c4c64e4f8efe263a706cd9d0f1d377e28b851301661074aac4ddd931e524c2864dcb932a21544a04dc98f1e55340388d9c98af107462b4be197ea2f8476a4d3785b63eac67cd2d719f10ebe3d28f7f1a6e1fa439583ae841f138427387f52656206c57b816b032e01441074dc18dee365e35489fe910306641818351072e0fd43fa82928c671e249b040cf858a36c43f483f71a4e0b143f48db107ee0134440873927a2365c51283f905b60fdc02687071dc60d541b289a70ee2340431989d10a2e1ad40678a9512b122063f4928111021f826d8c7e9050e1d6c3f04d97942e1cde3f48fbf0d5222944e842c58fd20e941d382c5009e0f7c39b84e10ee10b161ce89a70746263c14e83a5074e013c270928106fa1fa432a865707aa0b142b88563127627cc1758ab487ab0e941d3804f07aa013486242c5874a0e9c027873709c21fa4940865516ca28941ce89a707460b144ac8af7051e) (ReplayFast.packedGroup 6 0xc9c18f8a090fd21cc43b48d5f049a1dc2193c9dd00562e2218fc16f131235cc18f816f136e0b9c3c289ed0f1e317c291893520be2f7c4b7431f82de26dc01589ff0d4a28141d78b6685e705bc2eb874b14120bcc18f8a010f0e38da18fc31f02de26dc193874c8eb338445fc474d97ca2d6a179ca0702de26dc3a58a09063e175c78582f28e9705bc4db831f064e2f944ff87478d263e9238bcf451fb615bc4078b5e863f0c7c7588a008c731e5c4b744778176002a18fc16f136e18e423b8a07063e281231cc2e71f710c7e19389ed00aa1a943c789dd063e27fa23bca05064e27b430a80550d5e27744e5904322e90c9e19385fb141237a40b789b70bae1e245b38988885b1dac31c876c864f3784216816f136e0c9c4b780471e162682193c16f136e10b43f785fb1412175c15c8b6685e72bac4d041e5868e00261618297001105be0b7871103ca175c1938a0905e61fcc6f487c685e70bcc1938a0902de079426685d70e2211dc7ca874b0f8e03d43ba8f7e88ef0bcc216ca05073f1a6472c432783ca0bcc502816f25021d1c1cf41e585e628141cf81e51f5907be977906283cb07941938a0683cb10b43f987b903de25bc0f28199126a170c36d89dc83cb0bcc5028e9103de25bc0f285c30e2e37220f2c1e50fe62dc432941e58fe610b43e182f302de07bc4b782e105ea0bdc4c48953126a415438b8d150caa13640278edb0e9a0794815442d85e628140f7896f064e281c3f9842d05ea0bdc4a9893503321c5c3298575151110b61938a0705e61e3c8ba853d085a2c02193c2f3140a1854357869922ea272c5008785005637dc4f642f382de1fd417987590eb6281c23b859314fe0c9c32a4a7f82de29fc5048739250129fe0b782f30eb6281c23b8593075e0c9c53f475b8eb21d6c3fa86fd16662bb42e4819707ee1954474c27502f213340274477875e3134179432785e605bc0cb81910e0e42d473d42f38fea05bc0f7896f08ee272c732895305ea1a845388a01216a064417992e7064e1e3a179c2f3140e05bc23b89cb1cca254c3508a010e6228241d7871116550bce0f7896f08ee272c732895309d21fd447487c126520ccc1ab893515fe268417989dc91d311dc4e584e90fea1984668447788ee365a31dc7f51ad6345223bc7f502de1c4435a869f12a6280439888fb216a282450381910c2a1e3c22d855f06fa2c4c49a43e1851e2cd21efc2971ab50e9e274876882df05bc1d38a0507be0f8457189530d4228043c288e913d90f864ff83a7140a1aa435589cb10a6254a1efc1ef12de0e9c50283df09d2272c0b786b512a62a546aa893487bf0f7c5038615074e28143fa83e1009a11dc4ff8707032e370223bc3a7140a1fd43558953051e1dc21f0c3a7140a1fd43b443df87be22d44ff43df82de0e9c50283df0fea0f8423b8f4d0c761d9c1fb447787c20e9c50287f502de2d943e08b33032e0fdc14783e98d56254a1f0c3a7140a2bb427386fd07290f7e3fa83df15da171c27386fd0caa0fa43b743df8fea0f7c7a68b330ece34fa1efc7f516ca1f048dc8b3280f708bc114807b009e11dc7bc907a874f3cbc503861518450e8e3f98aed21520fcc0cb937a873f1a64500416f83de25bc1d3816f05c20bd417b8a071312254c49a87f307460e5c1cf8edb01ea0f7c502871707c2137454447178fe6170c2e48cd10b8e0da47f543e183321c5c32a43df8fe60a3c27090991a4e2cc21d3c37d03de25bc30e83a714120f847bf83df1846281427084e91db6224c4e58989196e014c6ad878f0a9a0062611c75118450f7e7c183df1c113e0e3fa8e09940a308e34c8a01140a1ac43c786af22ea254c29e89cb0f0a308c7be947f22310f7e1ef877087c30f7c3f983e11c121dc45024e0987c20f7c70487510fe61a6450086b10f1e1abc8ba89530a7a272c3c2931b1efa4462704c7f315da0f5c2e38dc196e219621f0c3a714120df41f08a0509d2272c6e08f4c91270e6480943e190f2224c7c143a787be0e9c1d2804f0fda0f843b88e07940a1a647d243e189c213745448a0487bf0f7c7038a0507c207bc4b7869914021e1c4c486af13961e1401589ed00922772703c28f09d238244a943e187be45d414784e911550f7e7038a051f060f7c45a8a0687bf0f7c13383e11f624a047cd4fb18f4a0f7c1f0837d14123dfc3e585d71f372dc432b4e918d62254a703c26706fa381c2eb928114123a441cb80f50f953a467038267250205e4164861b0bae0df48828a091e163dfc3e54e07851e254c1ef83e103de25bc748865683df3e6c4a98e0703de3eb63bf8a089f3707bc5048f9b1f4b1dfc5004f9b914e28143fa81ef1412229478741ef83de26247c7cf8f12a61a8460e4f8f8f0e2804a498b5a9cf73d644ff4a718d6a1a8435589cb140200ac4ff41ef857e229c50287f503de0ebc53887110f8e1f2464f85d706fa26841a88f9712a61a847c78a010eb639ec85a4f97851e0c2c1f94f8f86a2229c50287f503de1e944a986b50d421aac4e58a0113fe00a427490b5167200ec0c894ad0ce6200c32a85d3038646ca538c2bf114e28140f7861514e20a3c4a986b50d421aac4e58a0113fe00a47c3d1a70f1d29c64538a050fea1dc46a18d011036272c53886b5007a083c4a94f5d81764092453c6a513fe1ac4357895313960c2c45341ef83de)) (q (ReplayFast.packedGroup 6 0x2be4657903f1e323e9a1dec4dd0a690eb64e28e2b08b6270a034c6a11296534c1be85750ada01a41de8999075a26e44da89c504ba2cbc005947324910ef6a69831b0f060ef24e5c783100a321c4e242d580721e1c3c494d305aa27740ee89cb195a044c03a81871e5a13941dd49cb81a2272a4eec039042a0b6481581bd139701a467b92ca85ab534c01c93d500d232b426f808305aa11b41ff8215037a4b2a407c6930d3e25cc407896892df25bc9fb896692df0bc45ac892c91a73ddc51988d314623c2c57f89c505ce25bc4dbca1f13431a4c0968a2693130d745be496f9e16285437b8b3913b2156c57f8a671389049e37b8b3915fe3c2c2b38de31bb6172c2e684150e624e745a281272a5e0eec8d848d3928628cc3a886a5143e321436c835712de234c6de496f81662c043df85110ce1254e1b3893599d21ef22efcecb0f810d062ef834091ef197469648db8042002a0d4c1a91cfd1a8e35189508e8f507c63589708e8700fc76b46d189523e6231cc8db1369131e0718b44863f1d0c55642f38b6e3ed47ea93c8857305541bd42719e321b420cec9e5121e278a096c16f0f1d03d666983ae80873c4c36486c5247e131c80b400b863e281c0ce82f3136e04b44fe800b13ba010c4a982f918b9010e021827101ea1dfc0118e7a81eb04b44fe800b13ba0bcc47b89b6808709c409689fd0016277418f8a07008603d41ae82b705b63172138c12d13fa002c4ee8553063e281c021877705e6026431c8a0901ea09c415c87fd0dce2ff45a34639825a27f400589dd05e629fc4db43e986ba3aec3798648801704b44fe82f3136e002c05a8d2e80170c7c503874719a633a44ff80430c7203d400581c507d118e618f8639140d1d1e18f8a0700861d1c5a380f50c733fbc31c47478c720c7c50380431fde1b9c13846158a363e2420e866f25e50c7e021812d0f4a18547bf80478f023bba021c04712de0c7c0218a06863f011c0cec96f05e626dc178812d13fa317413e878f13ba27b42ad8a711396254c3c28c3d1cf5011e09689fd05e626dc69782f3136e1d1c4c4812d13fa011c12b89dc808f0bcc0ce87471ae60c7c02389a1208240ec2528f1915f229c44a947478e8e254c53882f3136e1d1c4a982f9025a27f462e89dc8e8f1d1c0e48f7a8e8f0c0c65782b5008e2684096833306ba35d4503404785e626dc023896f0e8e0b9c17c82fb1312254c49a95671ef5243675d92d316ed1d1e3a38a0705e626dc09689fd008e25bc3c785530ab615744ee89cb126a3d049a4895319d2295a464c3031d764b4c949462187061884575474785e626dc0ce8383025a27f430a833710b21f2a0cec90d140e23244b7874713fe28243bf819d1401234e2b28dd4901f15cc6ea419d8c2a04b44fe82f318ba06744ee853d0ab6157440786a1139624d44698952921b23244b7874713fe24344d08a051d761c041b782f3136e2a2449a82fb025a27f462e919d13b92a2650488c912de1d1c4ff890d1342281475d812d13fa0bcc4db8c5713ba29fe3c188f6940b282463c8a0514fe24d473a8e9094ff31e450282f3136e0bec35889530392471c4c48ecd13da04b44fe8c5d151230f44ee490d919225bc3a389ff14122dfc3f18e0691ef095c4c447478e8e2822464ca091f4a010c5038a0905e626dc02389a105e23ac43c089ed1bee1f8c7e6474d865208a4669439f8e561f8c3738be080870bcc4db812d13fa0bc46108043139604b44fe82f3136e09f40ce89ed0a7a1e147be8e7a80871e9409682f3008626da179c2f3073e3072179c39f14020bcc3a6890d12dd0e7e3a6896f025a27f447b88c913ba154c1cf8397121b2f544c4439f9d620e7c50387f1073e281c09689fd119227742a988f70f1e0b6c9cd48f796b63c3c47b839f140e1f9c34c86a1140a254c37b828f17ea2cdc57648f791920e7c503874d134219ec09681b10d3e272c8b28699140a1fc437b828f1fe23c9484b8b3704ea2bb402e8f290f8123261cf8a070d322bfc50248a78d863bb43b6480f825a27f42ad81671c86272a1cfc80f073e277240ec573075d203e096861518ba27f23cbc35105760adc18581ce8e9b229c502812d0e9a059c7c789890f2e215449a474d8f0a1d323cbc02913961ad4354895311ee27fa3a6ca010d261a8478089fe8e970d9c64647318b9a232231cca050d5e1a644e58ce322e90e7e30a812d13fa1e3c29e855b0d26272c7be89fe863f04b482842f3825a05be3c2816682cb08a4668412d825a0e7c179412d85e61d448ba812d12de05bc4db831f05b60be47d58952825b04b44f6816f21ae26da0b0c16102ca305218fcde502590bce1798989025a0c7c2a18638863f0674503873102de28144db82f1063d1cc61798989025a015431cc78913d90bce0b789b705ce0bcc4b7878f025a150c2ac855713da24d466e89ca85e705bc4db8a05008e26841798f0b140d0bce0b789b705ce04b417986390a86155c4f689cb17a20e1459e8a01121a2f7a31cc16f14ce26da096c9dd025a05bc4db82f10c71007640e801c863f2eac4b7412d825a0c7c4e5452385760adc0e491c2863f396c3c7412d825a280418f8eb0875f384475a431f93ba15bc274831f13fe106c2378a7112a6394c01c8f911ae20c9e37d808c863f3d64096c78713ba00ac4ff8f4f13ba0bcc274812d140e) (ReplayFast.packedGroup 6 0xce0088f7f0f0200440058795020a270c7bf811d0f06265417380330d8a02ac361807b04521ddc4fc810719ae100424c807503de062c3bf832b1e2228940a88b45017e038c63e89d7103a06920c5c01100661b0c0838cd70976002c3ca818b1efd069602a86ac83171dfc3e98a250ed235da0afc0a51689041e0198670820b004408e80330d8a08bc7bf81070c1a0412083c01100161e547bf811d073a1dfc42d8d7714490416008800b0f2a04747bf80330d8a02ac361807b15fa25ec1178783132a0b849408eee8067004400587951efe00cc0088f7f0efe00440058795143a004400587951ea5036e3f48dc48157004400587951efe02ac50e80af8efe3d4a055c011023a3dfc0058795185a00ce3bf87f8802300840f98011025602bc05e823100661b2c6728c2d154a120c44992a5077d00ce01081f3002204ac8788a97015615fc05780bd0f2200cc09581250aaa036a055c011004207cc05780bd02560494055810501b709ec06d4105802200840f9812b21e22a5c2bf80338d4a00ca06dd311034a017402793951b1902be01081f3002215fc179803305061e4401081f300220bcc09280ab2482325c8394033943a1e444214011804200cc0088791090a2a842c74033804207cc083803304da0cac19791d504522afc8958fb501b6013c5828a37015e041206dc17902ea16449878b44815f00840f98033157e1e445504033820e00840f980330f2202bc06d802103e6041c019879102be1d5c616415f804207cc08380330f2202bc106815f157252d40c58dbb009e05e40bb81b4831752d455c80210f2225f44e28451031601740a88b45017e05dc027822f06620df45ef418b8452094c362415f80661e441d440af804202ba06dcf1906b611f444e8aaf11f900ce083802103e6057c4e180db05f60bc4173894112f6265418f80331ee5036e010815f020e07cc06d83591e320d6c23e889d11fa09943c7415f820e00840f983531faa11f455d88fd04ca062a06dc107004207cc0af8dbb063e00cc5a28151247a52dc19083ab0c2d00ce01081f3020e0c7c6dd92cb0066036c4a0804f13f252d42a78104863f2aec91084832549057e4e1897b0666041c01081f30c6e26540af831f113a0554a2b802103e648848568abc863f2dec5a2415f82a248f4a5b83210d89041e01081f30ef2057c23e84830d821aec198832f213a224c0f688e906663c640278107075629042c58155057249ec18f8b4501320ea43c882a912f50ea60108aa0863f00840f9922d07521e4418f85550f0a151a1d4c1d314821de451989c316d6265218fc79108a227ac4fd80b91389057e2c8802103e6057c2668eb911fa164c8958fb511d20cc4195822f2156059c2048b4510421e4405783d3138a1e3c05382fb1285057e114832f04a61b22008c02103e6121457a858f02be0994008931884cb44ac7da8a130aa627a2008c4cd045244ec129832d1dc209d400840ab804207cc0928585015602f417982651ad2502a132c02103e602ac05e82f3025643c483940ab8b0a00840f9812b024a08c455d86c921e212a402680ab145e01749788a1d04a248b402895110d2104160af802103e6041405e85851575041601081f302be0c7c02c81550b6a054c2dd826d25e247545098265020a013c7e089c32596303c4a0431f804207cc18f823121090c7e0af85930eee062c4e1831f09062c142c889f90bae17cc5098c0f12820ea471d8b44875302a4410431f8316270c01081f3009e36ec542415f804207cc242815f024a04ac461802103e6057c179907282bf0c7c4fc8485004207cc3bb8af50bae057c0bc832b1d8e2a320afcaf5002e00840f983a926322344895815f0c250ea694a912b24be4f14114825304ea0cb218fc485002e00840f983a903162bd430390ab045e36ec8cf86cb009a0c7c19643a9890a00840f9812502560bcc461907285e704ac092848504f653ac8cf805d120a013a0c5c02103e6062c1d482f302090ea6a5a858f11264002082c9e9004207cc2c983a90a0a224c1cb839b09062c14082899501c616444fc8a2f0bae17cc02a8a1305c2134c4bd802913ad141601081f315020cc497d897b045e126c36d8591128242ac96588c113f10ea601081f3090a2bd40af817711262464008418b804207cc1d482f3031602642c987770a0a27a20c5c18b16892466117919f095249920c5c02103e60ea40af889315ea062c198822f21552306024899483170ea44fc802103e61ddc5a28af502be224c1958ec70315057e57a8021020a17cc0af80ab286520864f489f9013220d21d4c02103e6163c23e8abf1faa3c644e18b8312f5062e2eb8525084e23045a241059efe28cc843872d28e63c6c51990871efe07cc03b818b090616442f98a1313f252d455788d113d2309c4f48f7f1466421ca5a93b5029e054c0aa9289020a265403b84830b2207cc0c589f928e64bc45a28b1b1b060a3c2128b9500aa0f741758d33128104160f98f7f020a43c41d4804f0f0e2894a398de6831742ac98441058f0e289403983ab020e04aca6e89e90656488475585d70bee05dc85581671232062c4fc882100ba12942508def084e4aa4460846508d22d140828578875308bc1d4925093db1ce402749dd80720c2401084e90aea4a0453d86570c9e11bc0a784a5182e174a29ad03b094a)))) (q (q (q (ReplayFast.packedGroup 6 0x2edc4df9479100a06f40c3843b1a1a104c20c84990e2251bc47e8d470015061ea3c81bd100a1bdc06883bb030e0764a3785771f0a3f440a987be83b3103c0528d32812f025c16a947682db00e4a01846d00ea109c5588cac812f534c01c8a7b09d251343f781d9009d00865208db729a600e49b882db004205b404b8a7b09d251343f7862b03b3132c26487691be647f432786e71735025e4b382db148236dc01093710f0647244b8878911ba36fc04b81ef03b253ca04bc789012d05b652083bd0ada15d403f94f312ce14f45208db705b605b40f781d98dce00e4a3c8805295a06f42078fd107764b2c3df80a5029e042a0b6c7c30ada15d404bc07f1ce100864b382f3028601848e480210aea15b42b9897102da25b2010c14300c247244b38a41012e2594010838300160974731416d878a25aa04bc14300c247244b382f3002236dc01c81f714820b6c04b89710f12100c4b6816d1b7e0f145f68b2f12d61c441e3862503e24bf40054097828601848e48a411b6e534c01c82db0f1229ec274944d012e25b431591fd085e13241e9837d04ba07640054021828600845208db729a600e416d8e710bae1e2403f8a7b09d25134315846f085e130ca0b94732186108a1e9ca4105b6362496581110152475a04bc7d70e2229044b381430f1225b400891c90f921f1c63f8d4706fa175c4b2800b29ba18ac87884831cd6025c31f8f1d1571050e52081430f120f4a0a1c1430016004452087830e8e47221e9c14326e2259c17d89271b6e29041e9941f09ee0e7c1904143a6e2050c52c43d392da29040058d47077b1e0c4be43a992d62ce44b4439fa9a61fa44ee414392ee259c17d892726e236dc52082db004247243c4839f064200e4a2684e90aea3cb423785f30986132c8fe912b0b1219440a1805d0832045a1cfc96d176e25c2190c69f12d10c7e59c841b0ae630ac38342f392f60bc44e142838eda1da414387fa84f700444ca925d0f4d057e9ce815e84bf097caa642658f1e1a4c0f3938a84bf14343c78ddd05d624ea116c05d2546437488381ce841b34f44d341f38376464a0f8c97b0b2e25c20f7c78f0d260bc44b941b580da2fe42108518834b28345128597262d066e354898283171a4c9ae41038a2e146c2b28ef4819b2834607893a80f7328c69589a280c31e04066816700c201ec3bf878314ce03ee4c680ab8d26263a030c0ab0e561f8c3738bf501f6018457640fb8fc614dc07d839f0e5605548bb40fb8dce1f8c39587bb00c23aea055c0ab01f5036e29a90408157036c03d80cd0f061e043bf80ab0206041e7b489728207059c0818bd5131d040e0b38693227a1e3a055c72b2a2e0e746c4807b15fa1e5c0558145192d036e03d8011019a008400587830f021dfc0818a0d131627bc50580db1345040e07d877f019a1e0403d80210016447c0818dd70bb21792081c77f019a1e040b3872b0fd601ec010800b0b2e3efc1478f2a81f701eca3b877f1379033e35489b0819b1cac03d87830f02033407d80cf0efe040c3f487e11f7e0a1467f832282071fa43f0898f137a3efc533883f241d03ee3f4850e819f033c066872b0fd21e043c1807b01f61dfc1d892032a2e26f44f9898f14ce02e453783bd241d03ee06780cd0efe26f406787e90f0203343c190cf0efe263c07d9281009e05ac5338909171a483a07dc0cf0f061dfc4c782e7019e1e045128011213a1b343c787a71212483c2c980fa819f1cac03d87830fd2033406792030a1e0c8c27486930ee228744d2898d137609e41738da681f713a43f485750cb2193c0ca9281192e408a071c0390aea3cb206dc29d1865033e066872b0fd21e043c1807b00ea17fc27093ab019e193c32a80db01c6066c2bd8f6f00b2146c7c98dc325b9038e39587e90bfe03343c193ab032a03ec0818d8b192e35a405584811689036e03a857501c6066c9718f6f0c8e2d14240842f099d033e39580cd0f061fa42ff93ab2a2e3c2c27080750f0201ec7c880cf02a6053c0a4815523aa036c2678323171a10bc26340db89c217fc3f480cd0f064eac785872b2a2e3e44067814902aa0cbc35f8768819f1cac0108d530ba503363bf80cd00f63efa066c0cd231a13843f487dd0f022294147825f192e1bac0cb91b90cae0f547c88b310af5033603d87e90e561dfc3c0878310b6036c3f08e0f0bfe180414380cd07ee033c6d586cb0d8635a4346822d009a0d94771814703a2041c0c58317114a00f4109418b84b2402c2124107820e0c5c12c8694820f1fa418888a501c6111467a40cf8fd21cac3f0885b1c1e17fc03d877f0f06008408386e90d7e033c24392ab002e07c44528322820f0a1c3f4876a80f701ec3f4872b0dca1b0c010876909c2335c0839483009e0ec49dd410780f61cac37281070d86008406d818a80f70694083822f0e561b94361807b0762013c25d87d30ed101ee40281a5036a041c39586e5185a1b0c03d878102ce126494f8a8e836b041c39586e5185a1b0c03d8021073a1fac7928afd10b649e495c418b8dca062a0d2c72b0dca1b0c0838021031719cc8b48804823b00443d541078dca44d2082ccb10d2618ca057c4e308d100ce062878e80230044784802121350046008800b0f2a3dfc019873b144a1cac6bb40338022002c3ca8033143a002c3ca80af1efd02ae362807b0d85) (ReplayFast.packedGroup 6 0x14f42b7878f14b6079c53fc2f70d3224fa53dc5b30b0d29c605e858a94b32d8c27494a9299d099e13382750859295e18194a29413016c02b85d2940f190c3b54a058b6216d402e4a01a8ea143a4ffc46d09963cb24fec1912169277629e8d0322b1201e270880687c31fd41f049cb8b6216d474687f516821dcc449926c93534384a744919825617dc2c5490d89c217cc32a4905809e04ac19548fd8be61942474c5b3168d09061208281247d239e943804e91a31fd41478191166a43e2461c81b09ce4a2a460c5b30f7122960618bba914752b4a5490468ba340ec20a856720763cc425285d1224205240e1815e913b1e1451b486186ba2d1c40e843b0292173a39ac40f08b20b3e0c982ce85af1cd40f182850d1e1db416b867084df425c3b5827504de0ca225dc7c310c21ff499a8cc10976049405e84530ce20eec25285868977162c16a85bf0b7a114c244940900ba12ec215c28b085521867e787bb0b7a3f4242dc4150ce120862df882084ff2904532827e90a34cdc7a8484389ca478a420c53d018a394c684483f9cd2146c28b841b106f1e242be48218b7a017240ec32f04da06a23fcc0730352018a3f0c35d1e462c4405d82b705760c0462247dd8c0e180c02747d78f761ee42de8aec8fa7161c8ad800a8f67346c32692070b151e562b98b208eef0d7416f473b80aa278a39cc7e90fc107c66c893b282871dfc08bc975022e25d452d814303e21ce439d896b07d30c84193c32707d208e2193cd71064e310239dc1d112f646dc31688da8e7307c44b281d112ce1e0c63c8bf312c6333c2e482e3077625120f8c1d112e2008434f878f18ba25a49c5831f12d5050e4ba8a5b00c2074439c814303e21b3439d896b0ec32ce4190473b8f023d6a39cc1d11e161bdc01083a90f1d07c646d8a5b00c225dc3cf897512f61a7c4b487a712f6164c2cc81f120d625aa214c62d12d507460e88428873f30d402741d1873e1ce44b981d10f1e2374248c6930921074639c81d10fd61e0c16d8f631b6a0a3c01c8b9115a62b5c7ab824f07e51ce60e88783073e1dfc3b0878f1ec636d439d828f0e722d523b0c97111ba154c819896a8e771fac3c182db1b6a0a3c7928b911a861bdc7ab821e875325c42a9855b07510e7e214839f128a11140e8c9690d3e0742389cf63152a36d2214c77f14b50e7e35081d18efe25d20dcc2db1dce3d8a072c9b50a7a18f40b3854f005613a4496944d00721ab42378417012e3e4402e8195006202cc70f865102ee49dc072828503a21c4a04bd44d086e00e427491b505163a9412881b90eda02a469d90b480d329046f68021148236dc54989bd12ce0bdc496806908520b6c28f873b136200e4a26857509d23cb4265842f1afe025c8fe839f138a1d843bb84d71f224f723bbc51f0c7a38fa3b0c92d09d215d401c846f0bc61d5c02e841928ed1d5e0ca85b50ca11d1e2ba84d70b5e4f7239dca930e571a7c4de470f8ae21792214c4270f12513421489b48dd71a4c4de4293872e0a4a365c64922c11ab682f8f4088071f9c201461b80ae53aa2bfc57f0c3517462bf85d08ba715fc2e945cf8afe173a09ac57f0269004e2bf80128c2315fc42041318afe04c2245c57f0915121e2bf8486826715fc099458f8afe1842005c58f0015161e2c3800a8b17162c00540bd817a002a305c60b001516062c0800a88ff11fc00545b78b6e002a2ddc5bb001516fe2df800a8b0b1614005411f823e002a092c125001504ae095800a8b7316e4005447988f2002a2dec5bd0015181e303800a8bef17dc00545f38be6002a2f8c5f1001516d62da800a8b6716cc00545b18b62002a2d7c5af0015120e241800a8c07180c005447588ea002a242c485001511f623e800a823b1e9408e46958f4a00446254691894231ca006c30f00190f7e17083de8d1b0c2c73043e78ae61d82022c3e700890a4e18382928d1328e4a8446478f4a2b1a31fc64923c918ce00888608c57165c58346179a8a3a2226bc57309ad185613a8c668c1b1fd498a460180b2423a2f2c7ef174516461298ef28b1315bc9ba44d599d21852247c48f09a9155618688e68a6b0bc49824063a28a018a287c8a308c914162508fb289ef1e6c5b4413f860626a200dc01b027d134e3f98f54899f0c3c3d944c780b654d2260c303121911462b984c0888b1fac452442580e62c2a210c5651d9d0fb618083ec88070d9c5f34401809a42421f4c5730e1d0f563f9883687a715bc68f40318ae200c21dec5cb1d1d0ece3789468806b018401a42f387d2004216bc3ff20c907662078e9280d32704549869926e10086520802105e2214401082f100d2061e34f89b082db16240054069948201a416b802105e229a40108db7148201a40ee82f105ee24b416d8789116e1a4c4dd89cb081e10641dd81d9014a1a22034c02105e236dc52082f7125a1e2445b89b505b629a4a69816d05b20df403483b3009e47240c380110f9501a616d8a411b6e008417882f7125a05b416c8a69007201d4656806900420bc4a3b416d94d2534c3c481670cf602fc0688c0309be22dc4da8c1302da15cc4d940219482259c17d892705e625a43c3802126e10bce520869f1ba100860108a5885ab1644005418794820bc44288a410f06290417882f7125a36dc16d91c90d3e26c404b8573136651dc27e89b90a3e)) (q (ReplayFast.packedGroup 6 0x34c38dc56d16d912f601c87228303017c0c084bc89b30a24129931a897b12f476484930e36017c1708f6309b243243668a411b6a114495f87ed0dda3cf44bd47ed89b212f4764805f05c243242a5869912ea1e14652896c8e3712f4764805f05c23d8c6da8a410d3225d435792c1007251fc2318c3500b9168e02b91ce89b30b6c5208db500be0b844b88f63033212f476484d90a96386c2498535807213742ba8d171b52353226cc05f05c229044b888b51ec6432425e8ec90d6e52ac638853500ba535c26c93b9092514d67b18db5148251fc24944eb86d62f2a25fc4830b0d12f602f86f70e0e1be40c084bd1b6a2904147805f05b63d8c170860d12e112f60088db514820a3c03b805f1ec60b8425e878516aa095496044bd9482064c864805f05b60e964b68b2f16ea0df44b28fd507e1095634f897483030b840a1405f948236d416d8f63030209544c9828f00be265c46d87eb03f209ec36686f70df2087c1d2804f097a18344c544bd9a56265213dc7eb051e3c945a089ec80bf36d40c0825513262904147805f10e2258c3e185a3132a14d430e827b0fda1c443b6871b131e12f440084eb02b22e74405854a897b09ec6da818104aa264c520828f0fda1c443b684bd097e136c03a85350c3a017c77684d12582156c2d189951ec60b6c3c2868f1e0e19c433983bb080e080c0c9886b1e7626142858c8f0b0d200602790b505ae0a0c40884ea8fdb14d42d189950e36263c3c28bed1e0d1c6e02f869f258116ae24186c284f714d42d1818104aa264c7b18a410d9a18744ca8e9f04f514d62d189951b6a060412a899314820a3c4b18f6305b6262c29a87f510560f841be8fd508b61c4479286cd0b55168e3e18db5030209544c98a41051e017c4b18f6307860b6c71786f70b462d0438d898b0a6a0664055882a8e3718746f54719940a18ee241846b8be6161a1b8d01101660dc21a9c35306aa404212ac05f092506e623e85868303017caa340ab8fea2bb41b583571666422427391052046499c31d40a18d5e3b2202fc7ed1ec6017c6da8255131e1e1473b8f0702ce06040558ec9131606e4864896305ee29041e1947f00564afc1b98011132a38e4636862501421c6c38c815d11950dce1b5845884ab02ac34c8ec8830329047b18181032606346da803905b61fb4a3f846300ba0dcc12a401597d200520c0c18104ab02ac530418188d602ac0dc8f6300be262c6da803914820b6c3c28f070fda51fc2318daf0056017461a845903021fdc12a83f48fdb02ac24f8ec888d702ac764849f1ec636d40558ec900720b6c34c898f1b5e3d8c02f898b148236d422892bf0aa602ac01c87851e0e39dc99f8181100638ec16740ab9ec6017c6da80ab063e258c16d8a4108d61bdc366827a88d70c7ca3f82730bc200e41478219034e3c943b687f109be13944ca8e3901ee0174a1b819307e20d545e7897e815729046da8f6304e60b6c01c828f227a02ac56b42738bc20a3c1398b550e6603da055c03923fa137c07b80aa87470a3c03b84df201a2d521cfc18d216906e67b18db50072290416d81b9051e17843f581f91722086448f8d4300a2069c792821f0dee53e20dccf63148206e40c9818d1d9236d401c82db0d4a44f4a3f846300ba1a644c7837398d20e7a0fad47f08b106e602f898b11b606e404c81f5257e13cc80141f580be236c6da8a410ae62db405f878102ce3c1c73b8c748373017c4c58db505b6345c699856d017e313c783405f9b6a00e452082db033215d440081151512138c1d1805f132e1fb40dc83f5051205447ea837880bf200426e8db5007229042ba8b8f05b6017c0fa80d31886013a0fac05f1b6a290416d880109c63c1c01c8575171e066479d817720ba02fc08a8d9b1c4a0f3c02e887502a6162a02fcdb514820b6c542880109ba00e42ba8b8f03322a4c02780d300be2a5c1b981f480bf36d401c8a410aea2e3c40084dd05b606645428a93009e2a840ef846b00be103c8d14aa1950a29865308ec8952700e455048019ec62a146da8039148215d45c7819905b62a4c4008aa180e6078c0ed8f3b131e4e748bf843103b1200601c8575171e0664400817705923cea400c5750072066408a88012772054c54b81f529be3fa45f44a978aea066401c878503be10cc02f8f3a952715d401c8199022a2e3c549898f0f0a31a4712846d08de3cec54692771d8a366c0a984a50ba62812549c5750072066408a8217051245fc8fb846d042a11bc02e81bd07fe0292546c7f319a21962544c5751b6a00e45208b8f02ea2a342368db514820b6c26e8a88900315d44004a8d9b6a00e42ba82db148206645c781751e7610d4544c04f00a2310a542cf631b6a290438992e9289a324c2f045a38fe20a3c77d86fd16662bb45e544ef824a002a0c0cec90302124e35792c08303124c25f92bf09a218745d881811b6a3d8c2a48039257e0b6c61c88db2192177465d86290b2605f4a24816c89273b24249849f8d4a44f2249c61d09de127ca4086708303152428f861d017e06041708e771825060628f80bf1b7e304a0adc039081e0b3c231401f8072039c1e184070cc611241fe8c131bde109c23484d10926188c314801f0b46056c0c042f58b5e41aa14fc29f05ea0192540cb170f1d297e52f8f7c94ff296c5ac8a7f1275297e52f802b2ae2) (ReplayFast.packedGroup 6 0x50c0288f6314820b6c147807f1126324485a804f1002078c7788079118901fe6da83e714820a3c02f82e104aa0e8c03f801f258225c42ad81f50666014416d87330eda13442208d4107e1110602f82e104aa0e8c4b68971028625f426c801116990e9639e85aa87471e141f3425585b629046da8f6303ea0ccc501801f04a90e461d286c2803f017c1708db507ce01447b18a4105b60d0400f897103b2461a00fca411b6a3d8c02883e706823b2400f92bf0056127a00fc05f05c23d8c6da83e70f0a25b42a48dbf148201441a08ec909b225ec2d086a5227a007c60542cb85963b246da805f05c2050c4be83e71ec6290416d839125821e144b686a5227a07645ba897083b306642ba81d887230284165cdb507ce01447b18a4106824b04aa283e71482017c7b182e11b6a050c4be84d912f60b2c95f81f506660b6c147882b00a20d044b885530b420e446f58db90ed90e46415897106361ccc882876d07e213446b1434181ee01d41d142cb80be0b840a1897d07160b2c0fa833305b63d8c5208db5051e20ac1f3805f05c2050c4be84d9002211043e542cb87ce1e147b1805f05c20d044b8857114820664764829d1b6a050c4be838b05b61abc960803921de3cec05f81770596074c6cd43419d92017c17084d912f6050c4be886d07220d0422144d9948236d47b1805103ea0ccc02f82e105b613642d1897889b31d443b244918fe64c6c3e0828919a10f9e02f82e114b6017c170897503ea0ccc0288f631b6a290416d828f0d3e1a4c960913d007209cca3f8b5514e61db40c984e500b90f4e3619517074b11f402e40459e7605dc0ba83d300ba0f9c02293d283eb07d438884d91b6a017c170814312fa01447b18a4105b6124442d8cc10152203c4ba802b1a964b0480586710d5e25c420e897900ba0a3c481819300221e141d2449180be0b840288f631b6a290489e91870d521a4c147876d258225d426f80f683eb136402f82e100a23d8c6da8a4103ea124489e91870d522a1496044918ae2216c6608705015225ec401851683eb13640fa8011092121c642d8cc114e1124602f82e112e236d40a1897d00a23d8c64f87c712ca01fc2ed849110b633049ce80bd01522d12248c05f05c2124489e41f589b2290457f88710b9a07d2438c05114822bfc3df836b03e9200e0a18f6712f91eae9ce80a923151e461398f248e0b170c2b88513083a345226cc05f05c21364764870512f61d9635792c11ec636d401c805f05c2050c4be805114820b6c3c68a5b230e07d43c2947f1b5e0dcc0c9896d0ce2103c0ad80a5017e417443a85bf02ad07d6764805f05c23d8c6da8a410d5e461c0fa92c08e0b017c170870512e213647b18a41033236d402f82e11d920b6c35792c10aea296c0ec91868e27066400ac5751a2e43bc00a85350e351c1602f82e1028625f43c88fa3257d136695f8db500be0b840288f6314820b6c14784d9105625c42d180111f4625ea2d1c28f105625c40a1897d0fe22b843eb8e2d12c9136602f82e1028625f452084d912f60d5c4b2838b0f3a29043f88db500be0b840a1897d00a2322c79244d9a57e017c17084d912e2050c4be87911f4513ae3e38d870c45136695f805f05c2050c7b18a410e261fd40cc80ab002225ec31687ab0b262434449905b00be0b845208a8525821fd40288db50d3e1aa47928975227a42d433883bb023e17dc870816c80a336d45208f6301fa014489e82db051e124c35492c089470a3c59987f109d5124e01c8ad704a20862166c6d115d906060cc87050fe6136438484a3151903f602f82e1230e01466da805f05c2050c4be80fd00a21b947248ec914823d8c70d818105b60b3424980390aea31a46d79481009e200c74c82ce859b36d45208f6303260b6c12a81d98072345c5b68daf012210cc0ec425589263b22028c0fd1b6a017c170814312fa3d8c0c086cd14820b6c723915f1eca1bdc383897b00a24afc12a82cd0e26152c4b2838b18aa11063c2807e859b064c07b814312fa0df444982cd21be1e14551844112da09745a9810f02a61f4a166c17502e205e408781531952162a12ac2db148236d402f81811ec60b840a180fd1c8e457c4be8f6500a203dc37b828f04aa20ac3c2857684ab25ec0a1897d0d9a53fa028c70703261be4147814312fa4d2c4b880510ace0e92028c7070166064c087925918561d94337817500a2231207ecf63059a4afc07e9571258103f616692bf00be0b847b18db514820b6c05087070b46050c4be86f712f61c1c059828f0d9a09549cb85bb0a36145c3378415118a08640ef80fd0c162d122d1c5a312e10b3602f82e11b6a050c4be8f630302290416d84fd059a1b943778e1b0dda3b240c980110d5e4b0401c871b12da150c438837d05820e2c43a89651faa29cc482487182861f244be42cd90e227b416692c093db017c170814312fa0b6c5208f6306fa0e2c4b280a10a971c1c0c983550ec90b3602f82e11b6a050c4be838b12ca3d8c0c08a4105b627b4764854b1e0e1e1416649ed80720a3c38380f716aa064c1aa8a728a9729046da8f6328fe00e402f82e1028625f42a58ec9194a25c42ba91f7116a1c2a438c05f05c2050c2a5897d10e221e4764471b8ada00e438d8723022a013c00a815114e521c60a1897d0dee3d7a405c89307e51fb60a3858a8e47))) (q (q (ReplayFast.packedGroup 6 0x67c09a83bd00ba15942e1853315d21d6485380850f3606843c48533033e2ba485386118f0a36848a141a1844a4efc0318610810b170c06483bd00ba15942f8848103424efc2c3808514c6193209ac1350c472c5c37946138eee1c6c4da458f81fa1b6226ec5d90c450b961728b46826b067c574819f016e1624685819f0b8615bc09a84810f9a429a240c7d30f66144a09ac5c3016e2d1c7858921026a184c6ae41a1844a4efc031901725c6184426e88fc826b170c5a389211e16067c2b78759016e16240df822500c648fc03b922f147503862e185b90b1e334c2e688290ffa12040d08ce90c0603841dc813502f512068788d691f3e1204111804e833f067c6748cd310da02d435c88aa90e30aec0df82bb038a4692436c133033e170c39145d98bb2176c4fd419f833e3fbc24c8cf09057176c31f480f934638cc63f480395d6389c3e3480199e235140f847cd8f9a26fc4da8c7b13811f363e689f513ee1f565e4899e8f9b178c12e8aeb229631ec4d54779802e3aa409880731aca018a0cfc19f0f7e2eac4908cf08eef1e6c2f192548e3727d44c383ed13ed073e57d825d13dd067e38d82150f7e1ef43fe8b33016e067c37f81ce8e371c6c2998cf101ba02dc7ec476594161aa44e647239a121e3a38dd0411a121bce099878e8da3176c3cd9242842b24d410a87fc843302d410c46bb9d760d74380841d156e146a309cf4506021b448e381bb056e1c1493e87f902621aea1b7cb0300b90db61b6836f0b11180e373875d10521ed46699307178e31dc8d241cf816a3cc428d8ef5002e43dc0e7921a893333a495784d5131202dc58092f30f7e107455b43ed870a21e210ac6f719d24bcc26a87bf00b2016c1598d8e8267180c3c181330de608520f0d0f11f6d04ce0998cf90e46172c0f080590c060d7481382e58f7a0a5659987fc842b0b6c301813319f2078439185cb042a0fb420b851300b2068402d861306fa0b9416c903103ba01b424c8b4b080a1ff414a845d11be1ef224cc05908f211cc09a858f02f6013a172c059017e0b9424c87d308ea10242c546138c260bec45b8999138a40643e54613926e24ac4a18e3d1265126658b849905f624ac49988871285126645b841198ea26d21f6c5cb007a15f41f68b02842b1c6c0cfc57d0a2d04ce39185cb03c2016430182db273202d43bb82df208208540dd851b093210449658b45033e042c10182d90f06443c92b81330c26161a10ac7230b9602d410c81e12082180c62b8777042a3fbc28a80cf05f225544a88bef129114564e282f912c1086620b8514842b1c8c62b8d5c83c340dc5d5872300b6016467c858903c2072467841e18e46016402d82db0c0633e42c48765175600f410c821503c2331a3b2cbab0c060b6c16f82b519f2072439e82fb127e1a9449c473d93821a944dd47238c060b6c75d82df056e0ad405b805d038a33e210cc03d04311c6e15b851b082e3aea384c47900d91bce3c486028da30db49f546bb816e16e41ae932711d21ef4382805d093a104481785868c073fcc3018a548d730db460346038d5a35640678ff314aa1ab46ac83dc88e322dc1738e7687bb0b9c0cd898c819f033c4dd42f3833215c47dd41e99af24dba0a2c70902070174669851702a21efa07ecafb0b720bcc07e8aed06ae003c3e587c9165e175c2c3847d22821e140f440fd95f60bcc3e181030f961f3486683dd001e03f40a294b1145200ac3528e2882e3103493a41458b721efc9b986f3024a13bc2628893180903f608187cb001e0f7457d85b90f7e03f40a293730de604946024145a19a1f34a8a86af1451040e57d85b90f7e175c2ee85870b16040c0a281e902e22c04092847082e316e42c5858705e6337c6e187d50a26146c2b381711cd23c8c238c00f0f0a450a0f4c3eb10f227d20a2c5b926e60cec99241038b721efc2c5858708e24dcc19d86f50906121435d811f024a05143058e9b009e003c28d810308aa427c0f4868e88e311c4301914300561e1483783eb0d7227d2301c79913ea11fe72188a887bb2bec2dc87bf0b161f0c3e587cd219a003c0928b0126e638a43528a2881fb0df457d82f302e216e43e185d70f96003c83a83971126487c07e860324e10bce2dc87c30ffa1ef43dc833304e2175c3e5877905e6003c01095512466344c8af42718f721ef412985870b162b249f941718b720df43e18271001e1f2c2eb85870b1605c484a851b0932370c576833b228644a432642718b7241d4449839916860f7423f857d0a2e1b441388e690b161314005447f8b721f742c3858b08ea11fc092827114e22c0458a81028e0b3f9403642bda8a61f4c15e45ab88fa1b222d1d3510e0d1286208828f1e4a1fd43b6878509ca12849414549824a127c6c580bc89b330dc361449f890a1b0a055c0ab15290f5e3f883d7220a0f043e09021204512465258dac888351fc18f805d03261c6a1f7c18d0e4501162b984510f0a00e40cc804521dd0f9e3f9849121124ca42718aec874708a489d88930b0a4992170c5710a2e352c6ec42cb90e2161c12ad0e10ce107d60de81df042102860de81df26ad01fe8cf804f0bee161a03cc4830c361c6202fc88b185a1b0c241848508fa224c0278fd50e81014642d8cc101520fba00fc01f2582028412a801f00be0b84165896509b20f9c0fa83331b6a) (ReplayFast.packedGroup 6 0x1c01689b900423082081c007019a015c38187fd0dee040c59c89b08207033400380570e061ff408c872a819b015c06686f71672049c081834f01990e068b989d8869f015c37b802d000e00843c7915717b206bc339412780ae033437b8b39019a00b4003802100ae3bbc37b878f0a7a34246ef885b0e621e2405481268283289c9148b848207015c066802d0dee040c3b08974819b040c016800700ae1b643fe80cd0e06297c52d81410fa24772081c02d000e015c01580cd14f206bc081811917b200840a3d1570f1d046602b86f710b629e4408802b005a1e1c7e887bf19a61cc46a5824904861e1462d806317523f0486f410380ae00ac06686f70ce22044016800712fa25c408c896507062bec37b885b14f2204401585b90f7e55641278085028e040c79987290b1614bc06a868e8233015c0158007005a1e1c7e887bf19a6173428585111a96183c1898742819b001c02b86d90ffa2e9438180cd0706163c40740cd89da26aa049c7a302320e0202bc5330f0200b40038499000e015c2998093069e1e6c066434f8bb61e1460040938a66015c049879d023f1e141064093812614cc02b85d7019b1e246704093819a14cc2dc80c9081a159428b805701c20ef43c2858b212a024c489811f0f12089c7cf871110fa083214ac48502e1015e016800709320d3c30185db019a14cc1de8fd10aca1e6c003802d15f60df42f5874d052a015a301c007141614cc240c7851d010d3e0668007005a16e41a782950a66159406484810a2d14ce003802d09bf008477742958ae61e5428b8fd101660a521a7c5b9069e1ff437387bf0bca3f42066c02d000e033424cd1c9136d03360678007019a12643b284df165a266a26fc02d000e008461087648933001c29980cd0932342426f44998b72378c70081e19b861f4a066c533005a001c3d281e10a661e24066879b0c06001c92986a90931180e00380cd0bb645b43548a0a819b14cc01680070f4a03340f0c97d11a633bc50a40cd800e14cc01685b9019a181c3ee86030b720d3c11787fd03c21b9c23e8fd28c07180c3cc89d30d522862301c02d0a6616e406685d70bd71e143c49242819b0d7c2c585870ace03322f2c47d001615262a4812b21e114ce0038a4909bf00b426ac0210f1d126643389cc86db077c34740ff824a122c9e740f59cd20cba003c0f50ac6179400340f5800e1c3c00380ff01e9054627a8fc681ff1fbc2e1856f02a1001e003878901fd01a603482fb26a905160a286a5112e1e3a07fc0ff15d24e94003414592f224fc8d78b5881ff33c42e180f50ae2377a07ac02d22b225bc3c740dd824a2c02012c9f70d4a27c2009c2f100d1001e009878100261c5c009800706d9004e2e180dd0ae203d400987ef09d219640ca8498802703d406e80250026170c6f180c9081a02a405983bd00ba15c426a8a87044e1b24362926f090e17c43c2858b23124252009c0dd0b8600946f180f50192103405480b3077a15c407f80e10026051207fc05d1fa208940d083290be23f042448586804b03d40128ae9214d009607a80dd0ae2170c574802509aa15c42e1802d205a1e5428980b300ba10349b9824f015232e451d80ff1ab913561a7879517263f4a012c0dd0ae2170c01287cd01c1009601680f501ba007c2e1902d0f2a3f44012878e89332ccc2f540f581ea1c3c06e447f8e222f4a1afce6f0b0d03d606e85710b86377c67840dd8b8603742b780f50fde05462748e851d4d03d606e85c308fe03d20a2ce43077a429c3cd86111fa2051475787be81eb0374574836280af145c734805702a20d7c58a80f480af4dcc8ea805701e90d8e1b1954c890339a424540dd81ba0db42b185e488bf007c3c740dd8b8633c41b680dd0ac6144c20e845f02a2556222fc5c30f7e00b42e18cf106da158c72880dd007a0c5458091e119da07c46d791c486db00b400f8215a2b21e3a066ce69264502160a881470916146a016c02d1d76172c06682192082021452486f284030e0c8e5863e833f44dc31f413594620e0c4d54133935624fc4c98beb13ed03360168ebb026602140668133010a1c8a070c4810a2d03361de8a80810b00b41b68bab005a3aec2e586bb19e100b606680b509aa2be40168fef1ab900b60668af9005a02d426a82bb188a20a404285c30f621ff47998fbe819b021467480cd0f0e334c9f58fbe819b02146748cd310e202142e18da3005a021441487b10eba01b467485b90b861ff407087850c0636840668a0b15f6287a066c693019a26f2042c085005a1efc373833b1f1502160169373016e1efc3738829033e04d43fe402d833e00b47f784991e8a02147a08d5c810b00b43c0802d0f0600b47a29554805b067c04280b505be04d457c8bf1042a311410085b908be00b40e78d9488bf0df47918da0840302149a4819e810b067c0428135042a0804669845f0f1221c222fc19f010a04d43114201810a067c22f820088ab351c3e385db13dd08060cf8085026a137c10a863104020adc1808e728403145c28d845505760adc18c82011ed5137e09a93768917002c68d858a826b170c2b78516810b067c0428215026a1ae42dc871b0266122c4db87850a65122e28885b9077a1cc403684310842137c24584048e37085445446b9810a02dc14a4533905647b450742958f7a0a543df4085816e)) (q (ReplayFast.packedGroup 6 0x1fbc08f89bb130226f44b382970d5226c42748f0b1b422aac4a58d811ffe334416492e0823f005c024822b003a2eac37387ef00023c2c6d0801f14de2fec083811f266209e466d832313a1024e3f78537087a3f5a045cd5b0e4d0076024851f002e000416c8da10c9208ac1388453138a27ac4cb8a2d135e289c173829d05c62c7c5dd81d710be198c5d5897d066a2f6404982ef18220c74045821d003a2092229c017090e114c37b822b05b219246d087ef0002448c5fd87c90e220e9ca0e448784560b646d08487132223944c744878456005c024827105b200040578487092f1bac4dd4487988e007c3248da10a3e29bc6148107023e2d9c19a85e70bd20aa45e9809b8136231a138c7ef0b6609162f8827084571e14024c0170fde01243738bab04563c2c56d87b9199e33442d9824508ff093c93786c91dd2121a115c01700922eac00f86e70fde000411584778f1e3efc29e9119010213a401c89ff0ed108ae00b80491756007c00087ef0f1e020411584968093005c229800100920812229cbab003d012600b80491e16192437b87ef08a611fc1d34453800204d6040878e8093000402489c513d627ec05c899680930004057801f026a29bc0248055190101260248a6e826b04d400b82d91b42114c23b825d1f9511ee4f2865d13c111de2d9849909d21fbc3de87b9166605348ef865488a704d400b80af003e00043c7822b89d21fbc29e9119045600e4a2690b508de10cc3b486fd08450b667858016845713a429e9119007251340c7846f08662e7c32c404980aa2b0402441358002020422f80af9756005a013c2e7132d005e0138789002d009e09a80170f0a11ec013943923e21264256869923cd009e23d8135004e02bc00b82d90f0a1bb42b480011982114ca3c8fdf0ce2333c3da9347081e55640a684e308ee08aa271c039159511ee05781350e5e0b6209ac135002e1e2416c44778d320d864f1883112e90b6616c90e906c20b648a086990091114e3df88e10ce50d8616c914114523ea464e42d98f0a005a081d2c501bb1a6480a4017804e02bc00b80dd06c2040c3c382d92392004c72491f285b31e1c37682db1a8a33e446480590b8e138c20c9577095621dc23d92cb05b218549ec41038f0e040c8e48013228247ca081c7871a8a33e44648701083201f206ec361015e009c06e86ed08a6040c6db40dd86c2005c057878701ba11860098a5a81bb0b6c1ae8857056e0ad467c80b1103a070c3fc883b02620372229c6ed19ce2f8a205cc3f14a10d8600b83610c0a1e1c61f436180021e1c5284017815e005c12ac01f1fe6559c52a412789c6106409340178002005c1024165935e1cbca3c869712f9005e0b28499015e005c3768bd319c21c442eb86c30d8a0954a3c8d0d08a6021c03b848684ab1bb436286c30b6611dc23e82450fda01720b2c017026b02bc3768103004e19c4a3c84191fa22f8c45c8042802f00049ff8001002e08143248bd30002368409a86050e2a43ea09ac9e510f2279a00bc001002e0812024ca212452327200bc6130002005c3cc90fc802f02bc00b8135000201240b28b6f14a505965b78984809319b438a8e4713ea01244c840178b660d7494d80dd11d22c4493e826d0e022c6c7e08017091205b209ac0010a6102be45490a7015e04d439e8499289e31fc85d413580020d844f089f1286a285c4dd878701722632057c0af0e79049e23e84aa815f04d405781650d4a049c4f8416580023482057c0af000205943ba879b06c227c42f181030f621f2c1be838504aa26321b0c6a5026b00044fb89e7026a28ea0b2c35d0b6623a49b986f5024a0d841368d6f0be6013a057c8a9214e28ec05781650d4a26ec71492ea85e31e2400f40af915202bc000802505e21a944f08127824e25ca178c9e7024e25e2057ca3b015e2d1c6688d5d06ba00040e28787056a290c18781a1a2321e3a066c35d19a216cc7d781a10ef2029c06640af804e35741ae878706c60c3c85c8039056a411440e8251014e244c219840b015d05964fb800113ce04d63c38da482070d745a381650085009e768802713621abc4e040278206009c09a8789070a1182081c10319e21bb409a800101020bc212ac35d0fc24b4c9b9407f8bee013a013c103000233c412a8c7f0f921e6c03f802685e31abc3c781f105e22d8c4b442558dda1c4412a86c2899f182c2c544998f3a009a1f6c61d0bde0064575802687232a1c1c843618b6629ec23e84851fa20174538812523a904d60818001026a51bc67841358002279c4ea8103026a2fec17c82fb05e2257449f897906ba13042e39368826b00044f3836113a901fe37680790b6611dc03f847d1fa1040e081813507da36f223bc5b30f7d0fb608181350d5e47aa09ac9d50002279c4e08135146219243e4889906c306ac5fd410382060d8435789d286c3040c6de81030f321c54a2186af13621e1c5b78982869f1e244c14103800227544f38557069e0004631810306c10d3e4bc80130f1d049e009805482331e1c22f410386ba07c456284cf03922d8c23b8ea881bb037447440cda66e02ec75440479376286450f8a1b07da2632016d10b0d264d8a003c97d1bfe29e2000c001005a001c010804680af106c2b98d06800300b4003802100ae03344b389c5020626640008119136230f47774119819a) (ReplayFast.packedGroup 6 0x3304a3794790ce252b40e3840f0776182c28585d702ca16944e241658002005c0ce86e7012206e4397800704ae06c4a3c8cc1038e51bc338840f295a0eec305850b0bae23c40b2899684af001c000897f1332267412b89a28373005c0ce86e70a5e067400b86e70a9206e4169909d16350b4e7e8832d045212ec3df41b98dce15247e893c90a15024604881b9137609163c386ea837306741698017033a024428881b922a614441c1878719f906e612285370aa613040f784c1048a14dc00b819d0122317417c82fb0b021e743498957037224e22c0c5111a79130612285370aa6001c26a82450a6e154c00b819d012214443c389a70f3a1e3c17c82fb12b224ec0dcc4c1163a16f437381b88a6f02440038a0b000e14ce3c38e80837306e49794245848a0242288c6e70a921444297c5bd0bc914466dd8fd106560cbc1d58229009e017424185bf09dd142e0dc858b097716fc02e4091800e000404884ad946e1e146184243930a154c4c54091800e13540488497000e024400084ad14dd024600b819d0dce001c39483a51daa127c362847d1d764bcc2df85810b0a0e441e982270486088c1dc82bb009e029c048879302f50c762cf88b0833b001c000831d1c6206720cfc94f0d42278a0cec31d033a001c0cf878f0042351428a419f89760c740cf850b0f0e20aa1e3c5db078d142e003819d063a26e43c7802105f235144aa44bb833e005c0ce86f7000e000453c886109a90c760cf800700020c7451b87df0f0a10443cd85531372262c7228b6e88ff271423f89ea8823277c92689b2833f001c000819f146e1e240008007033e1f7c2768a370f0a12ec8fc8553082113b64f28553141d12ee00b819d0dee001c000819f146e1e142768553141a12ec350895489db005c0ce86f7000e00040cf8a370f0a278c25d84878d42253a0cfc007033e28b427684870f121b2a243c48709db001c0cf8a0f0002142c4f24487800e121c26a420192ce25c46df8e20833f001c26a819f033a005c82585150f1d067e18e8789000e135418e8787000e121c0cf88b70c7d067e18e8787090e001c100819e890f005c0ce86f710ae2d1c2de8a5719f21e3a23fca1504ae265a13fcc5d04ae553413f8e5f131d10464dc898b17ba283218ec19d000e135400b86f716c62472160c9b914ce262a138c001235906760038001033a27144f58a15143e095c3498eb6833b001c000831d04e206744d989b913761a4c2a989bd15f61e3c3c3898105821e14208419d80020c74138879b033a11fc2a98c5d078f16543cd87cb078e189223fc007063a09c43cd8c01000e1e1ca65419d890e0672138c31d08fe09c44df890f137909c623f831d000e00040ce84ed185230042a982711f7e37f400b893b09821bf42de8b470c7d13b60ce84ad980212b424c447f8f0e11fc4dd8007137200044d98553063a005c4c080cf0d5655343c7894b05b6008401c9201208a1444221899888ff0c7423f8a190f321e1c929447f89da11fc18e87870aa6005c00386a90d56317412b954d1306251c16d8021280200e43cc9201208a3384288cff706ba49f42de8913056d13b618e800113ca00043cc848796ce37e223fc007063a1e1c711431d890e125c18e8487000211fc53784ed0f1214441c28e57245114462568c9d143112b634984ac89db1e24276850ba8023172276c71d095b095c4c7449984ae2632243c78508ff0c742ee800713e211fc349907e88ff00042ee89db18ba001c23f431d800e282c7408785000e282c18e8e8088ff1e1c23844779fc62d74410431d800e00043c3847114d906e62de81b8843b1e1c00f4017800e1ff400b8fdf1476005c00387fd1fbe1cf43c3821d063a095c8d1431d8002424a10ec017000e1ff47ef80071515005e00b8a6b0002001c00b8a9d043a0c7452886990d62095c62e898f12b23514010431d8002001c54e8c0f13ce288c49f8c5d0d4233b413f802105cb35144ae42d98f36395210ec017147500764d985531371005e00b80070f0a007200bc785002e001c36c880f0d96087465287d4843b19241f588031355005e3c280070ffa059c00b8b7f09a9005e00381670ffa005c26a804986ba1eea00bc01719be12a4003816709aa01741288bcd1e29005e0038167002e2d1c26a4017800e059c66f801709a9007636c8e27249222dc3e34017800e0d741724007802e007400382d9063a08742a1804917561b9c3f780011cc6004c3c4847688a71a4c49c431d802e001c024821d092e005c003821d063910f68ec89a712ea1c9c3e4825b26610c760248bab04e10b660248245800202be4f0878718dd012637387ef0091001e122801705b23c2c4d789c5015e001a16cc245143e0874424424585b2005c1228f0b0fde1bdc00e8787137a2eac350869f129626c466d828b050a13a41d38cd10e9e1f04266931319710b6600b87ef048a1bdc460801d0f0e3c2c18e4245843a125c16c8245043a007418ec7890c7e178c4fa899f229a27ca177c9f12836351a122c0170fde16cc122821d092e0b6400b8bab043a00048fc827105c7150c69a42718f1e07bc9b8422ba0521e3a10ec7870039047e4ce888713b5024e355894e80931ee404985b2803b005c024801d04e2047c049cbab0dce1fbc7858adb0f72024c667847f19a1047e00b8049045600745d5801f0dce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42944ae82fd000e284462e8d5913cd072e003938501c3059400780070002038419690a521423c0c17f80bb0386072c1de88210f0e1e24005858b098a10246b08edb25fd0ef60b2800101c20cb485080bb10ca003c78181cb03860bfc85280070f360ef41ec85db0f8e1c54358895a87b324dc4ef8baf12a90ef600083670dda0cec7c08d490936173a110c00110ca0b34092812b160241d441085850442089402780bd085e35f2196c00701c205943c38a9b14b64e4436d869912750a96410832c83b320842df85bd2376438420f86c3241a462426688ed05a903860078d5901c204cc003800f03b20ef2070c007001e05940ec80e10b72000441f886481c3076400382a5001e297c0b285b9106e03820ecc1d90bb61e6c1528165076f22643e341d9801e001c169893712e20bdc52f872282cb001c0b28993127e076442a4165800e05946ce83b700650e8e1d184830c350ede0b28d9d001e001c1db83bd8b7221043c743b7876e0a940b2800705b20b4a1dbc1651b3a003c003802b0e450a9600782a500010dce3cd845485a71ac44aa4165801e059400382d306bb059c22f432d86e60cea094c6ed00022ce409442d3803e001c019800f000e007c61e8722801f4e9400742cd80020e5c77c427185ee24f200bc93105ee25aa007c001001e09c4352898d002e26940038699142e1e14837844281fb03f42dc856701c1005e0078001002e09c650d827100522b92138c01f000e04b451d40f398ba279a00bc001001e09c407986a5003e357450c8799000e282c7148001059a0b040008a1906ae16e400b87be859b22a422a40f39aba1a9400782cd003e03ca166c00f04e20002079c0071416000407982c198ba0822079c007000203cc7774271805233c2007c00f1ab9095e76f82570f1d003e003800f018a09c44c98855127d09c6003800f018a3b7a12bd12d234502262c3858b011244e2122c00106ae1efc9b984ef09061afc4498ef8801f001c0078cb10d4a076649f855d142103f6003890b03b239dc07e91ca801f003c2dc8cf104ae117a007c24519e2003c22f42578002095c60f878a801f000412b800f000e11540e787c5232e307c2e5807084af00041de8070848b000422f8e9d19a6307c51d40fd871603f20f0c1e10a2d076679a89a2800f000445a800682030404000419d93ce155c4ea4133a57a0192003c007147504061868100800f35740668007033a1e1429e8001010204cc88c419d800e170c29e80010fe63a0c16687b8800f000445a800683031abc34c878f13a23b0453f41658002057e1b38c8882ab0c440ec414da76e0002003ca3b0f0a001a099c18107cd001e51d8787000d035e4b584f112d903365868000809313cc6b64007800e117a00bcc0910f2175c1be8587256651aa003c78719e2000400b8029019a012476f8006819b00049768b3f1ab902462f189c8809317240008b0d0fe603340244017800222d451d8787002d001e4c9912d000d00b64a98000802f117c5c08000800f28c44c989ab071604ca000c017000e035c00093a8802f00b4003809118f22fcc0aa86f70fc6035c00b80011e1632e466d878101010246048800701ae00040a640d7800e005c547402d800e1e0c00b802d000e000406b806109aa057c2a98a8a82bf018484940d7800e236c000809101ae13cc53740d7800e005c0a18001005a057c121829711b613b43cf809101ad057e00b84d5005b001c3c1802c829b1e04528854307b100b600387810122005c00381430fca28ec785802d1f7e233401c857509d232f44ff94030e7201d41db401782ca005c0038001146e2eac9578025a126150c0124017800e1e0c00b814d02be1cba0b2c781000d0536048800711b609c4279815f0c9205344df89811332445c4de414d829a0244138827f002d057e0a68271002e0d745268c5c829b001c00b92af058102463bf8006802f001c3c18017000202444dd8a0b09322782048c00701221dfc3754091800e1e3c34982e71c9d010e7f1835d00922ccc89081491039005e5d593a50c122eac3c786a50355001e0218007000238c400b800709a9005e021819d002e02440a6851516ae1e1c2a340918086005c0ce86e7000e0004048801d0f1e09144dd872f0ce234dc5a384a514ad02460218007000238c40a682f9008602440ce8017000e00040af83c712aa2d5c00380430a66282a0afc94f16ae02ba0a6c043000e0004052ce310f1d010e021801f000e00045278043033a059404880170dce001c000845f0a7a03149278a370f0a52b4338840f0822154c50686a112aa33041dd80a509c605340a7833a8087010c0ce816506361cba021c19d02ca005c37380070002095c062924f146e2fdc7ce8b4700860ecc33884590462103c0a4815e84af005c0ce816516ae24720b2c091000e00040b282571af611fc169832d15f626e2196c2e7165a262a169c4ad0f1d059600f89b7003e1e6c0b2878f04862d9c00e42578122001c12b8da1135e2bec4d14257800e000423f8257002e06743738b470122001c000832d05b635242e7849b0bea0b4a196c2570122001c0008a6d0f0a0b4e3cd92530d26050212bc007000211fc048800702cb176c2f18a0b090227ba048c017033a02440b285110e5e001c01081b98f123bba0b2c001002e067404881b90e5e1b9c00382570362) (ReplayFast.packedGroup 6 0x22ac3c289f11aa2109c2838b60808700b406680070002010c1b38c790251010e0008007019a326405580cd000e010c07f802d02d625544b089471c5a25220b5c6ab029905960628029249d010e000874b0fe2010a066c001001e2bfc000800f0fe205ac37b80cd005a06c451b83a90f021e140b282219b9a25520b5c00f00022bfc0b5414d829a287a0b5c02d02d606c42a981d9812627820d8c0ab08bd05ae505802d0d562552055c001000e02ac17f816b00021fc423b8f49199a352425485ce82d700041b387f11832367c57840ab800e02ac00087f10dee2dca0b2d1f127be04be4a486a1134d033669c80008157000400387f1015600b4094802d03622694355894881570e5c8e0402d800200b445a8001000e00b437b8efb0fe20a3c1388b3722dd00b6003800101560f54016956f224902ae0168001000e1fc40978165019a02ac4fd89ef13e225b446d8aff13b62f0c354893304422722066c001174e0332055c1d92ade001c016816502d602ac00081d911e619240a18aff09ea0914149877f196608da149ca0b13c2263416e8938848b00043f8822189461e420ecc165000e00b40b580ab09ea287c4cb8a2d12fa0a5c47b40ab80021fc40978aff0e96018401a86e713d625f450a8a270b2a1764a1885410f222762016c00703b23c2c00381d900020f545d5812f005a27c435489c8805b05ac2f184f5005a1924003800103b20f5409787c302ca02ac8ac8c470efa46f432e8aa6815700043f880aa83b305943e18007025e059c066845e82d703fc00340cd80020a3c3f8836706162bdc7cb8ee515c205ac59981d907ad00b60b28001000e1d2c00f80cd025e001c01689f300022bfc39d40cd819a001c0b28001005a1b9c3f888cd0f2214320ecc001051e1fc459b879115da177a0b2c00700020c1414780010fe2059457686fd28961ee20b2c0010fe2414a055c19901562cc2097c001000e1fc4147878103b2059437b8fdf1df6091413882210f0a04ba138c0010fe21bdc5a08dea848b00043f888fa83b300043f8836716522bda0b2c001000e2bfc00080070fe2059425181d904431e243c841658f0a1e042a380070f021e140b281d9044204bc37f8001051e1fc459b8aed048a20843de412f80020a3c3f88b3715da3c9484b87c11a3209d40974245800e0764110878514de1e140b2878909e61e6c6598107046e282c5e18938846f1a4c617898e8443000414787f1166e18d20ecc7851199072e138897682cb1e14003800107aa23320afc19107420fe20a6ca0b131a38b44d240ff80021fc407f410189e630ba07fc7d70dfe2ccc4108b9681e7224c1fb402d80021fc439486e71e49001e00080ff000e22d46ae40078002001c016800f029a08dc07f87e7122e100c46d85cf029e0404079857900762b44890866f11aa07c20a6c00f01fe00040038ad10dda3572016c0ff0002001c00787e7005a04a63bf8fbe81ff0004003800f08062b4418580ff0b22017207fc001000e003c48b830b1b8d003e003800f000222d43c180f306b903f62b7846e81e71e04003400f94761dfc003c00f1462001c3d74057861a064c0588114800f015c000815f001e28c4003878721cd038620a860a800f003c00f80071462293c3d7800f00ae28c452f8dbc80af429c007c001001e038402b80f321423c0c46481c30e02029c209867081e7038402b8001005207c4070800100ae00a4007814d2885015e070800f000e015c07e80f301fe04a451488990f321f1c3c483ea82531bb409491dd07b2059207fc0f300ae003c00381cb04424b3c003800f01e6015c0e5822101c20004a3f8787104203fc44c86490f8e1e2434c907e8397072c07941658dda04a43c381d901ff0004376878706761e24576836906d611f41c8920d23124a5425f40f381fa001c00f80f3048a03f407f845f0aa6169a07fc0ff01fa015c070800f000e0004122816528fe2084149890b0bae1774152856d0b16161c40b8bb10cb6118c25e42a5930e27d4709899e85270004122801f01fa0b020b2c01f01fa0592122c01f01fa001c34c8e1714d903fe00f80fd000e03fc079c0f3142103fe00780570252007c07e80e1000e03fc96741298dda000412288210b7a0e8a07fc00100fa51fc15240fd81c2003c02b85b9096e07c40078a5f065a015c0078129000e038407e85b920ea377c580856701fd015e003879b00ae0a4c50889e70bb60b341db855308bd0b3600382931422015c4f3855312f2038400786ed1b661e3c4ae83e7003d0a4e02b80e1001e001c16c81b105a607c47c6800106ae0a4c166819311722c0483a86770832173a169c05705b2007c169878f0aa61ac44a742d3800e0b4c16cc79b000e0ef416c889918d61e1c54e42d9877a001c00f8409025a0b62204c3bd0f36001c71984550f0a2a721dec0e1001e1bb41de83e78f0e510c1ecc00128fe00e466086710e6a103c96543bd801e1bb400080e1000e007c1de947f007233043388735081e4e7477743bd803e015c0b2c00700fb493c3c7405780fa059400780e100ae4eca0b2c07d000e28440078a5f13aa1c842ad845e80fb0594070800f03e2015e0158057083601f2196ca5f03971e1ca21416582ca176c007812914be1e6c3e386af2a2904f609e88ca82cb003c52f80070d5e2732070c0e1127e003c00081650396)) (q (ReplayFast.packedGroup 6 0x8041ab82a70d560e42153c6cd012a22ac14dc7290d8a13a41d3876d04d239020f4c729074a127c4458c2d00fe29c2055c0a3015607a43c28a1b1dde1e1400885af06ce273c5c389f083d302ac051812d0f0a07a40a2c145008a33c20f4c1e900220e843c283a90f1d07a600080110b5e28bc1b3836a80bf1b3402f809481571e1477780a31aba00442d783411155028e0518a1f015606ce3c289bb13e2178c0008a1d0f0e3a1c4c640ab8366028c50d82d301562e1c4e740ab8156039662f89388147000400381b30402028c5188035025a03940f489c481cb00040038a33006a02540089125253a0d9a051c78f02de0edc1c580a3115227dc2f187871f523152051c785076e1aa43c7838b014627244d885e318aa0e143c38a448147001c1db878f071606cc10084e901ca29f4003838b04020edc0d9878f01ca0d1c00884fd0d9a025437086df0cd63b7413c8bb907a22bcc15382ad101a0a6c07680a2876f1e3c1c581b302de1e3c1db8cf1008a1e140a2404580220c4422890ef0072011463480d109ae013a1dbc01107421e141d4c0070fea1e9c3d4859306660d9c598915887431b3404a872910650e2e000838b13860004003878513f2178c3c38ad48717000451781b30f1e1aa44eb80ab1282153c51a43898e82013a1b5c6a913ad06ce000820100220dac50e8a1f03660e2466289ba8713000450d8a1d11563d1c0008389143906ce0008a1b143a222400886cd012a1adc45587851dde0d3427489bb03660e2c24a869483673b744dd8957047606cc1488bd7111626921c5c007177201021b5cd93040200441b583571aba1aac455838b07120e46662894a871734ac4aa43899dee0d021b5c20106ae1aac332878512a213d4a4c8787128d0d5e0008f1a869b1fd41a084e90cc23e4207ec4e901f908064b986a51ba61e1c4be8973002225e41ab86a912d20d34003878504010d363c2896d069a025e2b784e90072025c237841723a10d5e000897312f61aa41ab8ca712f225a405580110b260d9c1b5435780020d5c4bc436ba7161e3a1b4c37d1a7d0d9e99989fd10a50d760cb802c86af25ec36680950e5220cc3c288dd0f1d0d3662f8926868315bc12c9171007642d474b8d01065b0a1c02742a3800e0e22008c0110546424a16ec00120e50a8e0088a3b043a0a8c02a82d38f0a27c2151c7850f1e0044352850281571e1c15183408023004416980ab13c10b4e169801f002202be3c388cc80230b7400f80af00020b7400f801100420cb450e8a0b12e60a8414f82f7051e1e1c49c8a170f120a8c1a68a1f0fd607e60fc827a869b001c4f8906f0f8e19f45ff432d80220b7400f8e310f060b7400f878701fe212416e801f0f120cb219dcc6512750cb616e8011065a008400f829f05ee1e1c7408693000e1684147893b20fe0a8c27542a18b420a843bd432d843a041a16ec01105a627843c7889d18dd0b4e00882d318ba282a166c2cd00d50b4e00882d30f1e0b662a98e8085a7004444e878e80bf1ca402f42cd8a021a52160c2a31cc90a96003877c85470a3c18884928233001c3fa8e650d9a3cfc3d385f10b264b8207bc0070699004607b89e1002231ba07bc007002203dc46d806109e632cc08c877d05271e0ca86424580c2343a07bc01101ee2332094c125192e152207bc0010232287450f8011142e03dc2748fbf048a15a40948559127200e4a26846f08622e7c12c89bb0f122634138c53905d904a600880f70232285c0948c64848b004407b8119142e27c42a18245025304a43c7424593e2150c63242378be215a427492e10ca2162c3fa92e282330044466800701ee004427481190aea04a411b851f01fe3efc3498039289a4d4c2378431131e101c5cf878f04b226f4628806b0cd6199c27f82a2846f03dc08c812900221a4c0b5c05513e504a6009829f25d251342f08c931529046607b80110d2620c2080c56909d24b8432c8e0f059103fe0008f5281ef004408340f38b3239b2049c00717fd00463bf8785023214f4079896b13d62784008808109d203dc394809300725134237843306ea33ec21140f78002276c040853d13d2278423d86ab129e1e1c01c89851d2e03dc31e83852932148462a40f38f0a000400381190a8603cc10e80ff0e5202049d889f10d5625443c38853079e18f431c8297068e13fc15386670ef903fe00880f302321e1400080070a8614f40408ae7276227c436986ab12a200e474b80f714fa18f2079c1190a862402055c6a9138d010e3c0911880231e14008402d86aa03ca008c787003e0682007c12b12323aac5024007802200060008043116a010c0078bab000d003e000802d15fe003a016c0070002010c58680ff005a02ac08086ab02522582080c02d015604a450f40ab805a1e6c055816b12ae256c4a2894f0cba04020b5c0ab00861aac4b9816b1e1626920d8c893009e06441fa416b808600b41c586a1142e06c4455857502d506c6021802d007624e445584e9123610e44f8416b800206643f9825909d22e2c668875b0cc102ae021802d000202ac0cc816b12ae251c18384d304b21aa44a6416b8086000405581990d56263418384d304b2382a066c307039902ae3cd8043005a02ac4ab895b129e1974279877d1e163162055c0ab0d5624e2055c043005a00ec355897313c213cc2ac809f1f7e) (ReplayFast.packedGroup 6 0x13ae03b872d1b59135e1cb832889ab327c3408f38800f001c929443d800e10f2269c00709d500060008a08899b00042e844c58002174a260c00120d10a0e0008282834b00040d244bf8002458a25dc00126bd0eb600083ac896f000431944af800218e215cc00105710f7e00383de895b00046e544a580021552251c00111d5126e0038d0e8933000445741238002048a24ac0010ba9124e0038d5a80a7001c0294019800e00620f5c00703d5120600385ec870f001c1c3447f80023e9a23dc001095d11de0038cd888c7000431b4349800e0d2222fc0071fc111660008d1088ab00048934451800e2f4a21cc0012205087e000821e883f00049d84411800247d2204c0012101100e000922487eb000485f43ef8002476a1f5c00122190f9e000915487b700048d043d9800e427a1ebc00121950f56000914e87a3001c47a43bd800e21620aec00702b90ede0038cca8753000475643a580023af21c8c0071c950e2e0038b1886f7001c6704379800e2cba1bbc00716cd0dae000870a86cf001c3e3435f800e1f221a0c00114550cb600387ca864700043fb42ef80021fea169c00113290b0600089c2854f00044bd429580022502149c00113d109f60008a2e84cb0004512424d8002284a122c001146508f600089d6842f00044fc420780020de20f7c00106f507a60008376834f00043864145800228720a0c0070f4d042600387a88203001c3d640ed8002257a055c0011359022e022808b142e28f4003808b015601840228cb30526236c0768cb513e103d60008f47143903b63c080ab800e022c07689f10156040450f8045142e00447df878f064614f444b84e9289a00e4a01842700ea132426180f50bc613d4929852d182e02fc01840f58b5e161a076c007011602ac4dd8a1f008a285c4b98789131a0e1464186810f91039676c80ed167502ae0458a1f008a039407a82ef0202022c0228a1700223efc1918e651fce02aa07ac1010fea022c50f8045142e004407a941b14323efc1918e6511ca243c1be85d70f123bfc6af94fb285d03d608080450116285c0088fbf01ea0c8a072c1010116011450b8011021227c47df832305820392084c7f502110406000808b143a040485889bb008a285c0a0816703dd050650f8001000e26ec5058a1d0f122634929838510b10406777808b008a285c0088fbf0646025c658878e812f159414780390622178435e8fa1012d022e0008007008a022c08088db0d26289450685970d4a09145114101808a28ec0008007011601140808693144a28344ba8a27137a3bbc1a38789131e48a442c8b66826f175c16a4101811601140088eef04ca3efc18888cd051e248c7d083ef08a22b4c0d387aa812f2d540ed86b28117011404581430d2628ec0008007144a018404a873714fa26f2045c04514761a4c09b8101012e01140088975144e26f43c788cd0a7a13a404585af028217c4328817d16761e2491441418b5e13a429e89bd1212500c2f987470ca248a40be8b3a8117001c02281370202289c46689bd12ea0d1c151878f0ea2025c008814115321adc3c4898f24520a5c045414189d214f451389f31212178c01c94030282135c6d485c527b904de3498145012e0114008813701ea23320d9c7f516620bcc7ea41458d26001c0228a21144e004404b828f0fea04044668d010e221f1c2eb8e051dfd04de022878f119a0b0448441098ac616bc2f88c531dfe1e240444101800201147a940f58fea04047f38e64815715bc429917121e1028e3fa90f10ed21dac270832c812f01147df402f8ade13a41a0834d1f22094c1268771216a064401740458efe0112023c0011e19011604b8137025a028c02280970ea20044023810907b603d44d28145015503d60008011052a15bc2d7891906be1cfca0c8b2311ae3e4c46c82530452093412880f509063a92055c0ab034608020a2c5af0d9a1d4c1af8787233104263528096808f025c05186a50f0a025c3a881450f0e011a022c12d012e1d4467880970d4a06cc04b86a50146011449c8c5f05a502ae0009071012d028e6798097825a028c50f911d0022028c518878513f602ac04b820681573654051c0a3040202ac15381e91436085c3c28108842f000450e8217139e1e3c2a682d2842f004410b827c83d307a4096823d19e10d7e48c83a5113508f60008011014616bc05589c1145e080411e82950f0e2c8c4c9938f1f2508f60008007145e080405589c1068e42ca0f4c2a70156028c11e81e902590ab63b48eed0d8507a600882010b5e0ab448c90b5042e0d7c0f48785192e13bc2418e79009e437c934435f802202543c7853d06ce17c41af4367800e29f418ad24b1361085e00885af123242d404b856f09d2096c2f9804f03c60a14a9b8b990f0e0c5410b8457205d0ab60088201236e09f43c38da1188e43cc2d785871b86344a13ec0970ade13a43c38da121e6096e2d7865125c6162a11ec0ab040208f40008a1313861e1413e89f8847b0004153801106d6000404b87851282317c4fc41b78002270c4d6914f05320cd463f8aeb26620a8c12d823f107208f40db42a78002001c0558201055a287450d89bb054e29f20f2c38503c90a9e0008a1d054e1fec1b342a780020a9c50e42ad9aba02ac156812c86cf1b3404a87290d8a21743b5826305210d7e2d7835e855b))) (q (q (ReplayFast.packedGroup 6 0x1e14045807900a604d203cc785011600ac10a85af0fea314c9a585f710e500b620c840f1faa4adc26b8125244602f200cc019011201440458079144e27ac0168b0f138a25f4028808b0be21a7c3c786db0d42276429e894312c213a43c48757289a00e44cb8707086a47dc02e828b038e1db470c81d3123e0b0c095837d075100b65138193005a47ba03cc08900f225ac7ad8079054e0064028808b043608a47b287890b1a116a10dc97500a2022c1c4832080f30224028808b00f20e8c25e878f0a8214f488c821b010112f64ed878f0d4214f488c894f21c6086e27480e3289a00e42f984cb23ee1d5c215805c80f3086c045866300f226f41328789059b07944c7407980f2086c16683f50f12118c1af42cd80f2086c166869f13a61e2491342cd811601440448019043601e42a4878f0db61a842a782cd127a1c7422d83850f1224a2166c56909d217c43c48757059a1c7422d8385097a251a166c2cd1321153e2b484e90be224b44a58757097b513401c84bd086a10c48fb864d00ba0b540e3812b243202f22a4c9b3122a116c1c2942480f300640448051011608a403c83a38e7627ca03cc051011600641148089026a01e42a483a30a8115264ed878f0d42446487180e3129d150602a8b78874701e40d080e389d2038a114c6e5025217c42c585b10b6a28141e982290e220cc41be845b07760faa10dc08b00a200640c9802d04360e8c11045398d4203b21d1c08b00a2022410d805283271b9403c8893032643c448c85b10746281210dc019011201440458389043608aa016c3e1005a3f542da87071395086e2f887f503324a2c2b5865309ce13845028fd5112616b200cc08900a2022c00c8a2713d625f44d7869f13b213a410d90d3138a0154350857513f625842f8878900721d5c4cb91f700ba330c0e3828b03a609da10dc9eb048a1a7c4ec833d18221a8404f8961159e250c14781af15a506de3fa828f02be028a00cc089003204d400c808900a213a40db821b0a6f0a4c19cc055042d086e8db808b27de1e3c29e91190c7a0e0c5758c7f0796175c38882790eae406a0dbc08b00a71fd4274878f22324ba412c85d70b6a28141b387070e22086a00cc0890ea20ce40db801900a614ce4b58bfb12d1014e3a8805101120ce40db8019236e147c30e853300a64b643c745338ea2022419c81b700320e4c045452f93a22fec4f143878f1225fa0dbc2a7036e07dc1f540198672022400c896b12ea0e1c4b344938b26208a1c3c051070e10f63508944870f022c2b484e90be230a449384bd0eae10641dd4019867246dc028851f0c3a10f4249812f0a7228844de91d9070e0062249c43d067246dc028851f01121874045852f00a718fc3c482991b4214cc4c7838b0926014c2f7452f8ad217c4297443d867246dc3a886b70a6e04bc29c89bd054610f229cc4d50d423a2a29bc3390112022c35b91b700a215a42f8851f0c3a1d4429787891b4214cc4c789bd00a610f2299c4d5071a260400cc2a3003114be274899d0db652b4495875707750ce6028808b07121104045805107120f7c045805107121fd42f880890f1e14f4814833925b114b6276865287131fd42f892e1071216d43834441864225d21efc51104c90e4e372945510090e263fa85f125c2336c1468a0481130144045832707120224110426f8d421a7c4a640898b5e0c9c3c485631d8617c4044826f0296550c1b843898b5e0c9c15482ad842a02262d787890ac617c404442a9a6960b82141cc470551052e383814b1ee109be2d785630be22ed404442218f1e1a8c907854d153d00b614783e10fea3f541378707032e243401640a38dca028a0f5c3df00a60e4c40a85e706cd057651f88b9096501460968050826f07ac1e182bf026e176c19680d988be20f40ae862480a30364110805101b231740cf42718b42134a06cc051149e014406c8283141a25c43c789b9049a277c718827113150a0e02880d9003b1e3c2a9801d1c6225ac14989e304e726140a3c38519061a0422d40d980a2036453641378dca0e5c094819306621c44360813706cd036606c8051041231740a38e45049a022c22d837d0f1e0a3c92780c50f120c445aa82730a9601dc14184e50881051e04586e5028e1e3a0c9c12924421b1436183d3093e08bc24183550711051e147924f018a1e245aa82731dd5036602880d9141a268c3c784d51c29036602880d918ba278c3c784d51c62261206ccc5d133901467778051011640cc450808b20661e3c2ad8d990d422742028c0511ddd02361328409121e0d02028c08b00a20bbc046838101160144177808d0f1214040a3852d1142023420e841501b20ab40c98706855b023420e841501b21a74145805d03271b440c940d98dca0ab41dd8cc121e204848f080d88a5b1434684954c811b106c2b28e430ffe1c1c363808d00ba1a2c105944a80a33bbc0288265011640cc288c69f0479142e472834080a33bbc285808b0a2210740288722832704942dd848a80a30c442b383bb0166064c6f180510b26148636681408a23022c28587230a1b159c61594c08a17022c283d0331ddd14063c788a10ab627644e884fd89aa260a278c397060a152c660885b259602a45a28671024210741dd44ed8b260472018cf9103320bcc7ea805d006241745414307872e066417983072a09) (ReplayFast.packedGroup 6 0x2240a883a300a2054404588d10a820c9c2434089864e02441d18091064e02242a087f507c2399414788531faa1c1c388836908b502463fa80530122033401d81cd01663f541f2944a819b014c2b4832709d21fd423691f7086a1314027828706b902ce3fa92e903324a1c164409180a615a419387f507c20a3c42984c5032e292c1ae40898412121a03ac01900a2022c03a8089144e09148db869f13b20c9c31689ea81130244132851101220a9c03a826501120144045832705261b6c19c82950bfa15a40c780d30d4203b43c480390772043440b817a812301d400c8051236e02444ba832101160c9c2144091816601d404481590032014404586630f1e039406687890122483a066c0cd059a26f2072c78f236e18740458449064e03940f181190a3e178c575863c83c746dc0e9c62d13c504663c7838d0c82204c427862d0ac102ce03a801900a21e84045832703a501d6044801900a2022c0598a2712fa44cc1228a2700ea13a4193815113d627ec2cc8bc512861a842ba940312c102ce0448051016625d408c896b00aa25b4190815183221fd427481e2823325d41f4808a816702240288019011602cc0a8821304ca14440a882130fea064427481e304ca04643728e650a71084e3c7833d0426498c34f862d138d084e29e833d09da45c20a8c1910fea1874193821304ca08f40a88217094617f47dd87890ca60b4c2e283bb197e03b2109c32700ea1e3c29e82130442483c8ac8a950d3e135476d898284270cf40c887f50bfa14b2059c1910fea02cc3d0899d09d24fb40f1c5fd0ad2195a059c08b064e1e82044c08901660f7a0d1c5631f220a342e2870701461dcc3b58b41212e068c322891f04ea00f43c483f9282a084c18b40b3811202cc22041a39f221434aa1885b0ee62d049ce862f169214ea059c089034602ca0edc5c51551068e2c98bcf0f41033634f84fc811301440458327019a022429b411981560a6410d408980a2022c19380cd27f60334028808b064e0814066805101160c9c27480b30b26006404483270fea0684974857f1e86201a066c05101160c9c00c80cd048a25f44d78e5d13d50336028856901160c9c059801902320a9c13280ab0526033416083d5066a0f341e586db02fa09e414a86a101da513401c8435086247dc02784c502a6138c0ed81bd04ed0336193829304ca028c1fa86db193e1a8406682948233014405985930032068c4ba911101160c9c4b586a1023225120d1cbcf03450396073855901c9033606681cd0622251a0d1c08b064e074c193899d134e1b6c350892b12920c440e640b38032014405981a30702078c3c7920f010208a4048c31515d61a7c0484229a2b21fd44ee84e10afe314a0f1c9a7133e05444cd41a381661104059838101660f7c0d180b303c61e843c792630d3e13541a741e3a36e014476180990f120a0a0d1c0b3088202cc1c080b307be01443fa80b30116068c3c7853d2052066432985d701460d9ca0e85571229068e3fa808b0ac63b0c28988691692013c14381e30f42068c366876b0e2209d41b38ee30bae0cfc29d41e38ac64d2c1b89543176902ce028808b064e02cc9fd8229016601440458327040a06842ba808b064e13a404481e3015508a6059805101160c9c12c81a08437099410b82930682197c04941ef9256317c4cf40b380a2022c193801900a602cc153896512d647fc4b340e5853226cc498838301c9074e055899d0b3212da059c08b00a2014c19380190166091448389ea8167022c02880530ad2006405981d303c713a413282c107aa0cd499883cd04f205f432885d7121e0d0437290f10859074e02880190116014c0598327236e074c2eb8aeb0c5a26ca0e9c0530ad213a4328817d0f1236841e689bd09aa2602059c08b064e02ac4d3899d133213cc176838680a715a427487f50dc6193c0cb82c90e0e0a1c66d40198116006402880530f0a02cc0e9419383c6531a059c193016607bc2fb812b0436246416a85b51351086e0c7812b0bee01d4274857527821d5c32887070b62281475583ab04823b7424482d483df02cc85a821b050a013c0f785b5140a1c1c140876b0c861db20f7d0b5009e1e1c11481930f0a08fc0f7812509de39e434790df04d60cc20f7c707085a099c140826303de0ca2142c4e10be608fc5668a048483092c120423f8b16161c09289a8845342d43c28229009e078c16b93670e0e39e42da84ee845313842f9822908562812114c2cb0b160494383421ba16a02cc0c984e90aea4f0410d94ad159a0574502805d0eae13bc2f98488843715d42748787289a00e421b846f009e078c16b82850cde38620c9c193001f0e6c00741938fea42d410d81970325086e3fa90b50306064e38387690ed6139c74641838fea16d41aa890d11cd01e63fa83e11faa2cc2029c0510116014c03c89fb18be01544a180b313d504062d486d50201014e00c80510116014c3c293fb005602cc10a405380320144045805300f2064c160821701560f5419a8aeb18fe11dc14c9331079a08fc416818318be0a520c1c61d01ce02cc0c183450525064e03c80510032014c045819303a708540e0c08b005606820c9c193026a02ce40885af0ae24d2c28b8673176a02cc0e0419389d200ac044d3ef0f1e18f41c1933118fe09e43888f37034501e63c2801880a7)) (q (ReplayFast.packedGroup 6 0x40a1806111b6026c060804d223202cc4f989e3131e24ec4ac8297013e030c15581fd01dd02ce024837f0cbe02cc09cc6a1128d013609c82c512b2113c0cc87eb09d215d412c8dcf009a36c41fb413984de031e0cc87eb09d215d412c92e91b9e01342ff9281231a496a060c09b00f2014401880010286236c045844502ba03040a380c70f4103061478a95062218348c6409b80f2022c193804100f2022c193861d00a200c41e1800111b6026c8ac815d188e051c4f9898f13a224ec27a80c30a523a5425a80c1027105761f0839d11a23f5413d87d915c5051e623814709ea160a0a3d1590d3e27244c18683125d026e14787eb269607e2044c77f04c901e60288eee80eb046449d40518f020002020c26f036500c63c1800080331adc0204001803202240008031048a01d44be40318002051c0448031003214dc02885990f1e150c24c405193b648144d94001803200c40448001048a25f44f585992862000400c8031011227ac4fd809b0116014403c896102ba175c97492c882bb258412285430b32353c35a842713b213a45004001811200c40d0809b028e0064018808900020144045807902ba05ec10b841f052603b40c381af8d6a08f20c3c4e904b2164c0e68d5082f71e3c0cc87f50a7a02041e78ae70dc6164c0bd854310fe25b407b81eb101215420bdc9db1a8e1c441d386cd0aa1026e0a38089006200640d080e702f636841028c47030e1e3c2f185e90bce0f3c4cf896d13b612bc04d8c9e82f701440a38019006202240bd81af048a27ec4f589610a86166435a89d909d24ba42eb8d4f039b109c50041af826a4ba42eb81878f1e0f3c0c385430886267a0c3c443133905ee02880010062022404581550269043612e8216811300c4045800100a200ac044814702f60c4c7e1802b007e04320bdc1470112022c000802b102200c402883bb0b8a0aa47e1410d821a204485a85711e7606543838aa900ba550c1248acd140e2ed20a3c787000102260458051000200c40448147005608520a3c7f5102215c40868b3124b20eea086c571005600fc9a58f6d10b6550c75140cd9876266a044c08b000200ac0188051042a42d43fa8f6d2696187a018c785000301440458001006204d43c7915900c702241104031800200c400c805101160c9c9fd832700c6091403ac1471389018e1938537064e4ffc07c832727fe018c71a848680c738d4193804905da26140d0800589d215d4071944d00720c2426591f723fa01740ca853480030064028808b000a0004513913309d20c9c4f58f4b0d42250c0e689608003000403a853300ea00c400c8063019903e671a89e281cb2fec14940758002110402885630f12022c018806304ca26f44c7829700d63acc04c81af03b6145a031c789000200c40728510800300c400c805101160c9c00080cd12e90006028808b064e13a4002801900020a9c1f58293039a1b6c14a400180a2022c19384e9000a00c403a801900c6259c07c80010f12183a07cc96b039a05ea031c05101160c9c2748005006201d400c818703aa00043c480f8800315a419384e90bfa063c06986510a76000415c810d00c6115c45c867483ab0c9c27481cd0f1209cc2798f4b05da24a20e6c5690bfa063c06980390ca2000408641878ad217f422c89b31e9624b40c780d30ca214ec000810d08ae1484338410da3ee4c340864005806200145139133048a25f44e2801900a2022c19381479c6a27aa002c005088200140c38147036727440d1c6b512b1061e0028051028e27440c38d1d1275061e04580890a5d051e00280310a221e24072c1870d3e051c4c14089855217042e283ba800b00144ba843d00a2022c002803112ea0224072897682f730a449340e592ce1e245ee8962800b014404583270062006400280cd01ca1e24028808b064e03e607c8f4b02331a8449240f983aa26ca072c32701ca0b041498c29052903960728f4b1c6a24b2072c089064e26cc4f28789256902262b484e90dca12cc8788fff0d861db402784c3041611b2002c05101160c9c0188019019a022c0288019006200141f5808b00a200640188005064e121c3508e3512950016073832709d2112428f861d0f12513421a804f01120014066c26513c638d44de4005800a118c28540058f1e001471a84f3137e260432f80b3852e0a92002c9b310f626142b082ed1906213427d84f903ae0012044c6e51ffd00c603a801900a2022c0188a2712fa022405988d123dd02ce5139133048a0c9c4f585992862091419389eb0b3213a44fd92e900f215fc26487490a1d02260188a2700ea0064028808b012244ca018c07500a2022c04480b3006223441104031811202cc09a8089016601d4028808b042a1fd42b8830703660664179803f1faa00c494386fb051a124402740b3811201d400c805101660e6c066822b0bfa06443fa856b01a64a2c329817b09ce052426240cd8bfa06443fa85631f76194c83390f88167022403a8051011602cc11587f5033217e41438b35267102ce02887f5011602cc0d1856306a61fd44348517009e224c14380f907e61e2418b40b38ac60d4c3fa81b3034621a428b88931cd20caa044c05100ea0064044808b0122099429c87f507c2399403c828f1faa1c1c0cb83fb07ee0c141be83d681230544048408980a2022c19380750032) (ReplayFast.packedGroup 6 0x137a00ac5b10dde049a002c0050efe001410e8005008a007c00a8537003e0014000827d009700ac008401f803e012c00081f10096001402280150002023a025c04b002a08540e0800480970014022806502aa00047688005002a011403281550f0e012c04f80a5026a001402280650002024c2c98f910a42352a049c0a10ae2024a050c0a1176a3e443788d4a814b1abc4c189c91cfa266a04fc005008a01940aa8135062216bc5da81f505123db2025c005008a0004025878e81272ed428982e103be06f4916841d06d5023e0158618811b34ac0a0859913bd0196032801f803e1e1c00240659dde00563c2800480231abc11e4005811e0014032801f12ea0a7c3c4801500020234008408f8d320052046c0790301019603280150d32022c4f9878f00aa14f49078f7d13c501e69078ec11211019600a80dd0116005400286990f1e14f46988f7d00ca0d8200ac0011446005440f4069923218ec0274015800225e40028015003e0bdc49f80111d82510a00ac0150f1d01961888712802b0004511881f0f1a000404580150097005c4fb85030a9a55c44ea401580020014045853d00ca000400b8311033200540ce40178a7a24fc8c0855f1efa2752002c00114b6005c002869903cd005e0028001270500160028017202a000440f401780024b12002c001153a005c0028068802f012c0e8801711b5012e0008a9d000a012c034c01f0f1e022c000853d0aa60824032cf7d2885018e0008a5a80970004091804b1be2516c4d1404b803e1e3c0008123003e022c29e85530ab6012c7be85011335012e1218bf71c3a327a002c7830009005e00084c100022a742cb8001179e4f9a002c00114b6000454e8031002e1e2400880050002048c15f944302ce0c6c00083c32ae208242d082a10096288c83f83d907a20362025c0010d3227dc5f6867d012500c600084c0802f0044000802d2ae2005c54e402d8002510a00bca51148e4f9a008c0011475001600094430d7a0292000c001043a000400f87830022000400f82db005a25f44ba8005026601a414787f500c606dc1f081cb009623941be83f907e6087c0cb82071cca1a6a002c02d006225d40088001003e005c6db8063000a0c82031c02d020d005e01689750022000400b86a100c900b6008800105ee0a7c00980171276250c00082f7053e004c00b87f5051e007c16d802d036e0f840e5869f11ca24bc1be821f1cc9012e1cb804a805b000417b829f0026114c00bc7f5051e000400f8a95166206649858eda802300444ba8321000200c40088975002e25f4349897312da25c4016841b100a018a016c96d12e236fc153816701ae2fb433f8524802f0c844be869312e625c40b39571089225b46df82a700020b6c3a880d712d60e442d086a1128a21ac41a852707fa123c04c80bf10de189a008c03102ce000401082f7002200b44998937128624ec00b869f125d005e000801700c72edc0e540178bba000417b8295053e0a3c3728b3904e2005a016c01100020a7c17b80310042007c031802d011a0e0414f82f707860afc0478209114201e4204821704ca08f422a8bbe80f301e44f989d110d6112c5ed408d80020b6c00f8021053e0044016803105ee018c2bb808d0dca0a3c1cb88a721e203440c6902b0226080c339408d802200b4000801f0062008417b829f00c60e4a016c001003e00c401082f7053e0044031802d011a09145138a1513d6341451682a1076d0236000801f00620084008802d011a000414f801f29a600842f081dd002251fc018802d046a00e417b8063051e059c16d809f072e152c05480b31c8a0dca054c3290d0a3f540958a750179027e018809f13c6269c1ed8bce813f027c44289ef1346283c4ef8391067a239407b834b0202233a04fd45d013e2edc90a8bce813f291c4ed402d853e17840ee803905ee018c0b3809f142a27ac23d89fb015200b42ec8c131bde137405f842709a2056c23440a9848a291c4d7409f8dca0a7c1478ad300721784a3f82f700c6059c04f8409049a099414980a9063600b42ca813681530a4c0ee828f01aa02a42ca84d2813f1b9417b829f00c60a3c0b3809f141a278c83f8270813f0a7c1e18167057e027c18d8209005a166409b864106e6073c4f7872502c220f2016c02d1009027e372829f0bc207741478ad3007251fc0b380d5013e0a640548373016619f44f7809313bd02ce2ec859709a502a62d5945300ba121496582ce813f1b940b389a323960fbc269406387860afc278831f00c60e04047c3df02ce22843d0838f00f227cc4e8907f14422fb422f871f1032209c047844d197604f431440798d3e27245db89d280c70c7c278828f0dca201442d86731982107496580a9038e0eec06f823318c243c41f180508023000414f82f70062059c010801f0022233435e833a80a31b94878876c80630bc4000c0010efe014403c808b0062099434f823d064e14da018c05100c606840288063026a000446d814300620144031809f00f202cc045409fa7fe1e3c1a3809e816752b42ba84e90fd2500c1dd85ff032a195a04fc0892425018e03c805101160c9c10a807901160c9c0288062813712ec3c740898c5a121a026c7071a520172018c051006200040a18079009a085c16980890d3e08f422280c701da058c14a404d80021dfc03c80510062)))) (q (q (q (ReplayFast.packedGroup 6 0x1a84137832712a9018e00080051a8a00b48264015802a43a40008015005a0014031807914464f8c29e80dd28863df4532809393c6156449d40798002005401680631b420eb4002869928862c943508a5112ba299460d4063802a00b400280631446007c3c480a1187e278a031c015000a014600086a10d320b9200ac001005a001403c8015144e27144f580510d42258434f8c2913b229944a14051910627aa00ac079005a005402889bd13c6263c03180b913e5018e0168051137a269c19b807913c600546d080930be24c5c1e68bfb0f1e164c0be89d10a7a3d82028c0150f1600b400a8da10126147c0288062815300044cc899d129230a4532892a80c71144472838b21aa1c94664806280a3024c01680151b42001437285f10a3e1874228837b07161c44392849f0d8a1b0c2f7847d090605640278fdd04462814267805c802b01e400a89e30f1205aa00ac0790f1204d43508093005a001400a80b31296252491b8c7e802b000427486e5002a20141d98a590ce6103c02e81c325461c64630804f04d20142049c079149e00b403c801f0152368435080930182253c4a580bf12910306000800514ca00ca054c02d003e01e400286a1015202cc4a7894b017f3b4c4aa40b39a8a0002054c00107de2524052ce03023901e6000800500f20bd42d791e9055901e6000802d000a01e451389af138a285404f899702fe1a844a18add12c1027e0008d4523dd01e60168005003e01e46d0850701270004016801f0d3e2114a0e845a803f269c00f89bc80f300040028d451dde0014819826e805b0004002802d012601e43c7944300522424592911880f3027c049802d000a02943c7861900f21a6428140a580020bfc6cf83b500b6162440040a38002121415e40a180020bd4400409f805a3bba049c001005a0014a498221000200140168eef0126027c01481a0813f000477794930082025e0008bc105fe524c029803b012e01641b284b11d42103c76d842f08d1025e000949300a600ec5e087f50e0e0ed41d38cdb08320a1c2348805164d024e000800529260c9c110408f80020bfc6cf82388117022c00085af032e0d9405b81570a363d44070408b91660002041c0010fea0bfc02c81970b6a3a844868eda80d712ac384851a80cb014c2bc803b10860004029803b05fe206c1da908d0962103c237808300ca19c2029c00105fe228a018c00105fe367c38383b5083a16dc59c9282805b000400280310002023c0029493008240cc3c48029007600b42b4805309d201ac8fb846f01161314337815321b900b60168000811f0004002808f0063510c819878900521e3c01886992301023e0008005292601041c48789206600b2045c7f50ad213a466d83a708da0a1c593406b82a2028a032c76702d1011600089a70d42524c4a440058002001402289f11f7e1e3c02a88971472417c4f0406385460fb2025c0010ade1d62022c0050d2627cc39d800113e63efc46686ad18be24ea002c789000a004c0228da10096285c50f89bb134a1a6419b8a1b1f7e23340318a0b000227843c78c29001a24e2031c9bb077a001a025c789002601146d08005041a1a4c4de89e3066e28ec466804b0ad213a43168062801b0034a264063937a0cdc2f8931709260f32025c9e318ba2832022c789000a01144f080010f1e15644668029127101163c480050d261e3c018c00113c6498c2ac8029127500b60b2878e804300045e087f505fe057c366809521e21dba00eca0d27864c5a002cfbf000a004a00cc001038a06ec7c8836e800b00043c480050ac6083400e9191119a162411d805b00e2417c6d085471f7a125c0108889160e328c2ce859b00320252010c3370d26263c49d878f0d4e03ac1e6401d800200142d791e9147608dc466400580263efc002801d041a00044668f412a561a4c513801f866e28343108b06803b001424b801d1476233404b814d00021a4c506893b0aba097a00ec001119a01c42db8e8e80270994004c693028900167df88cd00023d04082878e8003007410e8005028600044bc801d04021abc4b4802b12d600b47ad4005800a004c004801f052600b419c401f8002002413e80050026022c025801c80130014009801d001200b400f877f0409007e0168009004200c40028013003e1e3c1e7838508b61d5444a400980120014009808b003a00ac000877f1da1002600280130116007401580210062198c33d80090d5e07944c140098f8600840188347000a004c0458663003a19ec0008fa90012264a00fc0050026007a018c001000a004c045801d13821abc4d8802b13664ff4016c785003900863c3801d800213040168001098200140188a410116008400e8117068e0114031898f052e34c420d95711bea23fa031c699008b007408b8021068e00140188a41011600044c982972886106c96a869480631e0c00e402d8042007408b88db01f2000400e88db022e1a6471a89e680430014016401d800243a400e8045003a00840028a410062018c04586630d320b32022c0051acd007600e8021000a290401880630002288c4e089e713260bb403584ff0f1d00b60008a6a804300040028461003a00043c4840b003f0004298401d8002296c00e80050026022c0009043288500760008a9d0002048c0028021003a007c0028021011640cc016401f800a) (ReplayFast.packedGroup 6 0x96012878e802b00040398075002a1ab46ae4015802a018c0398362803f214400040158002005400280630052007a00ac073000a00ac6ae801500022c8c03840a380020c2c40d82b5014606ec03bc1c5045901ce002877f015202e400280730f0a1b343c7863d1946037a039c0050172007c00280150152030c05c806309d21e140398077015b52a400040779b421e3c31e83cf01be369c6ca8279181a116a039c001002a15d400287850152030c14d80b900c613a405694ad0ce219cc9e0805d0386038403985930f1e18f458380de80e700040ca80a70ca201cc148876d216a3a6408d810f055e055a039c07700e615fa070ca0501a3182c24540ad81a202b464a40d1940a1e3c002863d079e0344328818f216a1db413c8da701bf0f244ce40d18bee42d43b682791b4e4fba061c0b9002a001406180d1003e036600084e90aea559c1878039240211bc25381a681a3000406180b9002a001464b936b003d030e05c8015000a007c060c00109d215d41878039289a411474b84330182029c69d40b98002018c0548015000a00ac05c80c301a20e9406c803b063203f420b9341034d036600080d904a2094c5f840d980023e4410c805c81a3001400a80a900c602e4061802b012a13a4025803b01fa22b420b80d10d0e1db2068c00101a20004274856f236a00ac25c404b89d203643b690b501be012c2c981408097000402581bf01ba2fc206fc001031e15bc7c882190ca201740b98a8301bb0ccc08440d9800202d4a16900a81af0004274856f0b5e464402591e90a2616240df831904b6105c5e38f150bee092c80640d1849609245e340c3800215bc8c88c97053502e60008005002a13a42b791b5005602a403180b901861c440638f91038a0a2c3b682471f5e457403640c7800213a42b791b50056012c0ef836d1646144c25c845710c5030e04a84510e89030685a8ffd009d02fe00084e90ade417c2d7825b2322012c2fb80190b12077c85a81ad0516091c21640b9800213a42b791b50172012c0368f91285a3ebc76e40b9800200ac0ef81bb164606b411384b8815b11642cc811f13d502a60008005002a018c01487f5005e007a044c00110a627f498e402f800200bc0378e6480f7025403d8d2b137101d63c2800480c71e1c002401fa31e1e3a00ac12d000b0054260800511b6005403180a900ea007c5288599000255740a0401f803e018c04480dd002a4b0a054c00100ea559c00a8102803f02a400a8063003e1a645288f4b127502a6000801500ea288c350949312b9007e0028015003e510a050d1e90001018e00a944300c6410c03a4063802a510c03180330a0e01d600a8a3a80c7005403a8063103e028203ac01500ea510a047c00128c234ac56f86cd0666216c41d4075800206e401440638002326c00ac01507d6005403182c104ca00140558075001202cc16984bf053a0a543c08ab5042d01e6000830f0fd213a42ba944d007232f423783ff24024a046af90da80eb0004ab380150025018e00a800104ca004ca498538808b023c032401f803e000200ac015008a01d403c87a1008202cc03193630d3e24bc4d88983114a272203cc07900ea00540028327014b1e040d04089924a253c614894a80f301d439180751dde0054819803280eb000400a80752ace010203ac001000a0054022808900ea559c19380790a7e1a844a7805512a101d63f4807501660102044c045002a3bbc000800511b6133405095670111028600281a511b50226350894912960cdc044409f8a361054965409d9f56000203cc57509d21fa446d85fb184a2e34282814f098901d6000857509d20c0c52c94ad2952168c78a889f08fe1962022c001002a001403088db0786524c022804100f2027c30e8783064e1e04024911900ea02844ac898f13c627cc14e80c31d2a0b1c2a284b5102607ec41780ef01e202740c240a180921a844ad8a77128d027e00080152926010403c809f0d4224ec6c28a0c813f000400a9493008201e44aa8d85124901e645d800080c71e040024015800a018404a801500c61a4c056406380c202544d28ca3137500b682f8000803f1e0c0144015800a018446d8015142e28847df88cd088a2ef450640159f7e0014030809511b62334349844501e90016016801504ca09142088001002a09140168005003e0fac5ab83f508a1007e00082651a8a14e200ac06321d20004031802d000a0054511801f0f1e0374a2195672086024a00ac00100c60054016800514d24f9419b8b250c5a2942031c001002a00b40028063144e26bc4e28337013e265c35089610c5a27ac56e894302fe2854193913280c70054016800500c6269c4de801f066e074c000832713a21e3c2af893b15ba068a031c02d00c6368400a800500f202840528337015218b489140a98002028419b8b5701110296002802d00c601e409781f701521e82050c0010d4223944a58b57137d01e6000800500f202843c7853d19462c1c366859310b61f3c5fc40a1800200140978add0f4240cc0f74079800200b40318da1000a1a844a58b5721a9018e00a802d000a018c4d389bd003e0cdc0e980011a8a0c9c0204063802a00b4002806300f2028435080b323fe253a050c001000a0054031899d025e166405240798002116435080a51295018e0008015000a3514031812f0c56)) (q (ReplayFast.packedGroup 6 0x1416d802922a203c4042806b0af20354394807681ab0014064808501e201942d0849a80ef00041478b9d1036035403b84330d1e080c15a4077851e2e7406d80b90002206c03b82b481ab00041478b9d103602e4577819324023a5c06a804f00ba062457b810108661b14211876308dd040623687631e6503ee782800080d7000406d828f00de01c400084e5082e1db438888bd0b6e01aa07cc0ed05d20b4a07bc73309b61db207ac3330c8d03c616982eb052903a63c2800881cb01d40a240db8002077c82c40c98f0e002200ec0ed05fa0a52004c009003a0322069c47106f5003600680008193034c06440d785820b9c16940d384aa0012068c2db01390326002849705ce03ea013c027138900760048005003a032404f8001000a034467c82db1f7e01043509461295252b44a5894900ba02c40ca9321259633ac3668ca281a3256417c89bc8193002400282db01a2028c349809d01910346000801d000a0b6c09f809d1199032649c82fb1375028e49d82fb1379020e000856f0eb246440ee81bb0b120a2c108401d8012001400e8083013f0b0417c80ec81070014004801d0a2a1e247e48083012e0be435089bc812f252c4aa83c5129d020e000800519f20b6c05a82df2732093c23f81e926a23efcab89009007e027c085401d80120074122824d07aa1e241bc8216803b002400282db0106027400e4083800200240028d45119a3d0400ac49705f60052029c6930cfe1a2200ec01d0d264422010ce671199004606d800080130004002801104ca008414a82fd01da524c004402180220f7c000802900a600040658fbe8023000400280210192008402080210022025c7df407f8be601fa010c001000a524c010802b8056020c34990ea810724ec175898e8063000440d932b263a441413a813a80430004a498031002200842a3800129260a3c4668d010e22020c3498d4713e1020e6a389f280570004a4980d080430004a4980110a8e000400282db29260a3c01088cd0fea214c732871100561234200402b800239943fa802b093a53fc7cb846b1db500ae041802a8063000400887f5000a0b6c01887891b3a491c014856b033200fc08980d30bf20a1c1fd83f910360df434886dc80630004008800505b6524c3c4803122a223343fa88531cca1c441b3845b0bae0df420092e080cb26141758930806300042b58199152a280c01881790782206c27392390db900c600088c3140500ae000881b27d60172008c03100220004064800480230004018801102ce524c0158086806300440188fbf008a0102018c0012926151c00080110062524c06b8167000a30042ec85971a6a005443a80e9108d00c6051801101ca00c4032804081cb3efc051c0012926300400094930a8e0004a4988cd00020044a4980d7000a0b6c07280a301e211f402d828f0dd216aca2980d50421028e00080112926035c00282db01ca028c078c09509363cf4637906c8147000440d949301ca15e4078848509060dd42238edb08ca3e5c3b18495014503c6000881b01e21f4c79340f1892a0002072c00100e216dc072857d03c24a0a072c00100e216dc14784170a36144c07282b311be084422e81dd00da11e420240e5800201c42db84170a361c1423c87d281af0004068c0cb1199004600080050f120044064cd9d00520102023c95505d2262a008c0010f120044a498047010f097c000408593160bac49b40478002524c3c4802b8052233200ac4531275004600080050f1200446ce8029227d004600081650a7a001400884a51a11004600082db0052454403884e5082e108406485190b262ecc3824005800a1dfc00a804704fa004400a80050056005416e8047802a091402380d7010a021c00a80f0810f08f405c86b501d9021600a804701ae08f40728001000a021c056881100ba02dc2dd851b082a03440428f5081af00140238015005700ac0554047802a051403a80d7002a091402380f187aa0014077c7850219035e00a800501ae02ae055829281af0054122804707aa00140778787017e035a077c2450f0a0386204832c808f00540238293000a02ae3c28338808f00540a2804700eb1aa411e4047800200540a2800500ea01bc023402f8fea00ba03ac0150156001403a8e65069901d6122878705a6110c3c28408802b005403a80e081d70bbc94b8ad880eb03ac03a8015000a07c40008add1f0d03ae0028075102202b402e87850f1e000429e919102cd0386061800481031e1404040dfa5922582061c785026902e6a49800081170004408881b015a017405b808b0b760adc28b830d05a1021e0568729147e12cc40280d5010e1e147ba868e80eb01d43bf800480eb005403a8cf0815300040b391590b5e47a203ac0b900ea025400a80a91946033a05cc015115602e400a800500fa1e1c00087f5051e001418580150186000440d878f0a7a059481487f50332139ca258658819b41b435492ac8187280c98e8f97007a064488288e281730054455800100ea025408483331832000400a800500de1a343fa87228153266c35489a480eb005403a813500ea02a400080150f1e14f418a9159019a312479840a9802a33c400a8075026a00540028063115501ce39484d880c70004394806f09b100560028015005601cc03a86190002001400a95671f0d0056039801500ea) (ReplayFast.packedGroup 6 0xe0018357000622ac0138003000e00c40148fbf007216640ec403180063efc00080b5000600a401380a11f223ebc14d80950095001e0018029000e00c448e400b80160002003c003000a001c7df8785006d00e60a086cd0536025201bc1d90a863f2a005c129001500c60018e728057000401485930b2e410401b40278052000c7398a55025a3efa006c09712a1001e00080b50ae64d2428c85bb0b6e103402e90f5037e02f42634003800e051403a8003000e018c0a24003800e0914014802b049a000c57d84630f0e0f7a003c007001a00a446680af008e1e3c000905f01010036003802b000213a42ba803908de101c01f905f14de00340794007800e000c015802900d600041878ebf06661d942cb811c800f02bc001c02b0052000c013802900b2001c0188785009200de4dc89ef006e262a024c1670f1e0f1c4da852b1301001e50585db000d00c634982d927c5000e000802b0052399c22480e7057e38c43c3878914de34d42a38049039e0dcc2f184811c9a09840298002805700ac0a2803100ea018e01f80fe806301d4000824d0052399c149803101ae3172018c78701fd00ae015803100c6000482f8029008e030c466400b801601a423e86ce80c70004018802b20be0c3c01c803f0aea13a49b5920108de0174502837500c6038c032905d0222026400080390aea13a42378407007e417c537800d161234d2031c5f10b0d0036000803f20be29bc00682e280630004015813f015d00ae014802b0062018c035d24f00a1018e014801101520146023878e806302bc015c029006200ac013ca1f004e2682015c00100620c3c01c92010052399c177800500b200ac0278193208a08d407a923e809f013c24d402b800200140948051000a04a4015832f04da0cac58d83bf05aa05d436084850d7e03ec1e94059800200a473389b313be29bc4c2878524e60dda028c23123aa3c6437485aa806300040148e670f0e534c537804f0062217c561403185de00c424d404fa0da1a4c1ed4031800a04a4015832b06fa0eac027848321e60b52015c001000a3c64272800502521ba423e876905aa1c442eb8c6c805300040028351061a00aca5188f91cea0adc02c80a70052236c3348afd073a04c46ab818d0f6e0fc2014c001000a0d440158e7500620144440802880a30004018800506a200ac73a832300a200a601481f080630004015800506a20c34a5182b711f2029c20986f90ce100ae01580311ab90146000830d06a20e5c1f987b709ad00c6000802b019633c2015c02b115600040158e73005100ae00080cb01ca00040028351061a280c90f80cb04120334466802b093600d480280728057000400283510196487c1868a03119a033402f814080130004147835115fa0e743f591a8800b0014004802b00621e0c7f94031800a00ac028803101a20012018c005005600c4028c0090f062952018c02b000a00c40238005005600c402b8005005600c406b800911b6018403c807a805700140158051064a0022028c001005600c401480090efe010201ec05100c6288a015c001292600243bf803100560012018c783001300240028031007a1e1c52a4009800a00c401e8a5500d60024031807680d70014018803d14aa00243c3806a80ef270417c895c80d745f417c88be807b00040028031007a3fcc6a28005006200f47f980090f0e45f417d94e6807b000400282db1f560014018803d0012015e0d591a30d4a212a01ec7870002559c01e4031800a00c403580571b3901ae00080310012001402b802900d61abc4a682e9130501ae4c982e912b901962d885f308ea05b202bc78700ae00c4004806300ae00240288a2280c7014480a4057806200246ae4031801200c402b806300ca463c05c825680cb000400480cb017233c2031c00100ae00c40318009000a185c016913121d5018e05c800919e20004031816700ae0024014825680c71e1401840578f0e00c600480050062015c05c94df05d6539a02bc0011a8a00f60048a3a8063000400480cb28850026000800505b603240188a551f56001401880c9001200f452a8ff3007e011e1ee80ce807f00049b580c1192e036201ec005019200c401380090f0a034a018c0010192002400282db01d200c46ce8029007a23bc0cc803f015a51840238733216a015c27386f9087619c4915841302ee029c990405780020664750805d03da02c499040478fea011c27386f90ed1011e3ed8000807f000406480050062367401488aa807b000401880c9000a3674014803f01f2002416d80e9008e00f42bb8057115602b4a30870700ba19c45d68413014e20ec08a839f072900f600282db1156023c0454031800203a40648009000a0b6c14780630fea0194078806b007a083c3b88773216a00c403784a9032215ec36e406b81720e8406e808880cb00043fa828f019623bc54a8a031036139c6a1944b216a05e49154063801202e400282db01b603a4064806b01aa018c8a880850afa01dc03285a10936329c366807280ef000405c81b500ee1c4445e80710b6e2c0a038c071000101de000806f094201c2031c00900d60324074806300ee02e406a80cd093501de000828f00e62e7464b881b273d018e06480e9001202e403580d500c601da06ac24507ce038203bc0950002037460c406b8002002405c80e90192))) (q (q (ReplayFast.packedGroup 6 0x22c7908674802b01240008005002a017400fc0bb00610056002804900a62aa2009c007001202cc007800501a20124006800109d2004402e80bb04da0cac0098fc1140a1d3c2154013801a0024000823722325532008c00500aa014c026400f80020024062954d001b00040048007000a01e40208103001a003c048911900ca1e3a007c00500a2000400780110e0e007c67589cb017a00c2008c19703050036003800900ca00040194009800e0024a218a5f0205002600480070002001401e8cf900820c9c2834009800e00040028079020601041939033008a36742834007801200543c78007004a1a4c0144009919a3efc51d8005001a1114004400d9f7e28ec147800500a2004c466800d00221fd468080cf0e220df422d85468023004c003804f14dd00360038fbf147600040028011018a00840434007801a23347df8a3b00020014003878300d21fa4274856f164632f404092811dfa195c1d892e30655001e006800100b6001caa68001112e1a4c484400780b6003400a88cd1f7e28ec0028039012a001c77740158002005202dc00d119a3efc51d80050aca1e2403484e9014210842c4801900b6022c0368005044a0154069923e80d30004aa6818b087d00364668fbf147600040028097018200fc03880cb00f6139403685890842059c006808680cf01441fb9287051a06a402e806b1b1d015e00080651fe633e4011800501ae014c78f80bb0146015c535869905f624fa02bc0d700a61c1c068805680cb000400280790042367202bc0af01b22e84245403d809201dc33c870700d6022a010c00500a200047ae80b480231fd40088051007e008201bc78708c500c6136807f0b1500b63c3836280570174916806b0b11000e0028051000201c4147806f01ee032444987f500060caa014c001012500960009358804301cc14781b1032e325c2754011873208bc05b400d800a00fc03d80ad00a200041cb902500ce223c0ff83f307e22acc32580188017025c06540079f22020a001cab300e90006000800304fa0b74358800b01d9000e01480010006001c0068021001a0042010c00b08cd004600380030049001e0038001005a01a46ae400d8f0e00040068a3a80071e140018001001b002c08140038f0a000a003c011000e00840464007800e00840a04007800e00ac3c280010052236c36c801108061ac4005800c80430044003802b0f0a008400080290d9a01dc233402b800e1e140088021004b00a4000805700490046000801100d200440008d5c802300840148037013a00440b3802a80431e1c003c02900020084003803d0062119a01ec0010f060194059803c80cb000401486d9000e00849a7935b269a0f148be40078042059c0148065123a02e4003406580ca000c0008069aae207c2032c0a70092001a010c0030f120004014803100422a740cf90610aa609fa018c00b00050086001806901aa378c2dd859302821b3404f40039476000600280310016000c030802900421fa43bf80410aea13a400094ad0e0e02040328195016219640a48ea88043000c3c180290062002c52a80211ddd000652c800081b3328400040d7a8c6000206ac4cd0001034e0f9800081a32d5c00040cf9f2e0002066c7590001032e3cb800081931a3400040c394ba0002060c911000102e656e8000816f355c00040b59e4e0002058cf51000102be4488000815b2d4400040ab95fa0002054d2a3000101b60368000814f4e6400040a1a322000204fd19d000101be0378000812f3a7400040238046000204ad3270001023e6928000811743d400040819e32000203ecf17000101ee6cf800080f332ac000407796c6000203acb4f000101ce57b800080d702dc0004069816a0002032c0b10001018e158800080bb0aec0004059856e000202ac3590001014e1ad800080a30d44000404b837e0002024c1c90001011e0dd8000807f0c2c00040398602000201bc30f000100c6001877f1f7e000c018877f00f22332018c0030f0600a401880d7006e10e43c7403780620514349878504c900c6001806111b60254046802102ce000c0148783123a00ae00080291cce0142010c7810005001e00080290041000e01480050006002c003809f005600c401c80aa8063001c001800b07d500ae0038003001603b401881ae800f000c005800701be001c0028003001600a4020802b0f0e00e452a80c28057000400180050016001c056802901d61b3437c80372946295c16d807d0056050201cc0010f0e52a405a88111e32148a01bc0010dca1c1c1ad812501623d447544027952226ca005d5670001001e000800300520014ab380310aea13a401b91f1000200140148003006215d42748037000e55c4ab3800b004d00de0009567015a4f04a568f1900ba02c47a88121006e1ca493e4037800252b478c80ad006e49f2013c02914aa067c02a854113e5002e3c280010006559c00280070052009c0059571033e418401884e907160d7c3888037246e22343508a2109ee32a436b8348806f0004372928d07664b6a013d061070a04e4914400b800a000c01880ad004e281400540318002001401480032ace001c52a8eef0002000cab395710062348c4a740318002001401480032ace001c52a80012ace31746fd4027800252b4a548f1900ba04940588f5124f9001e00094ad14ad) (ReplayFast.packedGroup 5 0x240088d9d000e3e1c00480130002001c8c780111c19004e00488ab1aba000401d8007000a004c00883190f0a00542b784e901fa46d420b808100fa0164035806d0096162200ac0090002004c67c8eee802700244558d5d0002001c01787871b3a04b2004c009001b1dfc0034009800e00040028009234e002e03c80b32a990026004800b0002001c8c7878704ad002e004800b000e00043c2802c801733c4003800500a2025c060803f015a01c403d800b0b1201b4191843302e24124239820b10150026002800900f2001c00080b3234e5532004c0130002001c006918f0011004e0008007001a463c3c380130f1e005400090eb05d6066a009c005000e1e1c006820900a200048c780890026166424d859909e6001c0008005063600d43c780850bb6189418e83430c5a006c6534013800a01440038089001a017c0a08001000e00143c38209231e1684042878e801b004c0064015800224e4354892e801b001c3c2800c8027000c0038001000a1e1c7f9878f0a7a004c27491b5002a005c2e28f910032017403681df2459005e00a8007000a033402381df00550056001800700020014040805500a6105c30085c1003214741d780c700c6077c3af8210802705bc00340118f0e001a006c00122b2000c00380098f0e5532001c003000f001c13286990d4209f400f80ec800f003400080130f06001c00480112a99001e006810300c20104002800700020144055839d0f021fac05b801501760174058808f0352335414393d11a02358200ac001000a0c9c55980668027003446d8007000a01e4009802114a2005400b4021a886297c0034013801a236c0098007000a01e4000803d0086005a00fc00d000e001403c80010f063fcc01e80a4802700140068783000e00f40008079008646b2006c00700020014006829504ca1a64350827d01da01e401e82c1001f30a4149400d800e0024006800f0206294400a8013002f00041a1954d0132008a009c009001e005400381032886003400080050026005c2d8808101ae553200bc0050092000400b8081003e022a00bc41901850056003800100521a6400b4013800e002400080c500ae1e3a007c00d001200040078cf90f1e00460cf80010052156408c400f801a0024000800f205255340598006801f004c00380490022017433a8099080e003c00a84f30a1100560038005015e0034068800913d62454013845a801f001c002804900220174057800f001a00047f980130012164c2cc893118be276c2b4801519821094164814a802b001c02480110cea103c20c805d01520eea009c0070092002400080050166003c00980150b62)) (q (ReplayFast.packedGroup 2 0xc13e82dd0d62469c00580ec800700340008009052a000c16082fb000e3e1c00482450006001c01b80ef00220024001800706ae0514354823d0582000414a80bf001d0046001800900020a5416082fb0135000e00180070012001403c8001003a3e1a001c007001200041ab87870006463c25640098002) (ReplayFast.packedGroup 0 0x1400080070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h58 h60 h64 h122 h123 h173
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u60 Z3052 60)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u181 := (R Z3808 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z979,Z4134,Z979,Z979⟩,(R u65 Z1673 65),Z2418⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3920,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1193,Z1890,(R u52 Z2601 52)⟩,⟨⟨Z565,Z3994,Z565,Z565⟩,Z1403,Z2130,Z2796⟩,⟨⟨Z760,Z4064,Z760,Z760⟩,Z1537,Z2304,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3415,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1032,Z4153,Z1032,Z1032⟩,Z1742,Z2439⟩,⟨⟨Z440,Z3944,Z440,Z440⟩,Z1272,(R u70 Z1946 70),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z612,Z4013,Z612,Z612⟩,Z1456,Z2171,Z2821⟩,⟨⟨Z791,Z4081,Z791,Z791⟩,Z1566,Z2341,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3613,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1086 70),Z1794,Z2473⟩,⟨⟨Z481,Z3960,Z481,Z481⟩,Z1328,(R u71 Z1994 71),Z2742⟩,⟨⟨(R u6 Z651 6),Z4030,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1491,Z2225,Z2846⟩,⟨⟨Z878,Z4098,Z878,Z878⟩,Z1586,Z2366,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3866,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1130 7),Z1838,Z2511⟩,⟨⟨Z524,Z3978,Z524,Z524⟩,(R u60 Z1379 60),Z2045,Z2771⟩,⟨⟨(R u7 Z703 7),Z4047,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2245,Z2895⟩,⟨⟨Z929,Z4116,Z929,Z929⟩,Z1622,Z2392,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,Z4139,Z988,Z988⟩,Z1716,Z2422⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3925,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1200,(R Z1901 u69 69),(R u123 Z2638 123)⟩,⟨⟨Z572,Z3999,Z572,Z572⟩,Z1409,(R (R Z2142 u58 58) u170 170),Z2802⟩,⟨⟨Z768,Z4068,Z768,Z768⟩,Z1544,(R Z2324 u105 105),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3427,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1039,Z4158,Z1039,Z1039⟩,Z1754,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z451,Z3948,Z451,Z451⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1951 70),(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨Z619,Z4017,Z619,Z619⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2194 u59 59) u171 171),Z2833⟩,⟨⟨(R u65 Z824 65),Z4085,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1571,Z2346,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3690,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1095 70),Z1799,Z2478⟩,⟨⟨Z496,Z3964,Z496,Z496⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2002 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4034,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1497,(R u60 Z2229 60),Z2855⟩,⟨⟨Z886,Z4103,Z886,Z886⟩,Z1599,Z2371,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3905,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1146 71),(R Z1848 u116 116),(R u52 Z2553 52)⟩,⟨⟨Z533,Z3982,Z533,Z533⟩,(R u60 Z1384 60),Z2054,Z2782⟩,⟨⟨(R u71 Z717 71),Z4051,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1522,Z2254,(R Z2906 u116 116)⟩,⟨⟨Z937,Z4121,Z937,Z937⟩,Z1627,Z2398,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z999 u116 116),Z4143,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1724,Z2429⟩,⟨⟨(R u65 Z396 65),Z3929,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1210,(R u6 Z1921 6),(R u52 Z2648 52)⟩,⟨⟨Z577,Z4003,Z577,Z577⟩,Z1418,Z2161,Z2806⟩,⟨⟨Z775,Z4072,Z775,Z775⟩,Z1552,(R (R Z2328 u105 105) u125 125),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3475,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1048,Z4164,Z1048,Z1048⟩,Z1774,Z2464⟩,⟨⟨Z459,Z3952,Z459,Z459⟩,Z1307,(R u7 Z1967 7),(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨(R Z628 u69 69),Z4021,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1480 u89 89) u125 125),(R u123 Z2202 123),Z2837⟩,⟨⟨Z847,Z4090,Z847,Z847⟩,Z1576,Z2357,Z3198⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3746,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1102 70),(R Z1821 u164 164),Z2483⟩,⟨⟨Z506,Z3968,Z506,Z506⟩,(R u123 Z1357 123),Z2011,Z2755⟩,⟨⟨(R u70 Z676 70),Z4038,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,Z2234,Z2859⟩,⟨⟨Z896,Z4107,Z896,Z896⟩,(R (R Z1613 u64 64) u160 160),Z2379,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3909,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),Z1852,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R Z552 u140 140),Z3986,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u60 Z1388 60),(R u57 Z2067 57),Z2786⟩,⟨⟨(R u71 Z726 71),Z4055,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1528,Z2262,(R Z2910 u116 116)⟩,⟨⟨Z948,Z4125,Z948,Z948⟩,Z1634,Z2409,Z3305⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3385,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1003 u116 116),Z4148,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1731,Z2433⟩,⟨⟨Z421,Z3937,Z421,Z421⟩,(R u57 Z1223 57),(R u70 Z1938 70),(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨Z596,Z4007,Z596,Z596⟩,(R Z1426 u124 124),(R (R Z2167 u105 105) u122 122),Z2814⟩,⟨⟨Z784,Z4077,Z784,Z784⟩,Z1562,Z2335,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z187,Z3545,Z187,Z187⟩,(R Z1055 u69 69),Z1780,Z2469⟩,⟨⟨Z468,Z3956,Z468,Z468⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1978 7),(R Z2721 u181 181)⟩,⟨⟨(R u6 Z644 6),Z4025,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,(R u123 Z2216 123),Z2841⟩,⟨⟨Z872,Z4094,Z872,Z872⟩,Z1582,Z2361,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3817,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),Z1830,Z2487⟩,⟨⟨Z513,Z3972,Z513,Z513⟩,(R Z1369 u89 89),Z2039,Z2764⟩,⟨⟨Z686,Z4042,Z686,Z686⟩,Z1512,(R u60 Z2239 60),Z2888⟩,⟨⟨Z921,Z4112,Z921,Z921⟩,Z1618,Z2383,(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3916,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1163,Z1883,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z559,Z3990,Z559,Z559⟩,(R u60 Z1393 60),(R u57 Z2081 57),Z2791⟩,⟨⟨(R u71 Z732 71),Z4059,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1532,(R Z2272 u124 124),(R u57 Z2925 57)⟩,⟨⟨Z952,Z4130,Z952,Z952⟩,Z1638,Z2413,(R Z3312 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3318,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z980,Z4135,Z980,Z980⟩,(R u65 Z1679 65),Z2419⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3922,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1194,Z1892,(R u52 Z2604 52)⟩,⟨⟨Z566,Z3995,Z566,Z566⟩,Z1404,(R (R Z2138 u58 58) u170 170),Z2797⟩,⟨⟨Z761,Z4065,Z761,Z761⟩,Z1538,Z2306,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3417,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1034,Z4154,Z1034,Z1034⟩,Z1744,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z443,Z3945,Z443,Z443⟩,Z1277,(R u70 Z1947 70),(R u52 Z2657 52)⟩,⟨⟨Z613,Z4014,Z613,Z613⟩,Z1457,Z2177,Z2823⟩,⟨⟨(R u1 Z795 1),Z4082,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1567,Z2342,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3633,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1089 70),Z1795,Z2475⟩,⟨⟨Z484,Z3961,Z484,Z484⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1997 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4031,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1492,(R u60 Z2226 60),Z2847⟩,⟨⟨Z880,Z4100,Z880,Z880⟩,Z1587,Z2367,Z3211⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3868,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1139 71),Z1840,Z2541⟩,⟨⟨Z525,Z3979,Z525,Z525⟩,Z1380,Z2048,Z2776⟩,⟨⟨(R u7 Z704 7),Z4048,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1518,Z2250,Z2899⟩,⟨⟨Z931,Z4117,Z931,Z931⟩,Z1623,Z2394,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z4140,Z989,Z989⟩,Z1720,Z2424⟩,⟨⟨(R u1 Z370 1),Z3926,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1202,(R Z1902 u69 69),Z2639⟩,⟨⟨Z574,Z4000,Z574,Z574⟩,Z1412,Z2154,Z2803⟩,⟨⟨Z769,Z4069,Z769,Z769⟩,Z1547,(R (R Z2325 u105 105) u125 125),(R (R u123 Z3050 123) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3428,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,Z4160,Z1041,Z1041⟩,Z1763,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z453,Z3949,Z453,Z453⟩,(R (R Z1293 u58 58) u154 154),Z1952,(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z622,Z4018,Z622,Z622⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2195 u59 59) u171 171),Z2834⟩,⟨⟨(R u65 Z830 65),Z4086,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1572,Z2348,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3696,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1097 70),(R u52 Z1802 52),Z2480⟩,⟨⟨Z501,Z3965,Z501,Z501⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2003 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4035,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,Z2230,Z2856⟩,⟨⟨Z889,Z4104,Z889,Z889⟩,(R (R Z1609 u64 64) u160 160),Z2372,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3906,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1148 71),(R Z1849 u116 116),(R u52 Z2554 52)⟩,⟨⟨Z534,Z3983,Z534,Z534⟩,(R u60 Z1385 60),Z2059,Z2783⟩,⟨⟨(R u71 Z720 71),Z4052,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1523,Z2256,(R Z2907 u116 116)⟩,⟨⟨Z939,Z4122,Z939,Z939⟩,Z1628,Z2399,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1000 u116 116),Z4145,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1725,Z2430⟩,⟨⟨(R u65 Z399 65),Z3930,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1212,(R u6 Z1923 6),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z578,Z4004,Z578,Z578⟩,(R Z1423 u124 124),(R (R Z2164 u105 105) u122 122),Z2807⟩,⟨⟨Z777,Z4073,Z777,Z777⟩,Z1553,Z2329,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3488,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1051 u69 69),Z4167,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1775,Z2466⟩,⟨⟨Z460,Z3953,Z460,Z460⟩,Z1312,(R u7 Z1968 7),(R u52 Z2666 52)⟩,⟨⟨(R Z630 u69 69),Z4022,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1481,(R u123 Z2206 123),Z2838⟩,⟨⟨Z856,Z4091,Z856,Z856⟩,Z1578,Z2358,Z3199⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3756,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1103 70),Z1826,Z2484⟩,⟨⟨Z507,Z3969,Z507,Z507⟩,(R u123 Z1358 123),Z2028,Z2758⟩,⟨⟨(R u70 Z677 70),Z4039,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,(R u60 Z2235 60),(R u52 Z2860 52)⟩,⟨⟨Z898,Z4108,Z898,Z898⟩,Z1614,Z2380,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3910,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),Z1879,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z554,Z3987,Z554,Z554⟩,Z1389,(R u57 Z2070 57),Z2787⟩,⟨⟨(R u71 Z727 71),Z4056,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1529,Z2264,(R Z2911 u116 116)⟩,⟨⟨Z949,Z4126,Z949,Z949⟩,Z1635,Z2410,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3386,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1004,Z4149,Z1004,Z1004⟩,Z1733,Z2434⟩,⟨⟨Z431,Z3938,Z431,Z431⟩,(R u57 Z1226 57),(R u70 Z1940 70),(R u52 Z2653 52)⟩,⟨⟨Z607,Z4008,Z607,Z607⟩,Z1428,(R (R Z2168 u105 105) u122 122),Z2815⟩,⟨⟨Z786,Z4078,Z786,Z786⟩,Z1563,Z2337,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z188,Z3602,Z188,Z188⟩,Z1057,Z1783,Z2470⟩,⟨⟨Z469,Z3957,Z469,Z469⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1988 71),Z2729⟩,⟨⟨(R u6 Z647 6),Z4026,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,(R Z2218 u105 105),Z2843⟩,⟨⟨Z873,Z4095,Z873,Z873⟩,Z1583,Z2362,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3823,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),Z1832,(R u57 Z2490 57)⟩,⟨⟨Z516,Z3975,Z516,Z516⟩,Z1375,Z2040,Z2767⟩,⟨⟨(R u7 Z691 7),Z4043,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,(R u60 Z2240 60),Z2889⟩,⟨⟨Z925,Z4113,Z925,Z925⟩,Z1619,Z2385,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3917,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1181,Z1884,Z2594⟩,⟨⟨Z560,Z3991,Z560,Z560⟩,(R u60 Z1394 60),(R u57 Z2083 57),Z2792⟩,⟨⟨Z735,Z4061,Z735,Z735⟩,Z1533,(R Z2273 u124 124),(R u57 Z2928 57)⟩,⟨⟨(R u52 Z961 52),Z4131,(R u52 Z961 52),(R u52 Z961 52)⟩,Z1639,Z2414,(R Z3313 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3320,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z982,Z4136,Z982,Z982⟩,(R (R Z1687 u105 105) u113 113),Z2420⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3923,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1196,Z1895,Z2607⟩,⟨⟨Z568,Z3996,Z568,Z568⟩,Z1406,(R (R Z2140 u58 58) u170 170),Z2800⟩,⟨⟨Z763,Z4066,Z763,Z763⟩,Z1541,Z2311,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3424,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1035,Z4156,Z1035,Z1035⟩,Z1745,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z448,Z3946,Z448,Z448⟩,Z1281,(R u70 Z1949 70),(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z616,Z4015,Z616,Z616⟩,Z1462,(R (R Z2191 u59 59) u171 171),Z2824⟩,⟨⟨(R u1 Z806 1),Z4083,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1569,Z2343,Z3158⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3641,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1091 70),Z1797,Z2476⟩,⟨⟨Z493,Z3962,Z493,Z493⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1999 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4032,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1493,Z2227,Z2849⟩,⟨⟨Z882,Z4101,Z882,Z882⟩,Z1588,Z2368,Z3231⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3902,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1142 71),(R Z1846 u116 116),(R u52 Z2542 52)⟩,⟨⟨Z526,Z3980,Z526,Z526⟩,Z1381,Z2049,Z2780⟩,⟨⟨(R u7 Z706 7),Z4049,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1519,Z2251,Z2900⟩,⟨⟨Z933,Z4118,Z933,Z933⟩,Z1624,Z2395,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,Z4141,Z991,Z991⟩,Z1721,Z2425⟩,⟨⟨(R u1 Z377 1),Z3927,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1204,(R Z1904 u69 69),(R u123 Z2640 123)⟩,⟨⟨Z575,Z4001,Z575,Z575⟩,Z1413,Z2156,Z2804⟩,⟨⟨Z771,Z4070,Z771,Z771⟩,Z1549,(R Z2326 u125 125),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3469,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1043,Z4161,Z1043,Z1043⟩,Z1769,Z2462⟩,⟨⟨Z454,Z3950,Z454,Z454⟩,(R (R Z1295 u58 58) u154 154),Z1958,(R u52 Z2663 52)⟩,⟨⟨Z625,Z4019,Z625,Z625⟩,(R Z1478 u125 125),(R (R Z2196 u59 59) u171 171),Z2835⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4088,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1573,Z2351,(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3725,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1099 70),(R u52 Z1805 52),Z2481⟩,⟨⟨Z503,Z3966,Z503,Z503⟩,(R u123 Z1355 123),(R u71 Z2004 71),Z2753⟩,⟨⟨(R u70 Z673 70),Z4036,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,(R u60 Z2231 60),Z2857⟩,⟨⟨Z892,Z4105,Z892,Z892⟩,(R (R Z1610 u64 64) u160 160),Z2374,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3907,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),(R Z1850 u116 116),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z540,Z3984,Z540,Z540⟩,Z1386,Z2060,Z2784⟩,⟨⟨(R u71 Z721 71),Z4053,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1525,Z2258,(R Z2908 u116 116)⟩,⟨⟨Z945,Z4123,Z945,Z945⟩,Z1629,Z2401,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1001 u116 116),Z4146,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1727,Z2431⟩,⟨⟨(R u65 Z405 65),Z3932,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1213,(R u6 Z1925 6),(R u52 Z2650 52)⟩,⟨⟨Z579,Z4005,Z579,Z579⟩,(R Z1424 u124 124),(R Z2165 u105 105),Z2808⟩,⟨⟨Z778,Z4075,Z778,Z778⟩,Z1555,Z2330,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3489,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1053 u69 69),Z1777,Z2467⟩,⟨⟨Z463,Z3954,Z463,Z463⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1976 7),(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨(R Z631 u69 69),Z4023,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1482,(R u123 Z2213 123),Z2839⟩,⟨⟨Z860,Z4092,Z860,Z860⟩,Z1579,Z2359,Z3200⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3757,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1105,Z1827,Z2485⟩,⟨⟨Z510,Z3970,Z510,Z510⟩,Z1365,Z2034,Z2761⟩,⟨⟨(R u70 Z679 70),Z4040,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,Z2236,(R u52 Z2866 52)⟩,⟨⟨Z907,Z4109,Z907,Z907⟩,Z1615,Z2381,Z3246⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3912,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),Z1880,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z555,Z3988,Z555,Z555⟩,(R u60 Z1390 60),(R u57 Z2076 57),Z2788⟩,⟨⟨(R u71 Z729 71),Z4057,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1530,Z2267,(R u57 Z2923 57)⟩,⟨⟨Z950,Z4127,Z950,Z950⟩,Z1636,Z2411,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3388,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1013,Z4151,Z1013,Z1013⟩,Z1736,Z2435⟩,⟨⟨Z434,Z3942,Z434,Z434⟩,(R u57 Z1229 57),(R u70 Z1941 70),(R u52 Z2654 52)⟩,⟨⟨Z609,Z4011,Z609,Z609⟩,(R Z1450 u157 157),(R Z2169 u122 122),Z2817⟩,⟨⟨Z787,Z4079,Z787,Z787⟩,Z1564,Z2339,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z189,Z3610,Z189,Z189⟩,(R u6 Z1069 6),Z1784,Z2471⟩,⟨⟨Z472,Z3958,Z472,Z472⟩,(R Z1321 u122 122),(R u71 Z1991 71),Z2730⟩,⟨⟨(R u6 Z648 6),Z4027,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1488,Z2223,Z2844⟩,⟨⟨Z875,Z4096,Z875,Z875⟩,Z1584,Z2363,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3824,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1127 7),Z1834,(R u57 Z2493 57)⟩,⟨⟨Z521,Z3976,Z521,Z521⟩,Z1376,Z2042,Z2768⟩,⟨⟨(R u7 Z694 7),Z4044,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1514,(R u60 Z2242 60),Z2893⟩,⟨⟨Z926,Z4114,Z926,Z926⟩,Z1620,Z2388,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3918,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1186,Z1886,(R u52 Z2595 52)⟩,⟨⟨Z562,Z3992,Z562,Z562⟩,(R u60 Z1395 60),Z2117,Z2793⟩,⟨⟨Z739,Z4062,Z739,Z739⟩,Z1534,(R Z2274 u124 124),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u52 Z967 52),Z4132,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u1 Z1644 1),Z2415,(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,Z4138,Z983,Z983⟩,Z1693,Z2421⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3924,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1198,(R Z1900 u69 69),(R u123 Z2637 123)⟩,⟨⟨Z569,Z3998,Z569,Z569⟩,Z1407,(R (R Z2141 u58 58) u170 170),Z2801⟩,⟨⟨Z766,Z4067,Z766,Z766⟩,Z1543,(R (R Z2323 u105 105) u125 125),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3425,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1037,Z4157,Z1037,Z1037⟩,Z1746,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z450,Z3947,Z450,Z450⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1950 70),(R u52 Z2660 52)⟩,⟨⟨Z618,Z4016,Z618,Z618⟩,Z1468,(R (R Z2193 u59 59) u171 171),Z2829⟩,⟨⟨(R u65 Z821 65),Z4084,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1570,Z2345,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3651,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1093 70),Z1798,Z2477⟩,⟨⟨Z495,Z3963,Z495,Z495⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z2000 71),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z667 70),Z4033,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1494,Z2228,Z2850⟩,⟨⟨Z884,Z4102,Z884,Z884⟩,Z1593,Z2369,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3904,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1144 71),Z1847,(R u52 Z2545 52)⟩,⟨⟨Z527,Z3981,Z527,Z527⟩,(R u60 Z1382 60),Z2051,Z2781⟩,⟨⟨(R u71 Z714 71),Z4050,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1520,Z2253,Z2901⟩,⟨⟨Z935,Z4119,Z935,Z935⟩,Z1626,Z2396,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,Z4142,Z998,Z998⟩,Z1722,Z2427⟩,⟨⟨(R u1 Z383 1),Z3928,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1207,(R u6 Z1918 6),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z576,Z4002,Z576,Z576⟩,Z1415,Z2158,Z2805⟩,⟨⟨Z772,Z4071,Z772,Z772⟩,Z1550,(R (R Z2327 u105 105) u125 125),(R (R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3472,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1045,Z4163,Z1045,Z1045⟩,Z1773,Z2463⟩,⟨⟨Z457,Z3951,Z457,Z457⟩,Z1306,(R u7 Z1965 7),(R u60 (R u52 Z2664 52) 60)⟩,⟨⟨(R Z627 u69 69),Z4020,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1479 u89 89) u125 125),Z2201,Z2836⟩,⟨⟨Z845,Z4089,Z845,Z845⟩,Z1575,Z2356,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3729,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1100 70),(R u52 Z1809 52),Z2482⟩,⟨⟨Z504,Z3967,Z504,Z504⟩,Z1356,Z2005,Z2754⟩,⟨⟨(R u70 Z674 70),Z4037,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1502,(R u60 Z2233 60),Z2858⟩,⟨⟨Z894,Z4106,Z894,Z894⟩,(R (R Z1612 u64 64) u160 160),Z2377,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3908,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1152 71),(R Z1851 u116 116),Z2586⟩,⟨⟨(R Z551 u140 140),Z3985,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1387,Z2061,Z2785⟩,⟨⟨(R u71 Z723 71),Z4054,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1526,Z2260,Z2909⟩,⟨⟨Z947,Z4124,Z947,Z947⟩,Z1631,Z2404,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1002 u116 116),Z4147,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1730,Z2432⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3936,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1220 57),(R u70 Z1935 70),(R u52 Z2651 52)⟩,⟨⟨Z580,Z4006,Z580,Z580⟩,(R Z1425 u124 124),(R (R Z2166 u105 105) u122 122),Z2811⟩,⟨⟨Z781,Z4076,Z781,Z781⟩,Z1561,Z2332,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3498,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1054 u69 69),Z1778,Z2468⟩,⟨⟨Z466,Z3955,Z466,Z466⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1977 7),Z2700⟩,⟨⟨Z633,Z4024,Z633,Z633⟩,Z1485,Z2214,Z2840⟩,⟨⟨Z868,Z4093,Z868,Z868⟩,Z1581,Z2360,Z3204⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3773,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,Z1829,Z2486⟩,⟨⟨Z512,Z3971,Z512,Z512⟩,(R u123 Z1368 123),Z2038,Z2762⟩,⟨⟨Z682,Z4041,Z682,Z682⟩,Z1511,(R u60 Z2237 60),Z2887⟩,⟨⟨Z913,Z4111,Z913,Z913⟩,Z1616,Z2382,Z3247⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3914,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,Z1881,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z557,Z3989,Z557,Z557⟩,(R u60 Z1391 60),(R u57 Z2078 57),Z2790⟩,⟨⟨(R u71 Z730 71),Z4058,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1531,(R Z2270 u124 124),(R u57 Z2924 57)⟩,⟨⟨Z951,Z4128,Z951,Z951⟩,Z1637,Z2412,(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3390,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1031,Z4152,Z1031,Z1031⟩,Z1741,Z2436⟩,⟨⟨Z437,Z3943,Z437,Z437⟩,Z1269,(R u70 Z1944 70),(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨Z610,Z4012,Z610,Z610⟩,(R Z1451 u157 157),Z2170,Z2820⟩,⟨⟨Z789,Z4080,Z789,Z789⟩,Z1565,Z2340,(R u57 Z3122 57)⟩⟩,⟨⟨⟨Z190,Z3611,Z190,Z190⟩,(R u6 Z1077 6),Z1786,Z2472⟩,⟨⟨Z474,Z3959,Z474,Z474⟩,Z1322,(R u71 Z1993 71),Z2736⟩,⟨⟨(R u6 Z650 6),Z4028,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1490,Z2224,Z2845⟩,⟨⟨Z876,Z4097,Z876,Z876⟩,Z1585,Z2365,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3854,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1129 7),Z1836,(R u57 Z2499 57)⟩,⟨⟨Z522,Z3977,Z522,Z522⟩,Z1378,Z2043,Z2770⟩,⟨⟨(R u7 Z695 7),Z4046,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1516,(R u60 Z2243 60),Z2894⟩,⟨⟨Z928,Z4115,Z928,Z928⟩,Z1621,Z2390,Z3257⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3919,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1191,Z1889,(R u52 Z2600 52)⟩,⟨⟨Z564,Z3993,Z564,Z564⟩,Z1402,Z2121,Z2794⟩,⟨⟨Z758,Z4063,Z758,Z758⟩,Z1535,Z2276,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z978,Z4133,Z978,Z978⟩,(R u65 Z1670 65),Z2416,(R Z3316 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
