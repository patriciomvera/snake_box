import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7584178221) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 3391803) (lf 11476967587) (lf 11476967587)) (node (lf 1414164371881811994) (lf 136351656640566) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 62127843418185)) (node (node (lf 1302673) (lf 1040439) (lf 1302673) (lf 1302673)) (node (lf 101716705222821) (lf 3457387) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356244527) (lf 138554572243056) (lf 35738356244527) (lf 35738356244527)) (lf 1777753)) (node (node (lf 10671562903) (lf 70927023841377) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 15301640197) (lf 1450033) (lf 1450033)) (lf 5033730115) (lf 53332555767837)) (node (node (lf 4093878293) (lf 3178765) (lf 4093878293) (lf 4093878293)) (node (lf 101717107957911) (lf 15033573472) (lf 101717107957911) (lf 101717107957911)) (lf 972888033719779464) (lf 106390194929471084095471648))) (node (node (node (lf 1089541) (lf 1957999) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 3490115) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9224227824150620029082) (lf 119859653066816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8855446076609772716176)) (node (node (lf 1319057) (lf 16980599003) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 3473785) (lf 102815948431523) (lf 102815948431523)) (lf 106115691372703) (lf 16711950553)) (node (node (lf 84628054252200188107210760) (lf 70926620958785) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607917) (lf 11274616839) (lf 132504104607917) (lf 132504104607917)) (lf 55531042054213) (lf 123709890928845)) (node (node (lf 2214846487) (lf 3162391) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136309) (lf 102264782405656) (lf 66524279136309) (lf 66524279136309)) (lf 129206509461699) (lf 123709890896033))) (node (node (node (lf 1630343) (lf 140203907735727) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 3440975) (lf 1368103) (lf 1368103)) (node (lf 68723839311925) (lf 139651399532616) (lf 68723839311925) (lf 68723839311925)) (lf 1531272257522401300)) (node (node (lf 7748434236364146507923) (lf 139105067049149) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 401453) (lf 3473791) (lf 401453) (lf 401453)) (lf 9371806279240076607646) (lf 1794139)) (node (node (lf 1269787) (lf 141304224686305) (lf 1269787) (lf 1269787)) (node (lf 6863008549520194945170) (lf 15033171975) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8412670172895966150788) (lf 53332690034719)) (node (node (lf 12819095703) (lf 3277089) (lf 12819095703) (lf 12819095703)) (node (lf 66524279021593) (lf 109962437656616) (lf 66524279021593) (lf 66524279021593)) (lf 14027432139) (lf 15369535652))) (node (node (node (lf 1417361) (lf 111225898279995991730552880) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 3375457) (lf 1384489) (lf 1384489)) (node (lf 139100906021021) (lf 125359358771296) (lf 139100906021021) (lf 139100906021021)) (lf 990910679573102740)) (node (node (lf 99516339658901) (lf 141304358985919) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 12080021509) (lf 3154468903) (lf 3154468903)) (lf 141300197744817) (lf 9224371956933029675210)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447573) (lf 11275477032) (lf 103916265447573) (lf 103916265447573)) (lf 57729796874309) (lf 140202699612367)) (node (node (lf 123705863954585) (lf 3162411) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614280873) (lf 123157382692916) (lf 136901614280873) (lf 136901614280873)) (lf 100949364644900102929465414) (lf 62129453998121)))) (node (node (node (node (lf 548883) (lf 8389484621) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 3277117) (lf 12013887651) (lf 12013887651)) (node (lf 105016045559979) (lf 109963645616186) (lf 105016045559979) (lf 105016045559979)) (lf 101553901350691461298487312)) (node (node (lf 1433735) (lf 8658034745) (lf 1433735) (lf 1433735)) (node (lf 828755251310133384) (lf 3375473) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 35738356211743) (lf 139654889193596) (lf 35738356211743) (lf 35738356211743)) (lf 66526426865737)) (node (node (lf 12282159251) (lf 70927023808577) (lf 12282159251) (lf 12282159251)) (node (lf 35737416605737) (lf 16107044869) (lf 35737416605737) (lf 35737416605737)) (lf 13624713411) (lf 68725718556701)) (node (node (lf 10537361557) (lf 3293453) (lf 10537361557) (lf 10537361557)) (node (lf 105015642841239) (lf 15704662122) (lf 105015642841239) (lf 105015642841239)) (lf 58829174317131) (lf 123710025212113))) (node (node (node (lf 565253) (lf 69826572574799) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 3211591) (lf 99517413499043) (lf 99517413499043)) (node (lf 1548349) (lf 131954281152576) (lf 1548349) (lf 1548349)) (lf 14295916691)) (node (node (lf 1543675923) (lf 17114816699) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 3219847) (lf 129204361715875) (lf 129204361715875)) (lf 105015911309487) (lf 16711884953)) (node (node (lf 101715094462601) (lf 141304359002353) (lf 101715094462601) (lf 101715094462601)) (node (lf 8855301943827497320592) (lf 12214255623) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 117111478853827) (lf 139103322218653)) (node (node (lf 6375596059) (lf 3326231) (lf 6375596059) (lf 6375596059)) (node (lf 31339772715033) (lf 119856968712216) (lf 31339772715033) (lf 31339772715033)) (lf 1053955576194228418) (lf 8302034753247350751392))) (node (node (node (lf 79791760533807327459983364) (lf 140203773485263) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10846928735012479320070) (lf 3375445) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 68723570810909) (lf 128657088397396) (lf 68723570810909) (lf 68723570810909)) (lf 121510330785989)) (node (node (lf 46732801122323) (lf 1153060609606779068) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 57349) (lf 11879686315) (lf 11879686315)) (lf 70922862567457) (lf 1558297154291458122)) (node (node (lf 50031738724379) (lf 141303956250817) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387141674337476644) (lf 15704580202) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1468213065706651654) (lf 15101321435)) (node (node (lf 1318945) (lf 3178789) (lf 1318945) (lf 1318945)) (node (lf 101717107974297) (lf 125355600674856) (lf 101717107974297) (lf 101717107974297)) (lf 14832771277) (lf 1949862))) (node (node (node (lf 1679493) (lf 140753663541456) (lf 1679493) (lf 1679493)) (node (lf 57727649128485) (lf 3490145) (lf 57727649128485) (lf 57727649128485)) (node (lf 139101174472877) (lf 138553498501216) (lf 139101174472877) (lf 139101174472877)) (lf 14967054535)) (node (node (lf 6641530511650192507012) (lf 140204578824415) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 12482723845) (lf 7449468967) (lf 7449468967)) (lf 141300197728441) (lf 9224362949183415074970)) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163571364) (lf 12215001142) (lf 846777897163571364) (lf 846777897163571364)) (lf 99135754491495030974873608) (lf 9371954918371161129118)) (node (node (lf 123708011454621) (lf 3211569) (lf 123708011454621) (lf 123708011454621)) (node (lf 136901614182553) (lf 136351522422836) (lf 136901614182553) (lf 136901614182553)) (lf 16040730831) (lf 7449960491)))) (node (node (node (node (lf 1597573) (lf 7584129069) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 3408193) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399648923) (lf 125356808634426) (lf 103916399648923) (lf 103916399648923)) (lf 132506252353743)) (node (node (lf 1695919) (lf 141303956054201) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 3482023) (lf 58827831877675) (lf 58827831877675)) (lf 69823216705591) (lf 53332287234073)) (node (node (lf 18143619768341) (lf 70926889590897) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494649641645491191824) (lf 16912449541) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 945866985711370435) (lf 123709890977997)) (node (node (lf 12684894365) (lf 3244303) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552530070) (lf 16644186232) (lf 855785096552530070) (lf 855785096552530070)) (lf 12175328513094859710530) (lf 141302345490649))) (node (node (node (lf 1613957) (lf 16175194347) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 3408201) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311931) (lf 116561655005256) (lf 68723839311931) (lf 68723839311931)) (lf 14698569923)) (node (node (lf 10134659219) (lf 9372081034554964132026) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 3441021) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200551866527) (lf 136903762026697)) (node (node (lf 101715094446217) (lf 141304358969569) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550840499) (lf 12885426183) (lf 12550840499) (lf 12550840499)) (lf 125908377182403) (lf 8265136760400524181660)) (node (node (lf 86441664369572614550798358) (lf 3490073) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953542169) (lf 131951596797976) (lf 35737953542169) (lf 35737953542169)) (lf 1679437) (lf 9445746396616225063072))) (node (node (node (lf 7379382255801213173892) (lf 9372026984762365821102) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 3490133) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115557187765) (lf 139652204838996) (lf 106115557187765) (lf 106115557187765)) (lf 121510599237781)) (node (node (lf 46732801187861) (lf 8658083951) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 139269) (lf 12685025453) (lf 12685025453)) (lf 96718788228421268288241696) (lf 1558297154224209946)) (node (node (lf 10404368998033204142098) (lf 9482770506747171700928) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608667668) (lf 16644104312) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13893181639) (lf 15101321423)) (node (node (lf 35736342732825) (lf 3211559) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184567) (lf 138549740404776) (lf 136902151184567) (lf 136902151184567)) (lf 5436465227) (lf 66528037642341))) (node (node (node (lf 918828892453732484) (lf 1153054011731607728) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347790445215167578120) (lf 3391845) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 7084401006900703232156) (lf 136354743648356) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 14967005335)) (node (node (lf 7822230220957885309060) (lf 1153061709118554334) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 13422362629) (lf 16040468655) (lf 16040468655)) (lf 7121298999747529801888) (lf 68725987057755)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 12886089792) (lf 846777897163456660) (lf 846777897163456660)) (lf 114912455614661) (lf 70925010329681)) (node (node (lf 8265006124671624773776) (lf 3424565) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9150449853405433495704) (lf 105565330604086) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14966972615) (lf 137454927306922)))) (node (node (node (node (lf 1335443) (lf 8389435437) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 3522881) (lf 55528357437477) (lf 55528357437477)) (node (lf 138001528610971) (lf 138550948364346) (lf 138001528610971) (lf 138001528610971)) (lf 8265082710607389065360)) (node (node (lf 270353) (lf 16711876792) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 3375481) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691405487) (lf 14564368585)) (node (node (lf 48930482233365) (lf 70926889525313) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030849705) (lf 1187847) (lf 132503030849705) (lf 132503030849705)) (lf 46734412128323) (lf 139103053766869)) (node (node (lf 14832607389) (lf 3391763) (lf 14832607389) (lf 14832607389)) (node (lf 1515577) (lf 17046839422) (lf 1515577) (lf 1515577)) (lf 120410282221763) (lf 123709890961617))) (node (node (node (lf 581639) (lf 17114734831) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 3539273) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570860077) (lf 128656283091016) (lf 68723570860077) (lf 68723570860077)) (lf 51132995510293)) (node (node (lf 10403111059) (lf 8389369917) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 3359103) (lf 3020251173) (lf 3020251173)) (lf 9371810785588751548590) (lf 123709622395033)) (node (node (lf 7969822190145161576596) (lf 141304358772929) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12282388643) (lf 14227767303) (lf 12282388643) (lf 12282388643)) (lf 125908377247941) (lf 9298167940976408625308)) (node (node (lf 14966595743) (lf 3244315) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119897) (lf 98967321215016) (lf 66524279119897) (lf 66524279119897)) (lf 663629) (lf 1603338648727093284))) (node (node (node (lf 630801) (lf 7584211025) (lf 630801) (lf 630801)) (node (lf 11745419427) (lf 3440987) (lf 11745419427) (lf 11745419427)) (node (lf 103916399665325) (lf 131956025983066) (lf 103916399665325) (lf 103916399665325)) (lf 8117540287063797563540)) (node (node (lf 117108257235091) (lf 69826438225983) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 10200743941) (lf 3288719403) (lf 3288719403)) (lf 106115691421881) (lf 121510733439179)) (node (node (lf 102814874558611) (lf 9482761497348356702400) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995749) (lf 17046757502) (lf 103915996995749) (lf 103915996995749)) (lf 13893165251) (lf 140202833862815)) (node (node (lf 87045020344130017658339344) (lf 3424553) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288703145) (lf 105565196386356) (lf 106115288703145) (lf 106115288703145)) (lf 6375989323) (lf 66527500738601))) (node (node (node (lf 385055) (lf 1728691) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 3539301) (lf 97318121824421) (lf 97318121824421)) (node (lf 9298010295745849426076) (lf 136355146301546) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122060287918230)) (node (node (lf 10256632915856606773254) (lf 1148555359906676926) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819226791) (lf 14630469637) (lf 12819226791) (lf 12819226791)) (lf 9445602264933327044768) (lf 51133398294557)) (node (node (lf 6241361947) (lf 3383707) (lf 6241361947) (lf 6241361947)) (node (lf 4228309015) (lf 14228267092) (lf 4228309015) (lf 4228309015)) (lf 119311039013061) (lf 53332555735073)) (node (node (lf 2617548835) (lf 3408183) (lf 2617548835) (lf 2617548835)) (node (lf 34638710399003) (lf 123157516910646) (lf 34638710399003) (lf 34638710399003)) (lf 1712209) (lf 1126030764498567338))))) (node (node (node (node (node (lf 286725) (lf 8389484645) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 3440955) (lf 12013838499) (lf 12013838499)) (node (lf 11584834534455803985946) (lf 138550679928886) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62128917192781)) (node (node (lf 1433745) (lf 2039929) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 3309933) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738356244511) (lf 139654083887216) (lf 35738356244511) (lf 35738356244511)) (lf 53332287332425)) (node (node (lf 12282175639) (lf 70927023841345) (lf 12282175639) (lf 12282175639)) (node (lf 35737416622121) (lf 15301910628) (lf 35737416622121) (lf 35737416622121)) (lf 5033746499) (lf 68725987057741)) (node (node (lf 6241361941) (lf 3195149) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091751) (lf 15301640209) (lf 105015777091751) (lf 105015777091751)) (lf 972891882211819656) (lf 106390194929471083827036192))) (node (node (node (lf 73733) (lf 69826572574827) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 3178821) (lf 95119098552483) (lf 95119098552483)) (node (lf 9224227824150619963546) (lf 123158187999296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1745107)) (node (node (lf 1450129) (lf 16980598971) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 3506553) (lf 129204227498147) (lf 129204227498147)) (lf 140200686117047) (lf 15101272217)) (node (node (lf 84628054252200188107194376) (lf 70926084087873) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132504104607913) (lf 11275395112) (lf 132504104607913) (lf 132504104607913)) (lf 55531042086981) (lf 139103322218709)) (node (node (lf 6375612447) (lf 3211543) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558569) (lf 105563317338136) (lf 35737953558569) (lf 35737953558569)) (lf 129207314800843) (lf 141302345441489))) (node (node (node (lf 1122313) (lf 17114718443) (lf 1122313) (lf 1122313)) (node (lf 30239321546787) (lf 3539279) (lf 30239321546787) (lf 30239321546787)) (node (lf 68723839311917) (lf 119860995244116) (lf 68723839311917) (lf 68723839311917)) (lf 1531274456545656852)) (node (node (lf 1220629) (lf 141304224522429) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 3506559) (lf 4094009381) (lf 4094009381)) (lf 1581121) (lf 52233044189211)) (node (node (lf 50029859676187) (lf 141304224686273) (lf 50029859676187) (lf 50029859676187)) (node (lf 1482805) (lf 15033491552) (lf 1482805) (lf 1482805)) (lf 8412670172896167501956) (lf 69825498701903)) (node (node (lf 14966579351) (lf 3293473) (lf 14966579351) (lf 14966579351)) (node (lf 94300641436780481776779288) (lf 116559507521576) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 13758980293) (lf 15369535652))) (node (node (node (lf 1679505) (lf 141303419363537) (lf 1679505) (lf 1679505)) (node (lf 26940786663461) (lf 3408225) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557138605) (lf 128657893703776) (lf 106115557138605) (lf 106115557138605)) (lf 14967054547)) (node (node (lf 117108525703317) (lf 141304358887647) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 12080685108) (lf 4228243499) (lf 4228243499)) (lf 141300197744801) (lf 8191345281055680184474)) (node (node (lf 120409073901723) (lf 3227907) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973625493) (lf 12080021521) (lf 101716973625493) (lf 101716973625493)) (lf 44535120437257) (lf 140202699612319)) (node (node (lf 123708011454623) (lf 3195179) (lf 123708011454623) (lf 123708011454623)) (node (lf 136901614280857) (lf 125356405981236) (lf 136901614280857) (lf 136901614280857)) (lf 14027448523) (lf 66527500509225)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389484589) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 801734203301724323) (lf 3309885) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 105016045559963) (lf 116560715481146) (lf 105016045559963) (lf 105016045559963)) (lf 123709085573325)) (node (node (lf 1695879) (lf 8121032793) (lf 1695879) (lf 1695879)) (node (lf 828759099802173576) (lf 3408241) (lf 828759099802173576) (lf 828759099802173576)) (lf 69823350956087) (lf 48933972287513)) (node (node (lf 12282224791) (lf 70927023743073) (lf 12282224791) (lf 12282224791)) (node (lf 62126769446957) (lf 16107217008) (lf 62126769446957) (lf 62126769446957)) (lf 14161584323) (lf 105180088500219139439820828)) (node (node (lf 12684861595) (lf 3326221) (lf 12684861595) (lf 12684861595)) (node (lf 100617327796375) (lf 16107044881) (lf 100617327796375) (lf 100617327796375)) (lf 58829979623499) (lf 141302345490653))) (node (node (node (lf 1122437) (lf 69826572574767) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 3260743) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738222026805) (lf 136352327729216) (lf 35738222026805) (lf 35738222026805)) (lf 1794259)) (node (node (lf 1812111379) (lf 16846250203) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 3375485) (lf 129205167055019) (lf 129205167055019)) (lf 105015911309471) (lf 123709622493385)) (node (node (lf 119309428007063) (lf 141304359002337) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855301943827497287824) (lf 12214919222) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 125907571876035) (lf 139103053717709)) (node (node (lf 4228112407) (lf 3408153) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136297) (lf 123155503644696) (lf 66524279136297) (lf 66524279136297)) (lf 1053962173398221003) (lf 9445746397716005191840))) (node (node (node (lf 79791760605864921497911300) (lf 140203773485231) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 3391829) (lf 96218610196643) (lf 96218610196643)) (node (lf 95507501207548606221221916) (lf 131955623329876) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 121510330785941)) (node (node (lf 29139004497941) (lf 139104999932092) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 1105925) (lf 11611234469) (lf 11611234469)) (lf 70922862469153) (lf 1558297154291458074)) (node (node (lf 50031738740763) (lf 141303956119745) (lf 50031738740763) (lf 50031738740763)) (node (lf 1387141674337476628) (lf 16107044871) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 1468216364241534982) (lf 123710025195727)) (node (node (lf 35736342749209) (lf 3227941) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614297269) (lf 128654135607336) (lf 136901614297269) (lf 136901614297269)) (lf 14832738501) (lf 1622182))) (node (node (node (lf 1417373) (lf 140753663541424) (lf 1417373) (lf 1417373)) (node (lf 57727649128457) (lf 3514795) (lf 57727649128457) (lf 57727649128457)) (node (lf 139101174472861) (lf 139653010145376) (lf 139101174472861) (lf 139101174472861)) (lf 14967054487)) (node (node (lf 7822122132367603810436) (lf 140204578824383) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 12483338298) (lf 11879702699) (lf 11879702699)) (lf 106115557105825) (lf 9224371956382669815962)) (node (node (lf 981886983952629915) (lf 3326211) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163571348) (lf 12482723857) (lf 846777897163571348) (lf 846777897163571348)) (lf 99135754527523827993837576) (lf 1843297)) (node (node (lf 123708011454617) (lf 3309873) (lf 123708011454617) (lf 123708011454617)) (node (lf 7084382990303170461848) (lf 138550545711156) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 13893198023) (lf 7181262891)))) (node (node (node (node (lf 1204359) (lf 8389533773) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 3440961) (lf 29140078338083) (lf 29140078338083)) (node (lf 103916399583387) (lf 128655343566906) (lf 103916399583387) (lf 103916399583387)) (lf 132505178579145)) (node (node (lf 927837191354318982) (lf 17181909208) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827026554915) (lf 3506545) (lf 58827026554915) (lf 58827026554915)) (lf 69823216705583) (lf 66526963769369)) (node (node (lf 31338296188951) (lf 70926889590881) (lf 31338296188951) (lf 31338296188951)) (node (lf 106114751783085) (lf 16912523388) (lf 106114751783085) (lf 106114751783085)) (lf 1613893) (lf 139103322218715)) (node (node (lf 14832378013) (lf 3260687) (lf 14832378013) (lf 14832378013)) (node (lf 828762948696850582) (lf 16912449553) (lf 828762948696850582) (lf 828762948696850582)) (lf 12175328519691929477186) (lf 141302345490641))) (node (node (node (lf 73735) (lf 140203907735787) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 3424585) (lf 125906229469349) (lf 125906229469349)) (node (lf 33539064504365) (lf 119860189937736) (lf 33539064504365) (lf 33539064504365)) (lf 14698569875)) (node (node (lf 10403094675) (lf 2072701) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 3473789) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200551833775) (lf 119311307448473)) (node (node (lf 119309428007061) (lf 141304358969537) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170915) (lf 12886007872) (lf 12148170915) (lf 12148170915)) (lf 117111747322053) (lf 9298167940976811344028)) (node (node (lf 10805829787) (lf 3522841) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023605) (lf 136349643374616) (lf 66524816023605) (lf 66524816023605)) (lf 630859) (lf 1876069))) (node (node (node (lf 7379454313395251101828) (lf 1974385) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745435815) (lf 3539285) (lf 11745435815) (lf 11745435815)) (node (lf 106115557187757) (lf 123159932829786) (lf 106115557187757) (lf 106115557187757)) (lf 119311307415701)) (node (node (lf 83418980732527781374738436) (lf 8523735135) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 1187845) (lf 12684992677) (lf 12684992677)) (lf 96718788228421268288176160) (lf 122610379350219)) (node (node (lf 87421711769747) (lf 9482770506747171569856) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447603) (lf 16912449543) (lf 103916265447603) (lf 103916265447603)) (lf 13893181639) (lf 17114603743)) (node (node (lf 53328528777241) (lf 3260711) (lf 53328528777241) (lf 53328528777241)) (node (lf 101717107875993) (lf 139649252048936) (lf 101717107875993) (lf 101717107875993)) (lf 5436465223) (lf 62129454227529))) (node (node (node (lf 253969) (lf 140753663295664) (lf 253969) (lf 253969)) (node (lf 89464347826474012186542088) (lf 3424613) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9298023808194401697964) (lf 138553766936676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 14161600663)) (node (node (lf 1237015) (lf 1153061709118554302) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 13422862408) (lf 11745452199) (lf 11745452199)) (lf 9445602264933595545776) (lf 53332555816989)) (node (node (lf 2214830107) (lf 3482023) (lf 2214830107) (lf 2214830107)) (node (lf 1499191) (lf 13422362641) (lf 1499191) (lf 1499191)) (lf 119310502125765) (lf 53332689952801)) (node (node (lf 8265006124671624741008) (lf 3473717) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9150449853405299277976) (lf 109963377180726) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16040714439) (lf 130857655943338)))) (node (node (node (node (lf 1597587) (lf 13429734147099646853164) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 3547567) (lf 55528894308389) (lf 55528894308389)) (node (lf 102816351084699) (lf 139650460008506) (lf 102816351084699) (lf 102816351084699)) (lf 8855378520966094717072)) (node (node (lf 401425) (lf 140754200232120) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 3408249) (lf 96218878664867) (lf 96218878664867)) (lf 106115691405471) (lf 16711885013)) (node (node (lf 84628054144109948558278664) (lf 70926889394241) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132504104607919) (lf 1187975) (lf 132504104607919) (lf 132504104607919)) (lf 55531042021443) (lf 121510733455517)) (node (node (lf 8117414157133615939732) (lf 3178773) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558581) (lf 92369177608216) (lf 35737953558581) (lf 35737953558581)) (lf 129206375243971) (lf 141302345474265))) (node (node (node (lf 1122439) (lf 16175194319) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 3162443) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570860061) (lf 131954818023496) (lf 68723570860061) (lf 68723570860061)) (lf 1531274456747122756)) (node (node (lf 12013723795) (lf 1711438235534327868) (lf 12013723795) (lf 12013723795)) (node (lf 368683) (lf 3383707) (lf 368683) (lf 368683)) (lf 9371810785588751548574) (lf 136904298930329)) (node (node (lf 7969822186296669536392) (lf 141304224751857) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12282388627) (lf 14228185172) (lf 12282388627) (lf 12282388627)) (lf 7822338331541218279556) (lf 1826911)) (node (node (lf 10671579287) (lf 3277083) (lf 10671579287) (lf 10671579287)) (node (lf 35737953443865) (lf 100066832859176) (lf 35737953443865) (lf 35737953443865)) (lf 6241755205) (lf 1876164))) (node (node (node (lf 237573) (lf 7584210993) (lf 237573) (lf 237573)) (node (lf 12282290339) (lf 3490139) (lf 12282290339) (lf 12282290339)) (node (lf 103916399665309) (lf 136354072559706) (lf 103916399665309) (lf 103916399665309)) (lf 990910679573217428)) (node (node (lf 99516339626131) (lf 14093889002892771967038) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 10201636888) (lf 3288719399) (lf 3288719399)) (lf 141300197744829) (lf 121510733439131)) (node (node (lf 120407060603027) (lf 3162371) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996995733) (lf 10200743953) (lf 103915996995733) (lf 103915996995733)) (lf 1630403) (lf 14967070927)) (node (node (lf 87046200935750735069642768) (lf 3457321) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288703129) (lf 109963242962996) (lf 106115288703129) (lf 106115288703129)) (lf 6375989319) (lf 57731139051561))) (node (node (node (lf 647199) (lf 16778936498) (lf 647199) (lf 647199)) (node (lf 101716168335525) (lf 3359083) (lf 101716168335525) (lf 101716168335525)) (node (lf 9298023808193998979228) (lf 138554169589866) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 118761350283414)) (node (node (lf 100615582834835) (lf 2105473) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 14630821978) (lf 16040452263) (lf 16040452263)) (lf 9445602263833815416992) (lf 68725718605853)) (node (node (lf 2214830101) (lf 3178761) (lf 2214830101) (lf 2214830101)) (node (lf 3691307031) (lf 14630469649) (lf 3691307031) (lf 3691307031)) (lf 972891882211819716) (lf 106390194929471084095537232)) (node (node (lf 2885984291) (lf 3424567) (lf 2885984291) (lf 2885984291)) (node (lf 33539064422427) (lf 125356540198966) (lf 33539064422427) (lf 33539064422427)) (lf 53331750412361) (lf 7584178277))))) (node (node (node (node (node (lf 548869) (lf 7181475917) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 3506491) (lf 11476983971) (lf 11476983971)) (node (lf 1414163272302936090) (lf 139650191573046) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 62128917192777)) (node (node (lf 1695889) (lf 8658034793) (lf 1695889) (lf 1695889)) (node (lf 828759099802173604) (lf 3342701) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 69823350956091) (lf 138555109113976) (lf 69823350956091) (lf 69823350956091)) (lf 66526963769429)) (node (node (lf 100615985488019) (lf 70927023808625) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695688745) (lf 15704342533) (lf 62125695688745) (lf 62125695688745)) (lf 1450199766641705027) (lf 68725987057693)) (node (node (lf 6241624093) (lf 3244301) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091735) (lf 15302008932) (lf 105015777091735) (lf 105015777091735)) (lf 972891882211803272) (lf 106390194929469984315408416))) (node (node (node (lf 172037) (lf 62129856929871) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 3227973) (lf 99517145063587) (lf 99517145063587)) (node (lf 9224218816401005428890) (lf 125357211287616) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14698586323)) (node (node (lf 1712273) (lf 17114816747) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 3539321) (lf 129205167038635) (lf 129205167038635)) (lf 140200686117039) (lf 16711885001)) (node (node (lf 101715094462613) (lf 116061638510497148122693696) (lf 101715094462613) (lf 101715094462613)) (node (lf 7084346957107568115856) (lf 12080021511) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 97926681079912863791333380) (lf 123709890928797)) (node (node (lf 2080595991) (lf 3227927) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558553) (lf 109961363914776) (lf 35737953558553) (lf 35737953558553)) (lf 129207314768067) (lf 123709622460577))) (node (node (node (lf 40134926082057) (lf 16040943823) (lf 40134926082057) (lf 40134926082057)) (node (lf 10846892702916925472774) (lf 3211601) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 68723839311901) (lf 123159530176596) (lf 68723839311901) (lf 68723839311901)) (lf 12544200349672429617172)) (node (node (lf 29138736029715) (lf 140754468946140) (lf 29138736029715) (lf 29138736029715)) (node (lf 368677) (lf 3539327) (lf 368677) (lf 368677)) (lf 35738356260913) (lf 51133398212635)) (node (node (lf 32437539397651) (lf 141304224555201) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538661720085) (lf 15301640199) (lf 33538661720085) (lf 33538661720085)) (lf 1630279) (lf 69825498701855)) (node (node (lf 14966841503) (lf 3391779) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719541) (lf 119858042454056) (lf 106115288719541) (lf 106115288719541)) (lf 14832738507) (lf 16040648871))) (node (node (node (lf 1286277) (lf 141303419363505) (lf 1286277) (lf 1286277)) (node (lf 57727649128487) (lf 3440993) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115557138589) (lf 131956428636256) (lf 106115557138589) (lf 106115557138589)) (lf 14564352199)) (node (node (lf 117110136316053) (lf 141304358887615) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 12214255621) (lf 7449468971) (lf 7449468971)) (lf 106115557171377) (lf 9224371956933029675162)) (node (node (lf 120409073868947) (lf 3252619) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996881045) (lf 12080783412) (lf 103915996881045) (lf 103915996881045)) (lf 99135754527527676485877828) (lf 17114587343)) (node (node (lf 106113677893785) (lf 3309867) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184553) (lf 128654940913716) (lf 136902151184553) (lf 136902151184553)) (lf 14027448519) (lf 1925227)))) (node (node (node (node (lf 1204357) (lf 8389533797) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3350935) (lf 1351717) (lf 1351717)) (node (lf 138001528627387) (lf 119859250413626) (lf 138001528627387) (lf 138001528627387)) (lf 123709085573321)) (node (node (lf 1433759) (lf 8120901689) (lf 1433759) (lf 1433759)) (node (lf 828759099802157192) (lf 3441009) (lf 828759099802157192) (lf 828759099802157192)) (lf 69823350956079) (lf 66526426865689)) (node (node (lf 6715326495144419672198) (lf 70927023743041) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446953) (lf 16643981317) (lf 62126769446953) (lf 62126769446953)) (lf 13624729795) (lf 105181121517887267174711324)) (node (node (lf 14832345243) (lf 3162383) (lf 14832345243) (lf 14832345243)) (node (lf 105015642742935) (lf 16107315312) (lf 105015642742935) (lf 105015642742935)) (lf 58829979639883) (lf 123710025212065))) (node (node (node (lf 1220741) (lf 69826438324303) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 3342663) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738222026797) (lf 138551351017536) (lf 35738222026797) (lf 35738222026797)) (lf 1728707)) (node (node (lf 1812127763) (lf 16846250171) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 3391869) (lf 129205167022243) (lf 129205167022243)) (lf 140200551866551) (lf 136904298930389)) (node (node (lf 101715631349909) (lf 141304359002305) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827363070096) (lf 12482723847) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 117111747289283) (lf 139103053717661)) (node (node (lf 6375596055) (lf 3424537) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136281) (lf 125354526933016) (lf 66524279136281) (lf 66524279136281)) (lf 1053962173263995074) (lf 9445746397716005126304))) (node (node (node (lf 110512261243017) (lf 17114718415) (lf 110512261243017) (lf 110512261243017)) (node (lf 100616656707747) (lf 3424597) (lf 100616656707747) (lf 100616656707747)) (node (lf 95509714830349899919622172) (lf 136353669906516) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 117112149942421)) (node (node (lf 46731190542357) (lf 140754468700348) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 1089543) (lf 12684992683) (lf 12684992683)) (lf 96716463925156082222497824) (lf 12765570287955624935450)) (node (node (lf 50031738707987) (lf 141303419248833) (lf 50031738707987) (lf 50031738707987)) (node (lf 1387139475112755220) (lf 16107233392) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 13490512067) (lf 140202833862875)) (node (node (lf 53328528793625) (lf 3309861) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288719529) (lf 131952670539816) (lf 106115288719529) (lf 106115288719529)) (lf 990906280989769924) (lf 15973531814))) (node (node (node (lf 1679517) (lf 132507124760752) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 3539297) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 139100905971885) (lf 128658162139236) (lf 139100905971885) (lf 139100905971885)) (lf 14564253847)) (node (node (lf 7822230218758660702340) (lf 140204578693311) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 12885426181) (lf 11879702695) (lf 11879702695)) (lf 141300197728417) (lf 1810525)) (node (node (lf 981886983818403986) (lf 3350935) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 828761849185206420) (lf 12483436602) (lf 828761849185206420) (lf 828761849185206420)) (lf 99135754527527676485877768) (lf 53332690051153)) (node (node (lf 7084274890716363292816) (lf 3375413) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9150449853405433594024) (lf 139650057355316) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14966972619) (lf 1630363545428901930)))) (node (node (node (node (lf 1335431) (lf 8389533741) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 3473729) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911276715) (lf 131953878499386) (lf 105015911276715) (lf 105015911276715)) (lf 132506252353741)) (node (node (lf 1187857) (lf 17181909176) (lf 1187857) (lf 1187857)) (node (lf 58827831894059) (lf 3539313) (lf 58827831894059) (lf 58827831894059)) (lf 69823216705567) (lf 66526426767385)) (node (node (lf 48930482233367) (lf 70926889590849) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030849709) (lf 17046683653) (lf 132503030849709) (lf 132503030849709)) (lf 46734143692867) (lf 123709890977949)) (node (node (lf 12684861589) (lf 3293455) (lf 12684861589) (lf 12684861589)) (node (lf 855785096552431766) (lf 16912621692) (lf 855785096552431766) (lf 855785096552431766)) (lf 120410416455883) (lf 123710025113761))) (node (node (node (lf 188423) (lf 132507192090831) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 3457353) (lf 125906229502117) (lf 125906229502117)) (node (lf 33539064504349) (lf 123158724870216) (lf 33539064504349) (lf 33539064504349)) (lf 1744981)) (node (node (lf 12013707411) (lf 8658067549) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 3506557) (lf 1417261) (lf 1417261)) (lf 140200551833759) (lf 136903762026649)) (node (node (lf 6789122479188201341064) (lf 141304358904033) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170899) (lf 13422362631) (lf 12148170899) (lf 12148170899)) (lf 125907840344261) (lf 9298167940976811278492)) (node (node (lf 10805829783) (lf 3162395) (lf 10805829783) (lf 10805829783)) (node (lf 31339638497305) (lf 138548666662936) (lf 31339638497305) (lf 31339638497305)) (lf 5436448837) (lf 7047258181))) (node (node (node (lf 237585) (lf 7584211049) (lf 237585) (lf 237585)) (node (lf 12282306727) (lf 3359067) (lf 12282306727) (lf 12282306727)) (node (lf 106115557187741) (lf 125358956118106) (lf 106115557187741) (lf 106115557187741)) (lf 121510330671253)) (node (node (lf 83418980840616371454885892) (lf 8523735103) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 846773498580123812) (lf 1089553) (lf 846773498580123812) (lf 846773498580123812)) (lf 96718788228421268019740704) (lf 138003676373211)) (node (node (lf 102815008792731) (lf 9482770506746634698944) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973740197) (lf 16912539772) (lf 101716973740197) (lf 101716973740197)) (lf 1646791) (lf 15101321375)) (node (node (lf 53330676293661) (lf 3309863) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614297257) (lf 100067638165556) (lf 136901614297257) (lf 136901614297257)) (lf 6376005711) (lf 62129454227497))) (node (node (node (lf 385041) (lf 2056403) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582280) (lf 3457381) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9298023808194401697948) (lf 139653278580836) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 14966907031)) (node (node (lf 30238650343447) (lf 1153061709118423230) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 14227767301) (lf 12819226795) (lf 12819226795)) (lf 9445602264933595545760) (lf 51133398294605)) (node (node (lf 1946378261) (lf 3514795) (lf 1946378261) (lf 1946378261)) (node (lf 3825655831) (lf 13422960712) (lf 3825655831) (lf 3825655831)) (lf 119311039013063) (lf 53332555800609)) (node (node (lf 8265006124671490523280) (lf 3506485) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1531963) (lf 116560447045686) (lf 1531963) (lf 1531963)) (lf 16040845519) (lf 1126030764498567338)))) (node (node (node (node (lf 1597603) (lf 13429788190295175299116) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 3391811) (lf 55528894341157) (lf 55528894341157)) (node (lf 7010609527555859234970) (lf 109964048269376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8855446076609906966672)) (node (node (lf 663569) (lf 17114833147) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 3424633) (lf 102816082665643) (lf 102816082665643)) (lf 140200686117051) (lf 14564368537)) (node (node (lf 84628054252200188107210772) (lf 70926621089889) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751766697) (lf 10200743943) (lf 106114751766697) (lf 106114751766697)) (lf 46734412161093) (lf 139103053766861)) (node (node (lf 1302559) (lf 3227925) (lf 1302559) (lf 1302559)) (node (lf 31339772813353) (lf 98966247473176) (lf 31339772813353) (lf 31339772813353)) (lf 129207314784459) (lf 123709890961569))) (node (node (node (lf 1237127) (lf 16175194287) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 3195211) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221977645) (lf 136352864600136) (lf 35738221977645) (lf 35738221977645)) (lf 12544200349672429617172)) (node (node (lf 12013756563) (lf 141304224768221) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 3408255) (lf 3288703013) (lf 3288703013)) (lf 9371810785588751483038) (lf 136903761928345)) (node (node (lf 7969822190145161576584) (lf 141304224751841) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824099) (lf 14630469639) (lf 12550824099) (lf 12550824099)) (lf 8412634141899923931268) (lf 53332690034767)) (node (node (lf 12819095707) (lf 3522847) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023593) (lf 102265856147496) (lf 66524816023593) (lf 66524816023593)) (lf 630853) (lf 1876132))) (node (node (node (lf 9887797121271134814212) (lf 7584161841) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12282355879) (lf 3277149) (lf 12282355879) (lf 12282355879)) (node (lf 139100906021045) (lf 138553095848026) (lf 139100906021045) (lf 139100906021045)) (lf 972894631594852500)) (node (node (lf 117108525670547) (lf 141304358985967) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 11274616837) (lf 4228259887) (lf 4228259887)) (lf 106115691389089) (lf 121510733373595)) (node (node (lf 120409073885339) (lf 3187075) (lf 120409073885339) (lf 120409073885339)) (node (lf 99517816152213) (lf 10201735192) (lf 99517816152213) (lf 99517816152213)) (lf 1695943) (lf 17114587355)) (node (node (lf 87046201075363972919820304) (lf 3506473) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136902151184565) (lf 116560312827956) (lf 136902151184565) (lf 136902151184565)) (lf 7449731143) (lf 66528037642313))) (node (node (node (lf 647215) (lf 1040505) (lf 647215) (lf 647215)) (node (lf 101716705222823) (lf 3391851) (lf 101716705222823) (lf 101716705222823)) (node (lf 1564735) (lf 139653681234026) (lf 1564735) (lf 1564735)) (lf 122060287819926)) (node (node (lf 10268893331) (lf 70927023841401) (lf 10268893331) (lf 10268893331)) (node (lf 16040583343) (lf 15033171973) (lf 16040583343) (lf 16040583343)) (lf 1597507) (lf 53332555767885)) (node (node (lf 4093911069) (lf 3211529) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835849238) (lf 14630920282) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7969930299079227113608) (lf 106389051217826615441096736)) (node (node (lf 1306066984232058915) (lf 3277113) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 34638576050203) (lf 128655075131446) (lf 34638576050203) (lf 34638576050203)) (lf 62128917192783) (lf 8389533803))))) (node (node (node (node (node (lf 286739) (lf 7181475885) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 3522875) (lf 12013854883) (lf 12013854883)) (node (lf 1414164371814563866) (lf 105565599039546) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 101553901283135817486237712)) (node (node (lf 1302663) (lf 8658034777) (lf 1302663) (lf 1302663)) (node (lf 792726454291169416) (lf 3285391) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 35738356211759) (lf 139654620758136) (lf 35738356211759) (lf 35738356211759)) (lf 53332287332377)) (node (node (lf 10671546515) (lf 70927023808609) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446959) (lf 15704563818) (lf 62126769446959) (lf 62126769446959)) (lf 13356277955) (lf 68725718556749)) (node (node (lf 10805813403) (lf 3260685) (lf 10805813403) (lf 10805813403)) (node (lf 101717107859607) (lf 15704342545) (lf 101717107859607) (lf 101717107859607)) (lf 1663051) (lf 123710025212121))) (node (node (node (lf 303109) (lf 62129856929839) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 3342661) (lf 125905424130211) (lf 125905424130211)) (node (lf 9224227823600260169882) (lf 128655746220096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14295916739)) (node (node (lf 1204243) (lf 17114816731) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 3187075) (lf 102816082649251) (lf 102816082649251)) (lf 140200686117023) (lf 14564270233)) (node (node (lf 101715631349911) (lf 141304359002361) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855234388183685070992) (lf 12080701492) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 97926681115943859833552900) (lf 139103322218701)) (node (node (lf 4228112411) (lf 3277079) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023607) (lf 116558433779736) (lf 66524816023607) (lf 66524816023607)) (lf 981897982156300482) (lf 9445746397716005191888))) (node (node (node (lf 79790579942186610048679940) (lf 16040943791) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10846928731713944436742) (lf 3342673) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 68723570810925) (lf 125358553464916) (lf 68723570810925) (lf 68723570810925)) (lf 119311307530437)) (node (node (lf 46730922074131) (lf 140754468946108) (lf 46730922074131) (lf 46730922074131)) (node (lf 499757) (lf 3309953) (lf 499757) (lf 499757)) (lf 35738221944865) (lf 52232909840411)) (node (node (lf 50029725442067) (lf 141303956250849) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363464596172608667668) (lf 15704342535) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 43435608825923) (lf 69825364451407)) (node (node (lf 8191210140627843104918) (lf 3424547) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974313) (lf 123156577386536) (lf 101717107974313) (lf 101717107974313)) (lf 14027432133) (lf 1949894))) (node (node (node (lf 1417349) (lf 132507191877809) (lf 1417349) (lf 1417349)) (node (lf 26940786647049) (lf 3473761) (lf 26940786647049) (lf 26940786647049)) (node (lf 139101174472885) (lf 136354475212896) (lf 139101174472885) (lf 139101174472885)) (lf 14564352151)) (node (node (lf 117110136348821) (lf 141304358756543) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 12214902838) (lf 4228243495) (lf 4228243495)) (lf 106115557171361) (lf 9224371956933029609626)) (node (node (lf 837756402579759250) (lf 3260675) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 6936804533563976614036) (lf 12214255633) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 99135164195684672269221896) (lf 17114587295)) (node (node (lf 123705863938201) (lf 3178801) (lf 123705863938201) (lf 123705863938201)) (node (lf 136902151184537) (lf 131953475846196) (lf 136902151184537) (lf 136902151184537)) (lf 14966989007) (lf 7449960523)))) (node (node (node (node (lf 1335429) (lf 7584129101) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 3375425) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399648939) (lf 123157785346106) (lf 103916399648939) (lf 103916399648939)) (lf 132505178595529)) (node (node (lf 1695903) (lf 13872528070709319761976) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 3457393) (lf 1400875) (lf 1400875)) (lf 69823350956063) (lf 66526963769417)) (node (node (lf 1253401) (lf 70927023611969) (lf 1253401) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 16644087928) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14161633475) (lf 123709890978005)) (node (node (lf 10805813397) (lf 3211535) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552530086) (lf 16643981329) (lf 855785096552530086) (lf 855785096552530086)) (lf 58829979607107) (lf 123710025179345))) (node (node (node (lf 1351813) (lf 69826438324271) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 3375433) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738222026781) (lf 139650862661696) (lf 35738222026781) (lf 35738222026781)) (lf 1728659)) (node (node (lf 1234000593027235859) (lf 16846119099) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 837765199746654370) (lf 3416479) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551866543) (lf 123709622493337)) (node (node (lf 119307817394325) (lf 141304358969585) (lf 119307817394325) (lf 119307817394325)) (node (lf 12282405043) (lf 12483354682) (lf 12282405043) (lf 12282405043)) (lf 125907840311491) (lf 9298167940976811344076)) (node (node (lf 6375858207) (lf 3473689) (lf 6375858207) (lf 6375858207)) (node (lf 35737953542185) (lf 128653061865496) (lf 35737953542185) (lf 35737953542185)) (lf 1053962173398212802) (lf 9445746397715736690848))) (node (node (node (lf 6198790635083801870468) (lf 17114718383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766243) (lf 3473749) (lf 11342766243) (lf 11342766243)) (node (lf 95509714816837451367415836) (lf 138552693194836) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 121510599237829)) (node (node (lf 46732801155093) (lf 2089087) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 1106053) (lf 11879686309) (lf 11879686309)) (lf 96718788228421268288241712) (lf 1558296054712582170)) (node (node (lf 10404224882845128286226) (lf 9482770506747171700960) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1387141674136010772) (lf 16643981319) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 13490512067) (lf 123710025195679)) (node (node (lf 53330676293663) (lf 3162407) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288719513) (lf 136350717116456) (lf 106115288719513) (lf 106115288719513)) (lf 1695823) (lf 15973531814))) (node (node (node (lf 1679533) (lf 1153054011731607728) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582308) (lf 3375461) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 139100905971869) (lf 131956697071716) (lf 139100905971869) (lf 139100905971869)) (lf 14967005383)) (node (node (lf 7822230220957683957892) (lf 140203773386943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 12885991488) (lf 12819243183) (lf 12819243183)) (lf 141300197695649) (lf 53332555817045)) (node (node (lf 981886983952621714) (lf 3416479) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846776247694688404) (lf 12885426193) (lf 846776247694688404) (lf 846776247694688404)) (lf 99135754527527676485861384) (lf 53332690051105)) (node (node (lf 8264866511433774596240) (lf 3391797) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9150449853405433594008) (lf 102266795671606) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 16040714443) (lf 137454927306954)))) (node (node (node (node (lf 1597575) (lf 8389435469) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 3506497) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911276699) (lf 136351925076026) (lf 105015911276699) (lf 105015911276699)) (lf 132506252353737)) (node (node (lf 139273) (lf 140754200232120) (lf 139273) (lf 139273)) (node (lf 58827831861283) (lf 3252619) (lf 58827831861283) (lf 58827831861283)) (lf 106115691405495) (lf 15101272277)) (node (node (lf 48932092846103) (lf 70926889525345) (lf 48932092846103) (lf 48932092846103)) (node (lf 106114751783081) (lf 17046741118) (lf 106114751783081) (lf 106114751783081)) (lf 55530236715075) (lf 121510733455565)) (node (node (lf 14832345237) (lf 3326223) (lf 14832345237) (lf 14832345237)) (node (lf 855784546461073558) (lf 17046683665) (lf 855784546461073558) (lf 855784546461073558)) (lf 129206509478091) (lf 141302345490593))) (node (node (node (lf 319495) (lf 132507192090799) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 3490121) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570860085) (lf 125357748158536) (lf 68723570860085) (lf 68723570860085)) (lf 48933972254741)) (node (node (lf 14161191059) (lf 8658067517) (lf 14161191059) (lf 14161191059)) (node (lf 3288703019) (lf 3539325) (lf 3288703019) (lf 3288703019)) (lf 7084410014100092207262) (lf 136904298930377)) (node (node (lf 7969714099905612644488) (lf 141304358904001) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550856883) (lf 13422878792) (lf 12550856883) (lf 12550856883)) (lf 125908377215173) (lf 9298154428528259072156)) (node (node (lf 12819112095) (lf 3195163) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119913) (lf 139648178307096) (lf 66524279119913) (lf 66524279119913)) (lf 6241787981) (lf 6778560549))) (node (node (node (lf 368657) (lf 8657969263) (lf 368657) (lf 368657)) (node (lf 100617059360931) (lf 3391835) (lf 100617059360931) (lf 100617059360931)) (node (lf 139101174472891) (lf 128657491050586) (lf 139101174472891) (lf 139101174472891)) (lf 990910679573217476)) (node (node (lf 99516071190675) (lf 8523604031) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 1187973) (lf 1433647) (lf 1433647)) (lf 96718788228420168508112928) (lf 122610379350171)) (node (node (lf 120407194837147) (lf 9482770504547611443392) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973740181) (lf 17046683655) (lf 101716973740181) (lf 101716973740181)) (lf 13893165251) (lf 140202833862863)) (node (node (lf 53330676293657) (lf 3408169) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614297241) (lf 102266661453876) (lf 136901614297241) (lf 136901614297241)) (lf 5302214727) (lf 66527500738633))) (node (node (node (lf 647185) (lf 2056371) (lf 647185) (lf 647185)) (node (lf 89464347826477860678565896) (lf 3506533) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9298023808194401632412) (lf 131957099724906) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122060287918278)) (node (node (lf 10256524826167014998022) (lf 1153061708313116862) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452267) (lf 14228168788) (lf 16040452267) (lf 16040452267)) (lf 9445602264933595480224) (lf 68725718605909)) (node (node (lf 4093878299) (lf 3547567) (lf 4093878299) (lf 4093878299)) (node (lf 34638307581975) (lf 14227767313) (lf 34638307581975) (lf 34638307581975)) (lf 119310502125705) (lf 70925010313297)) (node (node (lf 1335331) (lf 3522869) (lf 1335331) (lf 1335331)) (node (lf 34638710399019) (lf 119858981978166) (lf 34638710399019) (lf 34638710399019)) (lf 8781650092566125297862) (lf 137454725709994)))) (node (node (node (node (lf 873787397950718084) (lf 13429788193593710182444) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 3424579) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224227824150620029098) (lf 116561118134336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8855446076609906933904)) (node (node (lf 1187977) (lf 16980599019) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 3449251) (lf 129204361732267) (lf 129204361732267)) (lf 106115691372719) (lf 15101272265)) (node (node (lf 84628054252196339615170568) (lf 70926621089857) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030833321) (lf 10201653272) (lf 132503030833321) (lf 132503030833321)) (lf 55530505183301) (lf 139103053766813)) (node (node (lf 2214846491) (lf 3277077) (lf 2214846491) (lf 2214846491)) (node (lf 31339772813337) (lf 100065759117336) (lf 31339772813337) (lf 31339772813337)) (lf 120410416439491) (lf 141302345474257))) (node (node (node (lf 1368199) (lf 140203907735759) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 3342667) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738221977629) (lf 138551887888456) (lf 35738221977629) (lf 35738221977629)) (lf 1531274456747122708)) (node (node (lf 14161240211) (lf 141304224768189) (lf 14161240211) (lf 14161240211)) (node (lf 4094042157) (lf 3441023) (lf 4094042157) (lf 4094042157)) (lf 9371810785588483047582) (lf 9150593986187708924056)) (node (node (lf 7969822190145161560200) (lf 141304224751809) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824083) (lf 14630838362) (lf 12550824083) (lf 12550824083)) (lf 8412670170696942895236) (lf 69825498701915)) (node (node (lf 14966579355) (lf 3211553) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023577) (lf 105564391079976) (lf 66524816023577) (lf 66524816023577)) (lf 761933) (lf 15369535652))) (node (node (node (lf 1286289) (lf 7583965233) (lf 1286289) (lf 1286289)) (node (lf 6715398561535624495238) (lf 3318163) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139100906021037) (lf 139652607492186) (lf 139100906021037) (lf 139100906021037)) (lf 990909030104334484)) (node (node (lf 117110136283283) (lf 141304358985951) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 11275378728) (lf 7449485359) (lf 7449485359)) (lf 141300197744825) (lf 122610245066907)) (node (node (lf 102815008776339) (lf 3195139) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447589) (lf 11274616849) (lf 103916265447589) (lf 103916265447589)) (lf 1646665) (lf 14967070879)) (node (node (lf 123705863954589) (lf 3522857) (lf 123705863954589) (lf 123705863954589)) (node (lf 101716973658265) (lf 119858847760436) (lf 101716973658265) (lf 101716973658265)) (lf 7449862223) (lf 66528037642281))) (node (node (node (lf 9961593105864873607174) (lf 991287) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335497) (lf 3441003) (lf 101716168335497) (lf 101716168335497)) (node (lf 35738356244535) (lf 136355548954736) (lf 35738356244535) (lf 35738356244535)) (lf 122059885166742)) (node (node (lf 100615985504407) (lf 70927023841393) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 15033475168) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 4765294659) (lf 68725987057749)) (node (node (lf 6241394717) (lf 3227913) (lf 6241394717) (lf 6241394717)) (node (lf 105015777091763) (lf 15033171985) (lf 105015777091763) (lf 105015777091763)) (lf 936859236700815496) (lf 106390194929471084095537184)) (node (node (lf 11208532131) (lf 3359035) (lf 11208532131) (lf 11208532131)) (node (lf 1414164371881812010) (lf 131953610063926) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 53331750395977) (lf 7584178253))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x383645484209c17381c704814115a62b2c0138025113a37fc47988f508fe1d9c3b28ae901260bdc211842908ba0d1c5704e079c0e38264408b149c0f249c6e34e058ea61a8447a8e0390ea19e2700caa9136d37fe5698acb113a23cc47a873b0ea61d9c3b28afd01262104584892309aa217c3c14dfd866e115c2104dfb927e22526fcc4e9084137de23383c509e937d619b83909be70d943e04df1879622524edc9db099e25cc50a4def90b6133a6f6c84d11e137ae43a88c49bd325044624de78a7201c26a6c02700460c343ef826d1a9a223a6f2c32f07960e426f1c431117537864f982731bbf25cc4ed4ddd8e46376e44e892b118937664518457118d375e29686569bab24b44634dd387ca2252322c6ff0c89374610082b09b9f069402d800115921214245814f01f226dc55489a29b9b2b746e5c2551b930f341ca4dc790fe2c326e2c83911e5370e2ad867e9b7f1cac4624db5953636ae5578aac9b531a846ccc94b112500166cc8b0d000a045408981a501e6016c013802500022b246da8ae501f2268c4b089b7029e36e456e8d1115da0f446d58ae1069a27d44ba8a511b7636a26d5cda51b56252458488990fc21a945784db987aa36fa688c3f5004e009401184c303ae2bf46d78db915c20d344f7896f13ae34441364db98d422b2c010832f1a260f2c1c8825d04b636e26e0c69b112d36fe12a83931a3636f62ad8c9e9b7700a401286409b7312f46dbcca70eaa19e26dac029004e00944408b151b5e2bf40eb8aed12663694570834d13ea25d452886411b672bd46d8c69b112536be3508dad9262224a6d5c029004e0094011827313ae25bc52586411b532bd46d3c69b113136961ee88949b47188c33d4da18d4a224a6cfc8a10dc936660028115022603cc43f8d9915c9366e39d86789b33009c0128d9915ba21f458a8d9b15da128c6ce8ae1069a00a40138025004627bc4fa896f12ea275c52882730c821f8c69a4d9d865e0f141c84d9b839200a401380250046075c57e87531b2e2bd43208a4b12de275c1368273061a1f8c5848af1126a1a7c30b87ae9b3300a4013802504aa35c4570834d13ea25d4528887d0c822c5457a8d9715fa075c57683cd09460e526cbc6230d2e1d4c33c4d958d3e2bc26c9c93709f135366a689da9b231d7c33f4d8f88ba231a6c6c2330f79362e19184fa9b131d943b380929b0f1a5c33c4d8591f6245448f8b111612360e44e8d769aff18946bf4d81927e231a6bfc70f0dc927de4bb89f69afb0f946bdc323051535e63ae88f49aef20e4478437b9082024a123c46900e1001600281a500060004564837b01f2269c4b489d3048d35d65578d7393de0d326b8c32f078e0e4a6b7c6411adb25d45284d6b927e225a6b4c93d112d359e3208a7594ea2a445274d65869a358e5288d6194d627d26afca311abb2abc5254d5b9aa628ba6acc3e11131355e66d89f29aab22744634a999532354e55d8ab89aa31d7433f4d4f8de222ea6a6ca911541347e35688929a372b2c010807d86760ce400f4005800a346c1208113034a03cc02d8ad100022b2468f8b0d06f62b9407c8d13134626944d38ae112c225944b489b71322274c0a78d3713da25e44ff807d00fe0b9c1ff843708562c445768d4b927e35261e8889480fb000c564807d0491351e44a8d4587ba0d345704d439a6e2b826a0c97913fd34f619b8d3d072d34fe5698acb07a20e54250849f012534f65698acb095612a40494d3b878a0e4a69cc8390f9928ae49688c4800b045408981a501e60004564837b01f2269c4b489d31456001269bc027004a0d3251bc3d1112d00160148027004a008c00280031592092403e82db0a9609dc4eb89dd12de25d45258a370c8215ac69acaf51a672bc4698c5551a3134be29b85849a5b2774695c975146d34a644f88c69a4f1ac44494d25913a2312691c3dd1a43252444a4d1f8fc6341c5784d1b834a0dec68d4d1d878a345268dc2e10006000456480f9134e25a44e982489a33188c34c867a9a2f20e44384ce599ca27ba68ac46709f5344e19783cb072534460eb830d15fa2c24687c6a11a1b251c4494d0b913a24b4684c467118d341e2aa87ca9a0b10dc1a44d038b9601c2680c5210f7133fe4988cfd8d76225a67dc0df0cb533e62e288c499ef188c34d867899eb28ec5538a2299df17cc6774cf3909e17cc0494cf1855a1fe253dcabb14f533be17e809299db24bc4784ceb90f210443724ce9896212bc0494ce7907e24a44784ce5955e2a6a671cbab019e2f82670c0c30c7d337e258876711f133664c08cd899bb05943724cdb92e629d266cc81100b9335e340867699ab25bc525863e997b002c10e8cbc99a718cc318801e99a31c740384ccf867a0cfc00f4ccd841a082a665c98f199301744c1c9611305331e3fd8c62998b25740648cc392b6002a660c5a50fed32fe0058cbd80ba256c55389809977168c3b086e099730cc42288420996f155433b4cb58a4230d2659c59f0a2132c6005807f12be2aa44c74caf931e01fa656c80d18c932ae4b88ab0995314243f74ca78c5a18bc00f4ca5849e1f2a651c1030cf532862aa8c9f84aa1f2a64ec349193708343e04c998a621f0264bc22d066a0d7400f85310cb9325629b87ba99270ecc5f84c9197e2323e1de8bba991b322c5f883b317a9322e1d083a717b1) (ReplayFast.packedGroup 6 0x2bd401380251b7629444ba89f513bd000e2aa867a800304540798ad315960094011800300022b243118cf70cf617c456881230342075c57e875501260b5c4408ae501f236e44c789a715ba34f44b48ae913a609246884ad1804e00944d5896f13de277e440834d15ca22641e58ae093b30594213437586ea2a9208ac1151b662c321bac273022f25dc4ef4115822a1a04079811715da276451b837515c927664a58e12822f045c70b498f95a62b2c010825d04b636da1a8ca9f13b1045e7048ae5022e04540798027004a000456488fb1c7a11f40d58de501f22b844d2896513222b4458a8931131e2bf4588868708822bd41a88cf713e21d744b88af91562353a568c68115a62b2c568802115921234242807f15d2173c69e8d3504ba096c57e8db79b6e024a71ec8fb004e009471e8ae1069a27bc6dc8d3512de2b7457e8a11128e13541868b089c7b1a0471ac3cb1131382607988811c11386665388ba9c1b359c6804dff8c562be26e7c0711a9b14e43e04cab89463672653ccab13e126de6558a4c92c3125c6fa43f984aa1f221bcc337095a383202dc7b914e2275a002c005034a03cc02d800115920de41b980f9134625844db814f194e38d471e8dff08fa391c000805b034a2b241b980f9134625844db814f07f211f400280f3004a008c0918d4d1c3226ac570896f1b3a292c576837b1b9e2c526ffce41004a008c09189ab135a25bc4b889ef1426299469b8ae11bfe2bb468dcd9d0946346a6ffc87d162a37fc5888915086213426ffcad3159637fc44e84b3096a024c724c7651bd938f671a8ca700b606940008ac906f20dcc07c89a312c226dc0a8814f000a03cc47d8e3d08fa3534723c39907720e441978ae09a9b000402d81a515920dcc07c89a312c226dc0a783f908fa001407980250046048c70c89b115c225d41978d9d15460e441cb8aed111e0f1c1208dcf15ba2c543f18d4d15e22c24722c8391c8715543e34e3d9c7a39061e083b915ba38dc5704e3d91f600940118123135626b44d8896f12e225d45568a13154638f4576887d162a24e4251892d15fa36745888ae11c7f10dc6a74e3d91f6223c268843108562c44570887d162a24a45848e3b8fbe38e656e8e3784aa35c271acca71b6703cc6d98d1b90fa2c52653c05b034a0004564837906e603e44d18961136e053c00280f3161a329c23e83f91bca2b8468d8e19076a385270cc027004a008c0918e0f868e389c4d54d1b81e60de45868ca70d02346c44b83d115da373c704ce0f1629346e000805b034a2b241bc837301f2268c4b089b7029e329c1fc802701e62c3423e8de515c2009408b834713e225c455881510d8223ec68d8aed1b9e2c544c789311622353c57e4ca7961a016c0d2800115920de41b980f9134625844db8151029e26944b28991000a03cc6538e090732386444a4e3385f2024a718c399112938be52687851c5b25c45324e199c122b4456488fb1c32252c49f893312922bf45888b1516121cfc378877f14c225e455c88db105220ac03f4e1995da0eec70acdb915b9382601480250046048c4d589ad12de25c44f78a4b1426299469b8ae11a26379417c8e091c0a1a8434d8afd15ea1bbc31e4e0991f63824251894b127e2c5457e8b110e7e1bc43bf4e0991f60fd457684d108622c44493893d162a12f457e81c50e7e33dc3bf86ef15e9329e586805b034a0004564837906e603e44d18961136e0544360814f000a03cc3408117194e0f4444b8d1b87a2252c4998e191c2a2bc457a8d190a9a33dc2f88d1b0ed212841c84ca78d022c3465388929c0b0f2c44b4ca795da1a041fa88fb1c12329c5708d37085627c470284d0994f2b2c0108d131bca0be412d84bd194e071433c4e0991f6263c7048b111bca10c457084d11a6e38967138a1086f32b941bc8e2515d90dee1bd8afd1c57365c6dd8af486f72b4c5658913123a2c44584889d11ea23cc3b3876506f538a61ee88969c4f2abc4f74e25800a38841ba4d47804e00946a34e238e9219e270dc61710e50dd60798029004e0094011837510fe22045868b151c1e048c4d5896f13de292c1a6864115c22bd41ee8dc09c1f1a0470d86810c46365c33d8afd0aaa383a538caaf14e1388643f8881161a24cc58a4e1f9546387653589b09c2b1a343438e149c331a4434a8e1595fa252c586437981e60de45728e151102386458a4e1b95ea1a1c3458afd15e21d4c7084e199b662c3470bc68111253856572887f11022c3458a89311c272bf469ac6910d0e34d2708c5550cf9383e3488af09c1725c454e49b5954e26d2704c68111ce36cc33c8b0d0c4624c457a868715f9381e54e8e05953e284a6d9c68d0d2633a657a8d9715f9263e495892715fa1a4c586437995ca0e9400281a5004a008c09189ab135a25bc4b88a4b14260de47028b111b6611f402d800111f6134426a843115d2053c4db8961131e21fc5868e0915a62b2c5688ac919d224bc2e78b09060e01fa702cae51c0e36ce014802510fe19046d98b0c9b1322844644379935a25c45328a13135625bc4f7814101e6382c58883791c1226b44b88a13135625bc4f78ad31596009c0128e0f068e2b8470284d108fe2ba4454833111e623d421382f71b11381648a891b161a381457e43799c1223ec0a08e0f06f21342707c429088210c45708ae90662)) (q (ReplayFast.packedGroup 6 0x24a731c01d0ab61f1c3e5883d04bd39863508c609cbf1a943508c349c8f391c72e8bc10faa30da72ec7e10fa62f2272dc83d10e1396605080a517021a843d74e219cb22c8c7104e599cb21f845a68e209cb32cdc7104e5798821f6c63a4e479c8e31ba72acb8d12162e62729c02f00622bcc3ed8e518f7e2c0a727c8c5118e11a46684e4d876a01140914e4b8d363142723cc3b0fb62f32720c89d1142321c39f8c5a9c7b18ac37586e10cfe02e438f816699a31c7c6684e3b922e242c642889d190d38e6252884111ed38be251889d11e938ae233836a9c47154c3e34e21909a024a70bc8390f8d368e34e8da29c2b20e44344e13864613ca704c52b0f7d37fe11387bc9beb09341c94a35952228d26e6c7510aa219f26e3c83b0f8d36ee12d83929b7314c43dd4db7845a1ef26cac8390f91362e6ae8a9a9b130b4c0384d4584821f22674c24107250dee586837b073233a21bdcb0d06f635126c2c429118d35e64198cec9a8b000456c8d338d52224a68dcd7514610dee586837b19d300040028ad895bb27cc1a6437b80022b6435488fb06f62b840798027004a0f5c1f383e915ca2bb456e834d13de27c44fa896f12e225d45088ab114a233a457e893d128e24c45888b09162a1104186848b099d33a6014802519d233dc33c8af50c56190c3778af899d323ec4408b15124e1d745888af90882353a4ffc3e31129265e1f1889692f30c3413b437b80022b6408ac3e3000b1aa444c400180022c3408a80f3000a0ee46a28ae5132e2bb46c48b15094625e447d837b14a225d44fa8d3692f300a40138025069a27bc4fa896f12ea2a6c528888f0c822bd44bc8dcc932f0ee443e8b150052009c0128023069a27bc4fa896f12ea26ac52881230c82075c674400580022c346a28ae5000a2bb40798d1b15c125e63f18d32800b000458683bf1a8a2b945708115000a03cc0148025004636dc6c48b151b16048c0eb8afd0ea6365c6bc8af51b0a223c3208a49149625e44b789ff1462265c584883911ee23c423e84ad113a2ba458884310801265e4cb87dd1b2a19f26c5cd8b12422bf43a98d849b6f000458683bf1a8a2b94570811501e6009401188fb1b122c546c5812303ae2bf46cb893515ea2c246db8e3b111d36de0148025153636ce4b78a4b0c81362e0148025135626c44b7897514962a8c320888f15ea34c457887e31c713626000887d161935e654d896f149638aa6b9c3d91b1535be39188cc9a8f1c8c4624d458002371a4cbc029004615142aa899715e1191601480250c8934fe198845106d134f61ec832309e134d61bb84d4932f1f742b5496d80fe25b44cb4d11886e10024d3c6050f05044e3158e228003045407980010226269c7184ac98732225a4d3c9690d421a6c3528afd15ea2bc44d38ac915d9269e47d8029004a24fc4a489a695930e941dd8e1515c9269e5888b090dfe18144c7ce2f0c7925ce5258aaf14c525a61cc88988003045400280f3005200940118001134e1a8434d8afd15ea25a423e898f15da075c4b9812315922c524c7c98f0052009431e86ed0dfe1bbc5888af915a32284462497388fa009c012802303ae122c0918ae5135637944b78d7315c125a63528af10d362bd43508afd12d22bb4014802512e618f44c7ca5112ea27d46a34973804e009437686ff0dde2c4457c88a1119210a4233845715c22ba41a389f1080225c450149698052009401181d712d2048c48789ab135e2c544b78973149628d431e86ef0eee2be42b3862b0eba263a565cd6f13e92b264d5896f149618f437f86ef16222be444e8d78934f000444949698052009401181d7024626ac4d6896f12e2292c509863d09a21bb437f86ef08522c446c48af8800304540798029004a008c47d896900021a8434d86a511222bf457a8af1134e2bb449f893312922c4458a8ac91611269e23e8029004a008c0eb8123135625bc525863d0dfe2c444938b15090a122c5748df515c9000608a80f3005200940008aed129624fc57e8b11134e2bd437f863d14a225d44fa8899004e00946a249a792922c2449f8b1112962bf447d8ad3159600a4011862319ee19ec39d85450be2269c57886050ace28cc4b88a650ef61bc457c875f01263884572825d1a7d269e3118002800323ec08a80f3005200940118001162a24c44938afd1622075c09189ab135a25bc4b88a4b14ca269c67b864515e9269e39d875d0efe1bc457c496991f604540798029004a008c4b48aed129624fc499894915fa2c4458a8b09134e1a6c3528af515e22b2637f86050c7a292c4b78a3114c6159c3bd85450e761cfc6ff867e934f00a40128023134e2bc43028ac915ea1bfc31e8a4b12de28c453185670ef6151439d867c959318140148027004a008c3118cf70cf61cec2a28567145e28c4519897912de25c455c89ef14ca236c3bd888110461bc41a68ae5160a2be457089df865e274e455887a934f00a401380251a622bd437f863d14a225d44fa8d45113125a647d811501e600a4012802312d21a8434d86a515fa2bd457881d7024626ac4d689af12de25c44b98a4b14ca28d431e86ff0dde2c4457c893b0c562c2430287830ace1cec4c7c5450cfd25a647d8115004a008c0008b151262249c4978afd16222c240eb8123135a25c450984d509a20c342208add1ab22b82000c1150002) (ReplayFast.packedGroup 6 0x6ae5c48803172a06ac3fd8b8d12763b6a0d5cb91035628645ae869d16f2030c34086a716ea1f5c2908e0c9e0310a44654eff87c2225277ec1cd0f053bee12d87ce9da7096c3e54a1994322e2440187fb172a2e347568b991da63bc649d8ee990fa2e42772c5a90dd53b4e76d8b889d5b227449488c69433030c5c486811dca2e4440187fb172a2e3450c83651d5a2a6c4b78a4b10fa2e6476386ed0ca218fc5bc4ec7913a24a44624a199dca2e44214810f018606ac3d9868100c2017c56b8b6501d20ee400c8347047a27bc4b78a9b17121fec5c68803172a3b4c50c4ead88ce28667638b7092ef25dc50c496583ae01141dd812292bb22a447941ab92ba2e441068b890146027c0d58b7112ca2d9410d8b6107ca0a324b2c3dd0d521a6c4b28eee83572e240d58eac9db30f2c1978368835725745c886a916ba1a845c081d70d362de43528b751db23bc40d5896f146226ac10686811df62da477e8b6104360864108804507762d942b78123079617fc7744efd8146027c1ea828c9df722047734ef192ba2e4410680a3013e3bc45c686a516ea1f6c5b0828d1d4a0f5477ccb991de722045b44ef18fa61a945ba495d835625bc54d820d0d0225745b88ef3172a245443e89b11de22e62779c681035625bc54d895d16e20834763c87d1732227476389b11de3223c76bc7d11dd526c643f8b6907320ef44d88b609d8f247c4908b8d170220e43a988fb11e126c6051809f04aa0a0a4c0c47d092213dc22b8b6c92bb083405180a112ba2d8410d87d916ca21f443f8b9916d2128c65583c509f2040c47d8b5d0782223a4aec0a3013e21fc5b48255079a0a0a4adc263099d06ae76b8b611dca2e4410d8b651de606ac1e48eae83572e24763820d1dae2d8410d821904223b9477981ab16f22d945258b890d02017c56b89b101860d8407580a712b62e0434f8b750a421fec31d8b8d0dda2504466495b900a2c6456980951de2146c005895b12ba260402e8ef78e0218fa778c63b0dda1bbc46588a116f926c677889b117013bc65c487fb171a250476d49b197123b945c88ed716c21f64106821b04323bcc0d58b79100a2d741cc8b650d022c6456980951dee2a74551897112ea284c4d88ef91df610a42338ef108ba2dc41f880c7019a2db40eb892106e6017426884d71302120c133895d0242268407c4efb86de21dc4654ef98d023b5c5b0821b16ca3b945c887d91de63bdc1068efa83572d745b08b910fb22d9434086350d321a5c5ba8b811dee2a74551897112ea284c53289b103560fc45c489651df219444018b950ff62e344a188cc9df33be41b7499b8dda144c32f496588ce3b1a0d5c04507322d9458c8ad3012a0dcc1e2832f16e2075c49081230242030c054836f0852134426b81ab060603e44d089a512ba25944cd899101aa01fc0c185fb0f093bde1cc888f124221fc77b4efb8dda2d741cc8b91153a25c45098a651df20dbc214846708ba23044618b7116da075c49084d10efe11f4242873b11ea2e6277cc32f1d5d3bde5b883c516d13bce5c48ec71dca2e4452586811de62d74353869d16ea2de42908ef70186190277bc0a1013e04d40818eae9de73b5c5b08ee517221f6410d8b65149608343408b8907823bcc34b8b811dee10a4233845d1de22dc45b680c303ae24841b6888f065e2a745b4897108fe284c2684ef786d20dc443b865111953bc621484671de22dc2779c10f04362d941088219041a2de4777842908ce2dc44028ef31dd32c6c56b80c31dd20db427e8ef586660cd400f4ef38fb21a047788b810d3e2dd429086409de30f040eb8921111e2a74551897112ea284c4d884d704ce048a777c05f15ae0da41b8833501d53b965c488030ff62e547728b8c9ddb24ec44a4eeb9d4a2e32774cb1915a6025406380cd197d3b9e7528b989dcb02940518ee3927621ca770c89d1dbf249c4624edd8e32231276bc20d1712028c04f8ed717220a344488edb9d663ab276cc6a50d362dd42908b789daf0834051809f050e09547574ed59146107a769c0a50146200c4398ed192862e524afcaa912bd3b3e0eb84d69d9b0754665cccb00fd3b2e16182bd09ad3b260e7848909a93b1e4018b949d8b0f841464ec381960d2a760c42b09a13afe1d9842b06913af67568b889a2f029405189291a2d3aee377863a9d7309541cb4eb79302017275ac21b1a013ace05280a310e53ac62518eaf90fe2da2756c7fb17193aae45d8ea9956225c44f8834a9d4f127427b4ea5814a028c751c83910d93a862518e9f84aa39c274ec0cf0c7d3a6e220834a9d3311f420f4cc392ba330a74bc7531d2b21f45cc4e939d262a8a748c7fd1d213a4e6b6863e9d2321cc5c64e8f894613e2746c441122a22ea745c0cf06953a2643d850f1cd61b644624e8785220a5c36586c9029205342c7858b197d3a16486848511b53a0e067821b076a0d3251dcaa7147511d628485c30a8111ce23a806b08e53a0631286e49b7f250c4638dbf048d39fe30a88729cfb02ec0864e7b879a11ae12a828a848f11ac1234e798b8e1eea73bc2590f9539d631586230e6d39ce41e82590f9139c61e6838e9cdf31c43e98555187939b67368727118939b646288c70e52091a735ccf90b4d39a647888f5094e33ba6e3c55d1b8d399e2e5853a9ccb18b42ad8e630f8e19fc41e883b0216))) (q (q (ReplayFast.packedGroup 6 0x2a7c5ae8b75153a3ebe34a888e9f5b1f746978b749f57110445d4fa9814a027c2aa85829de3080c3e04c979f5222f464b8b911de234743c380a50142017c031887d10fe2e645b48f9b11f21cc43118679071221ea7d4cc9717223bc43c38fa89a5f029404f8d2e9f5321f45cc8fa7913a23c27d2ca91151d3e8649e87ae992f3bc468e806100be2b5c58d80631132224c45e893d0e621eec32487c90f7a21ec13d8207192e08da7cec6050ac93e5e198887a9de33474041806100be2b5c58d808500c63bc47ce8b911f42227c3dd87bd11263e5c49e87310a6219242d3887b0fee3e8e66782ae9f43020c0428f1110a13e767ce8e949f3f362c31d4f9d8f76347444e806300be028405287871f361cc456b8b1b0a62192443d867901761ef4101801e9f3724ac3d74f99866a21ea7cbc08500c6007410085a70fed3bc605280a3107221cc7788b989f0f188c33b4d1d8f0e017c0318f870ed61e6c72c869717221cdc7cb8e9510721e6c37687871f323a5468e88f49f0308cc3df4e2f911e247c7c04d1d8d462d7468e869716f21a0446384291c5e2d947c7c0cf1ac318fc528ca511ac20d2a717c8c7171a11f434f8b751c5e1a8c5ae8d1d0d02020c040846708ba2dc45b684b7123e223c54d8a9d155e2a7c4f78a131f1d3e6605280a30106021444e889f10e621427cbcb911f2e227474a4f9797221e1c43e88f117313e5641c88431d79345605180a107ba34527c9c42b06953e3e44e8839171a3e3c5b0830d1f2336142674f8f8146027c12a828b050e0f1c1068ebf16c926464c8807e9a3b0efc1d683b916e22da468e8b649f1b2d741df8b709f1720e47c4c4a311ed3e1e02f80630e621cd434e8f870d362e427c3cb810f0e21f45cc8f8712423e027c3c87d17322d745c087870dda35dc5c68f870d022a7454f8a650d322dd4302878503ae3e026bbc87d173222743c389291aed3e1e34c868116ea38bc79d888e9f0b1f8c4474f83928621ba7c0cb711ef7334c7574e2d83ae24843bf8e2d111d3cee79d8f3f16d2334c5b84e2f8fba345c5c64cd3925a38ba05fc0bf11e929a65358a6892df02fc2568b6900c6017c4b7873512623dca4b8c623196d25be05f88e5115225bc49a8b8d172a2c6c56b89710db2334c6788e8e92e31e1c58d8ad710f6333c20b8f7a92df2e5405f84ad16d212745b8847d115223ec3c386ed1636018c02f8ad717021ce4312887b199e0cc420b8b650dd611041cd850911762ab4558896f12e228444f884d10696075c0618b5d0cba1ad47b94f7f942213427bbc01b02ca3b9205fc8a900c6017c05f8927125e24c45ca8b8d0e6a1ce474786250f0e2c6c56b887b1efa333a05fcf7711523dfc2108f81017e21ea7c0c6db10f53dfe5c883371d5d3df643c85a50dd6106c6604f7791521e1c58d806300c2017c56b88c3172a3ddc43c8ccf0662104423d893712722e3439a8f7b8dd614244068f798f762e127bbc8c31152018c02f8e7510f53dd6312887a9ee721fc5c84f71907225627b7c3d711313db610d8b609ed7028404f83e30d6a3c3a7b4c9330146028425183d109f13d9e73d8b609ecb10a445d4f63886e22ea786cf0d17113d8647d88929ebf20345c64f5d81022c6c09280b102193d6e55b89f706912ae655c8abb15113d6619884209e77028404f839907420eb45b28b5d0d3a3c3e072813e9d1f1ff45c447879d1e3cec5cc87870e761bb443e888117222da434d8f3716ea3d345ae8f0f172a2e645c089010d223d3c449889912920f2c5b88b651eaf075c7aac4411ea71dfc45d8f519b56298a7a7c89311320f444aa4f4d8142027c0818f4b87ae04f279dc787010a020438c87230ed13a3e3c386230dda028404f8b1b00c6017c56b87530eba1cd444e8f3b1e9e2da47478b5d0d3a040c09b80d90cf6156c7a54e8f9e9e2da45c6889d0ea62e0439d8f43172224743498f4d16ea1f747a38a6512e22a744478399077e3a3c5b84f4f90fe3d0c5c84e8f814602844968e8e9e9b1a6431180a5013e2c6c56b85551a6215f408485291e97007c7a4c33910f53d1e48e86050d1e1dea7a2c337083d3d0e4938db09e3b030c78e4f4186a2299279fc0a1013e0e641d383bf16d22d74081869d02793cf60818da29e77017c03187530eba345c39a4f1d8a2619723c3c06300be1e1c3a9875d0e611e1e78e8b990f0e2e34771c0a5014621f47718b908f0f018c02f87870e621b543158b8117322de439d86ed1e722da479d8b751e6e3ba279dc90b0d063cac531896f149621f45c8863b0a2614845c2887b1e121efc1978f189e7322045cc4f37814a027c79ac5550d4a160a799c6a511313cc63438f2f83ae1dfa796c0cf06993cae34186050ef51e1e3c3878b1d2a224c5c849fb953e27ea794c21b0692355c6804f27869a18dc3dc4f258142027c791c103079e04f2790c10302793c7e02f8ad7020604240754d1d8146028468e4f1d80c6017c39c87490e6d3c6e49388949e33018456b8203046d3c5e099812b018138b67168a9c9e2b086c3dc4f13861a09d2788c927112525d631f8a5112ea27d46c2834a9e1f1e2c44940bf8102017c05f81689d132294042808300c223cc46387f108120abc1048e890fdd3c36419886e9e17148431d4f098146027c783c3d508d53c1638c86e09e0710440b34edb87a22da250cc3d50725) (ReplayFast.packedGroup 6 0x40ae4018c48a0531a9444d5027855a107a812c54d0cf5408e1198d3ea043153433b501f8eba23e280ec62b10f5406e0d9818703dd406619b8ffca02f0c8c43550158ffa3122801cc4b2006313a809c5570ced40462d08510a01f253430b8870a01b183c2bf500b8a6a1eea804c8ad0fe1401e45287f0a00b21d40cb88caa0072034623500191561fc27ffc80d18953ff612a838e9ff7096c1cb44bb8382071467b44b98976023425c4ff99562299438288bb02fa1dfa7fbc4ab19dd3fd6396872b00e13fce393872900e13fc627484db071d3fbe036806f08e13fb60e284bc9fd724bc4494fe986da0da40ca80ea9fcf128407f83909fcb229c4578c1a9fc7317c4548c0c9fc3304c2188c269fbf00c43df4fdd92363eaa525caaf149618ea7edc63b1fb3357c2b54fd59faa345c44e892f1072360c44988f30ece19a43e68e33807e38ca7ebc841095e23ca7eac89d0eca339a7e9c02d006219727e8c6831e153f3e10d8fcd8a4229d27e5c4b511e93f2616884709f8f0bbc4374fc58c461a6c32d4fc3896a3f063b388f49f7f2d440494fbd838219fa7dcc01b003a3ee2287c6e50dce143c2d4498d954e26327ddc5090b513e8e01680310cbd3e8647c88f1093a256253ac63b14ea1ee27cdc4ad072d3dee6af863a9ed7249c7d34f6986c61efa78fc2ad0fed3bd656b8b1b1de93be605280a31cb320c44364d2f8d6234ba667c9b70c75293654f8a4c955b16943f74a9d866e21ea539ca9f14e502fe1c0878701022c6c3158a9d17222ab44508e590d5202fc33f887b1eda39f205fcaad07022284315878710f6333c5b48ef90dd63e6c20b80bf1e713be63c383810c562ab4450887b199e2da4041806115ae2c6c04280630a1a16a47d180850a1a018c2d488431e7139665568a9d17223c441c0862b0f0e19dc55688a11df2333c43d49ad953e26b2667cf7b00fa14343754aad953a2e441c0862b0f0e020458d808500c62e546678679155a23ec72c89171202246c5c68b9916e2229c4788f69112e20cc1f38fa10219333e54e8b9100be018c34d86a10e712ab65568b69153a2e441c0862b0f0e020c040805f010a018c33c8f1f1f763dac05d8ccf02ce0d04375801d0b523bcc5cc8f3b108624cc25b88f8999f0e043c3862b0cee2b5c58d855b199d3dae1c08aad1ed53eee44088a717313ede4a488929ed72da479c862b1f6d3c7e1c08f1f153a2e443c3862b0cf22ab40408b1b1ed639f47798b991f6f229c43d4f8d929238a278fc787153a2e445568b69014a028402f80630e721ebc4988f38955b2a745c883810c561e1c3768aad0ed61c3c3508e5916f219e47a6894b1e3e2d745b88b9500c2017c7548b6507960cbc1b584771eff22bc43d4ea98882033c1d88ea91f552ab654e8b91070218ac3c3805f15ae018c37687390d3633dc33b8f4d02123ed45568b99114e3dfc074865d0a0e3e327bfc381114e18ac7174aad972a1a6c7a68b5d17022dc40eb88cf16e218ac041808115ae2c6c2ad807d003e21ec12d88af16da12f46f18431090a0e3c5568399155e3dfa7dac69b1f530f4444c4a33953e28ca54eca9d1d2925c634c89709f4721ec3f787f10b4a08247d14fa1803602e47724a9d9dd60e0454e8719172a3a3c74a838111562a7438c870f10a6220c3c388431e7623e47588958953b2a7475740bf8f0e02fa7cdc08100be3a4e05e8166953b0e0474988a10c561e1c54e81030cfe156c7c6c87b00fb2b5c58d807c9ef7020402f83370676059a54ec3811d2622843898a9d110618ac3c386bf0aaa19fc43d8f6d87161f2a749cb79153a1a041c0862b00be018c3768b950e721a7c3518b7516ba3abc74988ab1d1d3a4e7498e2f16c93a4e3ee89110772033c749888e9ebb006c2ad810d0cfd3cee42188f09c5f0cbc43d4a9d9d5e1e1c1c0862b0cf2042433b8a9d172a2b5c58d855b003e0ce43fe89d3171135de56b8b1b1dea21ea68ec80317112a7668e83810c561e1c37687130e322e045bc8685123a35dc54e8a9f14ca247443e887f0cf219dc5cc8b690aaa3dec0818b7516e22d7430281d70f0935de342888f10fa21fc33c8b9916d23dec0818f8c9a3b1f747d48b7487031e1c05280a100be018c68e83810e621cdc7cd8fa113df3ba45cc43819f6a1e1c68e8381170a1c8c5c08fb7172235dc5c6887d173222743e880a3013e2b5c58d80630c463cec33b867912e2156c5ba853d0d1e197471780c301622a6c00f8aaf10f627bc10383390666080c7ae8b6505063db41a64d779f6e2e446bb8fb49b0724a46c14fb9868221ea76dcfa51429260605180a108fa260476d84f89303028c05089809f6f0e0468e878700be2b5c031862319ee226433b8f370ab614f432e80b1024a3d741e580e89f6b2e541c08b851f6720345c680a50146200c436883117113ec67d88b849ebf24d47af4fb1928e3d7a7d6c24f0f91325e6da888e8703347402f8063192e1cd41c087369e7f22b415787f292df22b443d43818c461e1c05280a10f5e23ec5ca8083010a1bb433c896f173221f44408b9116d2251c4a58f4d1e122dc45ae889916c20eec1e5838707022d943e4887b1f56214455888ad0f7a2a7c5b6820d13e234124b7c7870c4619e433b80a501421ebc47d8b950dda24c449a893912de2e445c68b7116da21fc79f8fad1bc62da455881030aaa)) (q (ReplayFast.packedGroup 6 0x430e3b28767002d43062f385f10b0542fe23f8431099d42f61569008a177180c2fe8ccaa17315e443650b781ce11941b550b597fa200c5fd50b3837e05a2858c3c1008a09da857cc6b0de2317a856cc750fb22f4a855c1b903dd42a617b82fb0415429e12c87cea14b17c42f68510a14701a403287351f454286020803d0cf5427e0eb8780a13b318c3788c56a13712142488bf0a13331f44018c74a12f22045f75085a10a31dc4018c6e9fbf00bc7ef50958c0a01142b65093805e00b41b65091866621ea847c62710f54236846908f0d1e1a545d5508f986a1a4c5d2508d98ce2ecc3488c3ca11714a42be50898faa1f7c6384053813e014a843d08717760e945cd508787760e8c5cf50858ffa42064068c6ca0ef00340078340a073007410485a70ff13dde7ae87350cad3d7632e81970cad39b619a862910f537f6084839096b30b243f84b55943a1bc452f4b519ec62d364068be2969300bc01683709687010401f87ce967f300452d8205071d2c6e1008b1a9677086c68246d38da61fba59bc36d06d60b4c11c4b338a7a195a597c3af1657086c1a44b2788fe0e8c2674b238d62226258fc1d70776135a58dc2cb046d2c4e4a28e6c95f718b47ae4acf915e3dda55dc8a12101007e585801e953f2bdc54f4a9795de2a5a543cae7150d29ae5898a6a94bf2bfc52f4a5b961e296a52bcb1714ad29565838a5494872bcc5214a4195c6290251ecadb1479288656f8a20943f2bac50f4a1d95f62872557c4971bf9024e56b8092941b2b5c506403b805600ea554c02f20712a9e175907680a700ac029404f8056013a028c02b00a1012604b8048808f025c023404b812e012a024c0330091011e0198046809700cc0254093959e024a00bc0170125005600a80928027004c049401f969a007a54fcb3b003d2a5e599801e950f2cac00f4a6b96aa007a52fcb43003d296e5a8801e94af2d6400f4a559692007a521cb37003d2906593801e947b2c7c00f4a219646007a50fcb2f003d287659f801e941b2c6c00f40898112007a043c087003d0106020801e807f00fc00f403b8076007a045c08b003d00f601e801e80bb283402e400b941a002a4d4ca0d135101fe52f807e9387297c4e14987950e261a4b5ca8712d5259e543896692c72a5c4b149cb952e272a4d2ca971349267654b899c92ff2a5c4bf4a1b955228f24f1caa913c5278655389e0939f2a9c4e749a1954e26824caca9f1329262e54f898a8a0b2abc28241fd955e07f2057caaf015d281e5578a5694032abc50049c7957629520d8ca1b0361271650d8a069367286c4d9499394d6264a4deca6b14b5178652185e0933329042f04505943a14124caca1f0a09264e510850483fb27140fe498b938e07f20d8c9bd036102be4cc80ae80ff265403f4987932601fa02ec98b00b926164c2805c92d7261c02e400b92d6002a4b3c9670015258e4b1800a99e322b46784f298fb63ca2841c8ad1e3d399600b8e649c7b228471e4e63802e398a7aec0171eb93dde3198f769cd3010473450819286393a802c19520093df64558f7c9d13249c744507f914623227fbc0411fed3fee19c8ffa9fcf0f3c7f34e39926e38e26fec8a31bf933ce0208cf281ef00d407b431181360c42187c09b061d076604c81d883bb02640ee41db8132076a069c02501a5035601280d48443009c110421f804e087a07cc03501f1091601b8244849300dc124454b8072152a2a4c0390a91149601485248a4f00a42934ce7913a339a65dc8ab197501260118048808f008c0234609813a1822303c09d0c0d012e011804a99d721dc675507d914a21ea81cc2cb207141ee49f8dd8a0f30f7469f5077814641da811c3d92045345649f8d149e9b1aa47a64d79914a35e2733c0311ccd38ee48e8e3a9cfb00f473e461f814a187a29fc0310a7d014e01d805299bf22a466f4621814a188230cc0a50c311876052861c8c37029430d40e9805a03a2076c02d01d903ae01680ea81df00b4077432781460c9a192c0a306490cae051832a865b028c19641ed814207b20f9c0a103e5013e01d804e83eb02840fa4051807601420f7c0a103dd33be0208cee821b00f4086425f807e097a29dc0310a7503c601680f08653028c194423f805e08fa0f8c0a103e133064558cc08a8300c42a0453d806214f22a1c0310a8508f6017823c847300bc11c423b805e08ea11bc02f046d406e050901aa07700b481d4fbb8b863eea7f1cfe51fc511d60188474a0ef0b24194507583ae0ec4268507383321ce4838c06f08f541be2ae87cea0db168c3f7506b8bea179c438506990d617a443950678b4621143f7506590722572548c5070f952a065488a80a0c740546255061848215143e5505f84620a3282ec5350f7d416e1a489f1953e27c253ecaaf14f941660c384f4a0af1fbc82ac5c30f75414e0df8420a0a318543d6504f854a107a2fbc55d0bed26364c6807ea09b1d4c47a504b83921e12824c56d0ade13fc29350478e0a112445d5045819611241a5498980ba297c4c450438de2310a3d2c7a510e541063dd85130ac92a3e5478a9114cd3ffe7ff8c4692bf257c005498380ba260c4f44a25952e289281fc0c3069540f635e889aa07702cc0c480eea073080411e50378dda232a81ac207040a107a819c821206315143e3502f908623e2816c88117e9) (q (ReplayFast.packedGroup 6 0x5340a480d28ad334b42b4514b879e452a94fc3b11d154a76283853ca5371894387865aa5331fec5fe529788520d2294ac89f1a8d4a4e35b8892a5231d543a8916ca51f1fec5e5528d806600dc5a2928b843609ca944c0cf1c994a1e04e809b10c14a1605080a5017e1eb2941d19304362e0a940c71315a149fe0d081dca4fb063c3d852799fbe49aa939d27924e549ee016803115ee1c8c3305279814202943c387b0a4ef1c8c93ac6230cb53c8e0f586a31e4549ce05080a50f5d49c613b827305b60c42937c05d148d49b636886c9029a052437a8cbea36b10d48da4cc5886645cc1a68cc51d6d49ae44f8b12a4d30edc1d78c2aa4cf10ac89551bb8c4646ea65bc69f196d49961dd91dea4c71c1421d88ba8a4f149c5128984a4c329947fc91311d6d497e1dd81d709a9497644f920b0fe1496e32b92598a12495e2e1853ca3af12148eb5255901a31d2929cf510f0149468e58f62a49f14dc3df524d92fe2612925c4d7249325dc53646038bfa180c0e784811995491e061865ea48b1fec63e52438c461a6432b5241930a289482440f7815203da91fc69d0cb548f631287190cb548ee44f88caa47320346305237994e3d8a91ac3b51d1548ce29b865ca46320345d6521199ee3f140589210a45f1a442b2522d9ec63d443bd50bb813a42ea915c80d186d48a640c8eb6a44f0ec48cf5223808a488a912c6bd11313d2e08186a91e95488e8b3856d0a2a152a910c33b06722a5a90fc6a5196d48764e38a60a4370ed476184331991486624291058856441290bc5e50c394856214834aa4271ac48dd52118d3618947e2865723d603a42838e810dc601b445585eb0b5147ce8f986e0933b2674069520f8f82483658d87f6a4172c6c3de5209a3661462903c55b14b54816319833b10f547ee30291faa3fb1bcc8fe52038ff631e2900c48523ff10ac83a51fd82921b2a8fdc7e122cd47e6022856aa3ef06fc06051f5a3d61ba28f9c1bf0dd1261e0ec8987138116de3c185b70efd47c612e87cea3df03cc08f51ed8b0e1fba8f5c189016603a28f4ca01142143ae01c803321d62cd28f3c5450ad94796107834c9d8710d476151e387fe0a3c800443988720aec1ff51e1905643f28efc48523b147762e08618a3b718ac8cc51d98862475e0eb84d0a3ab2d940098017002a2902821c6ff2085474e0c9813ea3a310041a589f114051c2e385896b14b9473e00a8a20a39b005452d51cb956a4726534877ea2631c0c89851c38d3a470a8e3c32110e547162fd8782a387040c1c88da3072a0ce419d86570a0e00fa8e0c0c31f89000601280230002047a8dfc103027546f64fa8e1d023d46ee29b8656a373083c65f51b78a62195a8dac0d1069d46ce064863e8a33263428c8caea3632f944118be6a35f033409151ad8dda10a446451ab83ae2e7228cceb70a32257a8d4cc651046318a8d3d15b2291469605680f88ef327d470e8d6d13e628d40678687008a14847858e4d0ef215ba8d1c98d195e26444b18eb722b614628d0c205055d366e0798d9aa33f10ac8bd519d985e11fc602519b86720cec52b51998206000a8cbc62b232a096c33f875b22d9000e3538002a32b096c2ae916ca327025c04d8276a323050437242df85be0ba4137518f931a32bc75b915b0a4618f228cc5190c7546365318f2aa3172da48c4cf4d16b9461e637882318d9461661388231851460e1f383d1173d4606290863ca2ff2b6c8aec3e722b945f635e8892a2f7033c83a91799c4a0d2a8bbc2a3200145d621581cf09a145ce21a917181a20d2a727c8a11c9d45be1e78bb4a2db005c009803ea2d716cc3f6516996361fc28b3c0450add459645587ee9dbb228476e51638bda3eea8b0c2d3046d457e41887c6a2bb1aa444b515b8e021bf46645159946a26ba8abc521149a18ea8aac0cf1aca45228a9c6fd226145463ed8d00a29f3cac5d8514d8c0a1a443bd514b820604e28a4c6871d39451e0678b9aa28b26448a1c9a501f145060818d30a27f1fec62c513d94e2389c3dc8f1d069944ee311869d2273040c33c513781863e4a89ac69d0cad44ce1068ebea26317fc3bd5041946a4102897c5130f7544b673c8618a2570c34267512990ee449e1e7912582060e42219c4332247085c1a4512184ee09d40fc8248a23f0c3458f4e6b913e39ac7fa88c4a2074474302910317fd447660e83d117e5446e63b8605187139ae44f88c705a60b343e087f10fee14c42f78e6aa23325cc31d51179406296488ace8707fd444e2898c9aa2230664398510f84be44360ff87bca21725dc5625109841a1ef2883c5fb1995441618683af099d440e1e88c28a203189c2988510a1ff179430c50fd860a218287dc4950926332a87ccb0f1722439c63c50f793060c4287ac6b521e70f5c44b50f1829a32fa877c6b521c943b643b88c4a1d718142b650e9813a02643c150e7913e435c3958247118d2df65be80170026005450e50e587ce225a871c7fb190143860d080ad02e6053a86fc3d71129437667c85110b96231286dc6ed118943660ec896b1381435e44f88c4a1ab1bf4291863aa1a71bbc31f50d1949a2962867c77b0bf221a2866d0cd077a0ecc5dc50cd977e0edc5ec50cba1960eac1db8bd4a1972ee41d08bbaa19310ac5974e419c82319a3fac29f0fe9431e32e85070cf5431663386f118b5) (ReplayFast.packedGroup 6 0x44007800d06a6296c43b887d10fe2c5c543883926aa23e496a876701264d5e12e87c8a6ab0034008800f06a6296c43f8a8710fa2c5c43c88e7096612d41c4867f0aba024a9a9c803160d4d3e4188e42a6973f7c58152fd8022003c006835314b64bf49a2c87d162d4bf697e8877269e4d149a5887726a320fc3b288f0a69f21dc6e25077893a128c83b4b49805600bc5a4534d838a06fc211534b81263f5c2599076a6931d5c67353478eb2024a9a2c4b1096a41da9a1c011001e00341a9934190fa296a97ec011001e00341a98a5b065e366e43f8ae696930c8c1464871908220fc04943539b362b8c198887116920d4c97e806700ca24ec4a48476a5fb21c444a43539b362b8c4388b4908520cbc97e8af710ee21e456b8011001e003400f8353152e119c535933f15fe1bfc48b88bb156a29a49a08b1725a624cc44b86a515e63cac39d8e6911ea19fc2538e7ca683366c571832f26294cfe3509217929638a21a9cd9b15c60cbc573887116920cc40328067098611dc1a9932c90e3366c571832f15ce0cc457592fd15ee0044007800d07c60f841ee8a3d14422bbc23f92170d021a943508af31ca62bfc7ef8b030a4221c400f8923061a181492f9167267334ac50b4871a42e1a946cd8ae307c21a84448832f15ce0f7403380691b8e186499c8871267b1f241768324a67320e499652178022003c0068fdf11262c0c90b893d128e4c3c5355217a5fa2bdc7ef8b03112623ec6cd8ae3065e2b9c1988aeb07ba2bbc23f8011001e00341f08a2107c628f490b892f265b220458b521795fe1a1c008800f001a007c90b830d0faa2bcc92f8605265301142908a13146615ba8d6c065005a00ac98e4d9b801a003c008932914d646b46cd8adb0d52249c58b889907ae4c564408ae69b374bf457b8d9b265a1a9498a8af2a65b00340078011265229ac8d6893d12764cb490b8a42a65b366c97e8af7262b00bc29093149b3700bc98a92fd15ee00340078011265229ac8d6893b127a24fc57783b1019e4cb4579933915fe366c448933b14421de610d877906994cee033802b005e0a2414682ed0651366e97e8af7001a003c008932914d646b449e8aff0d0e033c49f8aef03ae23ec49d801f07624cb45798605131e1bb443b8d9b13ea3c041a54d9b90f23874534811d1b361e0a99cc011001e00349948a6b235a24ec00f893d1fbe2c0c3e98a43265b1a9490b51ad91261a8457f8011001a003c3548a3d112a4bf457b8fdf16061a043528399019e4ca45358af30a4246b49968adf07ca2bbc0eb933b2672007a99dc89525fa2bdc7ef8b0311261a0435283990022003400786a9147a033c9948a6b15e614848d6932d15be0f5457383e515de1a8457f88771faa2c5c245890f1b0a45ea99cc8770c0a248c86d898ea35b21dc53b8a791ada27dc1a591ad0c794cde354933587d2225a999c011001e00344a3930ea66323cc997c7670eca129404951bf805a00ac8df5329a5fa2bdc1a18011001e00347ef8b0326520e6444c88950d021a9435486a111f62bcc51e8aff0a420e7c1d880cf0dfe2a1c54b863d066e25245268aeb003e2ac45a85329806200ac994932b8d4a15542c053299fbe2c0c97e8af715e6148499489f313ea336c6b6932b265e2b7c99888990d021a8431e86ff15fd4cc697e8af710ee21e4008800f001a0fa41ea8a3d0d1618f437686f70dfe287457f87490dca1a849678678a65f3f7c58192fd15ee4cb657985210436394c3dc532b95e63f7c58192fd15ee0044007800d019e2b6c354889907ce0fa45778a2108823ca2994cfdf16064bf457b8011001e003499480cf15b61aa444c83e707d22bbc510844116554ca67ef8b0300560044007800d005e0d2c1a6844104362a5c56f83e5051a0c8c9875327901a29aa8ded1bd06994c267ef9308a64b0c3459353238d762262990c94b1a914c7e49e8894a63b04fc09d81b503e1485e018802b00d2160490b8584a637075c74e931992e61dfa98bca87065e2b8a98ac7bd16054c4e10d8a74a623127449988f4a61f203400f530d9ac618ea985c5230a3632fa984c80d16054c1e49f88c4a60b211496253038bda1ba21a9d07706a63c6a980c1bd096d4bfe007800d08ce115c1a052fd90f21a6c7e952fba492134297cc13525ef06e40f852f583e204d2979c69724e94bc61f192ef81ca0daa976c46d08de01c2681c8c7118a11b42378d029b13231c46287bd03323622528ca510c814bae21082cd084d4ba632e8c50a5cf0c343ef8860a5cb22b443d80b5067a0102971c44503a2135a970c1b903d94b7e45484ad083d297e5c080150026297a65ec21519794b761e5838e8bb700e466485daa5b710dc37b8d60a5b3358c31f52d787b634fa96ac765109a23e2969c93322b94b4649c904ca59f06ec08645db8bb64b360d78caea59709541ea8288a59303141a5505b88820ec482d52c7929235226f3c65b0cba06646f352c590ee1fba961c015002e00f2960c1eb027d4afe29d87c2a57b20c43e452bb841a341295cc6ad146d4ade16787bca56b14e43dd52b3813a025c2b78b72a563144c92352af8c2a1ec2956c0b101d14aae190886e9adf25046b74ce599ca0d2a954c1fb05720a62953c7d117910dee012802306f634dc8de8ad8a54b252c51b52a38ffa31e28a5c1eb229527164e28ab6a543))))) (q (q (q (ReplayFast.packedGroup 6 0x1d643a69380a72b0aac2578426a7271aec6d65391913e21ea940c93d25014e3e2208903099d46e610b91b8a2e310fc8b8538d9146232a9c5c1c9026d3b061cd847f1d814e2617b809310920ac256bcae70022003c0068ad726f54e1e1448adea6fb07e465f4ad795ce1374577839b0022003c006937d15fe2b5c5359383270b4dfc54f53838882033c37f86871ac1217e57f8011001e003442f8b5495af4df457f810f15ce1374577839b15ae0194008800f00d200349bf8af727064e1458b89271faa227400f892322f6489c2148a1f11921cc4315875d11e223d42588cef021a19fa9c2c00d0022003c9c286a515e64e0c9be8aff26fe2bdc34380cf09ba2bbc0eb8ae70736243c8bd92270852287c45188c715de0044007800d1276224400f933b14420c3472684d51c3a285a9c2cae71126249c996538389ba2bbc573835300ca0044007800d08fa11fc2458a1f162e228c49388f311ea1d743b28767270342cc04982f7084d4dfe34d92c0a6fb1a84573889312624cb29bccad1143946063459180a6db1a849b5c93d11251de60678778a6cf252444d5365843645429aac25f0f9d4d2e416898ca68702ac0a75331806200ac30b869f0b094cbe018802d262f1c6497fc6250cbd28264b58a089c27250c70944dd95ce1374996527b801a00440078a9f0d5e49ea960c6231fa53f0635d92c090bf0044007800d0dfe4d543128a9e89bb1374997800d001e004497f84dd1f822b9c42f937aa1470aac049485f801a003c008893310be25744798a4115d621d4453934b0ea60034008800f143a217c5208a6b21462bfa97fcfc109ba33fe496889d266113767e08ae70022003c006931709ba3e9c53544dd801e003400892ff14824d0c57f8cff09b94d8645386e499ff0e841cf8b0f19fe2b6a26ed34315fe4c5c9ad88f7001e003400892ff148223c445384dd26f54d7e3fe801e89bb0034008800f143a22cc24e8aeb19fe28f426e868126bd13760328031005a01a432e88970e6e13743d5535f8d5a4bf457b4cff87ce33fa9a1d31726b6003c006801125fe29049a59342a6b721d4478534b87320e8444a8b0ea6871dac459931711ee1274575800f001a004497f8a4110fe2c3c47888a7143a428e8518af726861a1c8bf5343a5b6033c8bf5317801e0034008893326f54bfe1a9802d005e0db41b792ff09b223da7e0cae70022003c0068e5120ee3f049bd444b92d6282422552ff86a600b4017836d09d20dba7e0c4a712663f0297ec0cf25b5217e1a9802d005e217a83bc00d0022003c4528b07113a29ac018802f0f82200c5814e51909e21340494d8b86a600b4017846706dd217e1ee836c8c07114420f437f8022003c00686ed0dc22d521a9c011001e00341a98a5b25fa007c1bf891f120a2a5c58b92ff1fbe2c0c008800f001a0d4c52d92fd003e0dfc48e8aff120a2c5c48f8a9726c20cbc66990770eae1d64049884b0ff62c1a1bfc031005e3944007800d00224df4543832f14820d4c52d8d8b15fe4d7c9ad8a9b1c4e0cdc575936715de3afc10e837f25fa007c9a186ed154629a46ae87b710be4d9431d8af686ff003c006801126fa2a1c1978a41066e2bac9b38aef08564c5c1bf8d8b15fe4d7c9ad8aa512ee2a847d2934b25fa007c56a8acd0042135c43084cf03aa180a9b3c011001e00349be8a8726da4d829b1c2f1064d4bd62f5809286ff0034008800f26fa2a1c9b5882126861bb46c58aff26be4d6c5528977001a0044007937d150e0cdc575832f14824d849a5835314b621dc43e936d162e2bbc215837f147a41d4716847d26c50dfe0068011001e0d4c52d887d162e4df4543936126da4d0c3768d8b15fe4d7c9ad8aa314d24bf400f887710f2040c8cc92f515e60dfc7a393638e7623e29a1c00d0022003c9be8a8726c24db40068011001e4df45438337065e4d8443b806700ca4d0a8bac48322e941de9b08877125a41dc47952f59b1621dc032802d00564bd409a92f711f14bd66c5800d0022003c9be8a8700ca00b401592f4a68711c446552f5896a0e2497a4d8ba6c221dc6c593431189362e0068011001e4df45438d8b15b60044007800d06a6296c43e8b1702061d4c9b15343a6c224ac9a18b16a6b70044007800d06a6296c9be8a8726964dac4474d8ba6ce2bdc008800f001a0d4c52d937d150e0cbc520934b07724d6c067888f1b164de29bec011001e00341a9937b90fe296a9bcc6ed0c7d4dde4a288c6a6eb13540be84cea6e724ac7d3536390f24d8a9b2d35f10f200c40168fd30cbe1bb43c281d726c94dc620782aea5ff4d8443b92ff1ba94d86008800f001a4d829b7c74d11e94db61978011001e00341a98a5b10ee21f458b892d19a641dc3b3876511e6213c049535b8022003c006835314b621e4018802d0d021a349ad536b801e0034008832f14820d4c52d83b715be0ee456d9317152e0e6443e8b1720ee09540818394a6d3094424f8394a6cf0044007800d10f200c4016865f0e464d829a5c011001e003497e801f06a6296c3e8934aa6cb1a7456d5361a6c229aa9b1c6a30cf14d86008800f001a4bf4984d309003d4c5e008800f001a0d4c52d83b3074e4c5a9afc011001e00341a98a5b10f200c401686810d0a4d6a9aec5a301254d6e32e8a9ea6b30aac3f853558022003c00686ed0dfe3e8c54f52fda5fa) (ReplayFast.packedGroup 6 0x3f7c5818a3511321a94579933b0a421f4c8b38a20a7c300c40158011001e00343c293df8bf2181452186a50b094f76007800d00224f34520837f15ee2bbc9de93d5270628f29eccf511f554cce9998a6a86ff4dfc1bf5387895a25721bfc031005a0dfc7e9c6230d2e19727d1c48f19950dfe008800d001e296c9ec8a3d15de2bfc1bf800f001a00449e68a41277a3f7c58184dd06a60e441c9847d1f4629ac22090751426382c44787d904aa2b7a1bfcaff0022003400793d9147a4f345208aef277a3f7c58184dd005600bc1bf847d071a3e8c535844120ea284c705888f0fb24e1a7d1c47d0c464ef47ef8b0309ba0044007800d265e3f4c7d18a1d0d321bb457987d7111e38b4552873f12ee2c5c8ff84ad143d0dfe26e800d0022003c9e693d915fe042c3118a3d15de075c9ed8aa314d20dfc535932f1fa63e8c50e86990cd61bb4579877f0f0a1cfc3028b1716162d5644e892911e90dfe54d8dab001e00340088a4115de019c03288b308f60dfc5aa8e8ca7b74ef47ef8b0309ba0d4c44787d91ffa2b7a1bfc4410c462bfc7ef8b0306a60044007800d15362a946d58977100641d452a88ab27b6287c20f82ab0126168c3ad837f1f554f6e032800d07ea12146f18167162e1bb43ae8e80a7b31a748df84dca7af3a3453553279fbe2c0c008800f001a24fc99353bd87320044007800d277a2c3c9e68a4127ae28f41da93d2a7af4ef4587839927ab137435491bea7a74f2c56f53d1926622529e7c5f501254e76497939ca79b0d4c84953cb89ba00ac01792caa77b0e6426e802b005e4ef49e1cadf04aa0a229ded3bd09ba0044007800d077a4f0c54b53bd89ba0e641a98011001e00347fe839114420f040818adaa1474ef485153c995be4f1e26e835310fa2c5c2518ffca78b13749e1c4a326894f061b68ae2a77f1b842fa87eea77b21243b088f8a7770e3433f53b985de0ca29dbc3cf020625829dac1030d46044a9d9c4ad11f14ec625984b501254eae26e8011001e003448f8905123a2a5c58b8aff0ea6334a9d3c1d7019e04729d0c89d11e54e76499933aa70336ac508537b89ba0d4c3e78673072d4cb62148aef09ba019c032847d095a12cc25a84d108ee024c0eb934915fd4c563f483fe92b70d0c55289771536389c5778011001e0034510888309ba090498a847d12b54c5626e8353071e0e5c08183f292b712b4575842b12b63afa8e4c937094623ca729c2e705b6133a573c5d30c11198e28a8cbe89bb2b9c008800f001a4dec99686812756198c57184dd15de2b9c1a9802d0022003c006802f06da0dbc1f083e3112210a45108a3d262a007c1868e5308fa11fc2459381143e2c5c57f93af1152075c4918a6b11ea135c42f873b2392285a729c011001e003498a801f0cc62b8c1a9802d005e0db41f18a3d07c228841b78429265a1a049d584dd15de4dfc35086a515ee2bfc5798e5303ae248c022860509a2284c50b89ad146629a409193a70add4c569ce9315162d4e76008800d001e198c5718353005a00bc1b683e3147a0dbc214932d11224eac26e8aef00ce01943508fd515fe29ac23b81d712364e84832847d09a14cb6573887f11022c3c58b932d1fd62c2a996cae710fe2c3c0068011001e220458b866315c60d4c016802f06da0f8451083e3147a36b457f836f085213745778923061a2c7c5088dab273a249c9968a6aa73b2b9c43f939ca75f0d4c016802f275b11741b75381801a00440078ae709ba2bbc23f8a1f09162c5c454893127014d1e3ab9346a7371a3456d939b0ea621c47d353ab8cc62b8c1a9839921254ea637b88baa74f18e43c253a59276224a9d0ca111b564cb642f88baa5ef1bdc31f51ad861a18144305123887a448a88ac43d06920af615e84ce9b37227449388c695af246c37f8f628cc72b5c56d8ae70022003c00693a109ba2b5c56d8d9b0cc604040468aef15ce0194016802b0022003c006813703924bdc0db81b31c064c5458b88f511f223ec88a8ec1235a287a88ac66315ae2b6c080802b005a04dc0db806509ba366c97b8e03262a2c5c47a88fb11f2445457b8aff001a004400786790c56287437781b3011a2b9c5088dab235a2bac7b18a6b124e4dea8d6c35300ce003c213884305614456032802d00561a743118acd826e4bdc33c466395ce4cb426e8d9b15fe2b9c5778ad5159a00440078021001a46b439d875d143a198c44e88a9114a29ac5758b07123611045aa8fab08fe2aac6a089c72229198e1a98ad715b613746cd806503e246b4331887aa7470aac2134663805a00ac3318671026d4e26491892116163f5458751ada35a4e24573524da49a011a9c4c87f161e39447b551ad89ba366c03281f115ae2b6c573834300ce0044007800d14d611ec9c491ad27431aa49bd539f9992268a8d6c4dd1b362b5c56d8ae7005a00ac008800f001a46b409b80f326f6137457784411b362bfc48d8ad715b62b9c008800f001a4dfc1f48af714421bfc7ee839b15622adc4f889fb12ee0d244ad837ca73b224c587538989ba2bbc573835300ce0044007800d08fa11fc50f88a9083e4e2447c539b8d4600b401581e1020204da9ccca111b563eaa6cdcae71b364cb29cbc2fd097d366e56b8adb001a004400793931b36296a9c0c4dd15de2b9c1a980650022003c006847d08fe23d44798a1f0eae)) (q (ReplayFast.packedGroup 6 0x1374008800f001a20344018b0b14aa20c41fc937f07e528760068011001e3f7c58184dd00d24ef454b83d1079a296c51087d90436223c54d8e27069210a4008800f001a01a426e8a9707a2296c50e8a6b268a41dc6ea4d759286231a50ed3bd0022003c006806909ba0f4452d8fdf16060f3451087d9111e2a6c5038e271676287c24b800d0022003c7ef8b031676287c2148353117220344018f6516162954210841f1062050415587ef0b0e1b3c50e816326b9217e7ef8b0300d24ef426e8011001e003442f8a9707a20f3452d8a210fb22b7e4478a9b1c4e3a0a42fc0cf1fbe2c0c1a1810f00d24ef4018802b0022003c00684c310be10f49d889f31c4e3e946ef8a1115364f0c51083f306122c7c6b38aff14861adc2c285f90c2e4f1c00f485f819e3f7c58193bd15be086c6b280cf10be19026b3c5211ace4d9242fcfdf16062b7c26180690686043c13083f30022003c006852114863a743768d750d6e224457f885f0dde4de45354d75819e3f7c58193bd15be086c26180690686043c13083f3002200340078521148635d454589d7006200ac2c285f9278e2c2c30b8aff27064e9453553c79fbe2c0c10d93bd061a1f54430826f278b20846a2532b806200ac99553c1927a4a4a56fd3bd15be4f0c54d8aa31c3a4f029e1c011001e003426e806907aa296c12a93bd1fbe2c0c44787d10fae21f45858a430aaa34e458b53c1819e3f7c5818ad5006200ac008800f0042003471391711b66148c2908cc9148625f40258555024616040eb869f15fd4ec621e821d068d4e7608593478ebe19e299dc011001e0034376872327ad4c9e82d8ab08363052c24181b0a61f1dac42f52f58f361b9294bc42b15c60d4c016802f212710a41b74f659fbe2c0c008800f001a2cec4018a1f115a2952728c10b072d024e5218699258101a603493bd1fbe2c0c26e83530022003c0068f6501262c5c2518391252e28849e88a5b27b62a6c71392f51ca222a48498aeb16762902728c8f311ea070c72852f59fbe2c0c008800f001a24dc987529780d2024c58b9297161e4e746e95297a78e01a2049cf651fbe2c0c008800f001a4c3c04980690022003c00693410d4a4d9a7b2c0690022003c0068a6b11922c5c6fd9340919313741a984a319a623240e18390919313741a984a319a624b444e838f11e60bec9e7436795fe3f7c581800f001a00449e68a410a424f2c510821b06ce29dc53c8d6d13ee18ec37686ef0dfe287453588a1127e4a5c46443679fbe4d94581409380d2024c5878d21001a003c0088069003e4c9c44a409380d24f2404993cd15c5024e5798367277a3f7c58187d7111e2a846ef8a9b14e201a47b28fdf1606086c57987d709ba0d4c008800f001a4bd4583880314d6250c9e28391071e090412e826f060241a427c81b501254bd60068011001e3f7c5818af30a422a7c3eb8af309ba20c43e4824104e6011456d869d237d3d967ef8f1516053ad62fc830110d90d9e9de8fdf16061f5c4478a9b1c4e01a4008800f001a007c9e68a4104361fec406836686ff145c3dc4367801a00440078a5514d6227c006800f002229ac52083490852231c43e892d162d01a61a9802d005e01a45798eb5278101a65778011001e003497a8a5b06ce007c99d8a21277a3f7c58187d1111e2a847d28aa512ee4f7458b8011001e003400f830d1fbe2c0c018802b00d215542bf85810bf21a7c35392e715fe187451e87fb101a208492f85e714aa29ac23e889f11f10d9e1b38aeb15de003c0068011279a290421592f514b63f7c581837f15ee4ef426e83531d6a290c7b293b127b60e441c78a9b1c4e43241a58adf019e09449a38adaa763003c006801125ea296c9a293a7a76213727b2c03100564f8a1b3c353006200b40158011001e00340178f6506ce290475a8a4326622bfc9d393c327c7183c2a8857ea74f0044007800d25ea296c1bf8af715de4ef426e835327b60e445518e1d274d4f0e26e84ab0952024a75ac011001e003497a8a5b06fe2bdc9de8fdf16061374015802f0fae223c54d8a711d6a4f0a9f0c0f319d13d9626e83531eca228c9ee8b17095a24a41c888f311ea070c43853df8c2221a29d3c4dd0022003c00680f302064e9c51e530983ae04727b2cf6527ba2c5a7b2c00d001e004453592f514b60dfc57b84dd095a4c249ed8aff15361bfc6d58f64a7bb0044006800f25ea4d029a3c0ff01254c2649a93469d6b3f7c75a8b02a5eb0044007800d25ea2bfc984931f14d54c2697a8aff001e003400893dd128e4c229eed2f515fe1a8444d534789ba0d4c25688a912ba0e3c47a82fb268d4bd697a93d515b54bd697a8b17001e003400893cd148213741bf8af715de4ef41a993dd07224e0c5358927113a225c33588f4a7bb137423e84ad244e2baa97ad2f511294f4e0e78ccaa5eb0044007800d27ba29ac49d801f279a290426e837f15ee2bbc9de835327aa28f406781d725ea299453689ad12ee0474079839108fa135418693d2a5eb2bbc008800d001e4f5451e81d727ba29ac49d801f006200ac9f092f527be1e0a97ac35309ba0034007801127ba29ac1bf8af70dde287431588a10dda2bbc9ea8a3d03ae4f3452080cf12764ef439d876d1b3e1b849f189af142a047490080f3143e0e4433f816309524bd29f1c011001a003c9ea8a3d003e) (ReplayFast.packedGroup 6 0xb349b84adb801a00fc02087ca94831a6c85048c98e4637a2438c2cb055d217e0c981ee8bab06340b444dd831e0daa1b3c5d525990d4e1b5836f07c208e210cc00d24d5019e291851b1979019610c8211197d00c61e68497203100be10a834c804323ec44a4011819e359a007c6b726cd003601088fb09ba019c0328011001e00340188aff10be2c2c0178a6b1226246c4808b0f152e2c5c1e884a3279a4f541a981ef10e213d44ae8478805f00c457f8021005e2bbc4879389162d00be0068011001e217c585803115fe008426e802f14b6241c58b8cd30ece21c467f402f801e00340088d8b1482217c5858031005e008447d84dd26fe0f4457b8da122fe2d245798367076a288242fc03115fe13740108011001e003448e89171246242c5878a6b152e2c5c1e888c88063003c0068011004223ec018801f10be0084008800f001a24449d58a6a86a713741a984a112b7042c1c8403180220034007895b14b64d140078011001a00c454b802111f613743a98f8a92b70044006800f09ba00c454b802111f61a8451b403189ba008447d8fdf16060044007800d006229ac48a8b0f26fe1a849988af71c0a2bcc520844112b6288450ec3af1e51256e01088fb09ba0f5444d4031804223ec0188b171212217e587857d8d42224a018c02111f622748269349274d00be01088fb09ba0044007800d0d0200bc56d803114b646fc1e78aef122a247c490890914d62c2c57f8b17273649ea018c02f15b61a0401088fb21e61372017c011001e00340178af70d161a34521932b161d00b625192d08057252c95c402180421a0426e8031005a00ac008800f001a217c4ad8a5b0d121a343428a4315b62bfc08181370aaa19f43ca857c92b7217c0108a1d12b62bfa50ec4dd0d0e2b6c1eb93d492b70084340895b1fbe2c0c008800f001a225c49e933292b7217c01084dd0022003c00683d7147a1a2c9958a4290bf00340078011004200bc54f4069a46e3412017c6812581008626e8011001e0034034802115b60f5c52d802f2689024e456884726b100be0068011001e3f7c58184dd00d2008456d83c914820f4c510821b079e2bbc1eb8a5b277a1f644478a9b1c4e3afc50f835300ce019425688a9005e2c2c41c906511f224a4535847b25be0de485981bf26a622a426e84ad214500be0068011001e3f7c58184dd00d2008456d83c914820f4c510821b079e2bbc1eb8a5b277a1f644478aa11bbe0c344ad826e8043137403493bd1fbe2c0c008800f001a024c57183cb078a0f1c52d8aef14421f644478aa512ee00849d78aeb252e217c0eb8aff143a2c5c83b802f1256007c18687fb099e295423e8ad5908623ca50ec06909ba024c5718011001e00341e5934090bf01a426e809315c60f145778021275e2bac94b93bd0022003c00683cb14b63f7c58183c714421f644478aa512ee134426b8485061a2c5c585802f804222740498ae306a600b4017836f277a0044007800d00d213741e58a5b1fbe2c0c1e38a210fb2223c5528977078a20e499685d3925223ca010c09315c60d4c016802f21260034007801114d6217c9de806909ba024c57183cb14b63f7c58183c714421f644478aa512ee2a8451a83c515de2b54010880314aa28742e992e3163e203440b87b7160e33245798ae7948a01148b38ae70ad52c1e26e806901262b8c1e383c51fbe2c0c033880d161620c499e8b068ba70044007800d14d601a426e809315c60f145778fdf16060f1c510880314aa0c041868b0b1062174c5838a428ba70044007800d14d601a426e809315c60f1457793bd0796296c7ef8b03078e28843ec888f100629541868a1d04ce2a8451a835300ce0194016802f0f6e459c2b585d31bd62a7c1b78477115a37526f5cfdf1606205c42f93bd0022003c006806909ba024c57183cb14b60f1c51087d9111e2a6c6d58ad5004222ec987870924de18226eac3531ec92876008800f001a29ac03484dd01262b8c1e293bd0796296c7ef8b03078e28843ec888f100629545508ddf06a6019c032802d005e20345858831143a0c045838af3008a09cc120836f08ee22b443d87f108124dea583d3bd0022003c006806909ba024c57183cb14b63f7c58183c714421f644478aa314d20f14577886d0bf2185c57f81d7261e1e1250ecfdf16061f646a2826e90bf0044007800d1fbe2c0c42f8011001e003426e806901262b8c1e38a21078a2bbc18493bd0796296c7ef8b030fb2223c5528977275e2bac94b8807163e133c52a8aff08fa121444f8b17108624ac479485f903229aa049c00d0022003c42f8a9f1fbe2c0c9de8a1d1c162c1c52d888f0fae024a583c00d0022003c9c24a1d801a0044007885f153e28747ef8b031baa2c1c3fd8b0b26fe3754008800f001a37ac214842b1d32287a6eac00d0022003c42f8a9f021e37545358353113e3d96311887a9d3300340078011021e217c54f8dd514d6228c5588a13265e130c1a184dd00d20d4c0328a5b07e609547b28aff03ae3a644638957095a0de41cb81bb02d13a6626e8255277a0d4c033802b001e00bc1438301063213541588e989ecb4cec4654deb9562284c0068011001e217c54f810f1baa29ac261834309ba01a49de8031005a00ac0178a5b07e60954143830109ae075c57f933b128237ac32f4dd589860d0c0348fdf1606))) (q (q (ReplayFast.packedGroup 6 0x471268ecef31a3a4e9c5c88f091e6e2d843ed8b74a74f1f643eb8b6119422dd268ecef306e60ba45c084c3119e020c040808510fa2e4405f918b1e123cdc0eb8b6116ea0eec3488f4d274e12f49ee8b6527ce2de468e92730c5629945be8a4d0dde3c2a9f3c3cb1b4d4f761748b810d22011410d877916f2188c7e2869b227a030c4d581229e9b3d341748b81121e020c040805f010a0cdc19d832f16da47540748485244e3f145bc53a785d22e04779837323163cdc5ba86911e122d8402283bb03ae243c3d9806127ba03cc09089ad142629949398d1d16da4e9c90091d7070e096c5b2842904720da29eec04505d22e040418081010a37941cb91d50482086c3bc827316f2275c311869b227949ce1748b81121e462c0eb9272a79f0ec49c14d1da70a2a7468e8b94a74f0ba45c0890f0986233c041808116da12f49008b6525bb0cbc96e538591462a72939c2e91702020c04080850c56188c5be8b790e7e1a1c377877e9f6318ac54e4e8f9f662e5268ec8ad1a3933960ff823893c718bc43d42e999ca2de41748b75270a4f745c893a7172a34bc7d842e985d24f745c8438193060c3a174d38512622e647798e8f16da4f9c9c28931173212140508381014a33945bc86ad0f521cec4a38b8d274e2e54218927306e64fb48c58b61279e01143f0830d099e284c5088a0f06a228046a9827504ee236c174882322420ffc4e889e325514fb66728b790d5a4fa61ea88989d1f4fa46728b7910fa2e443119385128e2e349d38b9511022da454e88ad1d1d4fae81f8fc4a78f33249e353dda7d64f7474a53eb99ca1a5c5bc53e9973233945bc869727b94f9e9c28b711272252c4f7527399ca2de447d869724e50e066728b790e1e0e02222c4450e1222ea9f1c7070a3a18ea672d3e317323ba49f18b9919ca043c440918aa7cb22b47ac53e3a7c63392681c3071a054f8e35193dd814a028405f87530f514f6e8f686c8a7af128c47a53d59366047a9e7c0a3013e0e641dd83b116c22d944068b85279b08cc14653cb819e0d1a7b3c0a3013e1f7c7b353c98c66059445786e4a78f2c6404a848d091e32ba9e1c22d06dd4d063f08f5f808a0eec4bc4ce596ba4e9c5ca80a50142020c0408085017e33945c886a126821ea447d893112961d245cc8b7116fa3d7c34593bd9e6e2dd29d9c8ad0fdd3d7e7af8b6511320f2c77953af957e4a16526902fa25e18ea7afc6f7019e3bbe7d58e97936e4bda672cce5170a4a1474a93a71ebe2e52672c0bf014a0284672869f1d2e1ea2672cb7516ba18d48178eef0102020c04292851d2e4ebc5be862b11f61a349d38b9501060204042887f10fa2da45cc89351272229c5c68b711c5e1f748ea888f019e110467253af91f61a349d38b950dee21fc43e8b69173224d449c8b8d16e21f744478a9b1b561ff46f18b8916da229442193b2a05f4a149d38b9500c2017c43f887d16d22e643a9893512722e3423b87fd115212b48178b88a75721e431780eb06dd3bbe5ae839907720f045b28b6104663bba9d3d385127a24ac4f7539b8b4a1b829c4c50b10f54e1693992850d422e42942d2851d294dfe22e88caa6f70db40588b06a6f307343bf53718582133a9aec719070129160b284248c0f2914303535981be197a9a9d38109a13c3605280a310063c329a2ca691e553a9e05180a11d4d4d063509272a50b1d4c942533d8146027c12a83d305154cee10a8cbea667039432d4dd1849e0a1a65cc497078a01ac9988189031e32e420e84f1115a0bac6e88368a6630f141b5532f86620cbc5f8932d88622fba995c3d511294c3e22e8331083d2b564528ad4a4af32a492b530392ee133a976c1971cce4b9600d80eaa17f246485f4b2788fe2c9c96fd1e907fd4b4622c845b00e110ee45d881308763ada966c3e107c6013a95cc62325714b0e4068bfaa58318cc3af81610dc94ae634d8656a52f1d742d3529186624bba01dcb690aaa1a7c30b92910b06390c6e387cb107a42cc3aa867d0202041c027824f00754a4600e862d0f8e19dc3e5883d1bd549ee93788a3161e117c463526f91462312935ca730f7148de14a87eca387094c3e451bfa2621dec3bf85fb02fa332a8d3cbfd0ffa2ffa8cbc89d125a39248bf90b30ece465625388f4a2ff24b444e916d909e129447950e79266374a859cb69002a004c00b8a86a14725c469881c30219428619983351481424e83b8c2d1212322283bc8fd122a30ba832c3350666227c3f787f1162e166c57180831c9d406630b894d0f613fd602e8a8510353fce31293031d013fa64b9863e9fbf2d7400a8017002628f27c5c1d50e021dfa74cc19501d102de1b680b7160d39ae78084d09a070c2c665400d801a340a727c00d25d937ae00692909bd300349614de7801a439a6c4c00d1b1137560068de69b9f00349724dbf801a470a6c5c00d232933fe006916c99a300348cb4cbd801a373a5a4c00d1cd502260068088810f0034043403d801a00f2045c00d011500fe006803e968700348504041801a010258bc00d16852c4e0068ff4961f00347f94b0b801a393a583c00d1fd12c0e0068dbe95ff00345894247801a091a55dc00d15752bde0068cd080e300340384af3819e075c9d88123234e25f4025478790ee21e437487870dd52bbe0cc818d08452906006887914812bae2e185a695c7) (ReplayFast.packedGroup 6 0x21ec6bb820308e20cfc5064981867a21ea03ec0a105d213044aa8f7908361e1c03e8b910c8e224a03ec4c1173206ac5c2841b1ef214c4440887b00fa2da23c3c4c11d29106e2608b9905d22e040508b71171a248c3028f7916f21a0c20d851305d22e040418081010a26045ca87fd171222ac3c3498185d22e040418081010a22843c3c98116f9106e7bc80630abe14ec284850b00360ba45c08b790d0613045cc80a116e22e3449186050a26020c040808513022df420d8b890ffa2e544d8887b0102017c781878688370204041808505d22e047bc8513171a18140508b71124613045cc8b790d06018c2af853b0a1226045be850b003a01843fb82af10f6106c3c349818e7e1bbc88c877a898326045c488a51ef2157c0418061010a018c4218ca90fde1fc429d85a70c4a130483e4981971a1ff45ca889d130226c605f88ca93032e343fe8b9513022e443ee87ff10020ba45c0868f113a028430284290ffa2e541748b8116e2248c58c809515a626c45508aa51f4a25dc4f78b61061a4b9c1de84d7104e20946adc1cf1d9927be0d58b851ba23ac4a0087bc9303227405f8ede814327bc05280a30142252443940a19ef2018c2af8ea70a763a445cc89ef017e144c1748b81010602040428b8d1caa18140508b8910461ff45ca893f13024c1c4508dd321de2df45b08b5d0e7e1f8434888db1ab6459a260c209141a0cfc15740a19ef2018c2af8ea70a763a440d58b8513de1ef478c84c1017e21dc98380a09e3306ac5c280bf00be2834116869b1f8a22641f380e889830ba47488f7900c6157c753853b13de02fc04080850c5221ec45587692281028605180a101060204030805f1dea01f41018237141a0f9419f847909813a9e0d58b8513de3de405180a10106018400e85091d4e3c644a4893f10ee2e345ca87fd17121fdc1578ae3066210543de823707ca13c278cc2e9170206ac5c28f790a622de4341850b1d222e644f78513010602040428ea711f6252449f8b8d172a181437f87fd171221ec4558b7d22324a5a753c01d03562e144f78061112a1ef41ee8dd3046d32a6284801d0106018479f8ca89d2327bc7bc80a5014624cc78c801d0a161424a07893310ee3a9c49980bf014a028c51587f71d213a9e0418061055e2b8c7534f1993de24cc6e9940d28223c640d587bd170950467bc80630abe14ec4f78933014a028c4498647281f21ec44e88a51d232e547488b88a81b24cc6d252978e7e1bc43bd49ef972227bc5ca8e95017e28aa4f7cb9113de4a5c5c689371d654a5e7bc87fd17122294042806310fe2da4251884311f21fbc6549296a81719944495409808a0eec13b4f7983563de2a03c337095a0e3aa02c32f02060f241c95403803203a26f0c0451bc23cb24d8c88f03562e141d983bd16ca2d8411989b0a803018402f887b06b211c443f938516d128ae44e8a2a9b270ba45c086851226028c050888f10fe21f45b48b99078a3d9c2518d9317194ffe051809f1cf54ff6067839f06954fee21893249d8b06ac5c280a3013e3b12962c0e507be0db27adc4411eb537460d58b850146027c1138dd09d8b08cc76251419f8a02c467b4f9b8d6a3b9e1f488989daf22a443d4ea5840e097a747c0c31c3a048a735c94921c906ae75281aa9667143496241ab9cd62d745998b9917223b9c43f8b69020606ac43c807d0ab619fc47187c6835739ac5ae8b9110fe2da4081914116662e647738e8f125a2dc44948b8d1dae23ec0418081010a06ac1cc83c907a6223c8ea8b6115362a8410d830d1c4e377c75f826f16da09047cd41ab9cd62d745c8887f16d2040c7738b3317323a3c44e80a1013e04f409a81ab010601841c8839311ca12b48d087f09413080411c444f9412113a786ce2706913b5e5c88b331dae2e62773cee71e1949d61748b810d021a1405f8b7901ca49d26a8c62b1aa14fe6126838ea7eb00640774ee796663b9c5cc4f0d972a2ccc5cc880d1e1a2e329f9c4d109ae0b741874fb39066229449b8eeb893a23ca773c89d017e231275ec01903fe2c1a758c62f0c5a2832752cb3317323a9475e4e6b96662e6475888431cd6390c5ba4eb197122ccc5cc80a501461fec7518b8c9d13153c3e34e6b9dce2e347358b9116662e647d987fb172a2e244218e889cd73b9c5c68e8f1cd62dc45998b99125a1fec7588b889cd72ccc5cc8e8f113a0ba45c08ee7171a24743028eeb0d2202fc0eb83bf1f5e2a8c5528a6912ee1e0c39d87fb1712210c47c847d1cd53b9e5998ee69f2b0ba45c0809515a61c0c3828f3792d6267c06a4eeb96662e643e98eea9d633ac456a4ebd9e6e3af45998b991f663a245ca4f3796663e545cc4ee981863476214836a9a2b3cdc5c84b3396663ba2260c4c109e12cce9fa8d1516f202fc68e8b710f66017c03193fb16664ff49f993f8a7fb198432d86270a794fee68a869b16f14fe68778e2901d12cce00d862916654fde00d80e8a7eb34545bc86b11a3a2dc444993f3927e3a3a68ace8f1a3a2dc40418081010a24fc68a8dd323aa2d8444a93f30fb64ef29f9c2e917020e641f38b5d0ef24ef29f8c89107214fbe3ed80450776075c18686050f0629941a88a3304ee1edc8b353ed93a209229eec6b511314e9e16082c709ad47162df85b90f0945061748b810d0a1a4c3478b7916ba45045ba4ef38e86)) (q (ReplayFast.packedGroup 6 0x20346084f958172059a7bccbd917aa2e745eb8f73874a11fc6df4f678fa614843418f9c9e9b017c0098de89e7f086c1324f39a086311437b8c5288eb11d437586e1031a172c39c4f25820219e278cc68726353c26128838e9e07033c1d8930883e707c40f9818f009a04ea77cc2f50fe13bd60e18eb09dc712cc7684edf8eca21244784ed1909623ca766c05f002a005c0098a6a8a8316042c185c70a813b160e08cee9d672d745fd4eb185f6020a757c10b0cf13a9e5f88ea3a79e2e7a041c05f010526c64d88c729d2b017c3b390c3002a004c859803f007a0e5a3bcc3b50ef13a4631193aa9cab21dc81c4d778d2635da6fec33b1bf91cce02f818900e11cbe397806d0e6538ce34592228ef31f6c3bc4065804e0192033c02700cd38b648792649c47243c8eb4dd19236477a6dfc91b23b1261e04c89869b27189c8634d77877e38b2697c91927f5345e1d791229a2b247c9734cff8c4636fa654c90f24012e663419152972b1f8c85846d38daa1b4a5c8c83d23852e36456939486cf02741b34b8992063eaa5c2c8a91fad2e06451930e96f322ac8334b7590861f3a5b6c3cd26d12da634b9276834b06948d24b6585e64682571c20915c521c6100887096c302e49674b5d901a2ffa5a6cb4d17cd283602f80150026005c54b49b1a1c631ea174ce23014906ae02f884d19e602143e540bf90861fc2052c05f0026005c00a8b16813f09545e7408580be38ca041c01519fd02067cf888e80c308dc3e0405f817e02140418081013e47545b2805f07660ec48c48b9080bf017c5ba80611a29028e1868e2716b901865068061172a029405181ab171a21cc4948e9483570ba45c08685017e248404280830102027c8ea81ab16ca017c5ba89b10692389c54d888f0fbe32845b049b1810a020c040809f23aa02fc2158b6d00c22e544518429136106ae0d5910917092d765088b1e8f0f26cc529406196ca1e1c5bc8b6916ba018499e8b6096e30f5c9124b69817e02140418081013e475417493cf170102fe05f8b9116e22da41e88b6496fb115c83f4b69817e2e4402f8f3316e92a6637f9154941b1e1c5bc40bf96e201845b0887f27fe2da2030c09f04c206ac5c280610f7a08dc0ff8a98813f02fc5068b91013e2d845be83bd16e12df604f8b7d16c1027e05f839903562e14051809f27992df65068b91017e017c5ba83ab07822da45ae86a71e49283602f8b75017e0e6479940bf80be2dd405f8b71141a2a461ee8f32941b2e440d58b8500be2dd45068a910a563bd443d81ab19522e12548c05f16ea029404f8b88941b06ac5c2805f16ea1eec5be81ab170a1ef4116805f16ea1eec2958a0d10ee21d468b8a911d5d2a6602f8d0716e92a4605f8b711522017c5ba82e917020f140848dfd195611f45cc85551c86241c33f8821111e1cec54c88da9a2f02fc5b880a5014634bc7b38d17171a2a6c4398d931da134be0d58b8500be2dd40418d8d0f7a08b412f8d069a2f36ac6ae8f790a2621dc54882e9170202940518f67078a2e3443988fb12862e5437f88bb1dd218f2654cdb71d6102fe05f8b6596d22d947b94b898b0a15fc332854d1aed2df629b8b7896cb017c9de4a9180be2dd40d58b8505d22e045488b911a5e2de43438b5d16330f8c79940bf817e1a045488e3517212a461748b810d2649d45ae40bf83562e1402f8b75192a02fa3c3c1ab170a017c64a8b74817f1e1c5ca8b7905d22e0405f8b91124206ac5c2805f16ea1eec6c6851316c22a4454d888f10fa1f7c5cc8e4517192a461748b8113df1bfc5254787817e2e44197805f16ea21f45cc889d0aaa21ec7698eb08983228480e40bf80be2dd4050c3cb1e65018e00c822d160d017e0d58b8505d22e040418081010a02845b8805f09822e5448d878717223acc3de892f041a2e6403189ef16d202fc5b28ec507960cbc5b088990d022a440eb83bb008a2b4c5098a6523be2db49398a9d0d3622bc5be90430e7e1dfa569c9ad06a204849f0827295231e1c5c889ef231502fe3c38b9113de02845b880bf0762462a05fc0a116e213045ca844113de2da43c38b9103562e143de820d017e0ba45c0918b0d22075c1a4938313ea2de47848e1d1f8a2d840618e4c93df1e1c5c8805f1d6624bc79c44c5888209961cd8348812b2a4429d406389822e543c38b9100be3acc4978b99014602940d58b8510da20843de820d017e0ba45c080a116e2246c7bc85130abe0254041808115a60214031888116d2462c20d8f090d22075c7a68ef916c221ec5c483bb008a202440589ef16da22bc5be873f0de213143bf824104ca29945318a6114da1f2c5198a071aa625dc2a286c911b64b8c2b385d1278d27be2608b9503562e1402f878717223acc4978b991df22e24405888123162da47848b61008a02845b883bb05d22e040eb86910f7a083448d843123ae284c50889ad13e236ac09181211a0a22ec05486ff1f29131648d873f0de21dfc5328a6314c20d446d58d5304da22ec26288da8f0f017c05280a31d463a52260c05f0982345c5cc44c19dc6017a20dc50b0c4614ea02fc7871722017c0d58b851ef2106c29884c101420ba40418081010a02fc3de89ef12aa227c45088510ed21f240ff9141141927be6d8841a80fb22fc4aa405f83562e147bc841b0a620284030805f00fa4d7446587bd0c46) (q (ReplayFast.packedGroup 6 0x214426876526b6533aa68c32f296e0e5ca68825d29a71d9404154d1865e52dc1cb825d0106213447c8875299f09746c5867ea99b02a407c54cb886253266a786f12395407e453901ea98f1a4c3ef8e0728e946466f184010dda4642a62c4311b7e28446d58d4ea987065c07554c185160a241678328a96f528ca5b87c8a97f01c429c8656a97701b40c794baa97b11dc0368191033252ee30d87a8a9733ce445d54b7a94652d612e8d8b0f8d2c1e58380eb00d608e2a59c8031871387e1e08045111e387c08f54b193662ada1bac3c1008a0dd444754a7987e528661c87fd187534766d58d1d117503ee167832681030cbc1e4808101f6528407f94a3295237a4a53808b295f096c3e454ad8d5e505432d54ab845a0db2a53d4a101fe03ec19783c9010252a46f48559294d52a612e84b3071d529e04094a101fe52963e394a3909a213c7a654a181f602041e4832f07260e4412d84b5007e525c042549f92b223c2a4ecd5d21a5526e861862d0cfd381e703888e81f70f2419780fb07260e4404084b5010a12cc3178d8b0eca19fa040c08107920cbc89294050206097412a825b292600fc31780d72332030402981bd026a334425e949983ca05aaa49c1030ab618b433f81c5010a4be62fa87c681030f24197887d29324494a02810304ba095412d8497095602146688d8b29262f4c6178c5f1b46314497c8a570c5a466433d867f18821a0435190a50fc631ac28989210dde020297cd40507920cbc89284ab04ba362c24b8255020618bc06b91990cf619fc06080530d46056497c549987920cbc2569407072203fc07d825d04b6020c01e94978ab2525642687c6a9270e645e99125077a125c61753e18d2e2fe2170c4ad115223e215cc74f27c109160fc82e105720912103c20704060a1a9a5c3350666295a99ec82f269537de1e7896089bb21dc6fb83c509b9445612a83928d9f1bdc367446388ca118c0384e538dca1b840ae859d00e1098e2208e53099e0d2488a8263048b091499e821ea923133ca47ce25069152364a48da0a9171a6c7c3504f915a117c8275489913a24ac82654878d624fa21d6c3ad17460e9c5cf43ad877e0eb45f852e18f624b843d354858d623faa71fc91b1c7d520e46388c50e56393aa40c8a310f50ace16682b2a8ff12cc12e93bd10ee0e3aa3ec1e1096a03fc0e35475924651d2a3dc93f1bcd51e61ff9477851e1fc2a3ac30d24bd51ce112836885530aa400a547188da0dbaa37c84f11e551b6a36846d08de32f2a36c87910ea0dbc32588caa8d710940de8168a8d308043de546780e2519611587bca8c711542298070a8c31184a2fc45f00e151762c58ccaa8b721d43f85459918e515e22f8b12a8ab24a4937527b928249eaa29c875109a23e42f887cea8a3125c1c75371858e4dc215ec2c30579513e0b48071037a117c150841ea89b185c34f867b0b0603f402752cd98ce1bbc62d405f80be4b3293dc05f24f5086602f8218801b017c0064e4f80be393a6f5c05f1bd537a602f8de89bcf017c6f3527980be49e26c4c05f1b11375602f8dd49b17017c6c54cd180be334265ec05f19792d2602f8b48802b017c00a401380be004a00bc05f002d430e02f90c29627017c5894ff780be3fda587c05f161d2c2e02f8b0a9ccb017c7324e2180be3882581c05f16052bfe02f8afe9cd3017c734424780be091a55dc05f15752bde02f8af699e7017c679404f80be013a028c05f00a133be02f8cee80e3017c038444b858e112a2eac425083e06f42ea544b9076154c3e64f2187a63c82a24c05f0e361c5c03854478c46511634e865ca88721e4313862906da089401e544181ca06440c992ef10f2196aa1fc89d1142317aa1ec87f049150ee169823ca873017c1418d0700a150de0c58168a86b24d482651cd80be005c8e654338be217d477d4fbf80be1d843b18fbea863017ca1887670eca004aa18c05f0ece1d9400a90c314b550be186827506a2284c69747af8f561ebc2e4861aa85b18bc086542b928e3682968c05f25a150a644f9056a39f017c00b91ce9d8b017c1c987cb1d8a1f22a13c5ef284b18ac3758d510dc2508e0c68f94a8435084488891318c95086633891718fd507e488891518515076a0d86790c4618bc075541b81620432829c1c520a550663f187df187e391464054178f961f1c17d825ea82b017c390872500e10abe3fb87ef05ee0aba50fc05f002a004c00b8a1ea8270bd41575411a1263212a07cc071212305aa00c3e526cd4ffe2f5850d0b4d4fee00e85a105614f8602f859d00e21c540ab86e4a79b04241cb53c7844e42a29dec84f11f13e560dd8f94a757063c0f653958e8a32ba9c1c1c5037a367a9b4c2a50fe14d7612d808aa3172f9c8c58be2a6870eb45ea533d939e27228eac4b50966475298dc7fb17c54c3e221830b099d4c263fe8be4a5cf0c0414552cf8d9e1b240d49342a4ef20fc47852758f1a13da939c05f25562c3a932c05f10d621a41908615161e091c4665223820e021a900c1c10181477e43491dd8bc647728ecc88117d9475e16483249fb301147ec51a5849e0a228d0c6a10ced462e4068beaa31322045ea515390062f8a891c80317c9438e2e285a8a18f203461250b19822086c5de507f87360ebc5dd5067838212da81cc6eb0dc206340b34fd780d61ce27cfcc151f3b) (ReplayFast.packedGroup 6 0x13749818889110e221447d8081176e0cbc2068d3b0a8a15742ad8555188201142828c2f124231ac3dd87bd0a26083411682350ad6295c5878a390212233408b835f19d209ca206c87d04d613742068d3b865e34ec880c62f220134ee33f838515a30e34762440d84d621f463a84dd2606221c44288fb01022edc2ae935f18a210343918c6b124230bc282c4a126b91036135887d01022edc47d8885110e13749818c7526be31443118555188201142a2847d16ae2e5c5688c5f1a76144c2b588cd1462520c206889f1836141463e4d3b8ab60cbc32b865f0cda1a5c06f8c6b14ae248412d8d3b185d14165008a710f722014466842908020ffc0a4814d0fd61414032535f90fa155462080450a8a2d5c5cb85210ad628c45388d5d1a0218ec32086ed030616fc06388c500ca50fc44f85050b1e31f26c3c6231b0d4d76042832f078a127c7a68392a6070cbc644909312220f14250849f19064c0c2ae9359802a35c2981c8ef0cfe0e4c317862d1b6b096c52b48ef871a473c3e744dd90fa09ac19784dd11de36d443d8109220318b47698a569b6b3fec33f89798c5e18b452b48ef865e156c4778ffb13c6295a477c32f0ce621ea26ec87d010209ac5db8a3d17a60f04197887511de36d426e91010aba156c2aa87c518820e5c9e6838f0fc601147d791cf1e9a295c1e28aa1190642a46178ddf041a25e2880c67f0cee04243409101070e1f2a8a2c847108a3d32880cbb7147a2f4c8e78c830fbe0cbc1c782411d62096c04588450bde31f428887fb18ea14ac8808c4126f608341ba44dd976e23bc43a832f110623ec8a2867f0cee04248e78c83123e244471d8c2f191231ac1e284dca39f20ec41e8f4ca28b0cbc2ae87c5072e0e3c7a683c5107a450e617891f190536d643e826b01021f245db88ef296913762338e2b0d2e137407548ef90ea28f45e9832f021636741cb8e030cfe30bc12085450aaa1f1462088ef11f6424c490891f18d6320c43487991487185472788cc91df01143f18681185e0f047d78aa11bbe28d413a856d06020c342fc886d190509ae040832f11de12d4085876719560e5c1c8824107320f1c1358ba3177e3ad447b88f911f621d444e88a51c0619fc6168c270d0215142aa8c1d0fc601141ba8faf041a2a8451a856b0a261efc4018c2484d70cbc47784b502160e441e38399072e32ac3b3808104d645145219142992f08844e589849487042c3b38e030d0221d433f88a5114e22a498184b5148609044418eb50aaa23dc4ac8d971b6a2e845cd8ba917622e9c21887df192e4ea26dad1cf179a305462c8c3b189610c43f18faf1b6a4ea28e7d1cf0ffa2f2a8e7c7df061a223c8e794a6a60712d43b38a430482042c4418c81176a2f443ef830d1d6a23dc47c89591c061a0434f888f187e473e55080451bbe09d28a2c32f096a042c1cb8767113a450e47c8eb58ece042c25a808d1ff61f14a4d867f0c5e021a521c8fb123e245447a889d190109ae4778767096a09ac47d8a4284d723bc25a876716aa0cbc0858391078e0e64040826b17362f4441c8cdf203e23dc47c8bbd178a24d47018431178e1a040eb86f11a9e2ad455b8a6912ee1e1475a84d684d723bc25a810b0ece0204441914304d61a04708908ca28724d4521c83911ed09ae47784b50ece2d54197810b072e09040408a4304d62eac634883911f222947218c63186a1f8c1ba820d10061ef46304a4391de1d9c41c82e084d723bc25a876716aa0cbc085839107320e5c1208081110609ac5d08c191ff620e480f88f9181a21d47018e430cfe302435f855b0fc63ebc1ba80871536083406f8dab06de10a46a7426b91de12d43b38b55065e042c1c883990102450c1358bb5175220e42188d4f1562382c721888f0fc62e92135c8ef096a0cbc085839107321d9c5aa914303ae290c135803500662d4c09084312962353a8a1c839203d290e25a876716aa0cbc08583970482317441c88f9114a390c62b8c330fc60dd410688030f7a3152135c1d711de12d43b38b55065e042c1c88399072e09040ce887f239e1cf41358b9328323fec41c888f11f22a8455188751bbe3874721867f187e156c022808704ea04840538303228909ae0eb887f086253143788d4f1ff620e42408ab1156a2adc47c89ad1c1629a44bb8875111e1e1458f8e430cfe1f8c04e826b0ab6290c4c88121014e450a8e7c1d711de532c25a876716aa0cbc0858391073250647fd88391aee223c47c86ed0dde2a8443a8c4f146a390c33f8c3f0a8a156c022856b010e144c9ac4fdf907224dc47b4f918b4a0aba54bc88f1b6a353a535d303156d28f619783c71ff923be47794d1096652dc65580810ea638dc52f8d71293619f433f869f0c5e2c5c51e8a97108620e45358e21a6be2952535cd710cfa1a041df8a6a9ae3156c2ae8013008129ae23e949b0cfe21d43178b17144229ac41c88e51c42007c48f830d111e2a944bb8f9094bf096c00a884d20dd23bea6884b3296e23bc47288e7014a1574a4d867f0c5e4d743e748efa96e32aca6884b329b211f4040832f29aa0e4c6b8839911de535c677884d1072526c52f8013141a473c00a8fdf298e007a477d4d1096623bc3b280a4a9b323eca6c94d70eca430c52f892114195366677884d1072526c52f8013002a247400f54d7a6b619fc2ae80a4a9ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ac6ae8e270c7e1904761843323ca1bd428a8eb719860534057408190fa02048cd855b0cfe1f2c8cd855b067221dc47d825d1bd631ac4908913185e322486e81e7848e231a040c26110fa01fc441808103ce0efc61783f312420e4c635825d04b637ac6e18a56877f0efc12d8ffb0942127c00a855d081a19fa1dfc87d04c202040f38bb7111201fc5f68a570ab619fc33d83bf072e090412e8deb18d6247464186091a6231446e380170ebe317c3779155041a086c7048c748c1321f4635891319122474641855b176e222444288fb1106310435f80451606379c450805b214a144432f85c50b55016e289853100b50efe43e855b1e6d016e63a821b00b609ca0f3c87d2332014c0f3826b879e0e441c994931b69079e47d8c2f123e24846418c6b0d4619e433d81370ea21d542ad879514ae3fec00a81a51f8d0206130887d00320304040919900a609ac617892118d61a8c9da86790cf604dc0df8d7103ce09740b584a9279909ae1e7826b0725020600c826110fa01fc04083bf279a06f424f8d7113aa4c0a1dfc87d00fe098400c8081176e2224443888517da090413583bf0cfe19e42aa87c5188218246c38c51019e37846b38639841a1962304c8fb110631ac35f891d1226320c644886b0642139426ecb1311990efe12e801911f606fc6f5801318d6179c2fa891d10d2320a135c25d11f60e444b081bd19a2533c0b58deb031a062c6358913119a3222040c883185e0fcc4908391072631ac0de825d1bd6533a03fc87d065e02041358bb700fe1cec1df897909ba15142ae86690cea156c2aa8b431c6e31045e987e3008a0f044e7847d038a14140428d71185e0e4c254863918d61d2430488fb21263a3c060816b031a062c4664e8f90fa155462087e30d2a037c1b18c5126be19663de8c748c1321f462f8c1b078201143f18695014e2d5c5cb8b1510fe3ebc54d8aa115462a945008a071bbe28d470e89770ad615b415e85b50cb2030406180df1c3e048c62881d10a2a182232cc5b5028205ac20386d102e214042e88eb71476330c14b85908c731a5449081d71aee3ebc3768aa1154628d470e856b0246144c06186390cb231424e7c6751c6e2f4c1e08555188201143f186950ab625e43348b43065e0e5c6ce825d1bd630bc6c58c6b1242075c0df8faf01823a3c55144dd90fa09ac1df897900fe1cec0408bb7065e0d0c8d78a3d17a6273c52b8109279a19ec6ce824104ba37ac3408c2f18d624840eb84dd1a6231449cf8013037e1d7c0608c5f01861bbc98c863e939f09ac43e91af00fe02045db887f26fa070ca1e8c41139e4be47a649cf947a2f4c02287e30d2a03cc1e08b97162a0cbc16b825d071e1f3c1e291cf228a30bc6418c7d061a247c7d78aa11546377c70e87ff2242048440089cf03a23adaa53d35d190550f603f937d03864e7c00b943984ba1f2a9cfc5f51c854df643e826b077e25e48d78a3d17a601fc39d8081176e0cbc1a183970cf63674120825d0d0230bc6f58c6b1242075c3e385f5002e1d7c62f84dd1a6231443778d770efe42b4531852b140e14442c386c889bb2edc63581d712421a041e08c410fc601147d7837515462a9470e89770246048476580a909b94ba63af8c5ea35f21f4135807f077e3cde26387c693ab131c3e644dd98822edc7d78aa314d238743408b97162a220c63586bf03ae35dc31a81230b6e060c79b44c7838a17d417e84198026005c52b43bf80fe096c1df8e37147a19d4206c1a50f9d0efe43e826b04b601fc0408bb7065e2f4c06a83bf18821a540228ed30a8a157433486750cde0e5c1c981c5002a0bd4105820d045a0d8c63a840d14ee34ac2b585130a424ba2206c7b91a02144c97443bf8aaa3b4a0d2c5f5038a0bf400a40d58fc63b4c2aa8c4080ff21f4135808109ba529c2ae8555188210642638bd30fc609ac43e94a70aaa31040408bb709ba157420c84c717a6011412d81f70a0a30bc1df86950a8a103423e8b97162a0cbc43f888f15362a845528a011bbe28d44bb80d50ad615b415e80f30b6a3f4c0ce84ab183601fc105828f080e0ffc0d28177273d01fe34a888f1542377c02281f710fa2d5c5cb820d045a0dd413b8c7505b650f429089d518a201fc6c385fb18d53f4e67787c8898f096c1e38e37044a07047a682ef287103561df8695111e2a944bb8aa31c3a2a8451a8ddf16ae2e5c58a8343008a387c2b5856d0242030c28985b503a2075c63582bd1d6e25ac4cf80d5018e3f4c62840d59986145406a42bd857a0c2413b441990fa02041358bb709ba529c2ae8505185e0efc2aa8c410d2a156c2a2840d08fa2d5c5cb8b15065e21fc4418a57014e04243178e370cf22f4c3f18045111e2a6c5508aa3154a28046ef8a351c3a29a44bb856b0ada144c2da94b518a21afc28a876b1c5e291c3048e1f0242030c0608141037a10646b88c1b05ae100421684c71d6e273c8904a4783a246ba304c0450c12133c13a940905864df2304c30d06123adc02e89a1148e03e403d8608a96b01143178b57172e2c5434b80df18d6197c0eb925f0bf61bb409081230efe13441848303035a060466554a789ba21f413593031da6295c316867f071a1f2a9aecd3b18f94c0e084862f0cfd49168a292449a771fec63a440d89ba21f4135832f081a2f4c1e38ce984aa3b12206c87d04d6) (ReplayFast.packedGroup 6 0x35747138e1d0c7e190491a8e831e5a16ec0c282c3130a332451289bf116e310470f8e4d034203b40ee48b78abe15542928ed309fa295a057c05b10fa2d5c5cb807f17da2c540538109067623bc5e983b70fbe02bc5db804f019e1a344478a9b1aba389c31f8641138648d479691e50b7606142898c6b05863adc66185151882155434f8580815f042419d88ef124a030400d801923320f3c6fb8fe700a622dc09a8cd12931020643e8c511906016c03f8bed018602046358685015e042419d88ef17a60edc3ef888f153635744e1c63f01db1bfc3778c890982317a057c0c310fa314402d807f01da03bc0819199079e05c462087dd0c0a02bc33f88898ab6466c6dd8a56815f21f40818df71836043c34284c316ae2e5c03f8bed162a1cec26c8bd3076e223c54d8aa31aba389c534863f0c8247942198b990f06456c28a8eb7137e330c0ec81a1033e02ba26cc3cf0206095488a8dc90672466c26381318ab61f3a040c87d1906016c03f8889128a322404080ed020646643518f230cf219ec02987510eaa2db49ac4081a076030c6288bed02120cec26c88ef176e03c45e983b90d1a065c3ef888f1536357471392f7246a317c21b87491fc61b9202dc87d00fe23ec040805b0262320c48e891f18d630bc444c8890032042419d84d911de03c4035818f032a249419384f70942004c6b887512605249619d825d093e4f32444c0ed01de040c8cc86a303d601b40cb8679110f1ec43a8861a8263016c040888711f621f403f81311912424c4898c6b111203b40779199079e07ac791819509f60c8c02948898186006400d810906761364078806d00d623bc4448555289923be1e69114911314ec6208c5117da2f4c11b8d670f7e31d2442c4970841136619d810923320f3c791911500a504c643e805b18a202040618889110e01fc5f681310dda065c31f80ef01e2294c084833b13ee0d3410687bd18ea086c5e983d3222904c643e805b18a202040618889110e23ec03f8bed02622f4c4668429032a0d2c07889f313ea466466d8d6d18824d9432084c9a25e31d2098c87d00b6020447d807f04aa36f40a688b707a603c40ca88cc80b70204444888511f601fc43e805b185e424c48f8921190631ac34b872324f6195c28984c917a60954466819508e20b441698287050a341c098805089932fb40618c2f183610ac1a589f319b623340ca847105a61ef478a8c7480b70204444888511f601fc43e84c918d624744898c8319122c0c43b88ef079e016c49288cd1d3213649e64925832e1944074801902124f3433d84a1093e35c202dcb0310ee23bc1e78bb70cb22f4c55d8de701862fb4120825b124a0e1c6988c41008a016c06e89c3119a19445898679064242ac27b49c38852091c1a592b513e631d46ef928a80b72edc6988c41008a2fb40748a5700da156c02d867f0a2242942d548ef91de24948928dfd1d3203a40c784f4924b09742508dc7010523be1c9838f0216127c477855d1e99196612a83cd0cb1132643e84c9020646646d183cf1e46156c029919b2229132643e8697010223ec03f84c904aa0f34206919b116e3a7c1c980190382127c0748015031e065c3a887aa916f466c1c9810914ad132643e807f010222244438885116e214c5e984c918822edc8f5869701862fb46e389cf0f961f242a28925106232244e187bb2131270e41880450186144c2b58a311c4e4264884834c924b01143b584c311661c8c55789250cae306c5638513138615ac5188a391c4e26cc7618e4d1b0f49fc08f49cf84ba096c0418deb1d5d22de43e8bb700fe23ec04084c918822f4c022869701862224443888517da320c4888c891bce1c8c32b8513116e090412e825b00b637ac52b81090cf122de3e587c90a8a15742ad856b10a2466c51c849f13661e568f78396899714e412388cc89931554698897102161d44a1c8f4c810321f40408bd304aa132426587951912244c4888c6b19061a5c1918e7b2296341c028479589960f3412a8b6918d624746418b0310ee19667628e9e899730bc849892116d231aa264c87d01022f4c12a888900fe2fb46288dbd2336053452b810901824f3488a814108fa0f4c1e68bb7185e424c067891f1242320c635927b183610ac8e8414d90fa466c628814d1bfe31d20a6c87d04aa341c6208889110e23ec03f8bed0a42132c079810302162edc067864114a626cc4fb811d0696072421484c9185e0f3474f84fb093e0c8c7a68c830aba05343e744cb90fa2224443807f17da44547fd83d3079a2edc61780cf0c82294c4fb8ed307f20d2c7fb842b183510362ad87ca829b042c92240819112221c442807f10fa2fb4130808101e6040c0858109176e013c0a68241071a0e1c12e825b0106362c52b840d18ea36e462880cf09961eea304c9111905132e289852b0c823104529804527a9103627e8b57172e2c5410d840d14e2389c3dc8349069a144c2de88b7058e060406285111d6e32242d08cc318fa07f49c282971835103647d89ab13ae09cc1378045060231041df8c51019e04740e484cb09f230ba1dfc9710d32179c845414d90fa0204085814d1906473c3e4414d90fa02040818bb701e6247448f891118d630bc6448b6918a223ec43e8b57172e01fc5f68b1516164e1462f8c1b029a341c620414d819e22244438045023e)) (q (ReplayFast.packedGroup 6 0x231a16ccc5118821a244478a9b1c4e442475f40af90fa440402d408190fa016c4bc825b0ce61f2a02dc0af00b6042c040825d1b16020c97c86768103016c43e81090206042c03f808111060b643e5855d0ab63d348cd8a57071e0fcc5c88c830f9245149e3935c85b30e241c28ec480b702bc43e867b0cf2156c8cd805b072e131c3e441d18882134202dc87d015e19ec2aa8c410ab6466c33c807f17da020461783b300b6220c12e825504b6362c6f58bd314ae07140df8c6b0fc60e44060868f111e0fcc0618a9b01b235744e18c50815f01fc43e8bed010230bc1d9805b11061a04057855b0aaa19b48cd8c4103a22f4c3f1888f1536389c1c0825d04b6362c52b840d07220fcc78b815f05b110362ad919b03ba06f460d913701810e063408bed185e0ecc2aa8c4117a61f8c4478a9b1c4e156c8cd866d072e077416ccc1b219218e475f41d190fa02bc2aa8c410ab6466c336868100fe2fb40408c2f0766016c5cb8b1504c2095488a839707a611f45db81dd183610ac20684cf23fe134463581d10d2e3144067834b13da27d47138d411ada2a6c1ff8641111e0adc16c851d0fba0e02206c42b076621f45098a1113e2280475f834b08020ffc10680c302820a3c060820b14ad07762ae8ff7095212ac05240af80fe21f45f68081185e016c05780f3020619ac5db84c90d020ecc43e81dd18821f8c022888f1c3e2a8c0678e1d18a2048434b81d718d5077634083b310fa25c434f8c5118d6033c78181dd135502be340807f10fa2fb40408c2f0766016c0578c75081a31043538d31176e314464f8bd3215a2b7a206c87d015e31d4340840d0993327c5e944c7834a131a206c07f10fa2fb40408c2f0766016c3eb888f1536389c538888304c2086c86484ff1a02306c1208c51066e368c1f98392815f21f433f873b0d0201fc5f68081185e0ecc02d8b57172e2c543d98c9f17a602bc8cc8da30d4631046288c6b0fc6223c54d8aa1154636ac7138fa514d2345c8b88b991d6e2624541840d1906371c3e384c90c033ac43e544c9962a2e5c4c48a830ebe317c3778fab103d10365cc86051e8e34543c186ff103a209441381cf131902be43e867f00fe020444187cb1da61f1c12e82551bd6131c1f98dfd14ae1eec29585310d7d020602d807f10fa2fb44418081015e1034120825d04aa096c5e983b70992371c0418fe702162edc33d867f0d0237ac0df875f18d618043dd89250d7e14c432980c114ad249662f8bed1a623144477c6ef116f44248aa460180fe21f45f68bd3076e31d485684ff111e310454d8d311c4e3a0c62844ff80fe21f45f6821b076e223c1ba8a9b176e29c40818da31a023142264c87d081a095412d825d00b60204057807f10ee0cdc8cd838b183619ec33f86811bd631ac6e384c925d2020a264c87d17a6132485687e30f7614ac62044c990fa2fb45e983b7111e2a6c6ae8e27099231d43dd85130a623aec62844c984362cec1a48c89085235d2206c05b010202bc3e540ed821612841cb40af90fa15742ad919b018a3a7c5e980af072e4f340858de91ce6295a062c55d01d902be43e855518821f8c03f8bed076e156c8cd8545048209746c58fe7176e1a547d780450819020602d807f10fa2fb46418081015e0064084833b124a34c44778c4117a61f741db80c50a8a35c47f384a1176e0e5c34a8faf008a0904206caa106ea28d410d84c90ad5031603f887d17da2f4c1db8c83021234c462087dd0c6a016c5cb8b152606368c33d873b176e1a0434b8faf008a31ac54d8aa1154618147138a3514d215bc3c1877b0a26074c37685bb116e491c1a640af810218d443e8c8300b62e5c03f8bed162a02bc5db83b9018a0cdc8cd8c1b0ab613fc3008d310cf619fc2068c410d021a5c39d82550fba3ebc6358bd315362a845518605008a0dd47138a3514d215bc761877b0b7622da300c87d2336156c7b644ff90fa03148cd855b04821f2a26cc0452091103643e80c5081a466a062c07f10fa2fb404080af176e0ee431a8c8300b62d5c5cb8b1509b21804698867b0cfe23bc62086810d2e1cec5e987dd1f5e01146358a9b15422a8c3028e271bbe28d453491670ada1e0c3bd84ff03a616ec45b837506920d345ca8241057e03141cb8eb713aa07dc66148b7842e086c920460189b201fc43e8bed010202bc5db83b91906016c5ab8b97162a03cc08588b714ae13f43e5824104ba09540418bd3009e173c1df87df18821a5470f8faf008a0dd406580c51542083c10b8cc312be28d475b8a290c02152c2b648b789b23b4a444c7fd1911136603f887d17da02040578bb70772320c02d85450aba156c2aa8a571882096c34a87dd111e2a8451a80ed1ce20e5c5e980f30cda011470f8f1d0ad50b0e63a81a1901a3222076c4a1093e33bc05240af8206368c1e78888810321f4641805b00fe2fb46288081015e03b48cd855b03422edc0819199079e19ec33f8c410d021a8c39d84d90fba31ac5e980530c0a0edc09a888f03922a8c135ca690f05068643e8c5100b601fc5f683b9019e1a340d08bd30fbe223c54d81dd9aba389c3208e831e5a144c64d8c74834321f46de919a81db130c43e81a102062edc076865917a503b63ef80ec8343130c43e88ef17a61f7c076826b176d03b603f887d17da0edc5cb8b15019e1a344478a9b1546) (ReplayFast.packedGroup 6 0x22948f6509585b21f1a849cf3700b6093c129887f10fa30146c18c03111635c48af90b4a0a73cdc02d887f11162fec43e8c050fb21f5c5dd8bf304a615548af8bfd2056360c4018c02a0571d9ca694f6d92e234c43b387651e993cde43f805b10fa36546024f1da16a300a6bbc89d1252520a67dc33500b618bc446887f11162fec43e8c05152e15545f987d71e3a1cec3a9875d0cea19a45fc8bf70d1e223c54d8a0719f635dc3658b9f0282035c0604cfb8dda1bbc67d8bf49e3b016c43f888b10fa30146c18c03066a016c317887f10fa301483e90b493df1f5c02d862f10fe03f433c86810d3a1a8c4478bf517f22a6c29089ee911b21f443f805b180a20e43e4805b10fe0ef45dd824f04a60ecc5ea84c3075a22344458bfb10fa301454b88391c861f1c5f98d7105b21d9c66f81010c5e035c19a8d8317de19e40608c0308621a74351816117ea3ce4a5c8ccf8a42333a445c87f00b621f46028a9711163aee1d983bd17aa36345dd4a97922a24846018bf912bf1d4c6c1488b80b6371c43e887f180a20e43e48e4317e62ca45b38ae51116257c39d87530ece1d745fc80a5010a2fdc34782d70ba6223c6018a9b15461bc46d58a690efe22ec0e782c7237d257e445805b1b8e21f443f8c0510721f247218bf31b06300c4af808511f2407c47b88a917ee24d45f78bf908621a3c54b495f80b621f443f8c0510721f243e3855b12be4434543495f90fe016c43e8c051b06300c41c8cdf17de10c4046888b0f920064317810704be19e43408d8d111e2f5454d895f1c4e2fe49f0834b0d462fd40678b9e9117016c43e887f180a20e43e3855b1b8e1f247218bf311161f8c5dd8b91049e42cc543876719be18bc0838d8317de19e46018d8d17aa257c5fc93e1126a1a8c5fa88f1173e229c97e8bf692bf21fc02d887d180a20e46e38b912166337c5f787671b06300c21887c70ab61f241278a8712be27c455888bb1c7e2b5c3768bf717ea229c0b08e8092bf21fc02d887d180a20e46e38b912166337c5f787671b06300c2188639a2120d220a6c33b06722b6a03fc1bf066e109c82982cd0561016e0a6805b00fe18e443a88771d7639c478b84b3096a23aca6b8a5f071a257a78bc8f7056e0e5c75a94ce9ce31d9c3b288ed11d239c275dc05b00fe053431c88dd1d764d5c78b4ebf976a320484a8c689d77016c03f814d0c72237c47088fb114a229c454889d10ee21d408580811c060e4433f82410d020e642aa8ebb1e3a2f44a0c8c19187e223c54d8e271e6e3afc1ba916f18593cde5e8820d04361ef46394f1d80fe016c0a68639113a22a445388a511f6238446f810b1c061a0443b8391073221d433f85551d763c7455889f11c16223c79b8d05041a3db45e087d70f7a2f227b6c7d90fc61ef461b4f37977a1f8c6044f1d80fe016c0a68639113a22a445388a511f6238446f810b1c061a0443b8391073221d433f85551d7621f478e8fe318263cdc7d587fd180e3f7c60a4f378dee1bc46058d97181d3c7603f805b029a18e444e88a9114e229447d88e111be042c701868110ee0e441cc88750cfe155475d855b1ff6220c21b8f631e3a42143dd87bd041a08dc1a4806f1c4e14ec54d8d97111e427479b87fd0de2316279bcbc70fbe319278ecfdf126a0fcc89d8f389d772ee45f28bd717be2fac5ed87e3111e2a6c6d58ebb0dee1bc45ee8d9717c13c5e03f805b029a18e446e8a5f1e2b35c43e34ebb9bc61ff45ec8fdf17cd3a3e37b8faa924b304c473c7fd182918e631c87670eca249447388e31ce30294703c7670eca288412e8e0706720b643e74e0784ba0e5c06a8675214d288619d801304ba4f32492c6390eca1d9c49288f309660292492c6390eca1d9c67986008c73288449288f1107218e2510c0192606288425984b51ae12886981833b11f21f149e64925924a23e49de82b71ff60b6433f949b10f200fc1cb4925896612d44728a5f1ae202940458925141b0e343e746398c7239249eb88f511e22e54866847d095a12cc25a91d5056e33bc50f8a5f0026283433e8a21003e499c34087df1c0d18e647d8e4927ae23d44788b95096612d441c8a5f002618e26fbc339010d37863779148872b040c1e783948ba7227442085d29b6b075c220880d27e5359e21b87d707723ebc54d8e27102e20647618d0525924cea5cac4b3096a005a5b6c65d1eba03a256fc25107292b1e2a78c9e89ff0f4c27f4abb8eae4dca4eac89d10f5273e8158c469387505432d94bb01d1257e04080d5096623ac6b887ce924b005c2ab949a903b12d408283968c73283448f801e89ff12d4264c0ff0729053602d814d04aa0ce40408a5f098f213c3e4440da27e315a1c0c0cf180e4b6c616414d829a0cec64f82d98ab6010215bc10b2945053612a805b010203542598d710f9503560408397279a528c098803c815f1a343448ba4810312d4728405b80fe21f458a8bed172e2d5c02d88790c4618ac316897918a2317c0fb825b01020e4c1cb839908fa02bc2aa80c503ba31046178c1b0d1210ac06a8bd3029a0f4c5db80cf069627b44fa8e271a82271c6b68a1107fe100431f8641099e0adc36186c50a2a49b206ac07f10fa2fb402d897904b621e40408397015e031461781dd183610ac2aa8c4107260e643118c5110ea03547948c7505b223ec8498d891fde))) (q (q (ReplayFast.packedGroup 6 0x2a947218d1511ed325e43e8c0502025292543c68111162ffc43e8c051542465c6019007110619fca4d88750c5e2a1c64b86a30d4e37fc0298de921663a362538aba9bd319fc317887d180a401ca4d8a8710f221d46a88bf71542465c601888b1106213472492d50f9e3e8426f84db09c607fc5f78369026a2f5486580c325b5325e33f88750c6a325c25390b3109a39247218d1592721afa64bd19718062aee47c8aa590863cda550c63510fa30144458bff200e220c5f8817b1a2a247c5fc8aa50d3e1a8c5f98b9f075a1f7475d8faf17f62a6c5508e271bbe2aec33f949b10f22a1c6ff8bbb07e20c34022806304ea2f5412092350f9e10ac220884d17de300c85984b129112aee4458bff02f62fe434f8bf30fba1a8c1d68bf1123e2e7c7d78a9b1b5621f46028667021a2d840e0948918062aec5fb88a725ea23d255dc88b17fe2fc448f887d180a1bdc9d48e8d0ffa2f545fe932f20f92a9633b867d10ea21e4316862b17ee2a940bd8bf911162ffc43e8c051c860ecca518bfd038252248524aa59a2a00f40fb80f311162ffc5f8891f0c6a220c5f987dd0d123aec5fd8dff17762a940808b9f07e2387c03180cf17a92a964458bff17e61f745f8891f0d122eec1de888f154a25dc5508ddf153636ac6ae830d1d7605ec5fc8d1510fa30148038b6715ca37a4a518abb25aa1f34601847d04821bdc9f18445261e09bc7468c969d7721fc02d817b17f2359e02d887d10fe30143a9888b17fe1fec5fe880d10864dcc6014d1580b621f443f8c0502f62fe43a9862f15460b7ea52867e82f721fc02d888b17fe401c43e8c0502f62fcc16f83b317fa15543fd8bfb1c86341c4268eb10f7640ac127852b150e2a8e31781070cfd0ece4218e4285bf21fc02d887d180a401c0bd8bf30aaa222c5ff82df17f60ecc12f8205101a1fec6018bfd113a02fa1d9c87f00b6222c5ff887d180a2dd494c42df8aaa443c3e5417b8ed621fc02d888b17fe2fc448f8b2916ce2b9443e8c0511061f74302868f07662fec6b386230c5e18ac3168bf5150e2fdc0fb86ef1bfe2eec1de888f15362a845518aa51aba3e946ef8a6912ee18ec31f8d150f0a3d1c289817b1042073c39d85df0f824194106822d08fa0b7c5ea93712411359e02d887f07662fec347888b17fe1814803887d180a3aec6b3516f8a263e0275dcebb17fd43c619a833305b13aee2a287dd17e2247c8208aa11d76223a6b3c68f17fe18143ee876b17e2247c5948b6715ca220ca4a90b3033a1d9c33f80f3020206ec0e08b9f075a41940eb888f1042210c5508aa317fa3e9470e8a690ffe218408e87850f060c2c18387fd03061bb46648c031b3e32bc39e8bf68767016c43f8bf1200e222c5ff887d180a43c41cc83b3077a0eb46b38bd5177645bc376909317ea20343778c0317ee2274315875d0dca1b848d7867f02023d3405c94a30b3e1f3c1278a86a35f18ac2ae855b21664b048488a86a2df016c43f8bbb0d1e222c5ff880d180645bc7858bf5227f188c89f516f8d1e21fc02d888b17fe18143ee891f16ce2b945278d5d146a298c2b78785101e2044866513f8d3a33ec072865b0b962c4c7279121845e0dc2878c68f10fe016c4458bff0c0a1f745f8891f200e21f44478aa314d243c42908bf50c4644847a387850e76075c5cf869d226f19dc33c855d02023d32890cc050dda20343fd8c0317fa227442187f111962b8c83e50f190fe016c4458bff0fba2fc448f868f111e2a8451a860510fa30143fd856517fa151442187c6a19b07540eb924ca127188c34e9332a0cb23dc47c889d12b1401e43f805b10fa301442791c310fa21fc02d8c05109e222c5ff90f117f2401c5f8919718061ff45fe8e43114a43345f9500790fe016c4458bff212621f4602884f200e21fc02d888b098643c443e8c05109e424c80f888312b2227447c912117fa227442787f10fde024c17987cf0cde4ffc2e2923b20fa41947f7512190fa21fc02d8c05109e424c44e88f90e76222c5ff8bbb077a43c45fc891d0fbe407c5fb82d716522d9c5728e4317e61814347888f0ffe20045508aa31f4a29a468a8f470f06209437993d2a2031fec5ff50f190fe016c4458bff212621f4602884f0ea6522447c8c0321bb229479b50cd80b621fc43e8c05109e424c80f8bf70de2222c5ff88f90e763d1c5318a070ffa1b248f68bfca15b229447c50ab97fe2034601500791e62b5444e9006a14b1ff46014d6797e20ecc1d68d6717a942560a490f0a12721fc02d887d180a414e17c84c6a00f300c79bc7fd17f9396e48f83bd2255359e289852117ea33ee31180e5288927be3fd8bfa911b15543e6488b90fe016c43e8c0511162fc44468fdf1c72129c6e390b2911b21fc02d887d180a20e4721888b17e224dc3a987670eca42cc252831b15aa22348968e5a911b016c43f887d180a2fc48cb8f1c911721f443f805b180a20e44458f37111a1d9c3b2902b010a0bcc2e989ef18052a5e17c825e911b223443f805b10fa30146c18c031e6e222c41c8a9704be0bcc4f74a9790fe016c43e8c051072360c6018f37111608144f7d0072169223643f805b10fa30146c18c0320a63cdc446888b17f62a5c41c8b2916ce2b94127909319be2fbc84a862f020e19fc33c85450aaa33ec3408bf317aa223c4f78aa3173e359c28b90b51326) (ReplayFast.packedGroup 6 0x584aa68070aa9f1b84aa586e8aa9b45dc043554b837e4902aa4c83d06364ceaaa3c25d072d55166338bb30d0e3132aa1c8811805550637187a903665292a9fc697022554f660c8485185954ee6098485184d54e610d8beaaa6f004c0b35535aa0222ec4018fe09ef33de45f055339e563072a98c3dd06d554be15287f6aa5b21ec19f833d168554aea958c69190a2484616552baa5630ac48d8c66aa57244c48a8c22aa5307047a65527926638a2a7bc63129ed549643d9091066a021aa7bc8ab00361694a7b5523aa465494632890d18455496485890f1851548e6358c83124630baa90cc6b18a22fb46178f19176d547e63f890b18cd547648489051851546e38a8070aa33545449253e186660cd45a150b3a1664f82a8bc2ef050554567b18f46aa27065c0cc836e91cf304c4738c18aa230f1ca5a550f8ffa304a923c32f248d54366338c7f124630aaa85cc4b188a248c60f541faa16507c63f89191855542e6168c85123e3202a84c3c9296929563fe8a54aa0f3e7c60c549f865e527aa82c1c1037a021c19d80c0938b10dc7b189c507fd540e21b843117b154066088de318493f1e17e8fc6a9ff255470254fda9fa31a44878c2ca9fb240c4808c22a9ef53dc3754a37927e28daa7dc93f22b953e61908f82a9ef06340de8166a9eb22045ff4faf8c563ebaa79c1bd010e18cc3724fb1915e3ec2a78cfc50d3602c433d54d1a9a23222a77c67f0cee1aa45b054eda9a63222a75c851014918263048c89190a241464051b1a3622fb2a74c5c30a1214eaa73cf950dc553962008c16a16742cc9b98919185d538e3fe8c4aa9c31ff463f54df865e4dec1c9400180022b62a6ed3390ad5536e61387fd185153662158400a9ab016ca0c54d398fa53463fe8c82a997024425b54c780b6305c6158c67176652e620091e91c4552de16c867aa96b0cbc1b650b1a1622f5aa52c6250dc6490432d549f878a2cda7d7c75b002e004c5a14cdd9f5e30a448d8c64803f004c00f4c9380263372645cc8b18020e6c6154c8b9916324aa4cc90718c9524e1978e2aa8e7320c635891d190d51366098c11288b1fec60a543d8c6218cc04546098c12321c47f8c7ea48302cc9205439990230b44918c68a83342b46425411a1ba3224640890b18d111de036806f08ed4f866448c81121a30b29ebcc2508822f8a9eac22905a9182647e8608a7a70c3461253ad82f64e7e02d939b910230029bec4af096200529b9c8ff2165480e63f920318e14d8617e8ef8a6bf32249aed35918e94d6e6449359901a320a99dc94d10dd4c6e02d91e48dcf07140de86e38dc621d4373530990ee082a974c4b509660052960c803182549060c48166a4234844a4551d5a3aa321c9208c88a55f016c64252998ffa309a945cc790ffa3212077c13b027a063c077527f982a30a45f38c65244e2ec2936c7fd18c5499e251949ea4af18ac33b524d848e232a923c463248b0f141b45241922631aa904c93f1d7541de83b8c46a3ab48248ea8c84a41323f44838c6887b70f6c97751ef89b650428f2cc7918e2200c6425099a13232228eac90118cd47461f09472a2670f841b450dda1ba320c4808c64a1bb23fc48b8c6aa167320c4818c28a15b4a8c63f50a59196231422b8956a0ef1bfc6305007975e1fec5d64faf9232245c6114f47a6122f9a79bd4211902321448e8c689d7742144d84e8d98f61fec6394e5b97ce4c6c5f24e1f98e231fc4068c849bd311840384d678af234562e3853a99bb016c8e64abb838206ec2134aa584360ebc1394aa1915618c49cd4a9b8c6633720e6c1cd0efe06b40904419802a1062543c94d255d222e23688c690ff0cc49d646898c4a3fcc7dd86e882f7321c02dc05b10fe05ea271d2570fdd136e83b8c2b1206321a16fc2a30fed05ee803888b10fa2ffc60284e305be1a2460184db02f6129c55044dba00e21f460284e309b62fd44458bff0d12300c16f8bf91b2e0704550488f908642b2344c2df200e21f460284e309b62fd48cb8a8702f607046cb8bf885bf401c43e8c0509c6136c5fa86232166157416f44e38eca1d9c85944db90fa30144458bff200e136c2aa855d21662a9423e84b1094e06dc5f78bf102f6247c5fc84e30c5e18ac33282d917ee1ebc4958c0308624ea44068ab717f625dc6ff8e5b1775138e80384db0aba42cc43e8c05154a129c0bd8bf911162ffc5f8891f09622fbc0de84e30aaa2fcc34487dd0ab619e435183ad111e2a6c6d58e271ace2fec55d8c03113a325c3de913317a9325e43d8333066a010255dcc971bc52a964458bff10fa30145438c031543437455d4a8790fa2a1c60244e3a00e136c2ae90b310fa30140e084e318062a1ea44919702f62fe2271d00709b615748598101173e041c2ad866d0ce62d0c079855517e61a244458bff0fba21f46028911101a2fec2718e1f1776093c55287c889c72e7c0678db717a9136e43e8c051542465c6018a870cee19f443a88790c5a18bc315803d17ee345408094a326b61f3c47c893909be138c12781ff093a136c5fc8bef06d21a147218bd52196014c96d80c3027d345643e8c051542465c6018a870cee18bc33e887511162ffc746810c950f222c5ff887d180a2a848cb8c03150e4b0a64bc6ed0dee4d845fb4a8791162ffc43e8c051542465c601863511062a1c64b94a5094e)) (q (ReplayFast.packedGroup 6 0xe5ab4ccaf70db20b7ab4bc4a5094e4732b4ac22b0f815a4e60f8bd91e5a2e8ab48c5ef0b515a3e63181d7175d5a361199510ad1731946258c2917ce3c0c5d854cb811e532a0b3c08f0036167c0b386eaad130b4c0c58070ad0f2fe45fa8bd522922e7ab42c22f2b0d5a0e614842b17cd5a062f985ef0a22022ab3fc9392329509e45385f3284d59f6550967b9fae3e420adc2cb19810226aa8815b011145962d19164acdb23d417e966cacf3540445d8f9f101a10c46145677894a129c766554d8b3a553293bc8a724ed59d645384b1010e58ce3199632a5ff17143754e81a5fe3a02b39d3610fe221c43e05611925220cc7d351e3886228048f152ffa4824bfa36bc6d72c2159c600d85a8aa6f570463d4ee5aa6e005c772566f896623cab36c4b51d9959aea9a9669a0ee200cae0566783d21eb2b32d0bd01114efe2d293beac2b30fcb0e9614acc71dfcb2e5661914e1d7447854f3914e1d8ca794a9f89624df400b8013153d597e07e803cacbb308c6f18c0eacb710a446646938ff62eba346c6930d1a3112b2cd461118d595e0b2808aacab1fec6095653855a082a9f0c18f03220daa810d02127c159465d08ba31bc62ed2b27c5870b994cce3599332ac9b0cf4212564b8f72355c132564985ea1082b23c01901d5591631286569c2711f424284911856384c6005643813a02643c24e13848e0f3470953f986724fe2b20c459045e0cc41b4563f97ca10dc609563d811616a2914c98d245158eeb09963b00293e46455801d1f2158ee41b9550ac73303c7b18be0ac6f088c15182d4ac2b30246f18c1ca4030cfcb0a9201002558d61dd8e22ac670cfcb0a4445891a1112b18c4ab095247329eac2a327a901260248276ac570cc4968962aac5f026404d84d48c27184c2e64de9ac56413c6f4562d9c9e232ab15c8ab0842107c0ae82a500e13e8e4558af71ca528261658a08888b11147d141878366061c0f6562990123322057c0af174e1a5461845058a0a0e42b13d627046a2bdc91d562785a608b4727859d055d589638487071d6d587e7138c9b1a090e865ee83a117e906b60d6961eac4710dc1ff5621876e0f045ce561f83460482442c337110932466488c86ac3b30fcb0dcc310dfe30d293bc76124ed586620b859f0dd5585e25584a90029291619f8a44ac174dfc11a8af695370cc40b2960b153558560b28a9b25d6108437594492a3606642e28738a39b004c8e6551b8e22546ab09c5a3106a4592b08d2eb2891583e4c689e7062158362cf80169faf01bc7eb560b8dd617149688f59084a0bd4158560985a611eab03c88f1d755816318801702c61baab01cc2b08822fa2b00d09b233957fe6228605186157f663e8be51712309aafdd5eb18c157e6020803d0cf957de6318923184d57d616687f6abe72f346408c6f182a2f9c5d8821b076a01a2af8d46308452c2e49f8b0aabdf31846638c64a9332414a4c55ed923a30a2af5c80318c55796af28beaabd317d442855e798c2245c63755e5987e313c5e88c7318d21de45da54b3a96630daaf1cbf90dfe2fd2ae0d5c118c5578645593bea9fb53f46448c6b123630baaefcc37188e1a2c5d6551d86460f342785143984a309c3fd8c28921324246438c7f121a30aa484d51d2285241e4838c871856243c6334907abbe24244838c22abbf31ac4908c2eabbb016c90155db97ba086c5e1545f919614b4a2f55d997ca31246138c631e062eba648cc01091630aa1d5cc91074e0eac5df55cf84be573aaebc80320ed57564408bfca77f18c48f993bf2ae2005aae9c92f1709448e8918be2a04f0cf4813441388261fdaae4c33d2b9157460b18426ab9f17c42fa87ceab9b096400a55cb867a53aaa9cd53917a153ae044808b010e53aaad8d5b118955726156842687b70cc422883daab8f3094ae2c803184d570e61287fb184d570637f8c48ab7f1fec60855ad90ee56b2adec25d071d42d644090b4ab77339423b8368ab732ffc5dd910517e156de312954f0d123eecadac08f2481529630d808f0bce5292ad9d4e70cf150e666e9438ab63320437f8c64ab5f0dbc1b483e301d556b643c86e923e63a4a9b7c8a712624dbaad5c87927c156a645d950318362f5c5c48c06ab4f22eca818c0f17ae3f746035581aa0656045eb55a581fe3d327f0c8bb1fc21ff460a8de31851568e31587490dc156860a6887aab3f0e3c0928396ab3b30242428c1cab371abc9995599a7561eaaacbc0b9007956566958a92a33b467460d4d918c563642ac9cc19181e1bfc6055591859a082aac7c88918f956360dd867eab17061c7495589886e46229dfc8ab0b464efaac3c32f078e0da2ac2c2c110c1560e5d38bc3223e307aab3c40508020b8c14c415b8026056cab38070ab031104603505983164162abfd0e916fd55f6614847f17fd55deabb8bf4a7a74f4c5e4557b91c6429e05290a7162d55e6058803caaef11fc60f5445a88a304aabacbfb2ae744045fe50aba1562feaab8c7ef05ee1fdaab7c3a107722e7aab6c88117f51fd642587f48497092c105556b8446082aab4cc151ec62f9aab3c84b053e4002ab2c161010d37de19d8df6aac708bc1b455618e923e1aaafccad18c155762f78fbaaab721dc114820b059a0dbaaaccc0709162fbaaabc1e32031555621b8404aaa719ec0588b42aaa30aa4800554d82ae) (q (ReplayFast.packedGroup 6 0x5c4c6355799981e31146118bab17c210ac94f57979c462e72bcac3e900095e4e60f8ba7074a2fd2aced59d18115e2ebc58c269f1710ac3418a1314ca45d42678b991f16340abc8cc09235a2ef2bc7c08329815b3662896cd18d55e361588422a1c71bac87186e495e71a1c579502987aa40a2bc5cc632d1e446c3c1578998c631dc61c8baf27de2f2a7d7c75b0ebe00547d74f09866e12a4784578787360e8c5dc5101a2022feabc2c2310f855e0e2f586eaaf032bdcbbfc2310f795df628387baaef75b5c617577985e20a2a6fac1031be95dde33a8136aed75daca97577587ce4892bb9c23322655d76457975caee324bc77f576faa863222b3ac7632ce9594e198822d2ca55db611a87bcac1722bcb0587bcaed71b742115769a5d60ac2b6bd6d719115d9e220911eaecb121c18384d4aec31814bb0576398062dc461f57619a062182bafcc4116e23012baec763096223d2badc1cf0f05286619b8a1895e729344d689f115e559664579658accb12c4bad4b8dacca0cfc0b28b8caeb7058cae4808d0ec659d4bacc5a52c095996457884b055659942d287f8953f12bc54f5659a4de1c74b2c5757a3b22f52baac8af011a058c37286eb0b8a41cc7eb8739084a065c90097550b52007415857558b4a0ab404357418d6e22627dfc937114e5d5493b8fbf2d2e5d02baac8a7126e23d493b9696aea7203460c57519ea23caa8e5c1d723955d3e12092dc95bf0f4c56f574d87ca226a3d2c3e50f4a5002ba5cc2f253e2edaba4cc25253e2eb2ba3c7bd10e24002768c4a51da15d161f386bd26cd5d0e252892f2e832104479573f9756243c5db573d88564a7c8648b9aae770b44437573992764cdab9bc01b003a0d02b9acbab12362e8ab99cc1f123631124e5ceb7130a330c4e580c906960d3c1d7821eae63120ca6c4ef781a23bdab97c0d10c7d5cb6b768c70888b240c2224db5923636d221dc815087548064579200a89f0064a2753ef8d224fba6a3c93d1a8d572e19f95ca9f5f1d7c7d74e078132381a34ac4b30d290dd63f1837480ff071403f5219921a4862b19c8af2c655cae4279356a27f0f7c89f5425914e5092af0c5a52bc1207619d881c9dc7229477153cd86764f3265cc45b19712d2676e8b48a37f210c4528ad51c9223c43b391beae53222c58788c4ac1f210c452893111e21d5c47981c5237f4d840524af387622bca874d0e9237d36d61d88db48f4b25343d2520182ca4802a62c91b298945ee1d8917aab6718acad9544fa89e05b2852c8a3214950be1d1942e9f4322a47d053ef92464fbaa2fc09b2c1d4336451945e9c0f008c8664695909e381a1bac69506e901fe046807ea977065ca5d5273929a49ca74ac7651d291b5e36a86d6ac4f22acb135605915e5812adbc6552b6d00463458010877f15441df4e53915a394a15cc8ab05714c3e48c930e9e071a1c7815727803a505a94bc901252d50963ae9424a4cb25349324cd184ba3342810c879204159964259664acff1d64b3f5699913e5a62a97c8ad2a5d53c631494f0aac31a5cab054f7a9ee2a823fac8a50fe9474619991d0a8fb1d64a3e514b8d46452a76fc8a51dbd5bce44f87f099730cbc65c4d8b84ba362ab00c3f52c01591626196f2abdb1c64b224921924257b2522c8af1489409e4569026ab9322b4ae44c8b8686322aa49c3c529254dce4679372a9570ccca5553fb81224fea9bfc8a326fd4bb632a92ecab1706ccac54aeb8a122baab92c0990136135ab91c1cf0efd5c8618784d2ae3f02acab35395a2b64e52aced59d186a30745ed922717495c761018340ae3710ac13257199142589c3de571780de58b2b8ac48524fd5c4e5db8bed244e30bab88d4f519055c3e6378be7176230ec3bc8bccad9b5b3463a570d921e3c62b85c87320d21862b84cbe117b2243c5f656cfad9e2f9a8cfcbf517aa2fe48cf8b9eae0f469c6015705988a240462857039bc64e046e856d998a230bc5f696d91911561e1199586ae03172c3dd56ff8ffa5702b7ecfbb0f755bee35d9334932f1aec4cb56f98d763dbab7bc9f12deb442413256f3adc60e945ce56f1a9d21eeab77c11715295bb63de87bb29d25baeab888710fed5ba685d8784adcf532c47c56e5974611fc5cf543b87d24892872c94b0d7643923d2c32305160a340ff943b0f4a13eab71c39b073e2e8ab70cab712ee3dcab6acc1f2aee5b545fa56df985e5b5c5f65689adb60dac1b684772d115b761698070adb702cc0c480eaadb331acb6bd3cf176d5b561d28dbeada7172443956d1a05a3142b67cbd912462f8293fd27f18955b365f68c4117a61de45db56cb984a30445f18c75188e31845d68485244d5b2630280cf03ae263ab63d65518215b1684b8c1aad8731acb60c88117f15506450893b11162bdc46254a5a94a5502b5fc39d076a2e7a75fcc81061a31a45da8ebf26722c7aacad5950ad95af660c8c4f191231a45da8c2d17d65aeea9e9226ad7355b463a56b78c4a1c3c3568656ad6b063474940638666018ab59c52118815ac616782d106dd5abe622891718955ab610680c3296943ce35d90f29c1b14841b583690186083470656ab83fe00fab54c1d702455a9e2158f28ad4b006c08656a3859e0b4c27b56a190924592490c91f12423192af6d5ed18455a7e67391ccad3b0e745f454238dc2508c375569b81fe) (ReplayFast.packedGroup 6 0x5d74988888f26de249c287833d2039143e0b184b10ec6023404788af2cea5da431883310dca143c7eb978c882f00fc20b892f2ba649dc710c839014937a6bc48c2693b3249c75d4475983e2f0c6188c4727de2e9a20bc03f082e1d846f48475002612bc97c89d88aef0f842bb4de9867a00549be884f1bd111d601f84170ec211d456d977d2f4911d601f84170ec222bc710892708ea12bca374e21807e105c3b097c508eb005c56d44179c4200fc4578ecd082e11d2319d3e103e1105e457803f1d9a006431981652792004c375884d0b4616547b584169d9b12bc9de44759d9a0054bf081ff0f7a3b3400a803f109a3dac23a5659988a560c6254ebf985a2f4475f8c3e9d9b00fc4578adb292e3f4c9de80169c4300fc457960f12621d349b78ded2cb212bc9be8ecd002e3882becc32510d95f2e094804ea0e72bdc83957c99e5231d2be1c08d010e0cfcbb457b39ce6005236dc6691125150e2e58542807f00fc36d85592f8639cc3af80148dbf320c63a87d318811b6e36d803f115e5ecc43c86df2f865f2404681c5084e572410288510f915f2600a82a71fa6109abe1d7272f6722bc4c086db007e22bc43d833f0ebe0b64bd253d7917620349eb5769aed2109abd4c2f105da1f22baac78f0f26224a97cc2f305ee1f2236dc03f0ab317c497c44758db63aea01fc03f08ea15644a3974990764f7a2acc559007e11d45bc96592f85595e6378bb1179a004461d55d1aba2312a97fc55d2341156601f88af08ea50f404897e12fc61b8437587112a36059404585590a221f1c2f492ff153a097a97fd2ff2efe150a97fc6b70b0609fc44c4e53ae92311a23ac03f115e11d472992ff003a39cc00a81630c56438a97fc4752e4e00fc729840b2cad394e457883126d218ac72944758c564bfc23a565785b2468223ac4752e4e5f9c20580410a0e1eec01f96591d75480661d8823187141c68c38c7488eb11d431592fe959f15c43d44475807e596445797271ca63e5c0358475011a5f24bec80872402070407886a9022511d67e997ca881722bc0b28acf279100fe2058dc708ea00fc20597a9067a5eca287d0730a1e1ce6036907088eb102c457972708ea20ecbf187c70dd61564b2b447588165ea401f8fd3093607040b188af2eaa1bac19f80870a1a364220bcfd70e720ac40cc8a448817105c23a840b0db65f0ebf0961983fe1ef475d46db8b461b6a97fc33d1efd1b6e4228cf0881711d419e948108165fb436d92fe881700fc23a833d2902105c048808f115e12fcae5961908161b6c4655619a5fe1b8aae5c5ef0bd63bea97fc33d115e1c7457b946119670a842124475882e5f8c01f8417287a32cc5bc88af0dc21bac7eb815d02ca01c404584750a5e15642884cb3a87a22bc65994812c32022a567d2ff159d105e01f95cb067a105cbd9cfd3093618acbaac8af1f2e5d52ae5c03f2b9658ce24d8fd2ab97105c01f8fd32c665f9cae597278c6218cc56d55cb82c622bc7cb97c30dd61434ae5563382c65f2404386332c653f4ebd280851fa558ce4578f970dca1bac83985c50b4a1ce456d8197067e59249004417807e105c19e84c09efb0bf44284417882e32ce319833f2901105e4578adb0c62520420b86eb1efa5fba01fc8af2e4e18ac6e38981007e2524bd496332f962b6c3188cb31fae5ecc00b831b2c0b20f4435403faf5258cc45797cb15b618c4659803f0a1a5814375883d02ba1f2439c82ed0b9221b2659c8af0dc21b940b197a50a1a010201fd7a91fae22bc3e587c7007e20f475886310562058c7cb9073084511d6a1e94eb08ea156465957f5927e374abf9d00b00e15fc69fe8baaafdf1434bf357ed927e2df2bf5c017002a5ee2bf4cc5118822fb45e98bb7002231d2be5d6332f96024c00b80150082429abf3c7cb0f8e0bec428576b84a61f2a853c601214d5c3eb878c64aba3208c62451a9a35231aa6f4c8af0f92096410295d1014933ae38e946115ee22bc152976a8aef22642bb828a882722bc67588791bd2167446584130dc533ae457887b19d6232abd2c7cb1d621f1ab93c8af0c563ec44c0887b067e5ee416c87cb0f8e5e94b9382530bde169442857e5afbe1ef2bf1c5ef0bd61f1abf0c7c90be61f2abefd6ab0f95415637190550a1d5f76375841710f55bee4a396fa9e130f5478457dba7fa48c45da49d9915e2762710c0131c415f663a797ca93b30cfc4ec57d7855640223d2c9470f4a5bec02857d585da21aabe9cc4f18e630fc5f58bd100222ed2be8c32505920b4420f57cf80a20a32918d2311761394ea8d8e52af9b0e6c75557cbaf92058cb1995c9010d5f26046808f2eb1596649e9658af8f127447a57c5971a3aeabe1c08f2ea95f0618d886a96a32d44ab457bfa45630eabdec0cf069d2c165828b47170e332abddcb01168a2e0c66557b9808200f433f57b7873e3cb2bdac3e51a415ece457808f011a058c043960505621714af857b18632094414556638dfe59440eb9662a2a71bfc8a95649ac921092bd7c5c92f5b21cc43482f106495eae4408bf2af5324ecb2c57a782163d32812cb43021a4092751cea317a9575e45d95d72a6d5e9631594ef0dd5454eafe8803184a2e248a995fcaf472ebc4018bacaf4324ec995579faf3e30c43438ba4af3f1a0c3488ba6af3b160c2c085c70c395e6e60d919d18a2))))) (q (q (q (ReplayFast.packedGroup 6 0x207464288a71ee22916c1694e0903b104c40e8a450b461574a124a45903a104c02d8c6720a61d748e6961118fe0104626862b111e210c0e09383287a354433c86ed0f6615142aa8681300e30f47bd8f66903b104c3ae88a7103a509c478892d1c79207602d90530eba4734ba3901f148a042c75a8d511ff620749034a4580b61d7482991cd2e8e2d5463f8c7908261fec63884c1148a5bf4a124a458c56229c2ad90e30f7a325c0b0971c8a1f3ad4040441380b6414c3ae84130a1e2a6c81c450f80b6104c5ca8fbf0a1e20fc522901e972b104ca6a450f80b618ac829875d0082229c28791cc8827016c829875d172a41cca4a862b114e1d74829805b082647340b196fd0dd541ce20992029f431d74a13901f09465a84047862b0aba3a942ca942495372124b098fa0948b18ac3ae88a72fba26042cf90530eba0104453808b27923f5c1588a9b20e6291271ec08f0c56157475285951c7952562ae94948d1b144c31e46858d1a2e9c3428baab05f093c6ca5375a6ea32babf5d57719e15d1e31588a7038206f49be8d50ac4b004cbf5450f82c6143c00e90e2a87b5d1c638443b902a589421d4fa3840a097a678cc45183e2f748ff8ba699d7223c42184b50149104e67591cd0962104a675c84919e1104e675841299e3168c678943d1f460a943f94a55802e2952c16c839126e23c27b8c8f91ee223d2baec7fd18595a7e16582b0972b24a4bae969e803f12d49748b95003d60ae2158481052a4b7c882578393e218e29bad3752f0543f641390fc89ff327c12a83f909fe33cac14cc1308fe2ff2c13c1d717496066703856ea54f147466547d9a11231fc3ec8c6ea11342249538bce9dcb1fec61c47d78fa231fc63787d718751f463e88ee51879601e61e852118e132d66228cb518c1414e3ae88a720a64ef28c8c43123211f766078bf908fe308a3e8c7d10fb9323e3de823100e10e9e1d38c8eaf731ffcbb05783ac5e340c664842d099d5b9e2168cc880930c340244a558026005452a47618ec61d847e956a9a5f21fc2b32c6ff2b4d598602d8c2aabff016c60b55dd87960cbca545037a06e18eaac5d24909a92906aff8c4a80832904020556fb00204daab0cc61122631caaa6c60f10d14df69be86eaaa7f15c4436528396c64a0c5af47d98fb22f327cecf9d18313b3e6078ba11d9e301aa86c84b0fe132366458c8d17d14d0eab793431739508e05a8adaa6fb17ac28690e29d3332045f3843718291b5e74c88ca8b770cc436b45b58b7616d43bd53038a9e1442933cfef119541b65fc8b9f2d522fc282fc4a5109623da81cd66523993a4e5508e929de308d43e04e938dc255343724e81925a379a65dd12d10d92c5e0ca840a863b0c7482f4921ab1604d2205c071119602e616987bc81132484a864041808246fc2059613126a1d7405c88430112512438b861920020b2443640898c4a584c44794f71086229c37086e50b3a06f404480a4881701043ae840b0e1e5772205c88f0c4a229c65d86e5037a3f4a05cc8430eba229c766906d19be0292020c75d0c4a010441c901f1b8e499c7e94041962e1d7431288a7008202e420593550f76508c32786788817189443d86e10dca557477880bd1d020b64ac640b9914e189443d875d13020cfc6dc97b88083229c312887b00821d74205901f2cc202e481c871b0e2e1c64749982912b21f2412784a71e2940e680f88a70c4a1d7437086e5305606f4bf180a48173010405c4ea58eba229c048855d2dce4c0c81c4b17b04e3aec3ae8ea481731d744538ecd0816189466f8fa1014a1c64c0340418eba1894453953f1afe558405c81bb0aba156c6798041162e4df480f55dd914e210c478888f08161c648b2982912b2129c0525355afc65bf23eec7dd186d499e04798189dcb1f4c6384ea58816360caee4e93914e102cc14862511f2499c9aa8ea51dca3a4cbc187ccb05718943708091011a3eec7405355914e023c0de84b521c61bac00e850d26a960a642793bd11e212944ac58278816609a883c5ff220d609e98d89291db94d8e9b184f0b04b0cf456d57598a622604bac887ab00f229cbf186e0aeb30cfc56d55518c3221b2520c75d12e1102e31288a70eba33dca45855d0ab6102c58b884320fa223c05d8a410976554258bd4230b52438c0368f9488171d74a45855b0aba1a6c31288a713022c5c2058b42962f189483e8843114e26045c6833f2d422c5cc039758b0471894c10c87b1302604619f9810b03f20e475d581d84a61f32c0dc1d509a1606645388f9037a438c37598178a1a1f1ab73c84d2dcd60564978894b027318461b914d175933b641c8cecb02336e456d560d896651ba81cd60d207158f612a94c0ac1b5834ae5963cb01f30b45e88c7318322fac186980d8436602e2159490b0130ebc5cd58078ec21d8c00b580597fe2f9cc01c4412f9960060f8818f0326196abc7c64f0f750d0600d801d0682423abbcd78f1d625de2bfdc6252ff55ffe35a97fd87c62262bfdd54f0cb5431e61490c718595fe64978ebaafdf1ac46ac4f7995622adc4f889772fde3de2bfbd2590fe55fbe2208348afdb229c3b08deca32b24cc453876323295f1642391c2af1b1ef43dd823700de14eab3ac25507aa3b147fe5311981230543f08bbca03b5f8c28697a4960f2c1c59b4417915e00fc20b87630962) (ReplayFast.packedGroup 6 0x10ac644927b183503be08180eead4321d4617889907ae5a84a33c6ed0cb6195c06c80e30a7214c452bd46714ad5a8660284411fba346eb7b8ab093cf14e4b508bed10ea0834038869b1126226447d89e707ae0f9c0718c05185e196c22086ed1176329c13249e78d3622641cc889311f614e403896a117da14dc62088b30ed608345db8d1b0dda01a460d88ad13cd383e31a8e4a9a3714dc6208c6b0d22322443a85392d422fb410685310a26196c4498899018603741cc8a57044e2f4c0228d1b129230bc0eb84411c1e393268dc39918d6320c30287e11a3615bab59c8750a7201c4b508bed041a14dc62085310d5a505432d88931132030c06e894b128e0e6452b8c2f1906089c2208bd3068e1f8418689f31bbe5022b56c6ad26d55a8626e966f846a01c2b36c93b24ee5c2c4668895059e0a042728324ac4b0cfcc1253f393e24a7c62849e7873231ac45988fb172e2d5c58a86912c4a30bc4aa81d708823f744298ab1156a2adc4d689f114d225dc3c2877f20ea135c2ff85fb035e0b74657898d13ce0c245e993f307aa3b2c1328c048613393418480cb199158964a494d2a59b4b346265613988e31543778c60ac233ce462e8c690dde313aadbd79f186a1a2c5d555af97c6315463086ef1e31540e451893d118e231422f8b0ea9ef330c21f8eb6a9e714cc33054e1924e27faa4cd6ad0c8152562b9853b0ca64bcaa3cd7e30b5151061fc8c9f094233ba2bfc54f0a5615faa1ec8790a21509e62e942598aa4e664068c58862f094c18b828aa70709e43e5536190ee33a66748ffca6970c0c240925e89bb13743588537249e3d7411693c889bb039c0358c4126c22edc9c18c2f26961a6c71a8c05074a4e641b79773045a2f4c02294250dda2c4ca0a818d18d6137434881d727923d742988a57112603044aa80f3024226b4532877f0f0a1cec2fc8677020e473c6b897a910d94f2631393c8a84b198432d8531279318a452b53998d36039c0358dd50c4e18a46db8a5689bb01ac03688fb29fa393c26e538387ba42dc9a5c879269614c434d8f5ca6df0f7485b53619f36014c980c0e707c61ad4a20813ea5eb0c9417582ef083d49de94087bb01220bc493b8868a5031eec834887324ef15e48965207949e357451a8a630ade381c3c24d8188ce3602901c63b18a1473649e9728a32b1c9c72751738cf20404b125073913241561f483e507aa0f84839803f20aa0f94839803f185e0f845f68c5107d22edc60d842b253e18ac4fa8d6d019e1d2465b8c410d16190428991718f7618c2839c3e117da31441ea8c0507d22edc06783e5185e0e6462f907318d64dac64484410dee3d84be65073a0a6224a82ad79b2db24e94a91505391f62fb46178bb718a22d5c58a876b03ae4f3c3778de10d0e3224a90915514a6357449d874113ee25dc5318c8322e25d9476596e8a09b392c44c503998be3f8c01f86251f2d407e220830d12324e642674fd79236110426183431a9e56a400f8c0c9f9721dc34d92b924b25fea7c8c8e311ca071a72ac6770cf61d943b380bb007a3d344258e549cd31f0411a822d055e17140384ceb914256da0adc15b1f21295616c867e914f5264a394763803e1d6c33497e68e9b007c3a64761803e4eb23a6c75b0aaa5f9a318cc512d6631d2209d8071899010660c8c151232301a00fc631114e1d84209874d126223c4bf68a4519da583c940936f00821d8cb368a55003d18c6453876108261d3449888f12fda465473486008083104c3b0936f114e1d344988041148a105c98097ed2c1e4a046768ebb11264d5482a86b70dd61c443188b8d8a761eea3b0c7612d422e3445384130e9a3cec3b04b8d88261d843a68ceb17193efe1d28bb2971b3efc209892b171a24e43b0874d114e223c98090670c564bd40894fbf88261d84425874d114e4d8447c4b8d80b61d845c6903896b32d644354ceb911e12cc6754f71854a40223b0cf710ec25fb27b8c05b1ee2104c3a688a7239a1d84ba3904c9f4312b447a49cb885645cc4e54f7188261d344538761148b213c4784761882624d449594d48ebb540c5eb4413914e104c47d875d15aa210c3b088f08ebb104c47d8041114e18ac3ae88f111ea0bf4ba39625284e49dc20b849d01111d8e45387631f952076420966e88270104209841720a61d74522888f114e210c4788933103a3dc425b94f70f923e8471e94f29f433f5c5b290009ee32de46754e3d840a1fc2522c8a70eba104c0208417148a4d54315887b0dc21bacb5a8041103a29149aa875d114e1b843758fd702ae5c040384a45903a1d744538a45303e23c26a8d5132b5d296e23f839b06f9291640e97f908252076209875d114e249c7b588f510865d1c40e84130eba229c4938ded2f492076209875d1ed6210c453892711ea5d1c6794413a0a61d7402088a70c56016c6338c4d0826305c40e8c850dfe2914b5091cd1c7a3544a128aa3021604042d28a5b18022ecc8488be9086e0e7c752c0cf1d5538f6522805b18ce0104626881d190a1bfc2098c170eba229c44788430aba11f4b4b8c2b1bc610c45558a9b9a8251e2522c05b103a321463c88a70eba18ac54d84131c7a50942ca808f148a3a9271ec75d08262a6ca13901f00b620743159053114e17aca0c86eb1f7e3e849804b95adc2378a54dc75d20a6016c8e6974718f2)) (q (ReplayFast.packedGroup 6 0x32ecc169541022a343c69198312d866094b6881d7057a243c5ab8b9717a631d462f8e57188218c4022863b1492293c52989c719b628d44d991670ad6048c52387710bfe031c364850300ca340215ec2bd18be2e564408bf6857b075c8ce82bd0e7e1dfc5328a4d0c762204ab6852117e50af658a8b57172e2f4c60d8e57188218c4022863b149e294c6ae8ddf146a26cc4bb8a6322ce291c9a582bd039a441a4bcc115009e343c65d8d2329fa60d45ca96112ede47b46178c51176e1a1c0eb95c51bc6306c84c88ad10623e5c3f882ad12f157166288ab1156a2934534863b0f0a18c42fc8f34a3db343cb088cbb022a348c8f68ba3184a2efc60f86871fb6457cae24fdb8a8a155460e80450fb614847ed51ed822a47b4c1cc881173d47b608a90871a1e584465d970303ae22045fa913117ee2fbc343877f14c6281c36491ed1e392e56c1a8d231a1e045420b98392ede2e54b62583d9102306aad5d15f1156325a5cad4fd2b5630bc6028b95176d56aeb7b94fd210e2204ad5583b983e2e9c62897932e06302ac1ccd23082e4674c1a8d0f29fa32ec08a95932ede1bfcb6a8c1f142210c46d595d71062478ac1bc88119115b5637f96d5174d60d668796c2b067311465a95b70c7547b641888ad23d960c65f88881185d60b649d8d8f9146363ac12cb9f11022eda996cbf1265a300aaacc425083e06f49cb519da33a5804aac581f980e240c60c57f998aa3174bf6c80318ad5f7697b86412f9b30fc2908c72aefb2fdc2458c20997736dc65d571d907621a265dccbb2e3a5df43e3571dae3a32eabcdcc2d0dee307ab1acbb517a230b4b1a8c18a23344643bf51f781220c9281cc7c710765e9265dcadb1b8e40e465d97a500263ac42aa97a923ed56ae5fc8bf1180a300c5cf970317dd116e22d841ca3ef21b44358947225932ee3178dc71b1a5db4691808d020e0c94ad593af1c8632ea81ccadb0c5e348c3e487cb104220e441e85551ae2041c68993af207247da9d7c7550d4219e28fbc7bb0aaa371c08a8d8d2eda348c89697ad12764ebc8fb8898a75f041c19a869b112219a429d806d03ea071c0af9688a073041c3178f99022a0cd46c6847d097212ec0e281bd114600fc33c80c10d021a84a7e93af20725d1e4408c6aa073030c1fa888118823224617903918a22f4c5db804503ae421c97b97298f0e048a9d7d61117ea301489893af11b556ae08387c504be56ac551571d8f7620f441d8d8d0a0e005c3e5825f1cca042cad5c1c51bc9191e32386532a0948a641895eaa3ef56ac3de8dc7045a0d8c56d8a232f4a004c2aa883d2f5232ea511c62f020e47dc33c45dd9446289c4c6805d0bba56128a0c88122632fe439f8bf699b31a6c3118cd90186196c37695a71f275ca455b49838d36188c4c1865b0cba172c29e801b0a0e364c0868db5838619da4c1c69b0c46260c39d948b19ee02c45b680e90a0e01b429e49839b6223ec34d889907ca0e644be971d130632246348bb518062fac61681d70916450426849839f2627c455889f514d225f434d889907320f946d888fb2e3a260c58a8b57172e30bc6358c7518822edc5f68c0508821a440eb907522621e0c3bf8489090e17ec3829228930736c447d869b11320f9413091892ada5bdc40c88811f562b945b38b9f17f2205c38289831b693e4e4be869b11320e641f280c31f265bdc4be869b11320e641f280c31f2646248a0834aae3b030c50989f11f2646240618a1313e23e4c1a591412def22045f851418882550a7c9cc2f17da3a6c6444cd9ae3a284c44089f117aa2fc47c98bee92fb1a6c6d88927127a2264bca8d5907aa25f4b7b8cd90e561c6445e869b0c4621ec8a085590ed2070c33d855b0a7a197405a8b6ca2831a6c311948b19ee156c05d853d16d93366b7b97951b62249c34d889907aa24f44be8d59127e336431192b91f8a40dc283853d00da03a48a080b50e7621eca40889f294e5ce6b7e8ac52e5325dcb8ec8812d695bf6aea888117fe2fc45f788231d0940de311867b0cee070c81b56f78d36188cb7b85390a625bf47e287bd0462089c03880dd16855bf6bbf8b12adef4ae4bc28b12adc310ac8bc8ec0ad6b2fe45ea8b9f17e232a45f755638dda4ae2659c33d196547d6ab18070a1b748f438c88a123e940dea0d810d0cb6006c79fc72b0a79336649d8db092fb428c69889710162041c91e8769218217d413f888c8087010c0bd4047901e3362021c55f0c62314463a8a4d1e7e010c0238c6b206e086c4be5037949a31d4628855f0c623cfc021804718d629cc6808e5712fb2f4c36fc6410c76033c37f8bb72e723222023c0430abe0d0cb5a8c2f0f4a4394bf440439e7e157c3188c7519061b7c0218c6b206e0682021ca7318a21fec63e8a330c0a15bc6808043041a086c10e8bd3259630144f88a4d172e2c544068c890c76227c376915b119625f421493fd008d40de6288c750ff631f444f8f3f0abe18c4526893d21b618ea79fd6e126be31443458bb70d0631ac3408c7513e224f479f915d206e30bab70cc510d162edc3418c6b2d6a43946174f3f927a43cc8ae9335180a30bc79f8bd2a06f314402d8c870abe18c4220842b1912306c45190370d06540c63550378852293481b56b5ad6a157c6288c75098629ccb7096fb17a6086c72b8d00adc327c4ba556b58882) (ReplayFast.packedGroup 6 0x25e46178c7517a6188c0eb8e630d3625c47c38cf71882395c2a280f30d22011409089ab135e36ac51a8de3100615ac60d8c7d0a26373c32e4d1d8b7622cc041805f07c20f2c2818cbb1a46234c68e8979185e31d431181d71cbe298c6d58de31006306c53d8c7c9cbf1dfc3c086910bf23cd46204d1d9976007c4978d1d18aa46fcbf64d1d9a4632ec281808311a634747f58681107224bc1f0886b10d217e43bd8a63140e22ec21486c90d96161c0a08e2d2a6a0cc4454842505924bd2716c8a50fdd34767f58681125e2ac455a8a4d14d21dfc0eb8da11b62309460e8f0b183d259655a8a69219d234e04183e30b762edc7f58cbb175a200c5d78d790cd2457a2ddcd1d01060f841e588b3119e25e446986b11126017c1f183991a1e348c3118f3512e2155469890a30c1e218c3e681c329e202143b485bb12c9347604183cb1a1e5b02469ccbb01060f2c1f088b3119e25e44698d1d115a42d268ec6231f2d29ee4568f9691a7020c1f083cb1166233c4bc83e30732343c69188d30c4a5b044b2ca7b12ca425a53dc5031976348c9d2953492cb2adc4bb9839119e46746df96f691a7020c1e58d2307c60e642818d0f2d8260e44b2869111a61cfc61097031819259660e97031811234e4698ab514d21dfc44081d717e1234e45988bb11024cb2041c5031a1e32ec6918899112a6054776868111f6369c0418d1d1cbe234c7ed81150d4a01444b2873f175230847168c0c92cb30bc5db8c1b03ae57146f148d39976605477692e721324b9c6918503302a3bb444a88fb1b4e32ec68e8d0f1132020c72f81150d4a01448ab862b0e761d143a19229185a31cc5da8c3f2f9a31eca9e81d711a654044b2911914a629ec4bb9634a2331a047854a7b94a625dc44084d32232300a4b2d689183230fc5a98b930d0210a4a258caf052a0dac061863d1492294c53d89b311021fb44b28c030b0e4d8437555019dda0cbcaa1544b983230b4216842f176a075c5888b930d0233242ff90af0f094ca621796e6a4534b9c6918cbb2b8e32ec7768da71a46140c44a88fb1a3a4b9ca9a8ab1149a605468788991cbe0454352805122ae1a049148c091e163042973c62b274948a67768d1d1a4632ec6878503113260546d38e5f112a23ec08a86a500a2455c3408de3156229347168bad1e162e92716ccbb1dda369c44a88fb0a06378c55b89771562293421884851a46605468e8d0f1132397c08a86a500a2455c34081d71c5a3dcc269830124522fec7858bf2a45311ac5e08f0b1791455e60f8c51189e302cc1d8ba71bc61214218970303ae2adc1dd89771786134c88cc25525cd397e44a88fb18d259745588a4d022a1a94c194d1d8106369c77698151132343c65d84172652397c68e8c689fb7322439f8c5c9cbf426439f97f8810732ec7768da7112a23ec44c86810a06343c6918083188a307c6278115174e075c3bf8a631b56378c4e793291815020e65d8eed112a23ec44c86810a06343c69191570106318472f8d1d199e597268ecd0f1976318444c93292bd5020e6918cbb0a062264c0a889511f6369c3408083185e04543528bb70c6211160eb91188107348c65d8d0f0a062264776889511f6455c3408d1d1aba29345318ab10efe1dec45d85f90b721114a809535022a457c41896632ca2156c2ae866510da1f24bd480831102549499693611fb62efa222cd231976343c28188991dda225447d8da722ae293455888bb058e1a046ae8a632afe29244e38d53082e045499497f924521b242c688030fce2d145808c25088a236a994d15f115a19947cb5229ad1e309a8e5d3ff0fdd34766918cbb1a1e140c44c8eed112a23ec6d391570d020454352863b23960cc420b92290a4230945d68d1d18a948a660e8ba5186634760eb92f70efe030c68e8a62a39748a42908c1d174a472cb0a5229984a2eb48e59500a2af1a046348c2d18e604543528bb5187e075c3bf90afa2ae29927a6d44b1e9925965da8bd118d230b44b28c3e99a342bc64445038a064f9c2818e350d52343c28183cb1dda58441978e35245219ac3af8cd1072548a668786ed0a0638d41e5832f1dda584420b8d232d1218ac9148cbb0dca1b8c45597e326520e4c12d8b07003651e403795baa6530cbc1e58cbb01625ecc12d81c125b902c659b80b1160d48a69b091150cd61b92281cd0f1976348c28183e11dfe5dc46ac8eed11f65e5434d9611214218ac20b959324524ca4b3593a5a2be156cad55329956e25dc44096d518d548a6687850307c23bb46ac869b21425dc4c1b50a1abc6300a281c5032142441e4978db0a1431bb4281910721425dba5a1c625168542863768503265248a4378889907c6348c8838cbb1cc642847e286232572037c0738b43214639cc43d92590a7a371c03785c72f660c9443688312ff222bc3af95b2a45322641f18d231a1e441c65d8c6118d2398c7e286232572037c5a190a31ce614f403785c7064a48a443653298d36140a883cd231dda24ec4628875220e11b41b08e4f2f5a171c32f510792762332281c6ed1a1e32ec6918503220e25e408a95411dda4e9449d982d2c260e6434086a5119a10a423697ad0bf25b443778c5f175230846068bc51866388c3ed9328a3db28cc8b351078dda007c76396108a07343cc1a801f1faa584215ec979274a1a943408eed0732))) (q (q (ReplayFast.packedGroup 6 0x88e11196352ad5622e2a785290af50bfe00982590552211c17f588984b242a43e458878ab6621633b87513105107603782a125a21072c41c67b135219daa5fd415297d6206009987f8eaa380cc3ec1b50f5161ee3de87bb046a14e4038587981ce1c9432d5873a15257a442885f30ced36d643d8e6d1b6955165db8823175d1506c3c868130e602bc317862d15b636dc317862d15b615043e5824f009d4dde23393768d0b1a14aa255cfab9e004ac3cd8730d0261de33b867b038661d62ac97a4a96f1a04c39867b0cee070c8a287c69b6b36d4a5b40b790f202dac39c555015f02bc5d98c4d0d1630f2c38c73f188961be61a873f188161b663a8c610e7e3152c35ca410ef561a624d841eb0cf2114c32c8470025618e3e497e110a152de43c8333296d61865fb86ef17f1617e33f86790aaa1afa7dec1c51f794c16009901d260953ae199833529d5617649f8da4b0b7208c63f585986460a128fac8ab2a9d42de1ec90b708c647d2c2bc6230cbd613e2e087eea76720c4037886d0b824eca749c8ab1d254ece9d9984f0fe5615630a8868b0a720c44355851a8c6126c27b584f96ca4af2c26c2552579355e10d839d1e5a355c9b2584b873a3ca2c24c6bb1a19611e62686f718b5611641e98439076004ac20cdeb0cfd60fe4998d48b07731cc3ea8bd0b0731bc47aa58358eca1d9c2aa982db03a004a164c2c9064d609643a8f24af8f0f248925771aa56227448340fd9b8e21d47c3867901fa0404bd982d8ae7b24d43a988f6a4fb49f497041ed90ee4f840f6564183fe097aaa0c0e50d5e5502afcc3c72c822c4c9bf5413803e3082790c9c7155507ce026913902063c840dc81f29bef0fe48678255193e33bc0e083930ab637da9c4c8a5003e1fc43f7941300de4ffa910c7670eca004a830d67524421eec2838c9e9ed31f846ef8a351e2641842b54661964614dc693805f0b0a1e7c7b48660a523227c729c8c50f7635462e58d8897032f2c1ea8bfc90af215c42d84d68c974a7c9fe8bf08bab12d40094353868610ac1a48e532e7a576a165cc21178a432462a40eb8a422e92043c087066218bca40408b87960daa043d37f1b1e249c043833108ba228c5c085d501162c4c165836f0c965202045cd5104020b2c56d80eb01164e243dd40eb81d601c4b80835297031c6401f408b80d6065c1a9408788ba228c463833108ba0f8c1b580d706d24a4420b80e117020804451893d124e0cc41f1836b01ae4a4420b86a92ee2022c04387692bf15dc6198862d10f52e06198845d11462e02ba7c52f0f7551aeb6a8f2a970351ac5c0574d8d3615544b890c1a1825e72b73c6ef229a5b564b98fd09b03227c6c05689a812444c8b3566383ae1a443c24ee59dca30dab1ac2c9050d58763779154ac2b22745815605928a2332afac323129a386a8e6c89f2399571642d8274ab7729945268de0802f378452989f7002b36149fe4013802a005c0098adaab6724cc44955ab8d623eda793ca711c4e3c9aabfc93125255506391865aaa270a94b79497992f24e561f08082857f3bcc24584d109aa0afcbb286050f064e543c255018cba172c7e24e119fd65dba553c69f1c21108e211887708390a0e5548aa7050553c62aa8541003a142c3e387cb196e0bec6f5544baf3a17a42c153cd98a21bfc64453a5af9a18ea6e7c86b1b9e21a28c6c10101fa5ecc01e4e5d983a2f6c31a88fb0ed62e940a3801f124e30cc61f961d1bc226dc7ee4a1baf5258124d4c67503865e920a3cc4117b6307431a876b174a567401f8c330dde050e39f8f18823722746c040f9808a1814377914d0d921b2c532858b0b1a26b45198e33145228b44d488011992074c0a380cd0286048c08d83a901f1019637789ff1b425e7c77f88531c8e01945808b83186e31d45d68bc90c0a242c39f8045229a29945318a4d1466281c8b3856d0d92147428a85d70a9628a450d859110023324066863e80cb1bbc4ff8da12f3e01942908e5d0c762edc6ae890b0e7e4632032c8531b42391c37789ff2f3e2e946208bc112161cfc032877f0ef6075c60e83dd11022fcc86a847d274a2afc55e8a4d1b5618fc06193cca74b242c42c88daa1ab0cbc1ee92dd1b3a02c612d80b080cb242c59a8b730dde29945318a6d149a0d446d589770c7618fc86a851b018603340638065274a30741ee97ab279b0cbca49836b187e4f1e21493a8a74b0c341dd888128ea09bc5f9847d2e9d397634386ef1cba1484302863b149e357451a8a6322ce2f4c996c90b0e7e3caa7a5c0830a060f2c15e4db5865e0ccc73e82d91b6918ce1f1832f1e9644940db8632a5cf18143ea93ef22ce28e45198977151a51d446c91aca4530cbcb3a51cf901a31728abc5551e6a390c2f497e6a233000c7218101239d433e64f855b04aa5f841fc93cd15b60ce47fd93c72f4d42d62e5836f2a26195439850a392961adcba64eed8332172c28495f500e1397e1f393dc8d9f2dec00f8b968bb3002405586cf0d9617642c84d1d91525f1a469c6231f8a197429c87348b771f1c2ad8e430f7a07fc13d978c8aeb343c65d85bb0aea3184635892f237e57aa2bacd1d0e76234c04183e10796343c691892f1fd620e467688f71c2e22a4a658fd3011a21a42ba886b1b9f1864037832491a7234c68e873b0b7622cc04183e107960e642818cbb1a46) (ReplayFast.packedGroup 6 0x64c4e98cd08327251c4a58c83268230ba074c7bd0f760d0c11b89e72d6603a46bf40dd912623ec9e48c1b0c6a4fa460287bb0f7a14e4298820d0462089c0388adb01ba196c376872d191201a40c9839f176d4f269e48dff0c4a21d41a18d7f8f761ef4b758b1b106f2bac2f787f0906b31d4326862527921c2e15687bb20f22bac841464d915a2604c08896e857320d441b801281d3007400c864d0ca61bb436098bb057201bc03594650a7a03a463a880d190658ec30b81e10e9e1ea215cc6530c9a1b04c5d88ab0dda1c2c63a880d190658ec15c91f28e17194c32686c1317622ac3b585bf00321bb431a8b97162a14e452b873302e235fc385874f102a58ec64158bb8ed616fc4598635172e2c5463e9099101651943858171297d279e45c86ed116631ac66898bb11564264a3287bd13ce05eac5dcc6b0c9a194c06188b3317e6304c5e8189032a038cc5d8bb70696389c508805b190e21ec7a48203180a1ef47b98c75185e20347db8c82b18322ccc5f864d0ca60e64c6086e93186038c5db83b91132321ac61c59d003219343298a5700e231d48bb880d1062320ac60c8b3317e006432686530312295c63a880d190658ec0df88311d2562fe84c86890a72519439958bd803219343298a5718ea2034641963b23e61674038883122ed62ee60d8fe52c9a1a22c5cc93d21e562de44f920eb16b62b443d58b3836e06d41cb58b18d6e2552c34cc531202317a83cc87520df1fc42f787f696c321148374765a0f222b41988b6110f6188cc56964d055a5b6c1b583cb0ec92d8645683310556107c17e87f08ecb22b420f8425097e06f45b080130eca212476f88910cfa17ac3fc5079915a0cc483c845107ba28241b5841f30d2109424c8013016606245bc8168b15f004462258ad8c5e18b456d58a991e223cc5c281c500254f2e22093caa74722b425493a2b14f0c343ea826ead4315742ac948a89bb397c628419398a21ad40c9826387ce22620c9c6b509ba2fb444988fb1eba14dc602872518d6064c0cb87b3185e5a84220839b1f562ac455b89f113f625dc1328f9b17a6014c107813701e65d6460d919d04c6296a52bc657236e14e452b4d6b87ce35aabbcc8530ed630bca9191aca87f1bbc62f8bed0dda50fc315885307c23564b86922900a25de46cf94ef305b156c64b57798eb61d7c334977930596256047809109795e865f688530ed65e84620970d30d72c64a25c6a50aaa013ca2587c6af432fb408a86830c0a157c31a8c2f176e62645328a4d06a228ccbd086310c755e865f68c2f2d1236345e95689861a1f84b44573f8dde317ab86d70d12fa3142b86c6351e661a9482a457781062c641978e37147a09549bd81c1045e12f49dc82fd0aee1f32b74c89120a95486c358c44a32b435c8ca8d289dd3203462a49e394ca298c5268dab2fba3ba49d4433f867e278a8bdcc3b245630fa784d1cf18a9005620b872f010e00544938f0917da22045ea907b866e59d2784c4170e5e0054493893b20f645ec635979511023c245fc517baa42105c3978015124e24ec47d907b010e1bb4bca96e922f65c346148f1917615c3620b86ed0e5e021c83d801512765484bca89272dd245ecb9f914917465c34bcf902f31555c3635293e92e195cfe47d8d5d14c63cac72e86a527d25bdcb86c8812e195ba66178c5f19062edc1d88de120a635746028a6307aa62647998e5ca2f723ec39f8c591752033c39f8c210762075c3438b3d15f21d14b9f8c330d4a4fa4898977d22f610fc21e863f14a635744bb8a632eca5ba2b9fd89914ca29348a45207901e481ab68cc3b1fa231baa90d795082e1cbc00a892718a224ec83d888117ea3c261ea8f091e660144b1e4a9f8ff6315225fc425083e06f425f40178b8a4ffa00ad07b082e1cbc04388a30dda005454f97a11faa5b447ea93372f425b0ca908bd918422fc400b8ba2aa435c34a9097092e7e243c00b8c5eae1b2f545cf970d18092a7e00a907b082e1cbc04386ed153e629c99b9895112a0f545ff8bf117aa62a45cf58abaa4656bcc558146ab5f2eb4ad78c24b15762acc568be72dce2f7ac56c52131564c6461096e7185162aea358bb0a633033c0eb93190c79625620b872f266e2a7cc4a907b010e228c3768c2317c22eacc4b8a5313ee231c214929eaa6745246ae8a631e3254cac54c9231e31629e20b872f112a0fa400a907b010e228c37698a32a4654864409520b14b2f7c6108c531e322ea2c51ce4928de628625884af002551be724946e953f105c39788a3112a0f545fa888118a2392454f946f91ea51bcc4fc767002562764259220802b105c39788a30e7600546228c430e7e314447a8e49153d005639d84170e5e228c00a8fa711ea0bf4258884d002562664919898a2832f9c5ce8be12d9e2f64c4c8bda802b41ec20b872f010e228c8a08c5f18d62fb499b8bb71bc235745318a5313ee368462086ed176e626cbd080151809626e6358c2f2a46320cc4cc6052cc5450620b932b2281625e31f80cf266e2eaac4acda10d024cd4adb507b882e41ec3975893831a01c2c48c6ad297e196c8db988f81ba2b6a76ac4571da962366288c451886290494b41efa7c207ba331c68b25ee18ec9f180cd018e198ab26c8ad055a5932b33c94d2ccd58d680093ff0fe555ae617888f184d5306a60808d2ef1)) (q (ReplayFast.packedGroup 6 0x2e8c5ec961d282660c2000c5552f3e27d470e80011c4e28445348d6d002a041c1838c1516d62cb46048bef174263740eb801f057e306a183c9f514d21554bcf8015020e438c44e8cf3124e1d9c47a847d003e0c1c8a086ef17bd0c1e7138a1108565c948ba89f51c3a00046b689ed1a8227c48ff927f292213441ff8b1d17522ebc183830b03aa0a5c37791170a331cf428c50e39c4e28448ce971311022d52083cc1f17ba542c605842b291e5faa060c55512fa156c3de8233041a37fcc568adb0aba5e549b6825504a61f1413d8d71112a37ec44c810711f6249c334942921c621dc45088a3233a60c43dd90530a7635747138a0100da5e640788e4b31ba0304c6f814129b22f72871c92711f6005443d833f017a4674871983120a6357471397991c96637c5959738b1bf637c5d48bdf2f6e2fdac6fc6ef11025a1ac6ecc0d18162e846f08bd69c97392cb898c1aa0a728445aa96451102317c8298c6ab1b70054c6b867714aa60c2c6bd02b2bd129563508c230d522e8c34d8c1f003e249c44e8c2114aa2f646f08a5313ee22541cc91092d2529564938a54b0e30cbc19a82d9282d5e5e8978640accb22b4a96545d985a307c61194fd2cc94d262c6945ca1a32e843488c0ea06f43443644fd58e4e091a7c1c31b1f0535464638fef22212caec388c42927719dc33d90370386506c32e46dfb1ae2fda00ac93b11261a6c00a4281861232ba00ac93b11261aa449d8015113a5e5c49d801511261a849a48681112a228c450889d05021b7c7ea890f921e0f446a88b2ab1b3355c10d961d1869635e62a8c33178a2f7c5d48d571885243e08298d5121e314c6198bc517be1de45d458d597ba307c6228bc318162e9c8cfd0c91c4a32a2487c90f178e30d45d5801117c1243e1f583731cc6243c39f86ef0fb6148431d8a751aba086c531970917391b7e4498681112a0e646e9932b233a467c36f58d3a33a467e440919e8dbf2fb460d8c2f08561b7abcbceff1e954d2649d8da0903b086cb0e45d3a692174c40e85d49fab0a043508fd52d99243e618911d121e5672ba5cba317b2004460f56b59842121460655af97c22f5cbcb8bd8a503030456d519f97e22fe45f7890f233d1b7e5f68c6b18a218c4ba58d630dbd2d56b5a8c048ba7174c3ab8b549f4f23cc0e28fa6820b3184c368c47184a243cad7403d820a00f2731cbbf17722ef45cd8bc3090a243c9134d5191025fa2595cbd517f62eec5fc918317e61de45fa4a4397aa2fec5958bba802b24ec46288c70332224c00a807105a221cc3cc86a52e15005649d8895033201bcb6987270e56172427297ad002a3bfc238428192760a0444945799aa22312140ce630af21ef416787bb1276290c44a8281046e49dc00e84e5119a193c3528e669cc715e43de82cf0f7624ec3568b0f119a290c44a828109ca08dcbd6801d1acd15e649d88730f76290c449857925021ab43cc8e62afab0becbea5277a50249dc3de570997c22f64b848f2eb1a31a942aa921f0bea620ac67c6a51b4215544aa88e3113219f415b94a302020faa775c8a912663baac66c42914d64ea28b6d16d1c92632ec63946eb19323d4c63c4a70025274e31589d2a9ef050421143479796200c5e4402f805e4ec4a7b834681d703ac5d352fb83ae0e9497d42af86660aba9bac47f13f6284c76487ff26e96316c5693849dc73b7c7718fc3002550a6a1493c8a41f09ec3de40b9a41e02e2c61c35114665a22a16c899112a1a844aa51d3a17a62b2070c0e123a54306860979d0cee19f4047942cb04f1a9479a85551c8617a4bce4a55810e29547b557af86b214bc3e0566db04e3072833c52f00e13e66b7597e315d5295647a82fd112a0f2c83398bb21223e6452a5383913e5bb2888c8c52222231a93dc7bd0f76224c949857325021f2c9c182cf221a08da731d27b1cc624ec44987bd114623347f78d0f2cd9398e49d889511261eec6a48d0f1ba64a0473184e51cce233293dc93b118a231c93d9701048d49ee49d88c7118a630c93d845f28c20054bd758c392763fbc6c45277a4ee6306167832494873634691893b11265db4521928124ee0c92c5fd8ad153962f619990b5866a2b6a734d0b508da39a285ac89d1256231a521c941161e290cbd64e69961e376a542d0b51195207e542881e801b363c44f90d71a5200340cc8e6881b7036c56d51ed88ce581268ac5711a291d5e3ab91ecb17736dcc5651ad8fc246b2c08c3e326452bfe44e8afe93b723fc3f083bb061a10c424289db1ebd5acec568f96ac7715fc2a7861d0bd21f1a157c87706620cd4157850915b50c9e27a84fb05de0c9a05cc89f1a5223140cc80b900e145a6a33889f082e51842d3923b0bde00548b45467913e1fdcb758b1b28c2005491d53c9913e5bb43de808728c21eec46594e9002a4832907c89f118a33e42e5920ea5f74becc4c51ed8eb2004a8cdd1ed14c941364de8a049b7b195c7dd86e2962f17c40e1801294af36f48cd8ce907aa05ea264c3d30991279e3568d0c89bb18d41ea904c81d31a448b340dd81ba0d0c3dd853901d2322444f8d7f0e3248f458b923a81d31ef410680dd17a6224c47d93c9183618d40748bb709ba30bc1d7946700d103a660d843711661ef410680dd17a6224c47d93c9192a31041da834900d227cc3768ddf0cb603a40358a57016a) (q (ReplayFast.packedGroup 6 0x275c6ae979685073334abd862b0c46126c1949523184631146298c6b1756033cadb89b918d2319461a8051315a21e40009613196a1f4c3208a4f1102336c5fc87b907aa0934106828304153336abd862b0c46126c1949523184631146298c6b1756033cadb89b918d2319461a98ad10f218fc96c8a4f19b63bbc440800117f2041465a95ef049a1f4c3dc82ad19993bbe311957b188a56dc5d580cf0c7e293c6ef849b1846319461a8bc72e361f848848f5e93733ce4777449baaf60ca431198ad03ee18ac43c8875002a584424d94fd1e4226e46118bab188a314c6348fab019e56dc74b49b983ee005479094fd2c225e7c4dc8c1f174e31445958f57189d26e60fb80151e4253f4b08977b137230b45da8fdb1e3126e60fb80151e4226e439f90a798424f3c5d449b9802a53f40a3979f03ee3c84b0898a5214e414cb718de1236618ec77b86451f5637fc3de8b1d0a2a2aac55a9467041a258c4e38a6900d226e4365877f039e053a853c01529fa58445248a4d138e2ac436486cb2b4e22ec2c381410852420c212946922a53c86a7e961116c62c945708bd9173a2f7c5f08bdd17b62fb45f586870e7e5c245328a63149a36ac33184431175126e317862d1f6e1994bf2849a921f31ac6288c5f2c3a2eda24dc9491a92126a36fcc0b174230245de80111821126e31197b506525fa48c4862b2f6a188cabd83291f6e1a044a4849b2fd2243c44a449b8c565ed431186df2af60054af283292fd23edc33296110c5e18b4c56887910ea371c8af90a70f96126c1029035084e10a40a0971b12021cfcaeb8f210d955c6e5d58c35178e62bc63056e3af3e452431d80eb175955ee6d4957aad27211c75d568b98b230ec5d88be7182a1a2c97e5437884e50dc20f557bb15a55ec350889907d6188c44983292dd237fc9b68d0f2ce7550cb88880d2ad95916c078c80ac0f22045dd47af836e1ebaabdd4c128ce62b412d83290c4618ac43a8d0f26da3b4cbf087c90ce63fec23e81dd1efa0e04abd960717622e9c5d48b9d17361bdc80f5607a8ce11f41c0957b216635fcbf48fff169a11040678eab253e1bdc7cf8e2718b22f14aecca11243155ee8598c8117d62f44c078c19061a1ef4215820d2921530643c967499ab291c37c8cd51355519ea148ba330122e72a14d429076a0ec45df542997b20eec5dc54138dee01a21c0cc1f174630743458380a81701a47a353c9a3fe44145cd4d63924631645d88c152d0637846b1929ea5b3308c5d58c0f0856033c96c929ea41b50e45328ab12b4e350a8bad5b70c7e18ec067851301d659cc5d6475dac222f7c5ee914117d61d748b6cf512751438e5da8c692292313a829cc1f184645245d14d43990230b45da8c69313230fa060c0c118c50e0660f8ba317b20e046104aa988823eac5588a4d13e20994b434aa399022ed45f58c692a66313a4d8d8ad10ea0aa43f849739092212c009466fabb21ff4b454329b15a21e443a8aa328de4b5433793bd00260ca412d8080865321d4551946f25aa19bc194892f124e25cc317862d07d6581c44c87bd0cca5f7a337c62f0c5a19bc3b3957a865321d4551946f1262188c31589270e5e584449792d50c3e23ec4b980510c5a62b443c8dff194a093cb3a82230a7e199433787c911324ef44478cf307320ca42d782870b9a083455480711362055421349b1a28626c47bc8fe0954762b455188e5204a3eb46a15025a5d2157477d4d43954623946a189731c970fac44c4d438cca1f1a551d8ad10ea3924974897314aa0fac44a4a55b15a502c652497390ea24cc8b640c181823122443d73f18a10d5644387aa828f051c618433f913e00049b687bd067e10bc34d862311324e441aa82032846589491e8d7e885f1eec3de889f2dda53a4043920c867f1eec3de889f0a6214bc28496ed010e519a185c62d003a006c79986a50a9a0f5433b867b03864092183c97331310a46b2296e317b103d66d089272e1903065d78c571bc22f92000c001018203d46ff8ada820f093c68340f5800206c4451897d26da5e5400a862d0ab61f1cc688a9d0f965dac08380f48363228c49398a2820f5d3c9e440f5b1ae21440478afa80035fd4bca936d12fa005400087cb0f8e5dac64f8ca5315a63449c18d8d31b6635c33b867f01ea2b6c3de8aa30176083413d94a309822254a91919d20a6357471397991c96637cbc9810681eb5cdc57d887b011e2274bf340c191460cfa000c0c10aba1f24bca855500a20054a6083d5073225f43de8233041a4db49c18107000256dc5d58c23181e5e645fc87dd17c2318c06789ed13ea10ac6a08d6d07fe100414882972e8e30d45a08b7f15fa007c4938c53312e190437a85152129000600a897d26da5e542aa855b0f7a083411980c10aba1f2402894c107320f5408393831bfe2b6c053979f060e0004b49842f1e5a2f9c5eb8bd517b611fc07a801f11025c4a07acf2d17ae2f5423f860503ae2f7c377830b0f0a1d0407a81b114d910be5cf8b9d2e362e82185c6051a86075c7968b63164a2f5c5ea8bdf17ca1bbc3c292fb14ca298c536842d085e293450389770c761354bb2851d2692340c39e86c8860f00544be936d2f2a15543de820d046603042ae87c900a253041cc83d5020e23eca9196cf1126007c679876714aa248c62c961d1761000600a81070002) (ReplayFast.packedGroup 6 0x3c04b888d3b11024402780c01f1e011d3600a862b0e9a487a731d1e909a51a4ec6a959d2b6e1a4c2908cc71cc64b9cba54edd9896242c6224ceb97c2318461a984b17f11b5e36b88a119d6232c0c5862b0dd133ae00f835b007e1b5cad684c08daf005400f835b0dae166445088cb007e2c2c7f794eb09811b5e36b981728f12d0e2ad87c68daf17bc4289691011a40721adc8a10e32232c67595ed0d6a18945a188a1262e3b7449f86d706b621ea36bc7190c4a2284aa791eb0dae3fbc7f9967086cb0654169836508e133ae5a1871919d63f12780d5d518f92d0e34d88a10e32189432b868902ba05944c090cd1685291647a8ded148a12c625880129c67249c7294ccda8b249ba16bc85310ea62b4316862f0c56188c00586a901de0934a7d892705ad1466061938a85af23ec3b581f712aa333444c87bd085e0e64b5587c92fc21f2c428854505ae38cc6418bed110e2f4c6028c5118be310458a8b57172e30bc3f0830d0d0618148208a4f13e628545338ef72366345c76485191e5538cec18902d29ea1ef4b5587c910425eac5ca873f0dde3cac5338fa5235a581a666cccd205a33347198c1d184230a461286ef0e7e51aa719cccd0ed638cc37686ef2c2631645ef8bc52efa41fc10d830d1e025242719d4f50ed622045f9913128d62fea68dc21b0d063f32666ce4717da221c5e98c51188218c463a8683262533163fe8c5689d3004c080867c81df002cc56887907ae03bc6fa8052849b002cbca824d26da002c02980ef049a041435484e91b5a5d5a274c00b00a603bc2748bbb272622045e944e98016014c07786230c5618bc31698ad10f221d4c2484e9198a2fd45f88bf718061bdc1d7880d2726407c5fd847d233a33343de96090402062c2134cc58016014c077984909d222046624ccd8f7a5aac10095590f913316311862b272642cc6288c5f185e322437b8441101a3eac68d8c7495471d4c47844e997fe4e4c4408c8281df1aa4311862f07ae03ba126c10500161aa4311862b17c22f1c61184e907ae2fe4126961118d22a8c570cc65112624bcba34aa388820ebc48c880d1f563184bc18ab0849b002c27483d717f21aa41268892945b249c8df44e9800a002a126c9272e8d041600580ad87ce0012005c6230c5618bc31698ad10f221d4abd810500162eac6228c53186a2f8406795b714322f1c1da801118c21ef4b5582010f9619944498899127e13a426f8c69083e4b6c607400b820a126cabd83290c4662b4315824d001602b447d896d976e374c5e9896d2fd10c1618287bc815b0ca4311800b315a18ac24d824d176e320c082957b015a31f43fe87fb191231d4bfa8bd312db1ef41da8305841a243a0b9c305254e459a056c6232f3e0ca40058c51315a18ac24d824d18be2edc6f08d5d14c6221c6208c830c0a1dec5268ab1015a3f6c4068f6318ea1c2c60d40ad820a0ca4311893f067e374cbf4400bb15a18ac311849b2f3e0414abd887910ea002c625890b015a2084ae881730dda584445bc93f21ad05ce6218b2b10ea54845318147940e4f6a056cc4b12162cacbcf81472a4229846a988db110211f45fa83d104b60e3a005d8ad0c56188c194849b049a5e7c082957b10ea002c5d480ad028f1bb49839610815b18ac6198c59015a28645e240ad921618148a48d5d14c61e140e9877b0e861d145278a351f4a2dec59e8af90fc2459c28e80ad145a38ca056c05d12da20acac2400bb15a18ac311832909360934bcf8105098655ec0fb88790dde1cfc50c8aa300165044485833f18762c245a58b8b17622f3463b80cf1bc20ed40228a4914a6271c4d989f70d921b2c726811f0b1e162c0b980ad12ce46e466289bb21c1002e39f86ef2f3e07dc45b8ae1163a2d6c56c8bb117363cac3028a6514c6299c5268a071f4a3bdc31d91b30d92145428e800b198628fc0a38eb695c31cfc37780cf1bc2294c6ae89b314c61dec7958bcd076a011408f80f311022ffc8818dba916f1bbc39f8aa3174a2f041da88b695475b8c5298d5d13ee298cb2b890b1e56604c5d28e83178128661f282bfb15a3294141c66511310936bcf81f716c62c945708be7173a2f7c5ee8bdb17da1814377873f12164534b738a6514c6299c5f18a4d140e3e9431d863f0d92145428e80cd018e002c6618a3f1d6e051c6ff8bb8828f1f84400958510521642082c49b2af60ca431198ad03ee18ac0828bd917ce2e745ef8be117ba2f6c5f68f210c0a1a1c3778eef3132000453298c31771041624d957b0652548c311862b315a0a0cbcf8147214e2a8c0828f57049a2204a608bf4849b548c777852118b22be459e8b7b18422ea430283b103ae033c3208a531aba26cc4bb8a631e0632a415f878301e63034898824d14312a8e3158623065255ec24d82832a46051c55180011999429e6288c5f176e221cadd989a95472a8cbbd8c5095475844bcf952325b22a8c39f90a71fb52a8e55193d9174654cc61453d99e323eacba88bb0a5b3584460f8b2b189e4f64a904f57aa46051cbcf97e9020a3d5c60f8ba716562f0c9f78c4a9eaf3bbc5d4801117893bbe377873f3155333619f87bd0652126c317862d315a5aac3e587c92fc219943398f7d11323fec1f54283893655ec19486230c56308c6358bab188a30d463280cf2b6e0a0c5e387e1002204143de820d1ebe))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c4435488932f2a04545f38f0117fe3204018801f18b224cc614839b1262319437888fb088238641068bcd04361ef46374e199c320d2274cc33f017900fe01f88af2d4254b46d9c55b3105333e37691c096db00742ad9416960f08343a6cf5b1f550b666d08e431b5a249cc67403180b631fc641888117fe3c0401841a59b7662b203ecdfd05b100c60d28c8311022ffc7f9805b18fe00c403e800b0a7e2b2c08584ab275e1d32565cfd32fc21564565453f818a12843e59875159501f6641888117fe00c403e84a1018a016c63f83cb034a312c7f98c3b17621a2c29f80630f9661d4c568acb871a533a29fc05b18fe320c99f888117fe48a419783cb034a312c7f98c3b18de391c706842908ce3204a0895b1199e14fa03ecc8311022ffc0188acb00fa097417e87c89597320c4408bff00b631fc510c6a11c6914fe641888117fe0cbc0d28c4b275242144e98c5880fb320c4408bff00b631fc9148bcd176230a41dd8ff3187601141978031034a312c3458c6503ae01f425e810b1a26096cc568fbd0ab654146f8887b0186255409188a11356527462c407d990622045ff805b18fe0f2c0438955112900c60d28c4b1fe630ec5d8868b190622045ff805b18fe14fc51086a118ca00c41e5832f2452379496e8dfd26f656f45e680f30cce042c12d8adb01f6011400981ef160e21ec3e382352d0237c4289852f00e2288c614807d0776075c1b58121018636cc4d54a2388ca13c2018cc8300b631fc51086a118ca14fc0d28c4b1fe630ec5d8868b11022ffc5f3800b1446033c01887c7179a1f2c02283b50f760974289864114a626cc4fb811f1c9a48d407981d70cfe30a4af483d112c20cfc74c4a218a7e320c4408bff1fe6016c63f8e35001661da29fcc8311022ffc02d8c7f144238d45d8853f0f76288e02d8c7f19063fcc0058be7034a312c4408bff0dae595a510cc830ab60694625888117fe3fcc02d8c7f0d4219b46328ffb1bca2f9c018978d2cad14fe641855b034a22045ff8ff300b631fc289853f219e1ef41068a210cda3fec6f2978c944306946258ff318761a2c641888117fe016c63f88991c6a0e645f380cf15963cb219dc21b076a44f44eb827285b30b6433a8ffa834b320c311805b18fe1a6c4408bff034a042433d8cf70be20cec44c83d5179a3fcc61d83d7176201141e88c29073238d45f38893138628843aa8a2318ca2554061869103ae52048668122938707147e941a59906188c02d8c7f0d3622045ff96a131060b6412d87c9138633dc0d28ffa9387320c4408bff0c46016c63f869b2d42620c16c825b0f920ce42ad889907ae38d45b683d5179a3fcc61d8bb1008a0f44614839917ce224c079810b0cea4514c39901d0456270c63289550d22075ca408121219b30544d68a131951407629e806f047d3fce80e8ff3190541fe3118d3a994f1bc4597c4411fba329c597501d919e016c63f907f0d4a0ecc07a8d5917ce4074853cc951d7541fe02d8c7f20fe1ac45918dad2e9a5f2c698507f80b631fc80e83b31b422f9c4938d3b31763aea80ec34300b631fc625901d124e24cc4988c81185231949e78bb12876633c721501d80b6368463f4ff380b631fc4408bff1f9b15547698eefb15a34ea018d7951f9a0d0c6258c830ed62ec40678eef1bf63204a0895b11fe601440188c59007e3a64ab48ab11d5627c41cf97bd17fe08349654031868637845268ab12ad222040188bfe9fe73f347994eef98962ec4343834319061dac614874d279e105c6408c5900023ccc7774fcd87aa5c427c9c97d0a9d36f6072931c8d271a6c6ac454f8d3636c444c83e512a9138623584e1147902d67ab869b016908f611e806f2e150a461ea869282c30a445cf8bd507622fc205acf571f263d5c05a862531a102d67ab889907aa0f9405e88931f36189400f8fcd1fe6407400987c90f8e093c13e854f15b6058405a870f0e9e36f205ac01f112602f44aa953f15b60584312801f0cae19747ae9579016a07d443d88af0daa40b625c81c6a03b154c3e6827f0b06183430789549fe73f34129888c9f9b3d5c7c9c89907aa35647cd801f13061d2438792109eaf5e541ad4f218c561aa408093469a77634472144c1817a5ed475d435b89825ed400f803f06b618ac36b84c1017a343ca7e96d92d7a3e4cb3546d787aa4d847998f4900a21a4e965846b059e08f2260c0bd1d750d6e05e93951d750cd635b8050817b0d6c36b8af71a7602f4349846d098208bc1f0913306e20cd4a6144c1817a1a4c2608167866661c205ecd3b0dae1c74389871f15ee00541ad801f007e22843dd94652f025c9c027887b017a1564bf398270a0e399a05ed727003e02f428381672fcd02f6b93947915b602f43754693961634ec36b87130dda0d6c3498f21002a007c01f874d2a4641cc6288c2f18d62edcb868c4117da18c434096c89e432c2c36b87131a76007c00a952306b600fcb65874d2caa3d5c58586d70e2634ec00f80152a460d6c01f96cb0e9a3c843fd8c63175e31249138be49eaf005458591429e4312148a1474daa4630a4641971518291a4e58586d70e2634ec00f80152a460d6c01f96cb0e9a529cc6a86932e1d217e27d84f3036e217a69dcd3b1e030f5c0024d3b8e9a0d6c00f803f114218acbca8d3b10f60454b9b87bd04065e3269dc01f002a) (ReplayFast.packedGroup 6 0x54a2256bd8aba19daa78c90b1246306c8738c06a96f303460c86ed2d8e227c9df801f183618ac90290968b0362f41b741a7836a506a0c0c6a51ab2013c6d08f350aaa38d42c090c129e21e4c31191a080f72ba4377863f1176060431d85bd16d60b1c75b8a3b136a1b2c36480ab0a02053c03d81a7033e1ff43f3877f182a29846a988db183657fc31a86c10bb224bcac0915d31b9176600a8575183101ee36586c90bb2053c03d8590a8db51b41168168a81f1d540808aa68ba722742e953798e8a4de20f9c3d30d4e07ca9cdc0c906994a8e261981f281e2434945c0151829011e4c68046a113038c3dd85390a6236ceb5e80708c5f21d43de987b046a039c32d872d289222c20d7c1a9035e53922bfcc7f0afe321c44e8c85114a4a8a2f9c1e30f5915fe63f857f0fae4224650939a8aff36cc4678c7f0be62f3c3f08c3d0c5e21d49d685551c8646643e58ed305f6013c94598d72fce19fc2f4857f02114a2e2aa87cb1c860bec769887710ea0ba40858fbd0f7a1eec33f839106c614ac0df92808c5f3134945887517d24eb42aa8e4323321f2c76982fb17661eec067852b021219fca75987531ae1a146c8889f0c5e10dc64245f38be6327c9cf45f39b664a2c1fa85f32736227c64288ab189a21d49b096e107a60f1cac08bb3296e2fa4067862e8be7155446785f2ad9752fcb5ed46501b136ce63f96d9187a1f5c467928b1b6617ce9cf8c7f187a1f845e787d707f25b2c86785f31ef936ce3f08bcf113e22ac6428c5b1b661a0434b8c67218a1cfc302922d1b1a2fa26d9c7e1179e37fcbe288751b6619ec7018d71038a5af49cd4db39b66451478a4db390ea023c6d99222ae07070c8a256d9992a5b620a9c15325015b66b6c8c79113e387ab70c3cd26c15b6663f87fb192a31c2945cc7f182e228c456928aad971f8404f87caad93186c2f287511f0d5af63f090cf179d5aae3519138a743249c9d0569982d221eab40d7290c7d59c66348605190105ce34581729f17248c7c54cbf804a32fab35c9232f71454e49197609d7f50e475f475da8721d72032c63500c93de60b08f7899ab233c8a940cd819a33522bbd4870aed395600f8e5486a7130c1a952e792164b9ab2cc9232f2155a60b49568a793248c9e453198d0e4c6297dc92325f556eea859658aaa72404b8154ebb15a6102a3fc1693121407e1d7901ea8d70e6cb7042bda72a0af2709c0151c2550deadd8f36a18718b4861543582d253aa9e5c3b127954fe600f9072a1b7189486d4df5867237d29d1c15f2f8546b649191aca5d362b4aa952cb866651aa953c625259546de31492a6883b0cf420e4f5f8c5a621a22dc33108b53d2e9ca8f4a9c5b0cdc9d14adb865e5f1a563c8431c59189e31391b6914f220c4534629ad325c9a0b7cac7029905a6313816881bf037c56d415982b22b6a0a9c15315b5057e0af8ada8213042456d40d981b22b6a06bc0d715b505960b28ada817702ec56d41698c522b6a059c0b315b5029e0538ada8037006c0b4416d803605ba00cc01902d93a5e00c8168821b00640864a199e0248a450c83d11bee1b5a016c32f005a52a4815402d865e00b40d28391021651fc009437597a20dd461f4ad387762b4a0d2c4b5010900b60d28063005a0424a4b8ada992732045e88c2d1ebe30fa59fd79b184100b6047802d299d18be62d8c4d190a154674b93a8834b0cbc01697c70206501425a84b32056533a08ec5510d4e19f2016c879034a016c33398ad0c46040c03188990ce619c408580f30c5a18bc43c8875176631345f48b3f019e305c08e80af0d0a00b461583b108560d2c4f68d41192611f41c692e907fe1834147820b044e334e0278582992750d447c94891926506208ec0cf003e316c08e8c2b19a6128c64293f925b60ed45e74b3f803e0dcc2568b3f286d04761d880cf003e316c21592fd069632144fa8d6d1c3a378431f811d18ce1bb40e4892b0f5559565d88ba3173644145d04c939096212464956078dde5c8a1aac72525e6063c1aa55e998be30146288c2f0dee0e6c3a6514fa29e2edaaddc8fb1ba650e2adbd62512dd56b641a80dcab3b3d6c5d8514f974a2eac9ec914eab0b5e7cadb8c44936f26dc8295569af1a142c3dd50c3a18619da768c8a512663b44a9f8edf313d553eb578c4eaa7f22944998ed111e223d442498c6aa43072426b550998d230b40eb8bb4a9eb038c35a8136a9d71c94c4854c388fe5312843d08717462efc1d48bf0a93b32046328c15176230a4abe94c518b151ae116820aa8d334bc5cd5459989e310c6058ba7183e53146224e6d9cda423c56d53db8f5222443d653d997561cfc5d4539383262eda983cc59178a317c5d48c0d1842276c61944fb89f64c1c27a538ba79a31aa85ac8ab13a6424485a5205915648147a48adaa3b71bfc8a4517d803e476c8be977512a9476e00f91db27594d1e422979ca1a343446044dfd9bfa4fe456d531d9b6e4c5e06d836a8497089c12540dd81ba2fb2174c013108a0ba26e6c69f1b994c1e17780faa5b314e439585cca597038c38d865aa54f189c43a872b16260b7c15190790b4d49be0729508a43f22b454e5133aa5e5122880c14b199540761d1901c997f1b2c36481750a0232fa870c8a31a52117c58988c4a19b02f438c923aa03b086c3a64ff39152628a7adc0310d52)) (q (ReplayFast.packedGroup 6 0x32542768bbd1f3a301c60a830d05ba411460796ad0082425c5d085d917ae0ec460c958102fe1ab46d68c1b17122adc4bb84d7156227c45598c091ed204641a55045982a425c2768bbd05ba3e746038ba102fe1dac64a8c0921a235a6c4c8d479ed2299a276c2dd00023e746039097174217645eb817f183256046a38c0f25163f5c55b897720ea13b460a869b27d23fac8ce44ed983205fc7ce8c070bb22f5c6a38c0f1fae2ad453482dd212e2e84c4c8c9518110b7627682dd1a8f1ab46d693e92d890b767ce85d91a8e3064ac084ed17ae304484b8ba1180e0ec40bf8ae9165a303c9458fd715622ad455b89f114d225dc767907505ba35a4a438bef1ef246742449045043a521460a90bb213e1cec4b84d69983230448838f9e9a8f25f4276cc11212e2e842ec8bd71f3a301c1d88bbd009e42c46a38bef07d64b0400a9153182a29b4b888d6909d94b067ce8c07212e2e842ec8bd718324c9cbab4d478bb242c484b804f177a2f5c6088ba11f3a301c1d88d47258227dc8a98c192b020d22960c25b02d209042ec90b1177a2f5c608909717423e7460383b1156e29b4bab8015182a1fecb8898a71826275c44f8e272b4221ec1c5834d0186364a6a3d2c1156e29b4bab8015182a1fec609889f1a8e005460a8f9d180e425c5d0817f181e6264ba68c08ae233e746039097174205fc35686b12e22303ababcf9d180e17645eb817f18325d4c5c48fd7182a306c60786ad1fd54b068a98c192ea64b0460a5153822e425c5d08f9d180e005460a934118121ac49b591529f3b3e74b91c93f1b613e767ce94b787ca369a7cecf9d1b3232547da94b6acb3144c2b74d998d5a3662a5bd3e71f3a3064a5b8c1b126636c2a5bcc09182a303c3028917212e43445d08bbd008a4c442ec817f0c461a6c5b696a1310615142b68a31146a36ac5339519252e4534606873b0f7a274c67b820301753e767ce8c1527cf25246d852c1a57a4b0284bc6b51ede425a9dfce19041a493a978c9273079425e35a8f610d6a098c7cd8bbd0bb22f5c5f7839d02fe301c84b8c19203a560470c91091821425e35a90971e22306a2ecd7ff25e25ab42ec52f18bb2343c60c8f9f1e1f1ef4c3d8235045a50d269ac489039613522eccda707ba301c1f0805f07324f9c5f78c0f251613b42ec8c1489db2e8460781d725162ef40bf8853061a5d34604931121a20114c4c8a6514da26b41a88977024234d478941f187962c8c1978f9b0d6a43d4072926f25e2014c09d82d326023c3c07f807109da07c449e847691cf0eec7894775a28a1fca0bfd4b7181605fc35687751a1a305437693bf1832203460886232572189c64a85392d4262140a696c911ce21ecc3f8fd32b27362c1cb53bfa96e302cb56817e8eeb05fc5f78775126260f2770d09101bd1dd6a5b8c0b1a3e05fa227c5c72d9105fe2278bef181e05fc60a801518321bc4606801f3079113e607817f182a005460c86f1181a140ca5b8c0b0dda1a6c78092110ebe3ebcc22935682ff303c3ba8c1b121605fc2df844e82ff52dc60586ed0e0a1bcc0bf81850306306460686251616228405e8c0710f64efc0a698bd17de46745eb839b22f213423bacc0f0dda007c60686f11dc23062227c44f180e425ca5b8fb51815113ea5b8c0b089e30243ba9153177a521c84b515390a60984027974c8eeb52dc6058b2307ae425a2eec1ff046d113ea5b8c0b089e1ad47b79096889f1dd4a5b8c0b2b26303c2af88cf10a62e848688f930c0a157c485885315d22dac5968bbd26225964022882b089e29b451c91530ada011c2ee9048889f0eec022830d03ae26cc08b897702464d0458f93a7068a22e42274775a96e302c60786050abe242c42986ed151a2a4c54a8a3314d225dc3ba97231742075c3c1873b0e7e303434d92b92422522c2898d590a8a4c442b247758abe130c607890b119e52dc60590d10eea3e6c5de8f012ffe0c345f7919d2f0e1352ac9c55f10a6303c4149593262259645498a6911022fbcbab86811ede4342babc88117de242c77981d72ea33c045d0572391023c045f75593919e214c7c954b78c6a5c8c3b586ef0dfe564c6068015017a3054ba79383296d454e3a2975a808f1f4c8a9882b008d5d3e3158d3aae8f05bcb3a5739817a48ec3de971905a60004b9c573f829a59d2b9cc2370406274ab91cc0f2e461a846d78e352d895ca6c5e887a9ed30eec0228ddf1ed2444c9a047878c821e1c08f5723981e5c8c3508daf26da3d7c1268c1b18321bdc606874902264bfc84b88e78212042c12d97b30f92451447357238d6e4dac60c86f7181a5c6e2aa862b0e9219da03dc6830dde3cac5328a63149a36ac503807aa6130834bdb432b85460b5498482ed06555c56497932aae236264604528b9236248c9454cd98d365e546ac97b502c2343c66c5709a1625eda6b5c6bd1ad54a2e9458c18adc35bac3de56d9ab4e3634b3c56c78d6a4a9c1f488a1219a1c64af6923d2ff60d9423882d10f7a0a340269258ab33186c04785e72b3157fe44e89271aa1441e6048ab100b6305c526876b0f6657fc60686f1220e3f448688f9b181557fe00f80b51836613484b51079562016c60b8ab514d229343788fd118163e6c5d081d70efe1cfc8838c1aa88b07ac1e784f89b1357fc6ed892b288a304444e87271b1156fe3d995bea88b) (ReplayFast.packedGroup 6 0xef41cc80831d750ef61e08347077a0e6475d9123076e34848f243c1877a0f0475d8bd118262fac1db836723c9304e1cc8ebb01064c6a608c49f0942004a282c32f0a090ef61cc8ebb18262f4461683bd075e3042609c3991d760d1c6ad8c131849356e1a383991d76200c6138c13877a0ebc8f2808322450f0660983472f460eecae38c132f460d1c1e091e50732348475d4c1387323aec5e88bb5076a0f04608cbeb01064792607c94d08c613d427981e9064201c2606c75711ed302e07994d6981324dc41c849d12b9301e41c87bd126e2f5e3e497d52c811a3634687ba977b11441988cb9078a125c4b0838f1742108c17982052d3e34fa5d0cba103763a5a5d0d5970376006a574c6972d791b7e3bd877f0b72356a314c19f029d074e2e5853c82ff250494a41439d8a0e3a08cc6a3194503e695e8b5916c901ee8e3941480830a04020950700f64f0407c974f181903e603d8c0f1e66046460581d317de01ec5b88ba10d8201041cc83cb07aa2f5c85898dd019e3592020c0f900f6074c5f782810232302c0bf8b711742010436f8927127a24fc60d8c0f1d9e301c5eb862902863032314c04103a62fbcb9c80bd0c523e7236fcda100f503e603d81d317de23ec9498d49181e4a2c603404183a62fbc14080f911f6352402040f980f603e460d957f00f6074c5f780f9183660fc603801f181a30645b88ba10232302c60786870dbe38d45eb8931819e26e236fc6a500f503e603d81d317de0a0446780f90d4a3d3a07ccc1900f6074c5f78b7117420464605817f0d6e5d0471a92a507322f5cac08ea480f7074c5f78281182a0464605817f181224c460d8f0117421a2c03d86a127d22ef407c8da91fae4db471a8c0718323da455995a881f30a0460a8c1103a62fbc03d86a127d2203460c893d1c0a1b7a03dc1d317de3c0403d80f929820ece91486d681f3302403d8c11181e0ecc5de407b850230544988c1b181e242c60481191816074c5f78f0117421a2c0bf8ae916d6287c5de931100f630649c18c13017a303439f80f9243a3caa03dc28103a62fbc60a807b181d287e1ea8df680f73e7c1408c151262306c4858c090232302c39f807a926330240e98bef0502305408c8c0b02fe287c498960f1826362460c90f317421a2cadf8c11265660fc5de8c0700823f847e1cf691565287e60481d317de0a0460a8119181605fc6078683143e306448b880d18223c04c1f8ba1180e62645318a671b563da4b6c8bbc943f074c5f78927113a58347248fc3143d41162f887c69faf074c5f788fb254635246034f9f981a18aca878f9da40a056c3de4ecf96e25db419783cb1b1a5fcc6db804f00da11bcb1d93168dbf074c5f7811917ae3c0436f4925acea5d1cb7c8339065e014414844ed9e021a942aa8e43009e4d1a1d9c281182a1f540e98bef0232302c0bf85210c0a1a0c31d8a4f146a459cba841d3876613b45d083730502305408c8c0b1b5a30240e9868b11f636945eb8ecf177a355c6088b6d1b5224943028c0e9d9f23ec1408c1507ca53c444d86a1181d36b63528da10aaa252c860804f08970f9444c41d383a630441d984ed17420a0408c8c0b1812112c5eb8d57177a0f946fd950688970a0460a985d2ea5074e1d984ed17420dcc1408c150232302c6d48c0f0d0e18f4604860503a63064c2e97f516da24920e9c3b303a60f949e8983c83a70ecc6d48c0f05023054276863d1812181408c8c0b17421a1c261837302fe2ba45b58bbd16da4c440228925068636dca0b85450ada28c451a8dab14ce204c45d878503a6112a492c1190f7a08342768ba118122ef402282812622302c5eb978d2f6e07fc4f987cb146a479a31ecf33304e0f9402743b3b07a0a0431e8c191f3e0464605801f181a36bc60782810c7a010460c8c15124a0ecc452884318121f1c3e487bd00f607fc39d938911f1249614089248c7b18f42768ba1180e0e941b9828102324db46d686a51b42155449390c11836017cc694dad8232302c2768ba126da303c3438c07050230540bf8c09313229945338a4d307a007c49398dd1dfe46fc5de8f69289918f6978889489db13b408a8bd689db13b460c86a925e2224a2ecc6bb26d513b61408f9f015a22cc1a1828102fe301cac0804107360b768848e1885030b742768c071a1a3fac1408c1b1742220416e8f6f17dd13b67db82dd89da046416e817f0d7a2e8435b8c0f18160a046038d2317ae452452989f7258e5ed4b848bee89db0b7435e8ba10d6e0a046038d23129249ea16ec6a905b90d9e1f38d2085bb1a845d08c090d020b72184c5bb0f910b761408c070232302c6918bd7019e252400a8c190612293c5298cdb13ee0b746088803182620c480b936517790b766918bd70232302c96382dd0f790c2608c8c0b02fe18f48c085130f76304216ed30917dd0a06607801518320464605928b0aea4f3c5eb411982fe2ba45b58b2d0bb22f5c84b8ba11f3a301c1d884ed177a046400a8c192b02279c607928b03ae3f5c5588ab5156e26b453489771d9e41d418182810d021ac43c2877f181217fc184836685033e7460384ed177a425c5d085d917ae0ec408c89e7181e4a2c00a8c192b0205fc7eb8ab712ee3b3c1819075156a29a455889ad03ae0b745748b6b165a3fac60d848f192a302486896631de617fc140411985ba))) (q (q (ReplayFast.packedGroup 6 0x331462c432b8c464c9c350832b1b6233bc3c587210e4a33dca4592ad253a1972677c32b1b6224f4311932725724bcc97485070a7a01b4a019579275e35c467797c51d7533be95c92e90a0e4bcc993832b0a7a01b4a0195790c464ebc6b88db1127a36bca11925926be252ca338623275e24f46d79673129624f447d8d8b072e11f42548cef05ea59143f992a2a5d34c9c9798db1127a188c35091a10cf61d443aa801328365a4c8f85217a7ee500c974441d91fe31ba195c32b1b610d8ea0d96a50a7a1972195c6a10c464c9c19591a10cf61d443aa878b00264bcca0d83cb065e0974ade93170f9d0cae35088990c463d7c2ae98bd06564ae4979853d06c6037c2e39889310221ea195c6a11ebe62f46ac88991c6a24f43119879242e4c9c6d7870f0f161c84a0a8cf70a7a2e8432e836106c6037ca0e887b0976107419588b0a64f604422747b1a70234ba227d0e50d42049c993893d3172225c99b8399089e1ec4a81918900825bdc215888117762fec5fa8f2917e51ec6350893d112e0e6499b90e51b5e31d46208bed17a631446d78c2f2a065a9c020444f927a1a845b48723025a1ec422792b8a64f049c7808f5b24ab36bcbb792c3110249520c4c18917411e5e04995ce865b22b47af952c824f1dac12686a111263d7c093832d0f16505433c94652cbd0cb63508f5f0ed609347e280e32d95049e35088991dce3d7c3b5824d310a157430d934711264db46d480531b5e5e343de8b1b0456080c196887b264e61fc7e982ff1162049c3cb8675026e4fd481d81950845049e3508679024e4f6a9a3c6a10e92044c093812527b64a6c993ce670f751ebe04787aea62f0bf4a9452efae963072895c7fb18ad186e73c861a92330eec89540b98dee24646f1400d801a02e28c6d6bf173a0ea45ea512397722f145e192fd1735441e3fe8f8c9f6330cc5ed8c3125fa2e92606d35718193e3662b8c49175e2f945e583b525f9198e37b86629f0b2ea40678c429e3b233c0184eaf866e487c456809302d2420c15695cb2c2e004c55d8ffa9d2b20fc258c4b111e939c62899562959b597c5664e5187be36f2705c7551d5d273e1e492ee93074d4c45d47598d265e544c143678d363e321a3d74326a2632a140c8b3068e3c74842828110724632140c8b3068e3c748c690851166016c8f2801f125e5fe443487592bf6304c1408367224660544ff89cf2f45304e49788a9148a179cc5449cf87324214459805b23ca0d1c78e83672246348ca6195c68eb322cc02d8daf23c91a3e49a88a9170a12d63ab88f089371d648a943bd8be217ac37043478936394484288b3139e156c0a693171f62426400f973d2ff257ec37884b523ca304c3478e711fbe0b84a9a83f915620d1c1de8e0b1f0939c61b986951d2912d625a892f1ce223da7d8d31711664d1c0858ffb315a4c9c4e7855b029a4c5c9a3810b072e09547fd98ad072202342ae849b1ca2157c84288b3220e3c048f383d1275e5e8c89195c72bf6373c1b381d70d2222440208fb10cf25fe439d9838a68f4c5c4e7855b029a42146c590b1072d4c9e48088fd2bf64ebc8f25317939e22cc2ae9327002612ac98b5327916612a498bd085262e57ec687931aa62f4214459805b23ca479c140836722454c463a8875500254a5677d8b4302124a52978c2550f99273e3e3849b91664c6c8429845021639442af8f0123ce126cbd19123275e57ec1b38041066e12ac1c8839707a21f14ae3867b279e1a6c4e752a3916642144a3931aa52b1f3412e94ea9ca33944a59528b810a1f3293dc15f0845441e459931a9ca342142aa8ed31ca2042c8834e519166155476998ad0cf61a9498d4d7b80a235ea710c8771ca1272e3af875b00250d9e93d876b1c4249ec4e595c706ce5e8c842894911660ef421b9099120236c44e78c6d8dfe3a921b3c3672109272e459927b077a0d1c21b876b210a246c94a97f90de2353c70c8ab11556009c162821b041e27c44e38c6d168a2e0c40492a32516273c4e5858f0d9261b4960c6a91fd54a2e95190850d6a3fac94552a38ed649ec45992952ff210dc1de891b1a9e2ac44f883531c424a2a94ac8b3003e42644408f1d2516273c9e78f012f454a2e459909924f6220478e83bd086e1a6c44c83d72f4632a4aa98a130dda27c49f5527ba10a22cc1fa928b2132240494a95c724f65fe47ab869b27d2336294ac8b325164264480908506462524a00915d10e636c434085f9139e0d6c37f97f90e7e48b2945d08525165ed4ae3528b9166007cbfc927baf2a49ec1d897a2a4f7421445983f524f652ccbca97a30d224bf44e78db10d363fac44c88fb21320f5466c527b8de210dc1fa86a524f6571c48d8eab2516273c0678ee72f454a2e84288b3290a521c66c9098a4f74214ba295ab2f46273c815c68725f93886842892f107221a443587c70f920bb42f280131072391481591531b9d12d6497960d107233b46e28869096a179c71051e78796020a8e3c0cf2d0146364409098a1a32534c2293df21a1454e2538fdea20f61145a18108a1a36114be08012a163156c84bc55d02165ecc0845019994a19ea6c4c3d31b113f5e652867b1f3f19dc0809874994b3294c564ecf8ab615748c64d898206327c88a8d658ab605326adc80b10065eea609d561122657aa1dec3bd26350f0635c9018877b) (ReplayFast.packedGroup 6 0x21dc01885910a4e5b0a2c8c04111763f8421495312a29149e35486812e9e2ac451985268a07007c1ad86a90d025d3c05e9411143e140c0758ab11466534c78e852791661ff475d8bcb223630e45d780450fc21496b2c87ba81d71a6c20b80410d4222cc35486a5117610a40758fe12a2a3aec381808b25da1eea075c69b082e18ac37340098d36002462180eb14ca288a075c681001231643528c33178a1f8428186050d522ea40228a33107a15ba004c50306b61a6c35086a90d4a1a040048aa10a26149407587bb1759149601886810d361a9435486a106b6140c0048aa10a2645c4302873f252e29945318a4d146636ac50388bb0ffa20341638813085200a436586c902ee14042928b770a4d14963028de125ee030c0458b631772017402287e1147e15b42eb8590801322cc3978c3b30de31046188ba5001214945328a63149a36ac6f092f711762f6c0618b1e801330ec3fe80088a4b1dfc0eb8c1d0ef617e42898525149a378497b8bdb0186022c214846327522aac4e3964f0d91149652c87fd101a1492004caa1166a30ecc378af116e631046188ba50c7629246ae8a4d1aa6271c5318ab11ff21b2c364877b26f222ec40985d110b20b1c75b88db136a28ec87d85910012053a550caa1174e29046258bc3311a1f848cd4aa18c76293c6ae8a3514c6453c5508bd323f6320a550c73f229a00c2511c35b0d521a84352914f0d02140c5e28c5918661f84302883d1ef6459a41ec8b3225e509a2dad89b1881149639f86c9252e45342da85010ba2149467a85908dcf1a8434d86e72cf64812281c6a10d36319440687fd1cc2318c2818c530eeb18ac20b8f9c8a071a8463287fd18c62f1c3548bab0d36311435286810a0603bc5f08ce3243e0ed496d80408a071a6c3508c650ffa318c4068e6111661aa435283cb00c662b490f83cb0f7a1eeca16823529d214fc96e8de516ca042c3ba435b91661a6c35085032b620d6cb7f470387a21c0c047810b0a091c0e19783d103de1c0c60895bd00251c0e19783d1082e18ac048875b0aba19fc9bd80fb0e0628342f786e32db63e54232808a8e070f4420b90d514464d54a73435b91661a8434d8f3927161bb41ad86e78c561b9c42389cb15424812373c8ab0c561f245a187c704b619a46c595650dc9140e350869b1e7218ac3768503257a20c48af8f510cd219b474994ce8a071a8434d8f390a061a943548cdd082e0104b0d86e70f922d0c7a8870304b631145d58bc717c25e341da84371e5241da373c69b0d421a9435486e70d361a84b3446e799ba3ce441e89cb1cca6114281862b0dda5e343de81ff040621ec7a88e212de21b9a7a8c8b306b64e2a66ecf390c5622cc9c583b306b72204af1431780a20f849ca8eff12aa0c5c6c689cb06b62a84c5e89d293bf059c4e947038d421a6c79c862b0d520ecc38186ff0d361a8479c862b23ce312c4ef96fe963f10a404547038dfe2f0c5d388b327163ce420b804117ba1c0c1da8f9d2b822c7c3fe8030963f4b1c60f8ca9142627c4576d2bb0f791c0e37f88b32c22105c83b8fff258e63522edc8310fe10ece50f83b289f7119c27d836884d3034ca0f4267ab3a010461480311b5e31949e78c4b03ae11041a188b317162c247ad839901a63164a4e8d4f0de253141ea8ab1156a2adc0348eab09022f34af986230d3628cc5348977041a085c06180cb163e493c32e826704d230ec28986912cc615ac92885ff0bb51b5e62c801f00610db65d78c6318722f94c4c8f511fb90cee19d82351baa19741b5853131790ceea26836c81a722cc8598daf19b9001e06980072e3d0b6e2b685130a8a3d7490b865c84ef0d0c4408bf10dae2efc10d8f01009e519c5d18b3115da2dbc4298015185a418447d894718462a6460f869b11324bbc60e87db008a44f419d89ab13ae298c1208277257a0b6c61390e9100e1c1438190f6a1d31a4470c8447039a517c3a190e8a5df34c42aa8583070e218c3e650619b4236c497746d79e024184a6086d69eeb22bc7ba8416a3af42447364589a5f2475c4364329acc230b46118329225e1622194cc2d18522554194884325310ca66168c23185218143488bbf008a043c2af87c70a8a15b45198b430652059cc5d907d25310ca66168c23003e30843788329241a4fc6b128ed68b131a445df80450abe32ec4978bd9285230bc9f885450ad628c451c8a331b56045c2c487c904824424139458991f6411c4298b3115da2dbc41098451062067461387bd10160834139827705b60c44a2f89e90bf61d0c4cc858919914fc665d8bd9177e1f1c3e59039107620f4120910d04be1ef4ab4820d04e6275c7138d0500820cdc255810b27e2620a045c32f01155076589846d162608d4a0e836f289b3264c5e541d962608d432a87c0950b228c198937f16261c6411a8a850f814f7e5dd8bf3235a2fc2030c06f00c14e2645484269f3f000c3538f9ea6a722a4a9653479a76049c3548893113219e43b3922111c6237c3e4887b0b760964a11956e824f1aa46868126a5d34ad4a7a8db2895f23c447984af244147661bb805b17d112c63ab84b086ef0fac5ea8bd92f0e2ee48ec8b9d17b23ccc5ed8045003e36bcc0a8bdf17c22f9c0eb86910fc2226434d8bdd0dde45045328a6d135a0d444bb81211e260ddca3a52a398b256746f08be699df)) (q (ReplayFast.packedGroup 6 0x35a2194cc1d177e1f84194485b818221540e8888906d92156093839903a20304410936d10ae30bc5db91a910aa529a42bcf11113a249c7b593a11f4e3924334928a90ab000472187c717a61f24620854504821a443f080450c0a12de2b68d2d1e25049e1b68821168607440608f0107d20f8c3548127017a4db478887fb18ea1f1c3e4855d0b7612dc046910e896f1da40098cf704b2597a093c6a907c6208472180c1096e4d7c093856392aa224a25bc8211c860fa402983e306da2d0c0e884b70ff631cc3e387c90aba16ec311934702025734b2f44b7896e0db60e880c118fa309c00f8daf06da3c041f483e30d522f2c5f28f1118f642742b19829203d0db60e880c118fa36bcafb8c63184e20845d7885717ca0db463d93a10362215423e91ff00810db600f8c2710424274721836c90af2ebc0e880c118fa36bcafb8c63184e20841e583e117960c3442a925f08fa60a49d0863d210231ea42acbaf018231f46d78c63003e309c0e88821142e29a442a8c7b213a62647218c3890ab07440608c7d1b5e57dc41089271ed6224c6d0873b0d025e2a411cfab0ffa42722b1c8210f8e208466f8527115215740098ecd0cd220842b0cb432a59149ec5687c70f921574ae644b78ffa074606088212b3a320c00f8daf18b231940e88c810de2149c5f384b7307e09a461481d71f562ad453493cf1896369c13382e10e761dfc34890a7187512de63b80c11906149c41081d119022f9c00f8c591b5e3194378959d1eb62e2c5848b4b17fe0e7c2b08269185212dcc02844103ae3eac45480cb1c32260c5558ab708fa121c24489c712ee23e4765873b26921b222b0cdaf18ca007c62c959d1dd624cc0208db12056312a293c5271c6a1a0419783cb2b3a03046418daf18ca503461481d7104207446408269003e31643788da70d4a312c61d88231fc22ac455a8a4d14d218ec31f8cdd0f0a15842b180c3296a5a341068ad31799208e17084ad0cd6379231ec331115215a2293d59d18ee03046418daf18ca20840e88c81281a149c60a83311152200c6378569b17621ea293cbff185255f42188f731422280498a44b797fe30a41d2949c83a322744938f6b27423e9c44981d130ba021c6f884b705f219a43e644478be20e0c3e641d197ce4e8423e8f6b124e22746d78c65003e3d6c25792211b6212946258c291ac649fa075cf0f0655030678e88231ea2208c0608c6301d6288441195d481d703acae888230182318c46795451b7a31ec5118829105646c40e886f718ae105cb1f84471b524612223c3b1253e389c508844683a303acae888cf2a8a46c406788231b7a31ec51181d1076a149c8c284411d55149e41180c118c6252c449882301821a8463141d181d657444679545104603046318dbd18f6288c0e88ea9230a123e4a5889483a3208c5c040eb9046030463186ad113236648c288cf01d655120e5c48f03960742223c85b1026205442b92e303962c12075c8231b7a31ec410908510b221543e38c950f7615143e487bd2402144c13d820d17964d0402285688183233caa288231b7a31ec511876b01d6111c5328a63149a28cc6d580c1104636f463d88210502216442a87bb0f8e32542898545245e4802060cc7b2a6e030420b9518888f208c6de8c7b119e03ac8d895451bd246143b58a23105220ac29395d12a6e1a1c06793790c7a28645fe839f1d5611242238813160918f641088231b7a31ec46795450a4e03ac3b58b431bd24614140863d0f7a1f240ff978c8a4f233c07595451b7a149c75d88cf2362208c5e583b510421f1c64a85450f92480488d82410d221f84022856d1472045cae24527919e1dac7c940eb9046233caa28de9230a149c0288da507ba03ac5e584e12ba9149e6f48a91230903ae13088cf2a8a37a48c283dd11321a044118dbd18f6480488d87e1008a39845188a351b56299c94b8c571b4e1dac4118dbd18f6288c4679537101a03ac29396b89cc3208c88d9201119e55146f4918507ba22643408821206215b26f4c76b104636f446784c312aa37a48d88df12ba937a64118de91796233c6de876b0986255463d8a23101a5d9c9e79187142657444498d2706a228cc340920122365a226f4c8cf1b7a1dac2618955104609845c088949b7b208c41095d507f202f46f48e612d5a233c8d48f7b1b7a1cfc027974d10462f2c46795452352461448692012f121a448c38d472f153dee730882327ba0f5caea4e619cc2208c7a8cf012ba9398605e8dbd2ba237a48c2890d1046233caa28e61127a46a4b47873f0dde1a1c3bf8f1914da46c44bb80872baa54ec91494751795398646795451cc257425c0c8811701398644986811bd2461448680bd1b7a208c46786a11b4246a4900873f0dde5b9c8c380011ad22f2a6f4c0bd1b7a208c467893f1bf661746a48dd307320f9c8d88bfd17965514b9195d11b5236b48d498d92c3a44248c34dbd98b2208c62b4cf594e23574a4c87b899bb1bbcb684b1f8ff637a2578c6b530022a7e06c8136947f2a7c62b4a23922e23fc6318daf18f920f6290868b0c751cbe61086f118591c0e1f186b5260236f2133c26707962f9a373c8a91f2d175e00f80bd26bd1746350862d234219ec3aa96a48b2310dc9fe45278f76140c5b6801f06b61aa43b1974f0c5602f49aa9411082e399c37186e12db6) (q (ReplayFast.packedGroup 6 0x40742ba8bec95231514311869b18d631045db86910a26172c2b58fc5147228d406189b314ce047c09180f303ae19e4617873b1f6e320c5488126916f1514311869b18d631045db86910dda4ae47e2851324b2141c061856b147226cc09181d7185e3edc093966523ea22dc668436786c60d9c376929d25710d8e311869b291619ec0e1836286cf2f4c72b8bb7180a0ea4311869b1882011406e8c6b0d2215141b38c83024e18142b68a39146a26cc53385b50ab614f432e80c3023e03cc33c873b1523453447d8de728210d9e34d83671b4e20d67db83ea86cf005464480dd06ce53f42ba45518c2a2a4206ec0dd1a1e320a06ec6a118720374429812717ca31d441a85512de2420a2a8cc390aa2037400e8853024e2f9463a88350f761ef473394e90a762c6c0ff96eb0fe639e4bf08847310130e6429812717ca1544525d5ad18e9154606e8be51b6e31d206ec853024e2f9463a80dd1e1e154420b88ab0f7a5c9c0ad97288aa3317c429812717ca31d460a8c8918a21bdc628857d10a62f9463a883518822f4c3dd87bd0a2608349938bb727261a2c52589d681bb214c06e8835264d064e3dd8c7481bb214c0938be518ea3054644857d129630bc5f6844117a60ebc41a8c41176e03743e0820d03263c344eb40dd976e214c0938be518ea3054644857d129630bc5f6844111f620d462080dd0aa205a429895b68aa3314420b80cf0d16154462f40dd90a6049c5f28c75182a32242be894b185e2fb42208bd3075e23ec41a8c410082037462894e9019e1a2c96d8eab18be1bb445595a281bb214c0938be501ba31d24cdc8ad243e0cdc8478169055a276483c899a982b24f40064be590a6049c41a8c4117a620346449503043247340208c2f17da086c86489f31bbe4d049938bb69703078cc284a918e424b8241ac6b7152220d44494a91a856320c63a86b726d6068241ac6b7106a2fb471a87bd045a288e2aa9416906b252c61788fb0d6e4dac6448441106a2dc45db8c9527e6314455893a92e9e317a41ac6b726d632244a58c2f088222641cc8bd32856320c18688fb106a46748849490906b50ac09386b726d6322494988fb12964d7c3d98835082e4424af449d98fe21fdc2f785a693371ce44b6c41f095612a400945bb8d7a3434ba286bd1fd630bc00a94fd0b763fac220839b18d600544b693cd05b925b64b686ed19a21894909496d88820e6c9df48898ffa575242dc1271eb6216c3fe81270abe2204bb1485b96e25752094c55522ae5f9c09485590239209e4a58dd2824f049c62888270d5a4daca764827824e31f4641888918a202f463e80c12e463e4c41342f187f211ac178963c904f2f4c41381d1176e013c6178c6b1906188cba68c410fc25de442ac4b71525209e5e98c2f18d6320c6d38623104e021c08a805f233a2edcba69475188212dc50b48278c46369c34d83eb0ff634ec63a805316da5a84413965f024a196ca328b12904f1a6c67b87690372422409b412798fa209c09394d10c6a31ac4438c7d190603043fd8c7510aa3104341800110b62f4c5db8d69185e24fc6d2896d17d9216e62086832f2a53ec5e98c2f235a4a145464855ae1a512c35e92251c86609c2aa81292fce17d433e4827a9a64db464445d7915201022ddcb1917d9111e7b593a1124e12cc0e28895088e004a25bc3bb008a1f840eb86910c0a38746958a690246459cc4c83298186266a141c7e10f8e1f242a28241096d07461eb93dc824f02f4a7640c1824e0a0c06092091b6103062dd812706520f9c1e88dad05060f941ee81d1018220842eb9585294e215c77595e5220e01022ddc12706520f9c1e88dad07ca0f7414180c11b5e36648388c41176e31446028bed1aae2f4a194c1271bf60a0c06093d126bd0a0e4108127050603041948db1126653b2194c821024e0a0c3e481d101820ca49e8958e86530f742dd42838f9224fc6fd985d1b6216ea093c1d1018220840938da70652390c44c80050d021a8414180bd10ae000462f8c2f18a231048d48bb717a61bbc6b44283824e0ca444c86a10d0200144108e43112a0a0c6d38b4303a2255400f961127e2209c6348c2d176a350c61f8a651ad229345e890e31b1a1d72413c8211686049c141889511321a844aa93f11b4e007cb0888fb000a390c0e88fe10ecf2ad453487fd0db7309c61c8c6331322eba1b6c7c70aba19e447c81c11fa50ca6093889513b20304a53428385061f1a093c82110aa049cc5696190f91049e3b38821024e0c2442a8eba824f216c6d788550ece50e409381d106da209441388211d760f841e58daf003e58445a187c70f7a325c3e4964105f20ca446f86da86531f241208b43317a3b5c0208e4307c20f2c6d7839911ee2244194867901e62a423b3cdb110b6049c4108b430f8e1f245118cf711be1d9c9108f651b16094cc5e83ea94471a6c42d862310422d0c9a980410f92090472188551b5e50e400f812703a20db44128827073203cc1c38a232af2093c548975d15a72b4c5e88bc517822f1c5dd84310de211fc97d4ad3ae0e27ee186847f06fa27ec50990bf28ea31a2548cbab16b62e8c56c8b1d173e2e6cb72830d26ea0df2511c69b10b6188c4108b431c861f246d888551b5e049c1b681d11f8a197437685cb0a7a1ef413d83290ffa2ed2194c3290ffa31a461f8bd10d22) (ReplayFast.packedGroup 6 0x2f4c1db8c869daf007c754ce79190e36340064e79910639c600f817a9cc3007cbc0800d02f5395e2fe873d0ef537a643c93c3315936f619792449417227ca41497f8e82581a4b1c9cd043d140645688c4889b25ac4c289bb12c61404967404993122614505897f009211326d1ccd1117632226b1c103072e3fec12e8d63002535aeade95a50721358e35198ad1c15357e06c865c95232a4460d4c39803a27625f2c2d3032a01c20adc8ab0f7a056c34d8b078c4a007c43d8203284648f42b14aa194462c640c04a9992964a4a523d2a318c9269e6db87bd0f7608d429a852b055e118c4d3807094473f3442d8979aeea36b242dc5bb0c023ccc7e683ea82a71ef40a987ba8c0336dc0948a231be262c471a45bb8252216c6d089551c861554a0788450c01054e58d85350a562762094c5bb2e9e054c451812910e31ef458d87bb106f20dc3fb4153ae9e036c094c153025248922ddcb1902a74f04a2540dda446054a06dc89f0f7a5bac3dd8aeb0a6a14ac048887113b1003606e800d09da16ec09387bb0f7a14d42958979113e291c58c8087046a08b4b138e4f009e5bacbf980db27fe022c35290c0948f16ec00684ed024e25e444f87bd0f7614ac29a80dd192a45a4ba78d7e92f313b400685bb024e1ef410687bb0a5614d406e8c9517a63224a08938b12f22fb458d8a47176e0ed40348041082e22b44ec4a47992a3224a0887bd041a2dc48be97752bd125e60068b1901ba003427685bb192a31446358bb70d0e1eec29585350f7a08d4038822d01b662f4644938b2822144c31d8a4d156222ec2149531121f25546d045bb89da16ec65d8bec8b7700342dd948d185d16ee00a8c8909da00342af80dd18d6110464a938b1fba2ac49f98bb70b765d7a33ec21b075e1d32276c4ed002a4264006934f09db13b483f800c89db049c641897917da2f4c5238c2f075e003463a821b01ba155435284ed1c865d3c3e59417108a243c1208eb1314e04044eb867d1c4e270c0df90c92b920102523c00d18ea291cba28d6b26b5291e5e98c7512f22fb410d800d01ba31ac5db83b5148e0054ad58c8915323142523cbd312f22fb45db83b518ea086c06e812726be51ec585890e92f3003458c8da1030223ec00a857519111e5e3118a7a8d1b0c9403796348a3327741b3c623096d06b620b88ab2dd904b609694fc8153039419d400d81ba00340d68f01015106b647d81ad22ba04b600a9522815300340548c51025a32245e994fb185e0054641830d024e5ffc5f68c05073a1aa4525821b032601040dcd19d3015064e44f86230d5259944c0855b2916368c0e18796825b0034354812d04c630ba096c053001a02a462897ff17da30145e9839d01ba31ac2208193025a31d472b821b165e39c4b25412d8986467445986230d52369c4498b6d12aa5a84c418ecf03721bb47e2812d25d106e622082e70a32260a0c9c4c311663014029800d01523144bff8bed0c461aa406e889316da2554b50803f2a5a620c66880fd1d9e600c3b480c3037204da054c0a90c6a0d9c6178bd3001a03747808c050746064c0d6938b191204543de8b0717d90d9e056800c835b23ec8ae94fc83272f4c72b863501ba02a49c5863118ea31ac6208683001a3c049af897926262fb2054c635001a310406e8c6b17a60054a7d8127185e3c0460283a30152221c20b89df00824e0c5f6842b2f9102a600a8127067e005464180dd18d60034a7d8c4118ea18d43188bd30fc21a0c98997a0801b310406e8c6b17a62edc348819318a202a40d68015161624fc6418127110e00343f0860518ea18c47e88d5f22cd06b60c98c5117a631045db80dd18d61a44644938b06ce30140d68343019e5b3452380410b2227d46b6868c948f2edc60283a9082e0c120d6c0a901ba2fb4691941103262fb40d68c5f01ba4e2c6448c6b18822edc3488aa1225e4d7a4d3c0db2a610d9e0c980dd271632240548c5117a60f44963812728220d9c5f681ad0bbf002444c436799122edc1a183b5019e002c90f82e78082084621b8eaa835b277c7a581268153064c06e8bd3015200546448c6b18a23d2cb6f40a9976e30bc1dd8c6b03ae314462080450d222e5c58a8b571906049c3f0860506ce0cfc63a863127de459c5188a39146635744d9811712ee2a344088a47106a048c0d68f13268251d4bbc80a905ce08442ef91a286cf31ac3488c89271620346b48c7483272f4c6208bb7008a037463586910d36188c1b381930cf6522c079810b0e763ed461781d7106a26b4532903918d6320ca9189a695233d8c5f6483583ae0eec090419386ce064c283814d0a261514311869b17a631045db80dd18d61a442ae8835002a3edc8f38c2f29fa2fb485881d70cf21cec6448c6b13860e5c12e8faf19a23d5241ac14d1882011463586911906049c3f0920510f615ac44f8a3519a2299c7d485b483270d9c311855b029a20d4641812710f6227c644880d032520d6311869b0cba030c95c86ed06ce2f4c6208bb7008a03746358691002a4f9c8f38c89185e519ca7e8bed03ae048ca588faa86cf0d9c3d9869b01ba224c44c8835024e0cfc52588b787ba255241ac899197620d21b3c6230d360d9c45b948b0cf6070ca0d9500916f0d9c5e98e5718ea2edc60283a91882011406e88b715224ae43958c89101a320c9f38c2f29fa))))) (q (q (q (ReplayFast.packedGroup 6 0xfd420e8c231852309439787fd02b6309a20ecdab086e22cc467941111761bb407c841d1a9e123c62a90850c4a5784902956c891f03e421b8e270f7a08341a483991b4d1076713843718c21ef43dd8e5f041a14c45d58349076a0e7c5e3973f17f103e67138dab086e0d0c1fa841d091e1e9440d80f9116a31842608c650ffa318c45587bb0f7a0834b75834f29d25dd467148b58dfe24047b144c192924b1c44a8bf907ce5fc207cc7a5091e233c6d5880d098225246d588cf0f4a203407c84c1916656c4a088f6281f3107440d8dab0f661e9424780f9120222d45e384c10646614a45ace271aba10dc59d923507322eac44d97450d0230d445a8f0a81f310dc45983f52bae20c445580f890371e94247841d119e36ac21b88b307ea5c1440d87b3101a575c62588311156252407cc0f92001206e6d584371176389c62387bd041a3dea3d2cda9091f107417688cf1c4e36ac21b88b306860fd4a2e8c1f091e203461489470d42226c1cc834b1676033c5df8a911745123e60f8e27086e0fd4612848f18521ff461387bb0f7a22ac10696eb069253a41cc9740891f251c44a984907323a2c5d1441d85da233c6d588b306860fd420e8b3f28ba3d8c68780d2883b0bb44678dab1aba22cc20e961110363d8c47d89012e0a43744b187b30502457c2aa915d30651076713843715924394247839907ca341410687a50f7a10723d2c437069634141a18b3b228e576a20ecdab188e4ea43d2841c9593252c71390e5086e3e14718834a903722ccb08881a92c710dc6d593a911f61bdc4b18c61184a1e966d593a911f6389c1a18ac917f60f4400787a5179248d48ae8bac95934ff45d683e72e8a5bec0298bc91f820e7481f4963886e389c6ae87bb0f7a144c106863b06921a04564481bb0d23d8a176ca011b5612145c49623051e258c40d87b305da0a02541c8990cb60e6481f42ed890a240c26188b307ea20c495e915f0fe6478cb1a806f276617041768869064a251cc268cd92c21176e45585da9037258c4298dab171228042428d1102f216fc21c85bb1c4e2b5c69b8d0513120834541881b0fca3c363de828095af258c6d58b8909860d0c1cc83af15ae3c345e193dd28cd3c366d58b8912c62b5c1d8839b073200145cf8ba7170f1a6c9f44ad787620e6c1cc8dab116618d456b8b871e1a2e7c5d5894726553c36b7d8c611bee42825c3c3af09860d0ca339849178d258e6d58b891402121468881790b7e588c21c88cf0b76389c21b8963004a02ac4c48eb7139a27944da8b871ee620347868f7b86920e641ad88989e1b07ec786821e9ee7312c94f959c9e1b2e240bc848512063c743fe91052552283c03c882b1aa605443618e84970f36ac5c485bf140212146888179087216ec21b8e272c46333c4b1c34b069e0ebc1d8802703f656744c4880d12c516ee6d5805b171e2e1c5b785bb172e1b3c6d78e3f16fd16ee5c38b6f0b762ddc02d8b8f0132389c6d5843712062e243768f0d16be3f14061834b28d60ec45b38b5b0d6a4fa2786d0c9075e2bb45c14b8780b62e3c7138b871cc23c346824f51a8020f9419186b50d625f3a786c20d2f6a2d7c10d8ea98f7a2e0a5c3cb870186016c5c78b8b1d523b5e48b88ff1cf13aa62dd8b7700b62e3c6d5843711761bb47e24e79972e36bc5bf4b878b762ddc02d8b8f1c4e36ac21b834b073239845c5802b16ce0e7c9ee8b5a805710dc0158b7f122e353c45d87fd16f61bb45c386251ce322acaf095a09cc30e646904aad9226353a2ddc5bb0da7016c5c745bb9b5616ec7b18d5d0da62dfc8ed891b12022d6c5b792d3172d1b4e6d585bb1b5e2e5c5c48b6f1c4e10dc8728b5b246a16445af8a1916cd16ee71383430dfe1bdc5bf8b7b003e016c5c786d3019e2d6c35d8aad1706224c6868ee7129616ec2274aad8d76389c5488b5f167643241ce8b6f254a2d9a548d6fb101a3d6a369c43706960e643698a57a6462d6a369c437076a4a7c5af831d904e2dba15ed8ad2331068600f831d18ea0af46418a91003e0af4641831d18ea1b4c58581a08da71b4c00f841718360af46418a57063a31d4376919d155a1c4c0d04aad985e2edc6288c83001a31aca919713244e3bfcbd089548da7007cbca800c857b007c52b8c05001a1bb436982bd27f21aa400f8bed002a322420b800d27f231445db80cf073e0b9cbda86a129f91b4e00f800d14ae0c7431294490e361c3c05a883117a63e6c45591770fde45943698aad03ea5f1443d93690dba004c05d902c94af007c52b800c95231c640d0431d8dda007c18e8e61191239c400683d527d236343dd864f15210c7600f831d02f6007c0068ed7003e0034bc08c891cf21bb46358ea91e1a5ba45484ea9803e39e400697811912224c99b96df2f1e314273cc01f001a5e0473c8eff1976255218ec01f1d520c7273cd76d2a350c7600f831d275a2f4ebda800c863b007c73c8bd3289205ec64a800d07ca014418e4bd3803e2fb473c8bb71ea22f4c3768c51019e3d54585817a9eab007c644817b2822105c1734f51803e016c6438827001939e600f8e79001a4eb2786d77f28913b5ebbf951a9cf35e547384bd3803e3b5c5f68bd307321bb43de823115ee51246448a911cf2321a548c01f18a21ef41068bed082e225402088fb086e2a4455889f12f7a5e545db4bd3801a) (ReplayFast.packedGroup 6 0xa640d2803100b602d4003820d034a0b8c5e783b9a75a0f3412a985885c7083410d86d6800f069405a805b190e4e7c05a81a5086e389c1a4834f0186001c02d88b323aa136c1718bcf076a452c5d94139826a04e435c805285c7069405a84371c4e0d2417180071166475426d88fb07320c8c1dc90690646304427c81e32bea004c02897b0877302d40d2800709b60b8c19188b323aa23ec1dc90691821001e02d81a5016a321c9cf80b5086e389c1a7800705c60d241cc8483185610ec5d980cf076a31345e7809f192a35ea241c0b5086e389c003834907320ebc6fb8bce8877069405a8c871b5610dc45d8e27069e1bb417180c306920e64615914b18ce371c45a8c1119fe31321dcc323129a51120c1c1092501001e6d582810fca389c21b834f1176060c2df82e3004a0d240d280b50b762804538805b275a31c4c26934f10322f3c61e896b13120ed43ed899f13ca340400342e3853206940184299834a02d42dd8a011c4e36ac21b88b310a6182445d87fd102a16fc14c863505c61b0437d843b06920d3c01280c312d626244cf89e5000e0ee425a90c4887702d4406820d00b61b5a171cdab086e02d40d288b310a6182445d86ed00b64eb462d94190c5639c214ccdab086e02d40d288b310a6182445d86ed0ffa16ec5008e2705c6016c5868c8718b6506462688b5115610ec63389e1273e18ac3a493b50dca2ecc0a082992f790b8e6d58437016a069445988530c1222ec360805b308d069602d81a4853310dc200955505c64aa20d2c5591b5610dc0d288b3016a126ca0f88bb0b7e2c3400f8c5b0df616ec63f8815199230ac14c8483169e120465785cf101a31c4a0c961f15d62b1a2acc0b5093630ac14c847f180249a41d88bcf09fe2eca14cc1a5116602d424d801f18fe20346389419114a30ac14c8a012c46344414781410fe21fdc424884b15d6004cb0f83b1191651f45d9449b816a069402d8c7f053224e43a987fd18f2417c24d44b58dda4bccc2343bd914a24e442183bc8937229449c8edf2cfe004a248cc470dee31520d2c839034911e65a78b0d1961069623c8299126a21a43e48c0d0c22069223cc47910ee21d414c87531c862804b9e847d1a22050449a801f016a389c21b88b306860fd4434886b1b8e2d0cbd48013093607046458d970cf20d2c6b386a301861eec1c09281305e0d4a23cc299126a2a8a1dec8f3094a12d214cc0b5092202d41de88b32a56508447d834312260a6423c8c79114a20cc3f89017163511e614c872f073202d41de8913116654aca1088fb06860fd4404880b0ab25a5c6e288770f4a13e4279819105a611e23d2c39906860c8c1908bcf046e0e740ff838f1801156605a801f077a1564a1088fb0b9e20fc3d2847d208a23da3d2c0b5161a2d3c2dd8a012c46344414a814922011cbe7138d05041a0a6605a83bd0532244c36bc7bd18e1156662d891318a5130602d8c5a8533007c14c87b3016a22cc1de88fb2a5613044898281114a20cc47988a5016a4d44b4b44c1816a124602d8c66877b007c05a8dab086e22ec02d90c4853302d46d5843711663cdc45d880d218a31945568c58816b03e40698281016a23ec8df40b581f2034c6d58281016a36bc50083bd086e22ec37684191da20a644068c2518c238fc62a4419914a24bca42883311e611f4b11828f2fee4ae207cc3bd016a034c03c8dab086e22cc63a80f91ec2368c40689e719050ef605a80791b5610dc1de8419001a317c62893a911f6107682a889a88330ef405a80d31402389c6d58d5d11660d0c6d796111ec60a0447d88a50832107441988f308fa51dcb11441dabce20345234419914a36bcb579733188e20cca0091c917862fd41ce8b3a877b02d406980791b56357445983bd1b5e58447b1828108323b44b9944199aba01e406980b5077a36ac21b88b31b5e584414088a51ec623ec7138ed10d523b8c3259734877b1a0462f8c510d421bdc63591490c762edc35e8630816b034c03c801f001a02d420e93f926ba4af41de824f2e4d0ef600f800d016a22acbe281a11062457c1de84190cd23a4a20ec079003e068471384370c4a2a0c07cc0791c1d034e20e801f01f20d6c069448f95aa54fc21cc5591385107621b807901f210746d788b301a61a6cb0840d39c4e36ac7b188fb01a510766d588b3001a1a846d190dd2f6a53f2069c0d311290a666148c651c7e316207cce271132034e1cc8aec80f303e403c8d99053203e403c86ad1c4e36ac21b80d311761bb44b4843727d50a6603c89e701f108561a1918d17760e7c5cd4079883a0bb403c8c23129236c407c4079891e36ac21b8901117616fc823841d10a60bb42dd8a0105021f9403c8c25160225247fa8439092235245fd40799b56240414087e5086e22ec2df90471a9e107407c82ed0b76206403c8af9184226244b5894913ca267c10a820d04363d445e242158c6a2804713843706920d3c003839f076a2fdc9958bc480f336ac4808281086e22ec376841d01f2389c03c91c1069d01e64558dab120210dc45d86ed2bc203e431288190fca16fc8238d4f05da16ec500820d004e086c10a898912d627944dd9567110213047a480a702a201e424a82992c4513065f88f51177510764678dab086e22cca08841d101a31946a786d6883b36ac45988cf282210dc45d80f905da)) (q (ReplayFast.packedGroup 6 0x3aa4166823f16c620c400b8b9304c24af497c8241040a097c11d841d16de11041db441d802e2e4c95e82410476275c2dd8b6b066e22b424b888500b62e3c7ba83d112922584204d05917410ede4eb85bb16d6377c50a809b01320ebcb9284cd11f6240c23e895d172d0b3611f802b16c601dc03a807300b2015402b87bd2f760b3497c8ae2859b0b3421482610136026495e92f904822d94102825f047622b42048ddf142a0edc5cb8fb31b8a2dbc47d83af09ad0ede00b8b9308524af4120823b13ae36ac418805b171e3dd45bd83b711f624044818b7f16de6154a3143b7a7523abc5bb423f80ae0164039807500ee01542b997bb10622d8c00b8b93257a090411d89d70b7640245b5423b8436026c04b826d04e20ebc1db83b50fb62dbc5c78b5b2e8a2dca015c26100ee01d4039805900aa015c58d802b2f7608ec11f81ff00de10745c588312c6a1f3220ec017083900ae1308b1b041a005c5c98b63013602640158b6f08820ebc2b98269291e135a2b9c4f90f7500ae5b1826116361eec1068017172613e45c5805b171e3b5c00b8b9309f2016c5c782610ae600ac1cc839d11324f440048b668ae7007c455812719821fdc2b98625144653a22b9d2050ab322045b3402b96f620dc5c588a5115a00345b58d0500d222044f886f716ce2ac40158b7689f320c480087f30b860b0e9ff915e802f005c5c1929109f22dbc49f892d05862e3a27cc4c309f1036e3de85592eda1eec44f96eb01b6170ca748b132c591566b05962689f3098400b8b830da6136e94887bd113e005460a892709f221c458d84db19822c1c42d842e89f31eec3de889f010e5c647cc44db8f7a227c4388b1b0fe2330442384db03fe5904b93920489b71eec3e58573067d005e27c8b8b002e136c5b7891f1246243473c8b8e89b7005c27c8b8b0ab22e3c48e89050875005e02d8b8f0ab22dbc00b83af07462d8c26d8b66802f016c5c7855916de13e45c587d5113e026c04c8017010e47345b58b7f04ea1354b928485085218c436742758136025c5098a1506a23e9413a4631810e2dac04c809d1196231c3768927001a1cfc2428781249258ba00bc05b171e15645b784f917161f543d9889f04c22d8c94189d71bbe0d447138a15151a4324b92928716d610a4410951311961f1c3f78af7002d15666fd947b04322c2cc2e839907ce2ddc5bf8b7b16c620745ad4275a50e4f1413a44f9802a1b4a26ec831113e1fc43f7886b10d22d6417585c1064a091c6ba44db9b022dbc1dd8f0116b512d65bf86830d222ddcbff8b5a89370b345874483927a34a2239c10b228910ee5cb83bd16fd10764068b92862f14a432e43058ab61f3c33b97030cf50b0e43e8b9683430cbc998417bb17a42da093c00d02f5010e1528424801b010c182894b0586049c0d0800d128e5ba4a164305808606843508316824f010c49e80152522049a161c1a10086003416186a120a90b0e0d08043263e0b0c64186a106090c5e20e800c860b010c006894708390b8e3dd87bd0a72089c118943500e1068602182e3127a32240d0812719061ab40068d59101a292a171cd1f008506864f38043801a06847c98042847b18147e88811240d010e021907300190686021800d20e600347cd800d00863564635800d008650046178bb703ae08f40968bed05c6068431286570cb6030c8f583171fca1a22171c00d176e137460280151912010ca008c2f08820ec463581d7047a31f4096885304c22c545cb8cd10876368c4c18e1901962adc243897709ae3b2c187962913d108f60068043280204b46178015191231ac1718cd108e6120c5db830503ae2fb41d884dd0882260c8ce8623047a1972241cf9b001911ce061843b802a33440068043280204b46178c89060a2fb426e980318090c16349800c85c700340219401025a30bc63581a10c4a22ac32d80c305c6306cbfd859d0b4a0c145db81d7062e35645f64317801a1374a358c04860b500400a97ff254e03642398071063e58da171c043001a0b8c7738bb685c7068402186250cb60034021810f115606846ac91eb0dd21694adb423da2be141cadb40439c1e31ac0068c5100861af4b86823d2ef62fb4146cf4b12aa3bfa11ec00d00865c34644823d18ea2f4c9ac423d801a010cb86828d1911010e3548043001a5fd4028800d0086322411e828d85c636345f6423d9912003463a935907ca25241918d7d1dfe0a340ff823c808731443408c6b001a30bc096804317da0c5c1f08a6514c629346d586a9060a32249c58de31176306c2148331082e5dcc4f18c5e860b31440068001002a18c4641943f2405010e3548c2f18823144635800d060a299402180012dad0c5e3548bed18823144635800d176e10ec0d083171e96320ca1f85b488772fb463588871e96626a182c00d0686002c18283b318090c165db8c51019e0d0c6358c2f03ae04b4b6f946b1912306c00a8417110e16d2171ca1f180a22cc9c58c5118d60d0cbca8bb72dbe033c1cf97b51eaa0c120d2c69f2e35001e05a81a502f6016c21d80b5053231fc0d28007275a611417183f9179d10ee0038dab016a069421d84db086e22ec2df8a011856121416285bb004e34440bc896b1376389c0ce848317660ec4964929f02a2313436090c50d2e188c70593ac8907001c05a888105c630046c48bce8877) (ReplayFast.packedGroup 6 0x3b1204bc2ad054a057c0aa859b00e101de4188943202e137203acc59002a316a039d1df0fdd01669eb880d0921015e42197c521ce0fe43e4824f10861f1c4528daf003e215c5a18e43315a48846b8888f19da0db466f847d09761aa4a92961102c21d749069459149a45d202ad221226d008e00b80230066332a00bc05b171e005c5af805500ae01645c9841d0639016602a88fb013a016c5c7801716be00546e98b8b121a2dba02bc055013a233c00b8b5f00b62e3c5bf812d12020f946fd8b9280ab027402d8b8f002e2d7c02a8b7f0d424fa42ac4055813a01545c988cf002e2d7c02d8b8f0ed6015c5b783e51432369c5b38b7700b20b343548a6516b627c4bda8b8b101a2e0c6c687bd26122d8a02cc05b171e005c5af805708962dba02bc09d00aa2e4c00b8b5f00b62e3c04c805727d235645b38b6309160e6c21d844114261df44c189f116f61bb437f862b15062dda02bc4c30ed62e4c04e88cf00b62e3c00b8b5f0d521a6c5ad8b77051a4f3c5b14055813a005c5af805b171e026c03b807500e6016404c805500ae00545c5823f1bf622645b7868104da2ddc04b8b63010e2dac24280011e6648a4bca97bb16e62d9c5ad85210fa60e94959933909a9025e02d8b8f002a08fc6fd826d16ee22645b7809707621aa45ad426d813a005c5af805b171e3e6c591805111020bc45b34097847e005c5af805b171e226434080151716025c03b807500e6016404c805500ae000479997952f762dcc5ad85210fa6033c9599159024508fe04e801716be016c5c783d50ab1027600b8b5f00b62e3c5cb86cf1b5e2dfc04e8b93124e4cdc77f889516b62d8c1cc8db10b7502761368b6f172e08fc02d8b8f1b5e2dfc36786f104ea605404e427580b62e3c00b8b5f07320f845b1843b27023f7204ec05b171e02747998b72813b1b3c02d8b8f172e36bc5bf86f1171609d443e8b7704da2dbc11f801716be026404e880d0d062e0c3c287c914c636ac7ee96d916c6206c373487d80b6369c5c7427580ee01d4039805900aa015c421827484db2e5c02d8b8f002e439c5af423f80b62e3c6d78b7f002e2d7c11f90e716dd08fe02d8b8f047e246c136484bb15a20de2aa8f9e903b091c6b7481ba21a62b23f1c3232da65c2a2c0d41d0cbe14e42988e4f0b011f7e44e892b1ca512c645489350d1e2e1441f84b086d308cc1b48e0931791e960ac80708da71b5c369477d8132027439f86f124a622ea397cb3302991c0e0b786588daf4b1411281688da70394962822f295918c619b94508c030cbc23392448b77025c04c8b770dde1a1c8e344b5819e1a2c726443b88825c921dbced1050109d63fe8b0484e33b6c26a423b8a52195a00bc6d3002e015c02c807300ea01dc02a823b2f76015c03b805900ea01540398b0510062e4c00a87fb171509b65c98015171508ee11d820d002e026c04b809d04ea2dcc02d8b8f04da2e2c06087e1076e464c13883990482225444c87cb11f61a042a29595250d0ede04d809d13ba0d446958a8d10c223ec44987bb0d020eda136c05b171e343c02d8b8f087608ec106827504d910ee65d8b6307320ebc44a894916dd09b61368cbb16c600545c9843b16e6026425a8681059a1a6c3548a6516ee2d6c4d69288896b32ec5b1801517263edc5b78441291e5c92136ccbb16c600545c9843b0136025c04c809d119e36bc41c98151fd61b3c5bf87c907321a04378824104da1e1221dc43b083a2dba13ac23b04c2155413a84b50da51336b518236896b40e43e5808d096909d6106826104ea2e3c3e387cb05f612d67e6964084db3d04136427597161f7c13a809b012e1f2c3e38241104209c4b77928684eb244448f8905123a09d45c9423b84761b4a13acb6f172e2bfc5bf423b80ae01dc02c807500aa01cc00b8b0504ea2e4c00a823a84eb015c03b805900ea0154039801704ea2c1221dced71716398476b8b8b11f6025c04c809d08762dfc4808b970d9e20e460486f116d6224c44a80070d020f9c4d58a630efa2d6c39d812122a638e4605443b812e0264872942b13ce2d6c5b98b77019e1a2c09189ab1aba16ec97b8b6b082e2dea20ec91b120639e213ac07700ea01cc02c80550f7a356a11fc90d124639e211dcb8b0ff63aa2015d41d1199005e00b8b93005608ec11f82750da60f74a068575267e22645c58681059a2994519880d1706269c3dd83b78a264aca166c68116fe0d6cb214275847e00ac13a8b8f267e0eda13ac7df0fc62e2c9a78b72847f1b4c00b802b04762e4c03b807500e6016402a80570aea2e2c11f82cd076e005c5c9802b047615d45c58b7f16de098420e8b7300a612d421d8b7730f61c0c0368b5b077635a413a97252c5e1bc4218847d16f658ac5b5443b84c2005c5c9802b04760b3420e8b73096a15d45c58b7f16de1bfc6b4811516b510762ba986a876f005c5c9802b047615d45c582610fc261ac5b942cd80562dbc1308daf1a1e2e2c1db82cd0faa1f845c1860116e50ede1cc83bb14ad0b360158d0f171636bc5cb8b6f002e08ec5c982752e4a58bc214843108fa122c5b5902716ce4cbc4568e6d01165be4b6d8f5884772e4c11d8b6f04d2245448d8b8f1a1e2dfa11dc8fb1b4a2e3c48988fd087500ae00b8b9300ee01d4039805900aa015c11d8b8b005608fe40697ba805700ac3de423b8056))) (q (q (ReplayFast.packedGroup 6 0x5c36f49e5802e00cc9a44173802e00cc0b940478066005c02349e18066005c65f49c3802e4ca2017c017006600ba4ddc017006646e2331c033002e198a4d3c033002e4c2a4c8c033002e59aa4c6c033002e3e2a4c4c01715e5261e01980171a0526160198017212925ae01980172679019e019801700cd25a600b926092cf005c8ad4963802e486a49cc0170066463a48fc017006643ea48ec033130d245601990ba922700cc4b34911802e00cc88b49058066330a47ec033002e32ba44dc033002e2642445c01700662632443c01712d521f600b898880bb005c02e4857802e26123bec01719911b3e00b8eb68bd300cc00b8e868b77208446d457b92ee56ba2b5c0411616580426e801517aa2d54b6395b88acf251c67e4561900631cc62797cd0f7115663f985c52c6913ee4378fc7064913b6a0a92f289bb2fe45f8892312362ffc00a8c028933474c53d449196c26192245c45127c910ee24c8422883b2e8433d43c1acbe19e21d4c1c530490db623384fb064e21dc44542c985d60b2218bd8bd10f21acc072831685e32f0c8698bc484eb07ac1e0423fb17a4c7210ad70b119a0c845894121879a37da05ad10d0f9500e62aa8ca5196d00de2aa86a71fad00ce0198274806b0f9c81e4033806e00cc01a8039016a2d140908da1166a085458e823f16620bc459087db07760db459c868b0a4215ac51c89b3022e20d47898b411a1e2d2a1b6c1211b610c7625b89dc85e308fc10a8b1d0242368459a80b5168a00cc01a8eff14aa0ecc5928db102c22ce4345852105db033c3c3423f8242374c10a8b1d0242368459a80b5168a2c8411f86a10d362d0459c8779164a0f740418b4b0ff62d1c8df89df00ca2cf211fc1211b422cd405a8b450fb6085458e8e29164a002c1da928d13ae29c411f8b2907a237049b28b38847f02d40908da1166a2d143ed8215163a0ed494689d70436355c89e8b38842b04846d08b35016a2d1478086a913fe2ca45929335164208541ce87db251a086c59889d721de29c46808b38842b04844ff8b251e022ca41cd8da1166a02d45a28b210fb64a3410d89d71c4e220426290c909da2d4c0d88040824308544938b5705e2085400a8b4b016a2d141768b3d2e9e2cd43e9862b127e2cc411f8b41006600d458e869103ae43ac51c89b3106a048459083a507662ca2176c215124e2d5c1768b3511023f3459442ed842a249c5ab82ed163a0bc6780836c85db08544938b57047e2d0439f893f166200545a588fb016a2d149f796e7164225f459c4215847e2d0405a8b45042a1a6c3548b1d16a62ce447d880d169625242ba8b31279e2c9210acb53042a2d2c4978b5705da2c849f4836c85db24bc5ab8949166223ec05a8b450aea2c941788b3d05da1f6cba78b3485db24bc5ab8949166223ec05a8b450aea2c941788b3d0c5600dc0198aa513ae0a0417688311156158402042f1847e2d0447d80b5168a00dc01986f10e7e2e244408ab1156a2ca41a88a691e024fa458e804f1642427c55285f90fb63cd459a426daeea3d3c6d64215816a085211fc0b5168a251c49e826c816b0bc411f8fcd079603bc18e8891016a2d044a3893d1c163d7cc428b4b16a62b2c6c5814d0f920e5c8a2841c816b0bc418e8891047e0f4459883cb164a3c0458e8a1f16423f340778b35006600d43488835135626bc6d58f691696371c00a988316a6156c7ee80b5029a1bc40208f7516790c76178823f07a22cc41e58b251e022c7450f8b211f9a2cd401a88931b621a043508b3916823c0c4d78f69279e2d2c00a8b52847f0bc41cc8037006608fc5a9801500024db45a58b2116820c746d08893166a1a043de87e1041a43ac6968272863b08fc5a98b29124e0c7211fcb29063a2ca41d482f1047e24bc41c8db1061108fe5a5823f1da210763fe8b46847f36bc5a08b4b122e08fc59483a9164a0bc41cc8b31078f110416e43a991660bc41cc8037006a32ec1f183dd07c22d2c58e8b31164222045ab8daf0c7a27ec596431d91022d5a178c2f1167a007c5ab831d06db2204594431d863a2c9465d8da705e22cf420b862b11321a847ce8503017a2d4a18ecda705e22cf420b801f16ae18ac44c86a11682001458e8b39112a23ec06788811652287c7ce8b21017a0ed45a986ff05cd0bc644c86a11682001458e8da716721a047998b35006600d4178831d149e294c51a89b306da2c94067811f073e0ed45948a1f16410db6019803919762d2c3f08605164245bc2b3431d8dde378431d8b250a2632ec7c08b4b0fc22c82178cda7167222643508b410dde001458e86811e6600dc01982f116520c745188a391aba045c6f0863b164a144c7c087bf164208341d48272863b2ce45a086ef112a23ec44c8681166a00cc01c856b21d6144c5a587bf002a3484041820d16a62cc45548b2485e322643408f33166a00cc01c82f1225e15aa178ca1f1642369c59c88990d422d0437786c1000a2c7444a88fb0d0200cc01a8a31147235744d98de10c7e20d459280c3166232eca06832f1c5600245a942cd8ea25aaa146c3d31be909d602d8b4e84db2d4c4068b4a847f007c6d78b3d0de22d020bbc01712021bc445d86c90d960b1c2d981771fe908565a9880d168902762aa8e430f9615ec3df81ff0bd262b4c41409b99022f9c10a968a81330cbc12a8a3d078e) (ReplayFast.packedGroup 6 0x724522431d8f7a36dc1068169063a4d024cdc85b001a36bc62981c917be266c5ad8ba90d220b2c4978c590c0a36345e2804507760a0c46e8b3293370b2c42d800d125e3164493855f18ba1ff462b87bb29d22b1a474d24b0f091936326870b02d10726165885b001a249c62e8441125e31646d788fb11d22fdc1cd899b17521aa47738bc5061a2e4c4118ab1156e27c44bb8cef1d3634bc26b88a5018601040e48b7a97270b2c42d800d11d22fdc1cd892718ba11046d788fb2c220b725bdc6a91dce188c64a944711a6260402985312cbe53d2510d0bd02d1266e42d800d1b5e314c165892718ba23a45fb93cf18860e6c220892f18b223ec311869b133629a44118ab113e23a6c13280c3041a196c92786ed313230ca411c69b0c4611046d788bb10461bb445286571f8a189c7b2853913b20824a11499b8736110455a89f51176333c74d48e990b600346d78c530596249c62e8f01175223a49e78c4291d3216c0068daf1e022ea4165892f18b2314c4938c5d11f6188c34d93e9178a5d9c64a8a17096e30ca42dc85b11023c045fb485b972a0b2c467885b16f6251c62c899b188631744748bc51752288c619868b1ed227cc3de820d279628845ef499b85962dec4a38c5911d2216c62e88cf09861ab444c87bd192a3c3c10683eb260e266c6624b7b91d2216c46784c3059625545bd87bb172a2e3e2988b8b8c46568465d87bd163615cc4588b8b04b65a8451596171c412e2e65d87bd163608dc1698a2b095649ea5bdcba918a6130c165885b119e25546218c5d279e3d2c5ef48e991d229166c68bde91d35e544748c4310b6317446784c305962ea49e7888118a62fdc4a383d5285923a65c38b9490b7130c47480872d6a0104165893d002a220c03a88cf00022f1442d8c33148a0cfc0604a4598a646b45448a951102354c4bb8bf71d0a51d478093d891d30b2c49e8c53110601d446784c317be00045e288e910b630cc8d68a9512ee486402088a31489216e000801510b5291600088e9178a2f7c165893d18a6220c03a8c3305ae46b443d8a9512ee4864020938516da5892474c0150182227c43842cb91d200344408bf71be22fdc86f8ba9265623a45228c5d002a288c00682cb1842220c03a890d17be002c9c2936d1b620104b5a8c53244e310a522cbf7265623a400682cb1842240c5228009112529169958a4516df343c6294a4591260b2c3b5927691d30b2c6108daf18a623a4522801518ba225448d839916f62ea40eb8b8b086236c46219611130611fc5fb93cf16de2f7a5c5c8cf00823f8cae98e9511e12dee9608a4598b246fc62b8a45113a2dea522c8930d5223a447a8a4500822254449847d059630846d78c5318b2248c5d4869b1886489c5ef83e1170b62ec5c1c16710f523a65c1889311d219a43e34b83887251ba5bfccef18b92dee3fe8c5c85970b2c6e9983f16f631742478c0719dd2dee165889d1c650b2e00688811a922fda051cc210856248c5e280a305952ddea1e96248c070cc43014b739c9250c4b4b88f4914f51cc453951e842b325410a49a9848e581240ece4312e234c441d89a8842b250c95a8247103a0852091c1d7077620d4a66812296df24bc6f84b6b87aa4d82569cb6b210e2dbc569946917692dbe61687fd2ad52dae8438b9f17fe2b4c5f848b78d36369c45b889284a75a8412782531bd6004c5b3d22319ed2d8e6498bb496bf004c25491eb144e623c0ca82a70845289e43b9217255a564a02ec05d144d179e2f3886896b71ad41f180a896af4d343b44b53a7be2ffa5a7c623247d2d2e3118e2e907f024441f97d8968f299c5a2cfa523592d0661b8c2512464c9476d91ac967f0894a8849cf865e273a59ec3df22412ce606f865a8153039405494ab02d12cd68598daf28712ccebff86230d3636d2598cdb112fa369c49f83ea85ab232c16a8b12965b0a44a43805096530fac6d34b258c465682590c69d00a92c7678397a92c792c562989624960f01042428ca92ca92bce5798bbe827703941ef86b3009a4ccca21813a8c271cac29986128daf21e436b4b0598ce1cec39f8e411e0a316a580d7ad2e1647dc30c4af78cf252ec9564af3983a1f846144aed986a2f1c3f08c6495d705341c3928095c74adc436433b8c4603941e4869d06752b5eb3792468bab12cc2ea4a2b9b8e61149ab801283cf079c5154ac9838639f240fc05d103d2b06299924289df1c3c56085a90bc6023c3d387a909de4eaa560c70f29492a960608aa4955b4b44b244761915e02340b18aad0ec218944e5937d29151d8631288af153a1d82556caad0c4a22bc2d2913323e504ae09581250cb92ab6b128aa98c4a3dfa552d85b18f11a2631288af0a6256dc3444aa3926e3e2206ec87710ea037241bc80b10121b3a0bec89d190e228c60b876b1c82316c429857f161a280453e883722d61fb461e88010b1a2a8c5608ac31f4a29a40be86f30d8a247c203417d8c0a45343c0817d029605244c8844c82fb1014203817d123d20de3fd8c711aba1dac43a8c950f76313496685130c7620dc3424aa394fa281c46d849509261fb48fe89e49523432c5e7969d1801295e11692d694ab166c3f74a4b887e606a0f3c72b03cd291e48286ce88f3222c3674017802e11e24fdc0171fe9113600b90d8806700cc00b844c8093005c02446df8066)) (q (ReplayFast.packedGroup 6 0x36bc629940d0aea246c610400f801e09c462c400f801e01040f88c53001a22045fb86a100ea2f7c48a8c5d146e13ec2158c2080eb00344408bf71e022ea40f88c530d42214c03a800f0082011c5e28105267e381476c8181184224f41068c3313b6317203ac10518aa01d462e939904e307c45b7407584e207c4629810518aa220c03a8219225509c642d842904e213ee007800d2d6a308402081f118a6011c5e2810518aa220c03a98b9061a24345d483bb099e284c4f890c917be4734895427198ba07c4629810518aa343c9cc400f83e2314c0068047020a31541388c5d0dfa15dc0078b95101a31644a38567095612a415c80130c225cec27d456784e23174006800f0dfa011c0828c5503e2314c2ef880d18b2251c2bb8b9530a60cdc45682d12fa211ec0c58e2c801f041462a827118ba4e642bb81f118a6177c5ef86fd147e1394023800f18662f140828c550ace36645d48011188528fe4a598528aef15dc42d499ba676184430a8b81002515de0f88c530aee251c0238bc5020a31542ef8bdf04361bf4456827118ba00342048c2112060ebc220899b08fa12ac25482b9002618444378301099e284c879905b1751266e19b8947115a107c15292f530a510261e88961092e1024442457784e215da2efc00d0bbe0f2c5ca485b972a00322efc10503e2314c1388c5d18aa1a842ef88968dfb09c408297f889c30ed4796427183e2540c62941f1801a011c5e2810518aa1bf402084e117be07c46108b95233e09c20f8c27f188607c49f38c588dfb003444181f100ea04145ca97f904fe3abc62144e1910607c403a8c5d18b20034480857483e3041462a81f1239d120e41488fc83e309fc621810518aa07c4a3d912a83e309fc6218c2114962fdc27081f11d5e120a28cc30d0a325022270c047178a0eec1d78ba92ffe2f7a0f8ca4b17ee0034b5a8041008e2f14610830d1216041462a81f1301a2f7a0f8c27f1886011c5e281f107962ea4591947518660d9c50b4483820a28fa13fc00d172a09fc24183d11a4215da241c76b0c6a09fc62e8f0117521a1c00689012c22011c2418bdf08870f2c041800929fd09fe006827f022a0f2c00a888300ea110c6fd8c2088872ea40238bc5020a3154177818118650bbe343852125cd09fe5ef827f1f9a30ca13fc047178a041462a877904e33c045d44047808e30ccba3827110b6011c619943b16fe00543528f330aaa406465290c10cee070c13f87690bea2232138c85b008e30cc46780f4808f220c42d807508861bb4023892709c1011e2af81052f2a014402383d5245253049b08f490521011e4cd8c2116fe314c42d97951752075c006888300ea248c1778c4308861bf4380810518aa2be45fb977d074a2e1c3a18745130e09c40234b87801a266cbbe8c2116fe314c42d97951752075c1778c430d06220c03a8605020a3154491878314ca29845198d531ece40cc46d4b7fa6da216a4cdc85b110601d422186ed020a315449f90d72255216e17784432c2236bc62e835b05de110cb088daf001a4fa45ca42ef85de3e6c5d444e1820a31544068d2518b90bbe6d8810f10b62f7c1f097ef00a2266c9ca8a3d09c211ac177963c93372fdc42d8bdf13363174596c92714972204006485b820a043c1a1869317ee0414440800d124e216a349c3d529824d847a48b2c8887110c6218db10d262f7c2218c4311f6292c00a8949125e251c62e8c21001a314c2208b89156e25dc7cd8ba920ea2e1cbbe4a4b8886310c165897d18b91a4e22186931885216e02b97f88887110cbca8ba88aef31640828f088887110c5ef83e1149631742bb931f18a515de2218bdf14963174043888300ea216c1f0810518aa3bfcc2e8927184200345bd8c330aee2e525bdd0af3131292e2218bdf133724549ca8c58922b0414774485b8d023562221c10518aa110c34586871866314c6d7936d001a31744408bf72052177e4a393988907033c610848315622e240068daf1fba314a241ca4d0c7d110e067810518aa220c2ef8c332302294c6ae89f714c6216c61083b10886317403a87fb3132315c62992150905216e0828c55019e177c61991812fea110c62e45df8bbe3174bfa85df18ba033c0828c5518420ec474e8a531aba27dc4bb8a63276230841d8888300ea2be49b68da101ea3ccc62988fb26f20f540eb8bf72efa5d943c28a4b1229177e067863f0887294c52689f715620b2cbda8c211712110400693fd2e2a2fda165d425020b110c61085df07ca3ccc2218c2110b6177c81182cb12660034082899b243e2e52522c0632d65177e1658443184224cc4a4893f18ba003447d888117ee0f442ef485b8596110c610893f18ba24cc006894911f6216c1ee8d8d1102177c5fb485b97be010452282cb0886308449f8c5d11f601044a5885b2c222f7c7b18ab113e210dc6218933001a2f1491a8881230600145d44a458596110c610893f18ba23ec4a5885b2c223d8c55889f118865e5450f8ba90b222fda4cdc2cb088630844a4893f16fd216e34d82cb08863084499800d11320f445ca4443933630cc64a912f15f20b2c47d885b001a249c62e8daf18a624bc62c81c917be266c6198b19175229145e2961118861a1c5bd83cb17ee18ec1dd830d03ae294c6ae897714c6447c9718d352eca1e14221891496f7266c7998c32948b) (q (ReplayFast.packedGroup 6 0x1d8e7808b6d0d523edc6e38cbb00a6343c3158f2131065ecc7678af12f19081e1038525943e177a103c7950096081c354800511260f9c4aa42079902027461f8bd10fc2081c627879518d21a0cb388bb5008a1d8c51a85248ec73204103879517a22ed43e9804b2822027461f8a67106a18ac20b86fd180614fc7ce889b26aa1bb43b1489b813a30fc1038795149e313c634885b8d0640ba41acc69189e58447ed8f2a8ec70f4444c862b1f3a1d8c37086e310ee406c1c8866d1f2a1f1c035818b26c51f4e04e8c3f189e31a4341804b191230b47b48d69142a5844a3a84172a791e560258207189e320404e8c3f19124c9c3508bb50d1636a461687d317a23da44d787951c6a550a3cacbb5013a30fc3508da91ebe1ef43e98bd1008a22641cc8c4f0d162fac005978d07d6033c705820303fe2b2c3ca47d3809632249f4954284a71a2c7ec8640840f081c125cda707a2177a103c69b0096158c04e9327166a30b4311869b1902012c6448da71b62094c00e82071c160f541e58f4917a22fac125878b0ea23f145af80412a7a10ac8828a1313e22a0a125c3390c46369c1e5869b1c164c9c67b83870c462ba43e48af7228a61cc11584ec840f094c04e93271b4e081c67b810d011e06d430d93db28ca5052103cda700a21d443aa801325f25ea412c92cb07d6081c1254253813a4c9c6d88da700a21a6c3e9878b0ea21d547e2862728fe004ca1180df311e5ea4b4c8439144e0fac1188253050d1f4e67b85df1b72042204ec04b013a3ccc6448a2307aa550a04ec04b0d4a07c46168da111f63ccc6878c690fa62dc41e58bb517d63254627809d0a265d3cb088fdb26310276352809c8fa71a9470846fd809660da2efc04b2edd138e20b96bb0081112e9638703144507c67db844b1445012e0f8804b1632138c497943b0bbd1b9e42188a50c1f1f242f3c7f10a3b0bcc7d1404b89c624bc0f88daf0096017e799805f304d012e27189331b5e54245da8c2d125e320428e81f117d61a942f3804b05b1179e2aa892f1b5e522c7b6974d11c66074027456582d241f228ec8fb09c736840f841f7808a20d20f8c1f103ee09f64978daf107260546e387c9143621ac13e8dce84f724bc41c889311ee19a470b41f783e224bc4498dc71c2e20e4b3b866911ed07c60fb85e71d7607c4376827b03ee179c42188a509c64ae20f8c1f70bce3aec13d81f70bce2ed461f8daf03e2299c7688d4283e3015c5e88045190231cc3e98daf18d21a44b388ddf146a15b42a28b750482131c0f888e71859131e5e88beb2a720ed4139427b990230fc0fb85e718e61f4c6d78c69176a1a44b38801f2c22313c9d297cd149e28d43fd916718f6015c5e841f783ee4b4c61641f7990207dc26386b518e61fec63d8843114a138c56387f1257222944218daf003e171439a91cb1eba1f3c102816883ef32040fb8bd104f6015c74641f7987e36bc6348c4f0d06007cb088c81124659c413087e10c1e1dec39d8f0103ee31cc9d297cd149e3e9451a87fb235a159463d88210a8a2dd444788a5063b38f454b41f7987e36bcb388c691902248c00f9611189e1a0c307878503aa003c4bf8e570fc20984588831d0aae2db45f58c7b01825e344c881f7151a29344f8863f0c76345c28e85150aa5183e5328a4d0c7644bc9d245e78bce0c745f545e7976a09ec5e883b51b5e31a400f800f098e23bc62744c7863a2fac13d80531b5e36c434d86232d4224ccc418c2d0a8a156c9a980410856179c9a380552cbe096426345e797a230fc64087e118d22ed43488ebe863b09ec5e88c3f1b5e31a4a068cbb185a32042f38b5b063a2ed22f3ccbb19025034616827b17a230fc6d78c69003e584462786831ad204545da427b84f636345f5427baf2a2ed48738c2d143e300c1d2801f001e09ec6278daf11de31a213dc7bb0a621ef434d82271132224c13d87c90f96238c5b38cf28bbf5dd435e82d880970ec4130855f1b5e31a400f800f2c22313c3438f19019e378439e87412d02294c799804b12ee0f544bd8c032eca222a2c1c62d0dcd0cce19993c28aef5304902456790261df22abc8a510861f1c82b91ca86f3062c5d04189885210c40458041095a0de40c48de48aa703240688a4689f722a47d04105808a4d2c0828122898356849d6440d8c463a04a3d889f0d3a4eb420695a08833227c152952f13b24ffc2d08b571f0d10369d6855b19450f7e2ab9010859723ec6aa88a685171cac589871911465184a278cb285131cac5898719113e0a8c61c427191f654acbb888c681c301341ef80e11ca104164d2889a8147154c307858280eb0a24167828a808f1304007c10518aa01d462c912b00ea31640238bc505963084186800f1b5e314c491827118ba2274493810518aa1034a4190e11a522f7c020842904360ebc0519491175211fc87a8bf6881b003c6d7827118ba2274493841922210b2e007827118ba227449382cb081a091c20cccf9158d103600782711b363172165c10518aa01d4206427180ea0b2a0f8c69b2a4d01d608280152ff2011c5e2807517be07c46108271020a315400a8c5d001e24bc6d78c53106635e420c80410bce62a220cc3af1236086c59d806913da1bb48218d41083109c600a8c5d001e041462a88a52fd907c600a8c5d001e041462a8ed12fd901d600a8c5d001e) (ReplayFast.packedGroup 6 0xd1c2c885d683932eac06783430c6a56140568c650392007c2a78933001e3ce497b8a4914a6271c4fb829900823bac262849d1a3a2fe439d93fd0d9610a4910814105ee108a262ceeb12660f4427d863112c217d477a4299916610dc91a9437178d07266328bab015a30d4006888117f228645e380110aee3182056c6351166308c0e48be1015a2eacac28ce3098a53f42b084172f3227d46b682990bbf32d432045618c6a26e400744c58762110431a801f1e723582056c29903922f840568c65055e24bc611844121be4cdc6758bc6853307240568c65053209f4157c2af00190a660e480ad18ca18d4ac2827d17562f846118635116653f414c84171262003a14ccce30c6a5e644fa8d6d2f2d07266118c350c6a22cc0e48cbb1b1a31945e38561001e007c20b800d12aa01044ff8bab0f7a08344ed41c98392007c007856104fa31920e4c63518c23d2c65640ada4722f8461188530c6a22cc05681c9003e105c00689550082225414c8a1124322f1c1ea96c0815b018c6358c230ac22f8442988b3166a3a3c558923913e2293405686f7098a2f1c80f86a9049a3c045b693530fb9131677384ff0d0218ec5fc8513193613122b0c115015b214c4598b3500c631ac37b8c350c6a2eacac2854f0ac220345e38c611846214c4598b350c7a3f0cb2e40638d8218d447f8063184602b45f082af1756561449842af91023c045fc40ad9166233c429806312aa22541e596c080c71bdc31a82af00c62ac452680ad306615dcb6042af815a2f8447f86f70c6a2eacac28ce3101a18fc6308a53149a1ff44fb8ab10f76318c3de963929d20834841952f2f6e08dc83d8bf880c723fc37b880d18c21ff463188bb0852233c3608853186a18d46c683dd178e2bb42ef8bab00c622643dd976d0012144c15794172a621514331c0c304a5177e1ee80048aef15dc50f8bc68aef30d431a95851756214c13085770b6a308c7b48ab30bbe007c2a78f39031222ea2efc577116625544498df100120d6c20b95a68b6b15dc1e8983f113200243ba85028aef22cc47d8d4904d1153e31a95850a9d158600f8c530c6a2034630805b18ce439c6118d8d12622f822a7cbab003e314c31a8be11262308c768926c860f205433141a390a61bbc1b986c1098611fc49181a3210e0c1ca629227005e476428f8bc128ea285c5348b6d1b6e505c44085b5315a227464b451f88fe1bbc97d84291102366c0064307924611fc26183f5174a2e6c302830d05222e74183802f0f625942183cba517361f844298373067e03044308b6d152636dcc5e8a69315a21ec44e914e85232e6c5d289230986214c80f9655005e285419f8fa5018246b20d1c92308fe130c42983f50dde0dcc31a9585060e2b645d28d8d0c0a05845ce842b1ac20344000802f241a48b414c8983149a068c39e8a1127c60a42183c47f0c6a56141d294c5005e005428f8001060d147e1d2847f298a00bc00a86ef0986220400689271dfe138e5f396831f1d0c1e1d2863508fe53140178923244e07d45968efe83eb2f845f38b9d17b62f745f186ef060e3f420c7c18f03e9138693e85c72b310a464c384ce84db36bc525424ba6da00ba0fbcdaf001a22049908bf4809709b4487402f80963224aa18fcd005d02760af8420805f177c780802f0bbe027402881f72fa659d419c829083ef30fc0178c4f176a1a2c025824b0bbe0274be68c73065e0f2c8f3967503ee391c270820d26422d8c67a89d6818f031c48244e18bbe0cbcb3a8bd1013a479c723804b18e600bc61f824b03ee0f2c6278bb52f9a3b64a5a94df26f6030c0ca964704ba094c2a294ea8497177c61f804b005e313c04e8c7304962fac2638bd12a721f6c2718c7b0ac229e44fb8f0109c22ed2271c09d18e630fc025802f0bbe131c5e887db049654e420b804117d6313cbe68c8909c630b4a9e842b24d6280c50983ff24320a3c2ed8c8089c7138c4a5804b013a00bc2ef84c7049643ccbe944e3805e012c04e85df098e092c78095e4898f105c1ea8f570aee095444a984d2cea2494be2967d260a25540e184391b91092e2ef832f23ce027475d967513bd07de6409411189e31a4b0896d5106900be27181f7009e02746398bd1005e1f6c61f824b0d62384469392ef16450dfe4b586ce83ef092c271809d272a1a4c2ef402f8496279c63484e3176a02746398b1104c2013c37e8c03258e479c616950917d650a4a9c869b0c4636c46d392ef187e1a440fb837f0f72144c28f865d1eba030c9fb94031c9a029c4d58e27005d07de2718bb50496279c63486fd18061a6c6d38261009e36c49778c3f0d22011431191e717d60274639804b19124b1c616919f18320cdc53b8a791c3a045c0fb84c701e6090433c8439072d092e04e804b0496153c28cd07f0655092e271804b009e092c29285192edd1496ba689712eaa3cd228ccc2d19020274c1d8bd10d36138c5da8c73009630fc1958c6912aa1464702953889c707442ef420791323c3c1f5409d80963224103809d258e550a04ec09d040e32ec3ca800b176a2fac6878c69009653f429284e30d3638449ce8a2a89c730b40258c8909c6313a292c04b040e343ca7e8c2d0f2a2ed465d8beb18d23f6c2928c4f2c223c62292c09d040e32ec3ca800b1b8e1494025869b1c22620c2ad8b8a8f2b012c6448f012a85)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2400f82690aae1582134c8b30012012c01a804f036609f4134908700c618d4bcf801f001e30a45d8949d126218f41bb45618012012c01a804f0366158400f800f00c64a642c88bf31cba068c31e80408b2318d4bcf86ff0ffa1b6c5d78d47179515864598009009600d402781b304fa09a4843801f00c61bfc8df8ff31fc21d9ca4e42d991260024025803511320fac0b382d9114a210c3f8907d0f920814c5642d98012012c01a804f036609f444c83eb02ce22cc1349087003e233c03186ff050218f4c5d80411fc2527443d8ab711c2237446f8e0312ee1f24079824115a506ce6d086a50aaa24bc8604035801206cc58c86bd1fd600d401b82d8806b24cc01a41b38ac200240d9827b1eb506ce00481b30af721d43548055109e224c3e48b4311be09641e041b3801215840d98843111e5aa491041b3af2a18d40d98115000a0c2414041b38012213442780130af606cc03189170ac2002437f86a9022a0154002887907323c34429820d16364e24a0580408af70024427884d0026014c2bd86350d520454080813720763e422bdc56128de00222bbc92f1b891586bca80091a6623943e480091a66012c47088e5063a0be4b208f0c863b0c743e4404b9e0200242a7850300960a6449988f68a9f1a54910404b8c6a0024016817706e6007c00780630a060b840208e432f3e012a281c84d109e0adc2ea80131ff63ad4c5680811aca19fa016d5dd244200b42ea884d053100b61e5832f02ee379496e802d01610a662ea8291a04a1574c568a0d0cfd09fe421907d111e4094c5641c98dfe245c8b68f2a82a756747988c28809718d445994670702246c31a91231f6222cc1c095810dfe569c5588ab5156e29344d68a6912ee012c322863b27c625fc39e8515020a2e7403491b31dee26ea025c6ff009646ac7a9404b8dfe18d474784411e3226e45588aab1c322e6c5d280c9149a271c10b820f27c6278431d40098392054c03186ff001a012c00492c7120218d478094671f9a0a64148873f04fe1ef420b820d0082569cac080690af62ada14cc04b1e02054c03186ff001a002496389010c6a03bcbcf82991562293431f96e307ca3c2c5f14299ab4e487c140429180963c0400481c902a6018c37f800d258e240431a8a2b1f9a5e7c3dd85130c76292452689c7156222ecad38429082e12ac3de800f163653dc36541c980960024c268a1f050105dea608f010765054e02591e7001102b63ed8d1a8143354c46d4009809602841e5832f00c6003448088b30c6a1bfc9148f01039256140a980ad001e00240bb8e050532278c4aa877b21aa11f446d8859006102b60258635245202b20a9c04b0c6a02849148063001a1cfc13f80ad93be0a0428181768143012c031800d12021bfc31a88b3015a054c5588ab5149a29a478081c92b0a028420b8f1d0c7e0f9479588d70522462c2da91408523012c780863511660724ac280630dfe18fcb7180cf052216d45d143e597b6033c5d240a1814200320a9c0ad0096018c0068901116618d437f81c901de054c00481770502487c5a8804082ef22cc2da856282a718d420b80412a3206b45a840ad80960f5479980ef07663c0402540a1801e4a8c8a7873f1bc23cac5ed404b80c6003431a804b015a028413f81ad1102469c00688810c6a018c050827f082e0104056804b0dfe3d2c5ea88b515622934b4397950ec502860508abf149a05da050c063009602b4050815300190da60558175029d05de0568063001a012c0a9c6ff1102216c5f940a1801a1cfc3d989010c6a1bfc5248d5d149a271c5318ab10d921b2c45d8141085222045728bf31e561ef45ff81771e961f9c050958911b65ed4020847d1636108a056c0ad00960da40a943d797e63f445fd436992920a04bda8831257a21a4bea91dd04be08143f942998dfe2afc5618a4d14d23374795922a82a7054c006888116b9098e45584170c5621ecc5e967b2bc108ce406959c82a755b400640ad80c6012c056415182a2380447e40ad801a1bfcab697ab1fa22934558800d0c6a1bfc406888117fe3d2c050cbd51fba2fc2025c0a10096155405a9416809722cc35285550096457c14040a18d4a18d40a983430142018c00686ff116600dc025934f015a5ed44db8cd482a7054c1f28f3282a7003445991891dfe255431a8f4a81430034a1d80a12f6a054c65d918882a7018c00696f7015b0d0c05640a19166028448740ad91023a8a050c6a503e1018e050800d2d820a6403180ad0142288c459932b0e062552050c0a117c202b403186351166007c0078f3902a6439ca1d943718462eac671893130061a049f48bf882a702840318299015a3194936801f114a054a050c0ad18ca0284119826324d908ce14c8063015a22cc5508eff04660f841b4895520ba118a050c0a100c50a66056955e84c7015c37341c98d4a012a056c0632e9e018c3528feb1166523405693e9178e3ccc1e58be107ae338c5d594fd184618d40078f391d1e2ac452689f10c864f2c289820d04361f0c63040ad80c61a947f596c10019018e03186a904c602b2031c29918ca48e4031800f0532007c63285772d85018e14c8c6503922f840568063281a31aa14cc0ad0392348c5f041c98532003405681c9258e5b0214cc0ad039225245d580cf0c6a561400f800f25ee294c96389f717f2) (ReplayFast.packedGroup 6 0x232c14481690e562c4c35a8f110bb234ec43d84192e6e14f46af42d78d6a3c441e38bff11260fa41f18a2305ae1ad47888c0522620f1c5ff889307ce2fe41f483e31106131c45e8871154a4f7c5448d5330425bf2263d0890cb50e0635a889307ce007c31292a70cb6195c2538c0312aa0e0431385391b650e061f48380894f1ad4312865b003e0fa41f383e30732005445080bd219a10a4af080d9130215ac0ad8e2514850f5e5f8801517fe2eec1868bd50abe22cc125863507ae618420b80bd035a2fbc8ce842fb01a2fea1ebc6350abe00545ff88b304962fe47958a6514ce29347d28b53018210bc1eb440997f2233c00a8bff13e63e946ef89f514d22fc47138a1124320104130840917ea3cac5f9812917f6629c1208d0688132fe400a888304c2064c5fd8c9509b62a945a94193802a2ffc13087fb03262ff21e3c015180600245fa8f9b17761ad45fb8e6b27ba224c5f8839907c623ec4a38bd517f21bc43a6910904362fea1dbc015180600245fa86b51cd62fc49ee83e317aa1104449894717f223ec1cc8f9b1776086c1db8bf70de238621dbc015180600245fa8f9b0f660e0614092bd0a3a176a1bbc377114a22748f28377113a3cdc47d88eb04e2405c2518c0686ef09c425288fb16e509c647d952b0112241cbb8832d04e20d1e4628dc516260b441a383770baa41ac6734377a9960ddc00981c51b050dde420886a868f515ca2a432d920e23ec044801f2a563b1c75681990e62172470a431d9b0620e46e292f10be21752185c5551a710c1e214891085cf23eca4188752a825dc216cc7bd10722f5a119c69f046509ee2b988310b11093656d8bdc846715547698f5f315a042433d41f38bfe1dcc4e184d083e3162c37a86c8834707cc09ec28d3159044e1e286150c22304460740d3915a0ab481387391871018e06995d880b31ab438796b7115e1894344862713020592004c0091b5e003402c88ff1a1e00c202cc05900124cfc02c8009027a1a84031800f1ab2277c140406380b2018c0898009264e1a8409e81f1156229341a88233175a35646378c25186e1bdc0d18e4717920eec02293411e2607e4183423380c6044c37b88b3246220f48bd41f18dee0164031811300124c9c09e93a9050259e42148a7b0eca4744c56413d822600246d7803100b2018c0f88d8d1b6e1ef41068009302236bc00686a1315a22241968041110204f20f8c059079622cc08980091b5e50b209ecbf3173e2eec4ed8bf081ff078407f813c834b1d4497f405980b2044e687800880b30694089806300121dac02c86a1049a1d2492b855b240a0a0202cc11300c65efc0f8811300c618d402c95df0d1608ca02cc00f0dee09ec0f881a50226018c0048b4d264218d4b2b8059101a2ac45d68a4d1d3909ee03181f1034a044c0048daf001a18d445984c7001e48c48bd918b0dee033c34597dd050229345588f6317124ea402090c7085222b44a5840883e3018c00481a521e6251c99341a58012343c08980091b5e00c445992550011044e00486a11a1a36bc0f882d9104e22640318dff264e1dac1268113001e00347af9885034a1f1413d849124464eba13dc88117aa09ec5cf42d980c600243508d0d264e07c46d48e4a83e3044c00786f700c600246d7800d0ed622cc99086a1049a343ca1693e9073207c45dc8bd917ce0c347a3921f008256a4ac0848514d509ee06794db1d1e2ac452692f70d1652820f8c0091a1e4c844598daf285a0e64b7c86f7006207c406782e71d560cdc4b78441253107c61e38ba2822707c403180091b5e22cc0898da91a1e4c9c1f5942c822700249908d0f0c6a22cc03181ad26aa00246d7862b2df21a8408987491ebe50b497f87bd0212186c115951b0dc6061c9ed41f18c6a018c0d680090c56343c9aa857d03e24fa45b5879b0f221b820f8c0091b5e003444091a6834b483c3e440638012018c0d2800e80c7002435b8daf04f607c46868347144600c4006937328761b0437b830b05b256a43fe80632bf90b660048daf001a09ec35b8d0d144607c49f483472876462455889f111022fc45cf84410c95018e03195b684f70c740048a99001206940078daf0d6e0d1c13d8041001a4dccac093a9156e25dc1bb82d911023f3484d95b885b309ec1bb8009034a003c4598daf0d6e0d1cac0800d26e60b649d44377801222cc6d786b723160d1e6ac8aa084f709ec18ed42b001109ee4598635001209a420b800f0dee1adc6d7800d04f6428c8c590c71712110416ccab113e24fa4bca97db215509ee140800904d2155454c8fcd1e66390c3e583eb108a503c75842698d6e36bc6ac942b1541068e01480250c85026eb6d964c80c71c2cc5640359736530c5df40098012026c02b80350501012e6d086a50aaa329433b88e3306900d604d80350aaa329469d4035813600248738057006a018c37f86352f3e09f46ff8d8d26aa62b402593f11686156c288884f0a26526c31d80f314a626cc337404b80960584004801f001e018c31a88b300820e04a4e875d03463a9a04dc09b00120edc134410d926620e413d8347094e12944768e171ae20434a6b409b8012007c13489331fe601047688635006a018c025804f03665e7ca068f8d1166225418488390ffa026a134c2d904d20a0216cc0091086229402582d90f8e19a418e888e84d3)) (q (ReplayFast.packedGroup 6 0x13cc6b99017036e611202cd8bd1cd9012658a8c9c801f001402d8c00800b03e402c820700922fd400280eb17f100160248bf50c461a6c103805917e6064c5dd80f917fe003c5f88005173e1dac25b828305ae285caba8c0328ea1e5c788919c8093081c07c8bff03262eec0028b9f00b22fcc022800f00922fc40dc819d15ca00243458c030496021c5fc8bef05b626bc50a8a670246447cc4c89a3085a259a16dc05917e603e45ff800904962fe43028005173e1a2c0078bf103262eec3f080451bbe28d47b493410ade1edc5fd420781f22ffc0c98bbb000a2e7c02c8bf3008a003c8438bf117aa0fac6d3889917ea1a0435080cf17f241b43bc89af1ed22fea07cc00f0092064c0028015180600242ba8b2917e9016600780490326001479983eb00b200542ba8c0280b3001400781931e660fac1b3805e801f0014007948d1b59003e0dc8da917f2064c5dd8005173e2fcc022869100b224fc4998949180630145ff80090fc218145fa869b0c460ba45ea800f05b615ba007ca31146a03e45338041252e1d840074059840e00546018db100b1081e0dc808d011e064c002820717f62db444a8db11b4a1ef41848bf500165e34004820318064e448cb8850840f2ffc10382e917ea00243fd8c031b022ff2103cda917f22fcc0c98bbb000a2e7c5ea877917ea2ffc40683b6837306e45ff8207070223fc48b8c051b5e2fe21c0c207009206e45ff8c030496465c5fc890b1809081e0dc8bff000a2e7c103838117ea0024601824b127e2c2c5fc98610d0e36848cb8bf3180a1814898877b14ca29346d296868703081c0dc80051b5a06e41038bf307020edc5ea8bff03262eec3f08005173e01146d48bf90d22181434d86231b622db4b50988312661514602856d146228d40038a6700824a5cb128f75001d0ede5ff8c03127e379c5fe87fb17f6224c3dd864f09950e0610382e987ba369a103c1b903260014174824b00122fd43568367040e0caa1b3c24b00122fd43568bff000a064c59183eb0cc24b0a174c1b90326001402782e917ea14941748bf503722ffc0c98bbb06ce2fec1418c0317f22fc40028b9f17e64fbc34d86230e7619e4aba8e7d27210ba61b38bfb03720a0c6018bf917e22ffc0c98bbb000a2e7c1748bf30ff60bbc5fe8a2d18090ba60dc957505d2211c97c96f286cf06e41418c0317f22fc45ff80050326013c5dd8b9f09b602f416b8bf50d0e61846b4982717e50b5e0c982831806136c0608bff192a2fc40028b9f17f2064c5dd8bf327be0d9c549428397f2064c002908717e22ffc5dd8b9f00122fd47598c9517e6011434886051ad20a0c3788821001e4f7c31288548373064c0028015308a300c0048bf513ce06e414082d70aea4f9c59442d797f223ec26e8901091e30120dcc015180600245fa89e7032632ec64a92b50f8e1f2487f8ae30bba1ef20c9c1b90326301402b804b21ce09f4b8381b90326301402b90e7009609f45ff8bfd000227ba0dcc14f11f6374c26e4193919e053c5fc8005173e064c5ff8015272a5ed46018bd517e2002422081d717ea1a6c3118cd9037232545f9803f0d222fdc89894c883730054601800917ea053c3ac934f0501064e467814f10a63e4c5fa80091806064cbfa8bf08327233c0a788531f262fd40048c0300022fec5fc8005173e1a1c0c98bd507c2060415f8bf316f61bb4c3088a1017a5f144e591af29de367a0c9c14f17f200145cf81d70986214c7c98bf50012300c0008bfb0d0e033c0c98bf30c0a14844c79861082e2fbc8ce922683270d0c2618bf50012300c0008bfb029e2fe41308005173e2b942af86a50aaa262465286771426299439d8b551e62105cc30414f849600245fa89e717fe4b0c125800905c62fd202cc00917e9001600286b500b22262094c6ed16260ad44f287ed07fa1b32024cbf109ba092c6d78903180900160028bf50012300c02489271a6501265fa819317ee0024125986107ce2fc4601801517fe0fa45dd830d09ba0f8c5ea839917f2043c5728c0522620f5c5f9812917f6086c3ea81b905ae0fd49cd8381087a10fc1a683b70c6e148c3678049136a275c4ee8a0714d21b2c4bf814e876f2fd40048c03002a0fa412583e709ba0e641f18193180a44c41eb8bf302522fec5f88bff17760c345ea821b03720b5c1c084292ae61f543dc8bf7180a2fd4004824b2262618453789c70d960504b268eee87032fd40048c03002a04a452142d797ea00241258193226261841f48bbb07ce13741f18bd50732102460141b997e22f540dc8bee83270f9c5f88bf50012300c00a8bff07d22eec186824b09ba0f8c5ea8399003e105c05e8bef233a18ac69d81ad085d01661f48bbb07ce2fc41f18bd50d6a224c47d819318060b5c00f805912aa0e0437683c7076e2fea1e3c3e317aa18941cc8063008222bcc104063a21201a202cc01f180a251c5ff880d17f6018c02c804085af0f8c0c98c03078e2ffc4068bfb05ae1eec29b844e85af0fa41f18bd507ce2fc40c98c03078e2ffc4068bfb17ee110435a889311f62fe44aa86f111762acc7d28c9517fe4f7c06088a50c9a35fa0c9c5d908320b5c0c944198e32129a0c9cbfb08321ad444988c3002a2ffc1f48bbb0faa0f8c5ea821b1e2230141f38bf12572144c9358a132432064c020441987c600545fd9573113e) (ReplayFast.packedGroup 6 0x62401f8087001606c43de8b1b0f7614c41f484232c4a188ca408db105c6056409243e9ad4212ec7e941258d36188c5d080b319ee234c3c5865a80170624092800b000a0a0401788a3165a231a0c4c12503120a0401788a30362518439588c500160cae59680048313021c0d887bb0f7a14e45f282d328c651840c48fc485c706c4457982284db279c69d832a810f06c40928087005e09b4787828084db021c01781b106620494136936f30f60a02136c1b1010e09b401794fd0aea22da136c1b1066222a47b2403f836252dc0d883e904da41fc0d8803f13ce0b8c195403f836236c434d8623001625543ac92b51b8e00fc5c88f77002614c4bac8c8f1bfe0376c4780dc84db06c46d8862307d200bc0928daf04da110414043638d36188c2b2865d0a7a141c1b144438ef61dfc302966c88830fa40d88955082f22a4c1043e992fa06c61f48417001206c220bc00b000a292c20b81b1836200ba20bc12518920fa4a71826d907224bc6098868835722a40d5852b2c4a107a095cda1129225e2092c12b024a002c0028a4b10863baa092c12507d2210c24c4125824a09b4017800907d25ccc60f84172c22002c0028bdd08820e6c70c820d00ae110a136c3e9115a249c257826d313a23d220ec0d30019104660f86ef184509b642498a0849b147454b84228257002c1368004824b11ec456800b0c460494adb86230d363d74035806d0a5214c4284850706c655c433d8677254e038ca5690c3020217d43b441258c4656dc456812500e2423c296859b0ab62dda092c8ad0c46260434d8125054a04ac32b8fc5049a5894284952e82570494311869b083a117c152806f115a002c20892eb2c4a54bc6608eed0a1a1cd433d86770ba204ac3c5889688230494311869b083a22b4208908f2cc9107615288ad083e108cb12952f1982143420e447b88f6589445698170fdd11ee85e88ad2d31093684780b3084d0496456824d024910565ec8bdb235a2ee2092c79708f622b400581690aee176c84784150d3612ec26287f90a1214342d092b91eba1974a45867b242e62843b4878b024a225a2edc1692b6d15de0058005093a292a2b2c69b2a0113164b9939688f7007c1f4c00d0016034e44080048017034c0058337155106260cc847a81a7062425684c511520cdc2bb83e90aca42f415689731576379406945658016062419b856507d30624454800b066e5a640c4857707d10de64548205206a0de49c443e9831222a401784ad1ff6096c4c0945307d2080478645779e86002a0c4c189005e228c00583372d32002c0c4802f114609363118980834b228c78f4189834a22cc0058337031259d41268577171e1eea2bbc8b312aa36c2126cfb5001506960d28188836b2c6cb048422834b002c3568e350c4660840e883371c1606947af988515962d7c6c584ed072e5194084418980163abc140400b8bfe22b42ed802f0012105c19b8189183e125c9db861b036a002c43d41898bfe22b42ed802f00120cdc0c486a11a1a09341e58269264e2914801424d9e023f34abd887a8313130c2ed802f0312181c0bb80091786105cb08824d17ba0ebc3a6820d0887576c3de8c46849b176c01781890c0e05dc20b8442831317fc45685db005e002420b81771b5e13142569611183e5ccc2bb8c4b0c6e2adc4bb863d17ba09340c495ba8c7b0024b998c1f188a110478095828c6f00247d588bb03122f722bbc4ad0aed17fe2ed802f001217fc45484ad0c6e15dc6254637801240522ffc5db005e105c30385ff0c6e1a84686800920c518de006802f00123124b088b2b1f9a538c0048c451e0256145d381d71ea611042ba8bdc8bff176c2ff802e8c370f4479945ff801231242ff94e28c0f003400489032e0a4c8460f45ff80124b1c60f45db9f9a021c07793848bb3228c66645d7930e0e6c26b9765087a11e22e4c041182d164623f8ec123d25362240c00d190d0c0e18188fd100e1df2181c481052a0c0c73184028b17197c29c962c83bb1df43034133820604ccc568ffb03ba3bea099c103066e44e433f855b03ba44941cb8ffb02662bac0af8d8a8b03096c59b98ad1b86035a2bec699246515b6bd798bc8ad712744474561a2fe4882291c89d125a45fc6f698c889e309545b08c111d3e37240a6810b228a04c226ec7ff0d9d079e44e892d03cd136e04b87ee89970f14197838e85171cb414544b7851208b46a6962c894f062c74b448f908642f2245c32f14f662b412d82ad16c225b2227d0f10ced04f609e96aa81531abc1e480a8885f036406f83f2847705a411d817a885b3eb40b444198436629a204c86b0f2621b21f4c33712da0f8e1bc842687af117491d43c7929a41444d443b7929a0eda04bc2ab054a025c009859727f61e921dbd27311990e060ac82d685cb205c3be41ef9df62834a7541b59b3a32e45de8ba1091506a61e2832f182213c40f781b50a0905d60b48dd702f504ee0298f2281c31acc070813a82a31d5c4ac40ab8856284c50889f114020d2c1ff94d905ca06a4055817502a10d9e43082c50b721df21aac91313810ba600f8046835710e472181ab0382041c2aa82dbb15a19fa16bc20708450a0ec2287c8840f4be415841b9844e46920dbc06d0d2e0d520c9c1c330f905ee0b48b38824751b42c086530f8103e6191883127663a240bd40eb8646))) (q (q (ReplayFast.packedGroup 6 0x2dc3488b091852002c0208a4f14a6357451a89b312ee298c8b381cd2696054c2fd88fd020a11fc0f94057806a015c4ff8f010655015e0748035002a02dc01f800b0082220c0c08057017a011c107822100ca120444e802d28de231c002847d0852393c2d8826d228609a414c82af1dca02f4023800b0082147c80342af974e4bec6184299808e1d0439e86ef0de6584c361876f15ea2f0c1818c4884d309b4bcf84750dde09a2136c923228509a60d88a8f0885019601a8015030202dc4678064844302f40238015016e00fc005804111f6249c8a1800d090a1cfc46d8ab90361083e01a81f987c23bfc15f83b30655015e0fc83e1057e0ecc02b841c83f300d400a818101d202dcbcf800b0082277c02381f911f6249c006873f08ea1bbc2218a611aa63a145d18c1d2dce30920fcc9df008e00d400a8181016e46fc006806580ca1cfc23a41898cee2b2433d40e9806a25f431180e9113e2e0a074c00b008200d40c48927001a23ec4be80152ffe06047238623016e00fc05e80470e7e06c45468a891466354cb7e8e851c5e2efc60e88bd0c0a4ae428980e9174506c67238ee50c0a218458f93d2831300d400a97ff0302188c34d8dc11c0a00141b1835713aa292a01ac189005e002405b803f0016010408a81b1006a0f8477f8da712aa307c5d395772f26007ca628046836304540c4803f079637c46d3802d12a900d608a8189005e421c0d8801f008e06cc311803529b6059c83e4035805e02dc3789087000a2cd401f800b0082527401a87b11bc506ce0178009007e002c020957728b106c60178009016e00fc0058041001a25544498db106b6307caa98ba683130624017803f04fa04b42ba4189807e368402f88fb0361053e00f94c3008d03d6a36941d10f6162cc5e835d193102de05b80f5029e043c0d983eb06e600fc5f08bc718460624632830d07762bf4005804103f2003409684852432284c5088a1506a227c450080071f4a4324bcc94d9005e318464a8e99186a2bb419f8047008a4d0463180c102923c4c107836730564fb20fcc0b701ea053c08781b307d6153c281829911ee23e44488e03070e1f220d9c88303f2120405b83cb000a00fc0c48c65029e043c07a804f178e308c0058041036630d4576804504421a6c13482411e2250bc01742698d362ccc44988dd0f91088601f80f5110607e42408189188a0024017889d124e46fc5c295ee83f302dc1e580d28313002c020803f184603d400a802f001231140c4800d090a04b405b814f178e0eec08781b117c20fac0038abd03f2236c39d8e652916425c67b41f9802a00bc005804103f227c48648d05221231820fcc00b0082121400a802f001231142188a0315620ffc5c4828f0fd21bb463184f9257106c600a8575005d0626a42827c816f002c020803f184606c40068485025a053c07a8bc70776043c05b8f33186a369c6229585001200bc00a8c65061a3da452789f3142a5e6426796c30852022c0619796816f00fc630800b0082308c0d8800d090a04b40a780f5178e0eec05b8be10856086ca48830d18ca00540c440b783620034069803f010631940a7810f18c203d419781f9188a00243fd802f18c6227c71798ad016e3af45048b6125ba344c98b87f083f300fc0418c6518c206c46e086231c5e255444f8cc68363369c01f8c4500123c6c01740f581ea06b6006817701a503d607a8f1b01ea00fc0c4c02f0012369c62240f58312053c087803f00160f840d6802f12fa3114bcc8ce313ea35b40d888cf01ea56142ef41b187aa10720d6c03f07aa002c0048c450d3606b47f5800d025a33620d6c03f2abe0626130814f021e00fc611800b0082220c3d98001005e00242188c450d36369c6d893e91ab20e6447d80050fba2f8400389f9142222047608481003e3fac632882315622aac7bc89f11a820d2c1ff8111048a296a0a7c14f007e5e545d5414f829e06240d681b1003e04920d8c03f055e2eaa0d6c03f17562c6402981ad001a18cc06941ad807e053ca708baa831300fc5d586b51e0200140a78f111495053e01f8bab184600bc0048c450d6a06240a78a11035a3dbc00241ad978e002462286b5001601046978ae0831300fc5d5802f00123e6c622414f807e2eac0048c450d6a002c02080072ffa2f82092c89d124e00fc0058d5080f3052c201403f849622cc0048079007e2cd44f38c1e80f3092c0048125031201e45ee86a11ab101e60c4824b0012049460f8079174e1aec77340798496002c0208daf001a01e45088431090a043c1d884cf060222040a793e9066a3c1a0c4c24b001204940058041183e2f0c0c48bdd1b5e003403c8a112432343c6254189824a092c0048bc30016010460f84311b5e00342428af5068609a46188189174e0eec0228d0f1896203418688150fc2276c62384cf142628441a88dab1e26378c3fe881303f2312411081ad139a011c37d887c83134c9c4a38996824b279c0928189008d049628c81250d5a2264b5b85390e1e189c94d862500164c9c3a49211216a13ba0c4cdaf001a1b0406986230d5a092c4598daf0016382cc428f5f2b42362c45884910f910566ace83bb1799049664a862304d9021e100969e807f36bc12589030019002e0d8803f010e062400587bb0f7a14e458d86230d360fa4211812528ca1cccc49865a824b) (ReplayFast.packedGroup 6 0xd401891d928ce022c0058005002a02dc01f8041009611fc215927f2792284c4f896f506a5012e000803500624764045804b000a005460f8c29183a2e8c5df80091aae00bc6128e9900ca011a01ac031000a292c0458031003e015cbca803480af007c02b808b8116005461480bd003e0304017880d29b6155c61240c19e8602f2045c0c101161ecc311869b009600c4000803f112623ecb5098830ab603a402380ef005e25f459887bb098e014c32a8b130e5a519456640ef801601040188005073610ac23f8015016e001c37894c3130627e450898031c322714ace81cf264a4c3c0fd8245043e296c4e489a101ed03a60258015007e007c74c89548183022c34d8893018200c419540c18002030401891d90096014c34d86232d42620c2ad83e91126005401f802f12aa01549a3808d2f52597c17f8f468183012c0008bdb002a2f9c01880050016010423f80b7007e25f4bca8f93005e2e7400f80472b021bc497d408b8062001400a8001016e00fc00580410182022c4be9795005e3e4c0b0814f1739022e0008be300962f6c00a8be7007e5b3c01880050016010431191d917722034017808b264a10a4077889f10f60d04074923b0512508a077c001002a396a045c031000a005405b8883142a3e948d68881011503a6311869b009600c4000803f0016196c2b2865d0a7a0074b9b855b1b265a64a4581010daa573c048857b0ed1030606080e901de2f240188005110622044068481005e249c8df928e81df02dc06080e9124600c4002804b110625f401788810902007c02386f13006030c7cd836281d3012c0188005002a02dc00580411eb656745e6836303ae25f40618b3528d503060258031000a005400080b70016010413080c11eb656741f5836303ae370406188fb28d50306018800500160104215847f0096005405b8883124644145098a1113e2001c864802f11022d04045c481145a0302025d07f017a007c000804b183e0024092802e8097012c05e801f008e022c06dc031000a002c020847f002a000405b80090de2312c5ee901f1785012e02580bd80621072045c02f00af0004092403180620024017803f00ae04b42a785031ed5015e01886351f9a05dc7808015000202dc01f888301165c3c02b8bd917b62ee45f18b9d03ea0bbc023801f0901015e0058041000200c478081771f9a022ca33805717462eb45cd96a71749015e00080311f9a03bc004802f00ae011c05e920516f2156cbd2810b1b21015e01f8001002a00c478081771f9a022cb878009005e02dc44186ef00ae54cc410873f088e1202045cf01000205dca3380310c6a3f3405b979f001200bc00a800b00823a6402386ef00ca138cace4065816e1bbc00a8009005e002c31a938301825e7c000805717b22f6c5dc8d691739015e05b86ef0002519c31a979f002a00fc005804111060dec02b8ba320a630745df8af3019e5874a998a4f0c0a358410b873d0e823e9451a8861086a05ca02bc6352f3e10ac0458d61151a033c1f291ad173500c600a8001016e00fc00580410062015c5ee950b183e10ac78081771f9a2e9cbcf94672b062f0c6188a4114260d444f88a332d120d4a02bc0570a9e522c67b855b02160424b958a5e80af00c401f869b002a158c00a8f0100ca013c292803f025a0034311869b06e6000405b800b0082036c07480c101ea224c44c96a10f765f9c2988545164a22f432d87bd018608340a9805717b1054e05b800d008e1cfc0009467002a054c5d18c1d15e6440c348904115b9054e01f812d001a005405b800b00822c1c082d10b1d0903d6023873f03622a246a98e852b8503a6311869b113e21ecad0855b060a0e2c33d40db802a000401f800b017a436caf6815b24b100c600a8c4b00620054005801f0a9e140ca458cf71ed615742ad810b005e004c0a682672951022e2158a4d13e218ec1a9911306910196a438f9b00a20f5400a8b1c80bf2614368405797722f6c5ce8be710aa105200ac057125e36c402b8feb003e005402f86a90069017e02b8fcd04f9015e01f812d001a005401780090002002c0208881000a015c5ee8c1f000e12147808a1119e1015e0068881000a06b400a802f000202dc005804103a2013ca338db10d36369c977805f00ae2f645ce8485298a554c02386ed05023f2c4e94057835a003444080050016010405b8015005e074402f862300ae09dc6124057800e284465480571735017e34d80150f7628ac298808d021633dc7d78b8a80af2eb46538b2f008e0a043768e70806b00bc0d980092f2500b6c5e90210a9a2b2468c4001806a000441080150182227c5a187c9317a38f4c5a4001806a005405b803f001601040168001022a036c0b3805f017a011c02b979f1b6e62d444e800d025a1cfc0188881000a37c43de88bf041a022c3dd80c30a2601945328abf08863a142084065af3e29341a882f10c82307c5d393411861015e00081670016036c34d862301ea2754317402d806a005402b8f5b005a019444e803080cb188c34d80150302424471783631276156c06f402d806a005402b8f5b03f200d400a8c6f1eb6060461d8c4b0a42567405b8691161230a401f800b0082391c0ac8bcd01d2011c3778cdd00ca293c52688fb025a28d444e802d237e459c463957d18ee1dc418340e993be02f2032d59d008a)) (q (ReplayFast.packedGroup 6 0x22bc02340339156011a012c025006505f6450817c81d70f6407543ef8fb63f3a1f6c8791ca900b618b802c874b0e94a6143eb80da15420e5c3b103950fa6b64862086eb0dd408643e7829a33a207ec69d01f90f96283949487c7153c78b402f915a00ba1f0d41d0b150c7644e831c87130e24568427f8a9e09fa19cc0250aa50c163168304838b07143d74027804e26ea014c029134d030619c80c085970b2c0fc43dd866e25b21eac62315d10f461e28504879720ecaa643b985f6635a1d9c89d1f4d0eb63778fd0807708cc01d43a18c4615f204bc2ad012d0cf63958ac085170cf4145439da36e05a21cdc05b02b50dee49485d286f322a47664377874203a20b7c5071a2903fe02d8172809b013435c80ff02dd0d9ec2283f882df0954026816e80eb013403a42f58dc6011a0b7c16f222a01d4bd88f4c851b1bac023407584aa05bc235807527723ff2128c103051a62b4b5581192622094456f836705ea0bf443b814d0a1a1fe21b3c10307a60e4a173c86d10d20c6c08a400180020b9a1b1c00106ed0cb6000832c84e30004138435d800210ba1adc00119190d5e0008a9086a700043ec433f80021302165c00105950cd60008b0482fb00040be432b80020ee2184c00130bd005e0008016860f000448441af800206ba181c0010afd0bce00087d685e300042a040af800202ba177c0010d090b8e000841285c30004c0342c380021f42044c00101110afe000972c855f0004b18429980025a5a144c001192109f6000960284ef0004a0f426d8002241a134c001273d099e00093ac84c70004645424b80021822122c0011c3d088600091d4843f0004a7242178002531a107c001283107ee00088a683f3000479b41f7800241920fac0012149027e000809e83e70004a1041d3800247ba0e8c00124d10736000908c8367000472041b1800243e20d6c0011cdd066e0008e3a830300041f8417b80020fca0bbc00112a105ce0008bce82c30004633415b80022c320acc0011855054e000895682a3000463c414f80020fba096c00107d904ae0008c00824b000463f411b8002253a08ac00112a504360008c8481ef00044ac40f5800230f2077c0010d7d03a60008c4c81b700045f440d380022eca05ec00118e102960008c67189a0294341934f187902960008c67190a313400f84c312a6475405e80a48183042c6dd40bd8002007c240873f008e18ac455873b0dfe4eb446b934f187a02f45248a4d1a822ac48c88fdd117617245f48429091502f60008f0b0c7644bc63840a58002313437f8831014a259445d40a58002007c9d684c30852580c21885c9115a122a041c16901be05ec0e9865c803f20cc00f8cdf0105007e5638833114a1fc400f8d9516ca01bc161409da44262b49dd88f8811700046338c85182e53145d940838126371c009407f914a3cec77c875680cb00041d68c011f7e30aa031c00123c90106140800c807f000498d800129aa12b401f80631ff60102031c03f066e12b4aa34041915220e43e382e10be201fc052403f895a0cdc454801f007e0f8c20f403f807e12b419b88a9003e010404882f705e60bac170938700ca10847f880630d1e04242c186710cea1ce42d585110a565542032c001003e22a419b84ad007e010417b82e105d60244acb8ba100da16ac03286710cea1444295861910da5352020d769056201ac5d0403f895a0cdc454801f007e0a9c020403f957600fa020c04100cb12c4031c00129a9015e02d804b800242b2020c337095a007c1bc940724420b8427d8001115220e4a518959037637e201fc41f094e109a01ac0c3033500c6b12809c805f136c3f84021800225740a888f8801b0004957400b88ba2a12004c00112a21382002d25b0fe5000602b8001022a0012000c0050002022c000800507ba020c00280011106312c00484811da231243fe802080130014000806500123b7446780350abe29046258ba7188a2bd4ac2800500160104006988d14ca298c4068815102628cc6d58c4724c6215c6c68a2517861f8426c400d91660024625800504c64052002c057000a0026125800903ee0002002c005000200c40068d4b01a50016018800d0002001450c80d2800b012c02b802f0012312c018800d00022204002880d0b6a311a018c04b00ae00040058041003e439c0188005017a00bcb08800917ba553c5e1839d00c600fa05ec0b70001012e0008d21258e0f9c08680011292003444a804b0001017602e9048816f15842914057800236c4499800d1b4e012e1e880d2806b012c01a8c31001200bc02b800d000224fc2618881223a2252045c00900cb61740174057800200d40258c31001200bc6858001009600d4618800904960194ac28ba500ae00bc44e8b0b008e30d4377893f17b60f941cf897480cb4b4c0004057800200d40258c31001200bc00284a3113a24fca37404b8002012c4998da08097003402580d308960002025c035000204ac352800107a228dc9b3803f805e00248014035a0fe000434d95b3001a369c00084c311024472018d83f0001008608d802e802b2044c0c400181160054000803500421aa405e801f008e00c444c8f11061200bc42180db29b500c601a808b003e011c01891bf124e00bc00480db183d00c600f808b002a000401f800b2bfe3aea010c035000200c41f580210002) (q (ReplayFast.packedGroup 6 0x99c40e865901ea05cc3ed821b0766280c52c91fd03aa2afc3be814b042e24441ff88db0eee1b1414a829711fa017c2a38998842f052c2498216876729cc4f887b925620d3a10bc14907fa221c4f2899f0fda29fc4f88349069e0ed495041d5880a1fac36840798f66018c07480810aa601e40ea83f10982232c1f987b3042e0654187830b0cae0ecc27d8f9507f5100e500821e87f71a7433f91eb0ab63b821d9c4810bda12bcc2280130cd247c4134430f8a06552c023430ba2c63eecada84fa842f12040ac85c9090a0fc426088cb08520fcc32f865b0616140c0238141037e6114133869d0cd2034c10b92f1077605ca185c3f122c6170c92c955d09f658b485c818b1f9107561f8830a839f07540e7847880f302043d9806301d201e42e4830f01d10d1e06d826303a20fe40b9430f91460c2e133827f8c462a7203cc1610102120439f827102b20544403880502b6121403c8abd11b620b441787e90fce0ecc1ff840713860c3a03cc0810902056424281610f66018c0a88553100e20140ad8a0107c601e418587eb068e0ffc214827e868f1bb436288cb0852100a185c0810902056424281610e7e09c40ad8151100a201c1f188db157e01e453e8a0714020fd43d980630aa61fb43648295052e1bb4379805f0da2232c3be84fd02960fec47e830b068e173c72780f50a0a184a1f1ca070e7e20b441787e706c70f9c379836280f301e43d98063117a21d453e8a07140202042408159090a0fd40b0873f04e2054440388050ff6056c46d8abf158a25dc1f187ed0d920a5437986d110fa0fec4f5830b068e03d499980d31c46075c1dd972087c71ecc0318079117e2804040848102b212140a885530fd609fc362840684ff09c40b084810e7e05642428a01110204ac46d8ac314d20ffc215881d01b6273c06981cd1e5d01e6138815902a2020424087b30aa6018c403880502c2056c13f88a303660fc42e4848500f223343768b1307c6280450383e711b62b144bb86c90fd6220436591fd0256052c4f283ff0856036cb4289cf02e64d2c06943e7905a20bc3f386cd0296052423c43e3890205642e4848504e2201c0b0815b14c62af413488db104220b441787e7103a1b241fc86df14b205cc0e689f1139e432406d40798902056445185c9090a0fc40d9887504e2201c402816102b610a4460830b1c9e01e455e88db105a20bc3f487e707fe0ece50289bd23fa0d8e368877d061f052c47e4079890a201c402815b14020ecc3678079061e236a03cc7e900f225aa187cac512ee2afc403815b100a12141d9887d13d629f43fd836301ea4ccc30980d30b0e388c0eb87ed0776134c14a830e8767281c8fe436394020d1e40288070efa0ffc20087eb052a0a5c0a5898511fa145c2a38994861712040ac85c9090a09c440388050ff605840ad80db03ee1bcc43e86cf13d60c2c7138a0121920ffca6c8173052a1fa414b830f11b6261456284fd04ce25dc1f38399099d0c2e24081590b921214138816114222af4654826911b6034c89d896b1e7a06742ae854083ef12140fb8abd11b61fa43f383ff209a1b2213fc27102b21ecc0318151010212042a9816102b6231c46284290dda1304589873f05a2117c2e4848503ee2af446d882110d507de5008a070bd20ffa06ac881025502063d9855300c62274494808101d2585404ec347118d02063d980630aa624a444e816101021a0c9a880f5107223cc1d98085061502063d980630aa620e4494889d01021cec4784081925222740b088f311e20ecc1b182e90dde24a444e9351244202147e3830b0bf203d4857877a80af003402b805b0179015e40683e080830e8c197827f013a21d444e88a905220f8c46e8041052228f42a78e4300ae5cf46ca84b31fbe0974bb6912d2fb1015e721829115b6153c197850f00ae132c06a839701021f3c0fb92cb045a19b4009829b297a0dbca5d94bf2c8d015e1488adb065e0f8c47d8a3d0482015c3de450f8aba1f1a259c84d0f8e17c42f28fdf09650a462ea884d0a9e0a4204ec50f0baa213404e455382a204943fd80bc89673634bb6883e80af083402b409d896617542ae9025013a1f3a287c3a3065e0dd62a792d511f24ef4287801280af015c1ba8bb484ff0e8c197827e87c3016c092407f908624ac03f8ad4874f155476982bc828f1bdc0a343a380b6036a17cc3a702560e8c0b94283810a0a0a0a1c25b0285066ea0282f915b504f6988813c82fb066c0be402d8d3200b20e5c903039500be85e802e871351b41f0431d92520c721c2c38507110f563a883d48aa31b0439a454d8d8222c22a0c6c10ed1149636087368a471b0439840198d82006228fc6c11d2d006e360801a82db1b040b645198d8216b2286c6c10b55142636085a68a0b1b042d7416b8d8205aa023c6e9008d140e370804689f71b9402344efaaca011a0b2c165008d138e2cf804689c31c5c02344db8e36011a26cc71f008d131e36e804682af055c023415d82ba011a0b1c163008d131636c804689831c6402344bb8b32011a258c71d008d12be3af8046894f1d3c02344918e96011a23dc749008d11d638a804688d71c4c023444b8e22011a223c70f008d110e2d1804688831d6c023442f8b2a011a20ec5a5008d10562ce804688275c9c02344118c56011a1f9c625008d0fc6450804687b3) (ReplayFast.packedGroup 6 0x584376800b01b605e40928153154a07d446285c903660414654417982b2005c0e5800b01b60ec42df816103ae043413880bd02b6214c1d98179103e0b14a4793a682f30564376816102f21bcc1f888cb030a4ad4a30418581b61724654848508062842005c5bf0dda04340ac88cf017a058400585c9090a00ac0a983fb044e05e40c294b8844f214c0ad8227058e207a015c02b1c9e14e46f99856844f056424280bd02b6214c1fd881f1c460aec96f41cb802e02f4467816102a2056c459804b1016202408a82270dda22e437887050d9e0d3c0e5832b01b5072e087807902b205841f9827107620f8c061865f0a6e03d431c81d713ea389c5348a111de6072c83a848d11150f8e0ac83b102c222041a5812b1c4e28446e885c907b22a721a7c0bd01a6325446788b3022a4ad43de970b059e01c40718b4e844f0544404880b009609c40ac8017017a18d40b0815b07c60fdc06d827d1fba2ac44f8840702e64ad43de8c8f0f76083411381710a620d3c053899d10ad101e0e882dc87ef233c459811506550f8e46788b3022a0544404880b009609c400b80bd02c20f8c19583f687f705641dd8d8d02e50cae64a8d8d06550fde0ac81d702b6036c13e83b11ea6260c75587450e861234065847887c7043c64a81cc86571ef495a832a876710f421f881e86ff16c42dc85bf0b66202408688a328c2232c260873f0f020d8e90e86c8865b06ccc5a427f914609fa195c235160102d6425855501690a560b28426843f200426e4081832e591a03cc68105de46ec0e640178f66018c00b80790c6a0544040855302c2087c14a82ef0d0603d41d38266852b058437784810e7e172431a880702b60a545248d5d1aa6271c53186c90d96099c3f3858d02822abc196815911b6123436f42958dde17243d983ad0c7e18ec07a851304ce155406188a3074e034c06780db08ba21fc04c8a09009e40341ee421f8f66018c00b85c91146020413384111539067e28b8266828b250c5be40eb8c6a05841778683223203d2050c63502c2034c18480f31e05005e3d9807902a20204240855300c6201c402816101421cec0d9873f0e8a1d0c20880eb01b60ecc00b8a73149a27c41958266802f036c208815102b6280c53f801707fe067c21a837e802f036c20883f502c205440ad8295052e23f44b3877d02e2034421a821f0282051427d828d002e12c427e80710b525a442f1855d29f2335c1a38d60833f101c3f681410b0e0a32075c48102c21cfc0d98267065e0752050c151100a201c3d980630aa6020403c83f50c6a099c0cf80db01d60284058ca3d1c6e0954c4a810b262e5ecc09881088143056431a832d090202c419783f502c2056c0ee80d301420fc40ea40a18dde3cc45318a6107c60282124c4af0882004a11cc6ef1fd23cc20eec32f07922b6c0cd940502063fb42c040eb9286119c3009493062203ac46681970a4601bc11c8ce5280a591a058c32f08fa121451e8adb02b20f146ce80b10995067e133848104920d8c4108807100a1fec0b083f7033e155c4a183fb02e6086c0ee8a6f22a2101672180f483bb35041ff8e830852034c46686ed0a2d067e417882d1042056c4f689f51a8229a41ff840711a210a4215843502b21df44a183fb11fa23340b9819f0dda1e0405681dc86c70924133848107ee1014208848106c61bb42878a6f149227b4195c5570abe0cac6c4919902e6454407a455f8f6618d406982ef019e190474182e1194205ca287cd531a82236c1ff88fb2cb50d8e0b0851701a645245248d531a82236c47d8362880b05840ad86ef0a2e034c6f08a4914a629346a989f71222236c2ab8e83085223ec0b988cd19421f8a1fbc80702c2056c249849507661bbc28b80d307ee37844f2903687ef1bbc2028a5923f90ece242815912860c4219cc399076a4494069431187e2231c46284b1048d09262408339090a05644a183f708fa0a5c14a87eb04ce05841958249079e145c89286ed21d90926242815906e618d440387fb02c2056c06982ef019e5ef44f989f50a1e377c6b686ef12ce19041d989d113d21ed40b9824906220ed41374339852e1fa43f58267100e20140b08339085210ac0ac894306562334376850f0a2e034c7418f2d02e60e64191885e8a2f36240b980ad07870e9c07a433986e60fd40ad83390282087c5018a0514e627c44de85570da2130c1958411236a0d24bde834f110e034c06489fd233200a41e180f50fb61ee219cc4810a2e155c19583492f7a0d3c1cc80d301860ce408184fd029a0e4c12d98ad2501155e31a8161065a056491390c90a8f034c6c481728a2f05844f68d5311b623ec138850f0dda1bbc46683f10822091c02384fb0bda170425798451f06004a287c9f51ada27b44e386c9229210440698d89233205cc269c0ad01e90cae106821b065605ca202c0d1149a27c432187b723690fee4a1901687cf0ed406943b392860fc470984b111890d8e1f88d8507fd085e47d8d0904e10756208887a80f31ecc2a9806300f2054404081d501d2250c4668b1306421cac40e970a829320b43f483e7209a05220eac0e91606228c2e483f1036621dc43a8481100e20140b0815b0852230423380db03aa20b43f48149140a26f410b4149880a0ffc0a4891e842f1f9c417882d100e20141b141d581d21204403880502b6))))) (q (q (q (ReplayFast.packedGroup 6 0x505cbd2810b07a106066e387bb022a5eb493b816f3105029e05e87bb0a26214c04088cf02c2056c459832d1b8e62d41f8863b149229344e391fd03e2207c16382671456042c1e88159090a2442040c0bd02c21bb437f86ef021a0fc4b1688cb0ada15a202fc02701b6002c074816100be1bb437f937f0219017e00b8027017a1eec28980db0f7a08b4198800b016a03a431d8a49316a005c05e802701b602043de822d2eda1eec467805f07ea002c074815102c2228c1ec810d0e7e202c0c080a700e102d6074816105de1a0c05a80f48303233c4e386cb04ce05041038dc7055e116a053c6ef0a26056c2978535014e03d4341863b1492357452689c714c63fe44b486cb0efe26d43144081804e036c1988017017a233c005804b021a228c22e8d8f26fe054c43d98b51bd2295c040402780f2002c4678017017a009c2e48181009604340fa81f708224e1413341f78686072e45187bd0f762c6c2bc85cb1186148c035818d046e080c2124181802e02f446780270b92017c1a1807902e6002c07481611b8e099c5158337055e0ce40858ffb315a1ef49c2887b041a04341ec81810dfe09f470c4185851a13ec2e29478829358941ec80132f664be414a40eb96da39942578a2a80bf23ec1108dd904e1009e03c8173002e02f400580e9119e009c47d822104e2017c3de87bb041a15e40b088cf0302099a013c34300f2005c05e800b01d2233c0b0815102b6099c0c280270dda1bfc2df86ef0e020434208881f07e2232c46288531e920cfc0a982470a5e0182013c8cf00f2002c0a48411002e02f40a88027009600341f887bb039621ea013c8cf082202f4133818502e603a40b0815b10a628ac075810b095e399433c867f0612053435385451fce03d40ac81d1090a10ac6b080d1019207dc40f8fdd1c32271455a80270fd614544c941f7817a16c45c6414982a2005c05e800b00f2233c133818501d2058439f814903e229645038a4d14c637845cc83c301a506161a182b505820b141638801024a1ef451582370bba042c10181431ff603b41cc847d292205620a4c15b02a2058439f818502b2233c03c800b04ce05cc00b80bd01d21ef4106818103ee04340258437000e3d8c5158149157a2ac4555819d11b627c44e38493236a279436441f78f76099c2bc81f71286072a0fbd8b50366137c0a141cb84ce21e40a6850716865f9c3e583b9011e0e2ca6741b3b16a21ec76986731ff5060643a88770a7e449c19c961d01a501e600b80bd001603a4467816102a2056c6c680db00f2012c0fd810d0f7606040ac81530af2228c0d983f10b921bbc0c2c42b03ed06064678017017a0484133417984aa618a03cc8cf00f204a61338105a8820954515810b1b9101e600b800b119e01e405e8d8d01b603a4467883b04ce09c40ac8161020a172415790ce820b12149138d8901a501e61fc826680bf23ec18882208017005c05e800b00be043402580790f7a233c082820303fe099cbf080ed2f65041646781691b721eec1338a2b029a041443d854d09dd04160b48a2b02120534046928110f6194c2a682490cf101e602f810d0096002c00b80bd119e325495a87bd28c636e46e39633225a01e40bc8129020a28aa0bcc7bd28ca0804bd9807102aa108a094d417018a0416046815f010e108a062d84505ce35c203cd77f191e37fc1c0405f8016017c22b938d051605a445188cf153a099a02fc00b02a2233c00b80bd02c217240628215192a04940fd8aa501ea1814082873f02520c0c0bc8513030206140b9805f146201e202fc7ff100205f43f5805e830b005c00580c5025221dc0e54181802e02f40a8800b018a0854552812502f2144c46781fb0b920414094830310ee05840c0818502e6072e32c8268830b058464a80f50c0a233c03cc07d01a601e48b341818b1e1cfc5188a2f140e05f46a986d107fa236a0bcc7bb0179017e0ad8a0700be05f2094c0bd11964ad4123410587e60fc446582470a72197c18784bb2b420352062c5c90016005c05e80c501a60584260873f162611a4a0e80db0dda05440ad8215192a5dfc09282cb154a03d40b9914d0c0a0ed43f08a6514c6299c53089f1140e29f47d28d5321fa236c761849502510316467807d84ce0f3c79e913b018a01f2015c6232269002e00580d30396043400b80bd02a200ac024c8a3256a51843dd938d0c925d62015c02b01b609c40ac816102b6172421580490dda130439f81f6809300ac02488cb1fde1ef45f28b4e8093233c1f8804904d1017e14b805e80931a745a78f3d2276040c31380d90aba3fec1d4854080570394a0e8b4e8017072c0868017017a233c087800b01b6507401581531b1a1ef495a822d2c5a393c3dd987b0a6208fc0c080dd1455002e0ac81610396043413881790b920124005818520e9002e0e5810d02f217240a88017017a002c082815902c2075c138815b06fe0eca024c1790b92005c05e81cb021a002c082815902c2075c087827102b6284c50b89f114d201241d98c95039a47120c2c8cf04fe0a22024c8a30762188c024887a82f3054400b80bd039604340058105024a05640b08271195212142158a11141e28046a9862307fe4ad43f487bb1b8e236c29885a9066904160ac8161119e214c0a985d90b9232a450b8a693132325407a400b839604340ac8017119e) (ReplayFast.packedGroup 6 0x304427b84f506420c6c1cc83cf00e2004c06980b30b92042c97e8157038d07d600581e383c643420ccc155001607d40cc81e30f4261141db4199801607d45878321030205544a684f7033230420fac1550c6a0514005894d0302018c0cc90d11822078ca8e84f5078a078c4a68233021639947fd8e67099a1f0a0f4c44b08ea01c20aac1e900163f540aa806283d3060431a8145001625340f48233145612840f1810b219e1eb46ce8ffb1cca185426692be83d305140058063078e078cc2292648333002c308894d2e3905560cc87bd2e025b720a2c00b03020514031894d2622127c18d815524ea23320aac2470c2a55220a2c18100162534868843903c6070c6ce8ffb1b9613343de40b3801625340c08337092e02cc1ec814503ea221420f815d02aa01c4190829d0542266c00984130bea17bc2814155892e0cdc1ec8145083e07d44a6806f0c2a05541588013206a124421783970f4e199c281414587b2125c19b894d28c618540a2842702c611ec20881f70a06080421780128167060400581e90165080618d82fb10dd07dea318615092e0cdc4a68631072e139c543866b0f5907a6a3186152a92518c30a894d03d21eb40f184eb03ed07a6a31894d1cfe13944b081c321a10516a318615129a05140aac31b05ee21ba0a2c45305624c4410287ad09ce18c2059c00b0302051403180b301b6125c19b894d01a6055427b84f303d2078c1cc83cd02e6085428f842305420a9c1008071008a402c07a4215892e253427b81e303d207dc4358091066e3ac417b83970846081e00d959683ef2534c21899a82ab002c0c0814500c602cc191832103ee081c18d8497042a004c0aa8423010e1ef210ac6112866599a103c0b301b6034c1918173076a0c6c1908497066e25340388615201603d402281f70402108c28f81bf0be50806038900b01a6021c1028cbd0f820e5c07480af0a2603cc17641f7846e1ef2059c497066e25341e28451197234fc27a84f306d608d411681e306360ac4301842307b2006c05941f587b2058c253842110f213ea0f3c0e9225e190a0e7c6811e4a02ba0e5c15705e906ae1cf80d28303002c0c08553009604343ef82668303002c0c0806304ce24d441c8d9510d61ef413c82d88303002c4af8266814f1d1c445409d9bba099a040c3eb1c9d017e3c186c30801009e0b0815904e23cc2012c6c7246e0da2011c6c9243a1dfa00bc89d12520272005c017017a002c2408023004a1ef46ca88390f761f1c01385e500bd009e571886d04f21772012c023002e02f400584810096043401280270f7501861488374804f009c44e82e90f7a15e4040814d040614c42978061046d0206496889d05d221ec04081ff1da6050c3e48cf302f62394b4d4081846e05a4037806180d6148c20540279bfe0fe412a8c9f0f7621342838cf30baa053401e8396804b002c240804b021a2274092802301b6005c05e82e902c2054409580251bfe5dfc3de87bb040e08342898579125a05641ad80270b9210ac0308081192a03a405a83490dde4c32040cdff01b622743dd8579125a05642e4847f11f6144c3de820d2efe09843ff880101ea02043118b1313aa232ca118dd50d02029a0bec1d723fe4bec2c88a170d8609aa053c605085652441a4885d13e6389c51a8a110ade381c26840818a76399c93340618a163ee2013c89d0f7615e447d87bd041a5dfc6ff82e9004e03d403088cb1626399c2e5949700e26284577406182c210a4a3085390a5e03a4b1283490dde0cb49a289f4804f14d4a3081aa804b04ac00584810096043444e802301b6005c05e82e902c2009464a87bb01d202d43de85130af21bbc106863b125a294c0ac89f704ca10a421588cb03961722012c02306ae05cc095800b0902012c086889d024a036c00b80bd02a20ba40b080f5004a079c0ac8271004e172404088cb28c2117c29c87c100c2177400e80a7109a1f3c2f585e50b99029e30f850525b102061458169082d00960b9812501b60ba407480b5016e058437786050ffe20040ad815904e20c3401380250912121c0408825168e395a040c7ff1002073c44588e9087e087a012c30d0dde1f843028025235a43f441281cf2b161e12012c30d0dde2a345458a93152a29345038a6912ee3bdc8d9863b0c7e25fc72b84cf0d9e00941a2888b04860a4c4c54027861a11fc2159105164e28543f48b448047005c05e800b09020ba40a883431b1a0104095807900960494013810d10021ffc43c8877317a342ca4b815905f2008c3e083591196156c28885c50a19008e6c68173061a085c0b085130a6214bc29580e9016a58b429180f50dde05c430287e10c76293c5298d5d1f4a28d44bb8a6321fa15bc7648e57004501e66c687bd1b2a20e43dd822d152e097c3e384b32f5221b402fc5712259009e0058481002e02f4025810d113a15a2005c017017a009c06d805f1b6e002a02fc02701b60cbc134400b802e009c06d80bd2eda005c0a8800b01d2009c06d805f0b92020405e80b5119e05840ad8079009604940fd8aa5021a20043ff832d316a0fc40538a63157a3cac72b88db01ea247c0b897f2814f0fc40ad8a070bd205f203cc01702a2002c074802701b6017c2e480bd016a01e446780a70f76371cc5a98ad1f761534075818103e215540b78e67018a12bc27782f483e3)) (q (ReplayFast.packedGroup 6 0x23c31a81250ffe03d408b948909022a9408c80c70a2600d406d815501e6040c0698045023e033c057878682ab1d4409c4035806a04e208fc3bb076a05648f680da806b05cc07a810301a6011431a80af01e6144ca44832f23da4dfc0ac83bb006a4dec1c3811f06de030c3c3411f865e393c159852f0416042201ac3bb065e011408180f30a2608b411a81b330c604241f883870a5e1e1c0b681ed00e2393c01a40c781ea05cc31a812502b61efc106813901e6040c0698045015e055406d832f23da4dfc11681590b9262b408498b507764d0427e851107e2275c4ee8587019a29f470e87ed043e047c14b80c682733fec16d411981ea05cc3a88635161e04e43df9695041a08d4c5680db023219fc06980af01e601140aac3b5019e46f209cc727161e1bb409280f50fc2173c31a815b0a2614ec20d84fd02324e1406980af25da172431d8a4f14a628d44fb91f90a9628a44b180db065e08d4a384117804a002c01e81810aba024414898631da60e14a75403d804a04942a98181001604e401e855501ea151431a90cf0ab61ef43dd8173029a083428987e11ac6034c05791f9028a28e41298117019e4d0406d83c502b10516ade8144807b002c0c080250096043401e97e6828b5e9c1c84139804a002c0c0804b021a00f42a98f7d02721f3c5068efb23e253aa09cc555024a151407a83f90ab605cc3f087bb0a260fe40b987c90872206c7e9825b2d56541433180d2807b1754a44403b87b2059427d40258076018c0aa8145045662b4059803b00c605540a2806f001606040b88025007a1eec1f28e0a807b05540058181016605c404693110016060405980250076018c0aa8171028a01acbb6823104561f1c41c810d0272023404381d3011e1eec7dd803d01d205cc06d81d1041a055c1ee8503282617220abc00b030202cc012803b00c605540b881452eda08c43e3883902b2043409c808d010e023c3dd8fbb090205cc06d81d1041a06642e4854d090a341417a89ed02823504a6c403d811e36e40a6803d10f6055c0af928105ea0d742a682af0721057e277815f0a99055e25381bf087206d42a641458076018c0058181016605540b8818d032200940a2887902ae1f14c59819d8eaa19943d441578076018c40d87ca828b002c0c080b30076018c0aa8171011e04e40468087031a20e43dd8fbb004a051464f87cb1da6177471781990a9a129c17a815720ce13ba0ccc4ab084606fcac64145811e3eec3e28507029a21ec0cc84ab028a108a0ccc54d094e0bd40ab8f95037a0e5a0c8c00b030202cc01d806302aa05c430a807103be06344318617004a1eec0858755083619fc1f287aa831b05c404683f9064a21ac43686170c2a1e8c3dd841b1c1505c6c2283f926ae004c30898c110d9055601d87bd00c505160dd8396827300ec03187bd0076018c0c080250166002c0a281390466371c51587550f76042c0aa853b0836370a0aac4770e7214bc1578db72745051643a88770f76371c515810b0eaa382c33f83e508ee1ce4157835f072104e695a87bd05a62f942764095802661148f8403b801600ec07488c9030221d4089403b804a002c4a088cd085206040598373012a0b4c23682d10f7a036c05e803b02e6027c70d8285050e0f4c028403b83a23ca401d80f4812b18d4012800b128243b405988cd2e9206041bd8481085222cc0ac81450c2e185407a807128c2393c0b8818b032206542e480db090a04e40aa817303a23ca405e87bd0f76177404a415581b6214c0aa8ffd262e0fe20aac0f50c6a056c1cc81988273036c1bd848102b2121430a807102e2185c07a86351166214c0ad815502720e4c1cc818d03330f4c06980af019e4a7c6b089ed13ea16fc6a08d6d07fe190415d8521103d0636029817b0d4604da09cc0db013e09541c185dd02721ef40698011017905561cb839104ba09540bd801300a604dc3c781c6828b002c4a08873001602cc4a08025119a5d240c081450632004c12a931102161eb471b81df31660cdc2384145801602cc4a097ac804b02cc0c0800b004a18440aa89410e4611ac58787270e5220ec0a283cb10de02f407a831f05a20b3c0b980e901224c442fb855d2b961464c568131059a19fc06992e5070e00441b880da82ab002c0128611016606040318145812220ec1fc886d15c60c92012c00b004a1d545158180804b05140c0800b004a018c23587270a1a2c3c4a080bd04660b8c2a180a7029a06340aa8013308a0c54435418d90ea62b4463825b05a656420aac10b046603d407486ed2d56382c33f81cf01a61e642a2863b149e28d40aa8173063e21ca0aac7db23f1029e00e855b315a1442012c1450302002c0128b0f04661eecbbf8e651ccd00960c08a2b0302042c0ce8145001602cc0aa81e9021a1bb40ac815102b606640b881df031a20dc0e389b508fa0abc14885c90902074c2188de312d62ac45598aab149a2a046a98d4103ce236c2008025014d06660aa81e92e0214920aac06f00d639d4515810b1c1619fc3cd87990d3e156c4398e67059e1f0a0a2c18100161c8c39287211cea044e34b8e0b145502ce0c0800b016603a408987250e421c8c73a86971c164342089c00b03c602cc07481450016253434b87aa81670514005894d030205540cc88cd021a07d43d687ab02261854308868101b6) (q (ReplayFast.packedGroup 6 0x4ad41f884c107e6232c20582d3005a062c10284f9106213ec3348b650f99027e0a597308057000401583a300b6056404f800f075e02fa04fc02b00b6027c089c01f0049027e02d802b113a04940fb809e817f05cc012884307f1027e032805b02c2000401583a302b205a42e4809f142210ac44e812b08fe4c9483a802510860d0405f8a9b13d902fe06981730696030c01b81f4813f000401583a300b605640b485c9017a227471390c902e602fc04f802510862dd42168112817f2804000802b0746016c0ac81690b9210ac095847f07fe0a3c44e80bf004907de311817483eb511c79f8b4e83471474b79417580c2153c148814d11f2156c15b867e82d300ac0ba8169091e00d20bac02b006a41f44218b432c49048e19b80608057049c311817500560194000805b02b2036c05e85c902c21214091873f03ea2afc56289f112ee4324654817301a6068c13341f591b62084721412380561a640ba84c1024609a49c8814d083a07da0bac02b00ca00d4870934f02a500ae311812703ea00ac02d80bd000201940b082670b92036c0ac8175157e2b144f88977219232a42a34175800201940ac85c902c2099c39f848501b6236c41080250b92227c0ba8173233e044c79e80d282eb227c12a821682271cbc43d402b83ea0004032863511660fc426081130e7600ac0e6805b01a6056c0ac80db017a17240b083b103ae10ac6548a13142e27c45348ec3069208740ba421782625682015c4c107e22d3c0159259061d07d601a921f04cd05d63bf85b703e9044e0ba84fb0a061a748f5925930ad043e20a8047013b043c0b182b880cb1c8c6ed809d00ca0366311811280cb027403287230d2e188c32b8ca30a0e053470582cd00262da406c82571fa6567a032cb69013a1a5c3118e0b275600043918657018609fc0328217159e19da032c001013a2da434b86231c164eac13f87230cae030c03287a9042f1cec02d81590902049406d80d30b920ec42158485069627b47138d53142237bc46d407587a601d20bac3f324b6140a040d06f0a1100b61f98195031605d432f4001805a085c734802d060e00b4000821711f61a5c0408d6e82470fcc091865a82eb011c8b184fa82470fc41f9830f0616195a016c05b005901962e383e8805b00b4012889f1695017e0ba8070805b0094505802d1256099a016c21f004a282c0918153005a424c589872b073a017c18b907c80bf33ec34e92590a7a141c3fa90c2805b087c0128a0b02a6058444f815900ca017c3768b13073a230c113802d1ec9089e09580d3024a29ec2e4847f03ae227c07a989914da25dca3a84d502e60c0411782d5053e488411398bd111e2bec2ad8fbc844f423c770836e80bf087c0128a0b02a6227c0ac806526fe017c3118699212208ea02fc2e90b9204ac23f816101a6075c09280f5039a181491d842909a24bec5088a17140229a402f421f9aee099a091d41d004a227c91d8389096e11747278365024605d2032c05b00c9085e0448d7704d901960ac8065042e087c0b983bb01a649bc07289cf0d660b4c7278b1329e5087e1cc8065042e089c589832f0c46087c073833d00e1087e1b5865f0a66393a10bc065065e085c31189d4842f01941978623042e0fc443d421780ca056410b80e501a601441dd8173044e2c4cafc821e844f11b4b42421f843e48ec012421f82b2019410b80e501a60eec0b9839906ca38dc0b9832f0216087c04f838e843f0e34a8b84bc842f188c1978399296a0dac169845d1c9e11bc5898b4f0cb6197c069852d077605cc59f8dfd0212191c0b5928080cb019489f821585f20eac0ac420b8f765dfc29c8b13249908160388b130cb6065446542018ff605420fbc529260507d6386888714b907b6221850283cf180c22884230a3e0f620b2c033082a1fda087c10f217a059203bc0770069003e1ad800f00b6099c00f80b2821f00cc20e87ee801f0d5c0078037021d078e152952f2c66131caf8410f84ce043c05b835a821f016c012835b00b6043408781f3077a099a0dfc8a905565432087c35b04ce043c24e805b06ae05b40129221111d043e133805b021a04941ad81bf017a077c40a810e83bf043406d85c9086e0ba41078d4f077a0582087c05b22120d5c0b6800f021e05840d7cdff01e5043e02d82e901ea003c087835b0986073c0d78376839f188c59041af8de218145558d41156227c452680db0b92001c531843702b61a0c8da93e303921e140d7844c837f016c08681bb901a04920dac6a3031903ce3519311315a03cc1e041ab9056120a0abc84502ad06460c887ee833300cc3f78f7103231054038418da62245ca007c00f268606ac06d4181883a011a0b6c84f2385055e22187ee82ab01c40ae84fa8233110c248850281c752fc07184ec822f114c22a94be81e71a8c7af40c7882a140a048c15d008d00f62148e18806b016c012c00b030200942a9804b021a00d4074803d1bba1c8c46583d50c460244ad08e2f1e92458464c403d90ea228c2e48ddd09021c8c09283d50d2e2da470580130cae189c061825d0a7226a40ac803d01b610ac0488173075e45e490c409187f23df4867403d81be61e4965829b297d00d60c0803d0aba327c0058181007a157401a860d0d3e37340818cd2806b05cc0a8800b030200942a9804b021a00f42ae87510122) (ReplayFast.packedGroup 6 0x58437780bd02b2357471381791bc20eb48d9863b01a603d4014807502e6432409185c8805302f40338e2702560124014802510861fc41478d4503f901fe00c807f0069012610e843d04c9008e048800100b603a400c804900460bbc0b0810315b6066c34185d52442047407a404980b6024400080e9003200d402481610d0603d41778843006e03ba048c019113a024419780608123024400c889d005a00d2048c0190686010402d8019000203a4011816104e2056444e80351086024405340ef83462232053c1670f9221ec28e945a8123210c1308e4300db007c09282e90dde02f407a82e105e608f2024c92b232900b64218d8d0c1d008e734801980020064136802d014e0124133802300b60564074806d017a1ef4c268b1b0ae501b606d848102c21cfc3778f19033e034a011c02d014e0064000805b02c203a40118683024d008e133832f005a029c011939110364af2011c04900b6008c1334049814e00b4024826700da10449c8406d8122227c0a6841d2dc10126053802d0002016c0ac80e9017a099c02480db01de02442e4842b00da049e9a780f481df0744c26817280db61347948172809300b40538267113e20c471787ef098a227cb16806d0091024644f809d012212c420a810f2106104a048ce2d066e227ca30964d0842109420984ab054a004c038844309b20242053c01900b6002a011c01902c2120439f826d00020cbc01180d31b1250140ee825b3189008e0b080e90dde05640eb8239004e111401180c314c6144c1718587140e029c2aa86cb1da60504c568182815703bc33b4089913e12c4063402d803200d40a99291005a02ac55e8a07157e27c4526805b0112036c05e800101d200640b08159006a049c09e86ef075a378436480f501a6161c01b81731102432409585c9034a0af209ec0ab157e27c402d8089017a00040748019006a054c0bd80db02b2049c2e484850aae099a055c05b0112036c01a80ab017a04940ac801902a6049c1368001005a236c742847d05121724074816102f61bbc78c80d31b12040c0b98ffb015a0af407a402d811200d402d80bd003205640a9812704da0004016801900b60584093873f02b200d40a9848502f61722016c1610e7e1044074826902f6036c2e4922701a636248cc802d01e90226055805b017a0004074801902c200d40a9812721ae04f4376873f02fa2afc5618a4d14d20eb401380f501a6022401b81dd04d105f600c805b02c2049c0a98035027a1cfc09281591d0a02242e440ab80b602f40be80ab01b605fe0ac800f03a20ec42a340ab8032049c0a9803500b6036c0ac826d0156016c09281271052208446a805b02b200641368127110204ac00080e902c205fc3778f1901a636240b984d30303155477d82bc82ff000402d80e9024a00640b0815902b600d40a9826d02f610442e492270aae034c4f89199131a03d2055c0db024a20a40b0873f11b205ec2e4842b015637ba0bec03500b6049c410889f110204ac71794af315905ee28084b128c234a209ed0d70962393c6944019803204f401a41798df25cba09ec89f10621fc44a090d7093634a2099c163094e13ea00cc019006a099c08fc11f0266211c9884133823e11cc553411f8aaa3bec8f898ad262232da078c5e70f9d02060bd81448093227cb8b804880cb05641d8826303a2034c03a81728073104465b401d8aaa60749888038803300d400c800127060004b78889f0fee54bc8418b0f316a103c91d401980b612040ac8035003211f414484850b920cdc8278b0f07ae019200cc05b017a000407482e101ea056401a80f10b92006406d842b005a0074057825104cd00b62e480db085628740b9401d81b6099c12880d3019e0ec4528401981e200d444f8001005a047c34080af003a393c237846d0e4e02040998019108e12e409e81dc81031d4442285970c1617da00ec02d113e231c4658b0f0e4e1e2c0bc887b315a007416f82a3010105e643c844e823f016c00080e905c20bcc09280f502b200d444f830704ce38bcc56825b280a034c0bc84291c9e11bc3939647167e05cc769830d023e01142a294dd099d05e6c5688cb161e1ca41148e90803304cc4239311002606340f08101315a00640e341338fe22954c278b65317a1f3c43d89b103c20672078c03500b602241338065913e000419b816900ca024c85e802f262262b4210813328c211840788a55030505a625482af108a15740f78b608113227c198845d011229ec24c98ad055a55620a5c87903020532016c89f08d600b420a962c8113227c22e848a80cb211c42281450026358c0bd810b1d71012644f819080770fe486782fd02f100aec5a90cf04b600ac7fd402d88f611ac208850280570e3c081817a802f104c01d4001800200d400b801f1bba022200bc03500020c1c0bf826c800300ac64a805b00ca00b400b812502b2000401a80bf05d2172444e80db10861fc4311817510f6082409583410092508c34e8b4f00aa0a7c58940bf837e210c66f90bd1e29012623f842b02c203d430280d3039a05f2016c02b192a016c240806502c2000401580351692054c02485c9005a1cfc44f848101b6056441887bd068e1fbc10691dd017d00b60248065005600d45a4802d02a502fe242842b069252444f683011aa616ec4364049809200aa016c7bb0f7a)))) (q (q (ReplayFast.packedGroup 6 0xfe000803e8043000401040098002002209ec00104ed0036000800c82730004125413380020912093c0010441048e000820e823b00040fc411b8002074a08ac00102ed043e000811a821b000408a40f780020432077c00101ed0356311803301aa0274b19844101dd041e000810d01b617240ad80cb01f7206417240cb886e1c140658eaa81ab22b406a809d28c657c421082a52c4a01c420e84db008d03561ec80d481df110c14640d589c2043a068c001003e0ef413b40a7808a029a048c6970121030622383f30f52061c27d82f500665f8c7dd8656816f0f6409940ad850200cc050c8310fe22d6443582eb064902467af883122be5f147d68d712622488c33c407f850201ee72c8831276643fc3e3401d8d56185cc45810700fe007202bc94d00ae185c03d40898c2e03ba03fcd312446611203bc6170b11015e35582752aae013cc2280a3201e0c6c00940038002000c02b4011837602f2001c00100b600440018159014a0092001c05b0226004402d80e900ea0b8c05e82670002058407a8683021a1bfc06d800302e6086c3ed8a7480eb016c9a780248007000c028825506ce1284264406588921c240688eaa8023016c089805b01d2036c05e8011009a0194133406d84822d82032c0010d4604346c4810302e6014c0318f230dee074c33e815880c711ec208867880730f4c01c404da81e4464c22852680731c0c02640118022008e00f80348023016c07480d3090200d406a934f01ea036c05e984d002205ca00cc47b0071002e000806280070c8c73d40018002016c001809104ce0cbc300800b045a62b49c880248017000c0488267065e016c005862301820092005c003000201dc0488267078a022400c89450046002a00cc077000602441338089000218042338035113e01d2005c0770006024402d800108ce099c1e2808906a602f4074832f05e2383407a8555128a4ddc005869f06da21d43c686768007006400140498dde4cb200cc0b70001000e02d807700ca016c001806d0001000e02d80010032034c00180b700f9000e00080b700b602f403b81250142099c02d801901a6040c04480011e46452c02982bd000640149fa401980b6012407480bd00fe01dc00c806480ff016c03b8125000224b43fd81b0803301dc0008aff0032099a024c05b01b602240b980bd0436009403f805b01b602240b983b500ee0584b0e82e9009102ae3ed881d01e9029e4f4927081430124100407780ee0002048cd0b0001022602d8001016e099c278802480db49e40124065804a01260fd805b02c2000444f80fb00ca1ecc13380a1011201241e7806d057d0126032826703f6016c07d8161011203a444f848101a60244208833f0ab6107402495710a560924055409180b6036c092873f0dde029c6f080f51aba298c8a6408980b61204050889f024a0004311840d012202247a4939101a608dcb75873f029a01ac234858727ee48ec1d086ed01ea0d8c8a6406581f6016c06d8267023a016c0748173017a086c1a9889f02c2000403283cf02064edc03680f505c2014c34180ad22a21bb43778a77082235b429f8641224e030c490814a80db0af4036818080cb016c074821b0fca07ec2408161024a056c06982ef019e0ed43bc961d1e5a4554407881100ca27cc4f689f513ee1c044b386cf0b92336c7d28d531ada29a45148a3b0f72146c2a4859302461d143a1876d23c224e2091c12311b6247c2fe85e08247216477e81aa823b099c07d889f03f6016c06d80010c461034027887b2b42156c091811d0f9614fc39d838b0271048e2ad8699067a0efc30e908a823b05cc06983b5017a086c1a98161024a03d40e68605008a1f2c120827313ae27745388e2714d21ee41a683290ef503ee00084f104cd03be355858480ff08640004075878a0cbc03a807e8183227c8eb408989820004044923b048e14e420a98b6814f227c92e87bb0f7a211429a852b163614243fb40a1913e000422b8497204e62fa04bcc110289024600087c1193214e40a6824727220e7491d4089913e082c000407580ea30446b5407f878a0cbc03a8c11035256f407d4075941241ba036c0c130cd019e3e2813880cb000422b8497155e0cdc813904f1daa0aac04b889f02c60574209801300e21fbc2fa808880c3104412481ed09f6058c0094049882210742ad8510806f5994014c87b0ab60622011c1eb06d90066391800100320cf44d4401980020f5460886970c46382c009825d072a132c3918b69128a06dc95690ed072d00561ea86970c4625c457b400ba3da000601a800b003200044218ac71c865bc2005c0190046000403f805b01d20584005868301ea39140b080e905de0e8c092868301ea02f40ac8065006e15540b9835304360c3400a89d704de09045ba8024802b086c793400b8032000402d80e900fe0584138815900460e8c005800f03a20ec407f80d3063a01d403680248017006403f805b0002008c1d1889d002a006402d801f00fe002a00ac0e9005226ac4eb8a111462298c00a802782ea21e40304015824a0ba40b080e90dde09c40ac8049002a0b0c1a981ad006e329406980a10e76009a024c0d1087e358200ac12b02c2049417480e90dde395c4bf80bd004a210c407815b0bae075c069801501ea223401b8241083205ca00ac52107de181400a402985d2) (ReplayFast.packedGroup 6 0x3c0ac80db01ee001caec40218006003c467811500b6056406d80f704aa36241fc8c9f219e00ec0108ca101a6619c23e84390b9201440de8007142236fc9c781610602071414386810d2e199411880d5006607a427d4017801e0cdc456802a802b0cdc007805b02b2036c07b8003027a36ac00b8fab01d2005437f8160803712b401f8843003500861fc8c9f1fee433a00dc8a5001e000cbeb80208033016c03f401581d203dc007815901b6000c09e8fab1d1e012c37683d908f6104400a841d0a05005e06d80f70006001c04685c8802b22b423d805d00c2005c7b8822b2151003e00d8015001e016c00880f30242006200dc01b00b6120400881610006047400a800f024a036c07b84c3024205cc02683b5074e4edc03e80f50b9203a430286830fc2001c45a86ff14c62a2c558922d0f0a478452687450e863bdc48e401b802a003c02d80eb004e013443b8ea102e500660268172802b016c07b8003002a00641de804a8033000c02d80f700960054174805b01ee05843788003023a049442188a5003203a400d856b0e76051c5318f2b0809006e02d80f70006047406d801901d2019400a884305d20584378812502b6130c2e4814b000e10dc03482111562298c63680c9149a101437886050d063cac9f187850c761d0422681d90a2a084c1aa4019802a02fc02d8161000604940538c9501ea181400a88a505d203dc378811d01b61724003821113f2298c061802702560d0400c80d3039a45343c2873b0222223c23e829900da0df200cc8a51eca188c64a82e90d3a511c5a780550a7205b425293bd02820fb402981e52eed005602d80db01ee000c09c803d04ce004400a804b092e0cdc090806f023e006cc33810b0eaa00da00ac05b007a099c00880f301a604840b9876b000604e409280db02b603dc26185c9000e26ac00a80e900ca033c10886f70e0e205400c877d01ea02bc4df80451b0e12d200ac03d04ce0044079800300b603dc02583d50c461a5c705801304ba30440019867060a47c40a68397021219d417f8015062613b2033c08701ed00de03380ec803703dc00d80e90dee03cc06980af217a033c31f8a4d005e2ac49e38030803722b475786970c46006c01b401180b603dc0018010810f203405e407f8006048a037c47b00ba01bca97841d088658cc05b405d915a104423d81e9010e055201ec0030272016c09280db01ee058401e810f04ce048402e85c9276e034c065807f01d1032e00180e280bb099c090816101ee001c21b8a6300ba03a437f8c6d0422034c06183cf02060e9c07a80530c0a1a0c825813480bb03dc0038a3104ce04840b987b302c2056c31a807d192a034c0e680f5019618143f08045102a204c02e403180620aac21d407f98da10a403f88ad0095038e07b808d9d5e012a00dc6a303d632541ea862301c6045c0299633031a01ac14e808d0846147c00d9597153d03ce09083a7027503ae2519129004d031e4258e430aaa1a9c73b884d244213a205bc3d908a6078c8138016815702dc0558012810f1044063404dac420f9c06d4003809a000c02d834710620092001c05b0226016c0018025009a003c08281328007016c026800f020a03fc06d83b501a601f4001404d80460464093805b04ce03dc06d84811456042c094811b02b209f4075808701d2013437b8ea501a503ae0ad80f70f66214c075806302ba1724340869701a6001c24280e9019e28440328a51004a16f49b887e513f5035606d80d325fa03a205dc4ab12b501363aa808d009a1a8c0f0810101e637fc3de805303fe04dc3e493f5032e041c3d540879b8e4ad464a86230d2e3d7c05d808d0eaa382c0da867900a2053c0e09223037204cc3de8087040608ac43d941509da01c40a2819501a902ee6e3984500263f4cbd98b91026602ecc5a814501fa4be4bd48b910f925f543de886d046e0b4c3cf80d481fb371cbd980bb316a004cbd49845081203f205dcdc72f66611434b8f5f0c46508c05d84ed25e619e43c48ae281d70f6423d84111b8e057c075814902c602dc0c28475106206620a4c2830291057e0af8dc7082211ec00c83d91722004c0b180b7051a07a4a74978482bf10441ec84470d2e5d6432b415d88221a8cc428ecf00c5049e08c812700b603dc06d816102be1bc4094827d05b904a608c805b025205720afc2671456042c02d8411095e19fc2ad814d082221ec019802482bb02cc099d20b0ae504c605280248233016c08c805b014e000c13386230d2e0f54705801304ba4af40054119803e002a083c8630f51035621191eb25e5031624b8f44815700cc08c40a780b602f407b81bb00b6044c01ec05b026600f4086805b01b6099c053984d0049029e0ac8161017a03dc0b98ca70159024e012934f00e722b44188072807b016c07b80bd007a06ea03fc497066e4edc442841f20360b2427b403d80b6000c01e80bd01ee00949a780ab00fe05ca01ec05b004a016c001812701b6029c06a816101ee1bc4418934f017a01fc85e8093005e05cc10d803d006322b4442824d0f9e2d840988d712c6600c2053d34f00b603dc06d85c9000e275c07a8003017a214c261812702c2206403f8173043601f40698107014d01fe191807e8003000406241538002057a0a5c00103bd0516000854c828300042a840a580020292045c0010115)) (q (ReplayFast.packedGroup 6 0x25406d802701be00fc01c80711b8e2db400d805d225a0374000400380b6044c13380d904ce016c0028003021a024a001c10500f6000c1ec400580b61204134805b0096003c00880050049003e007804b0056253401186230d2e0074028814501ca00a404140518056015200ec69708f6111c03192f3034e1eaa007c0530096008c00e86971ebe0144060800e8097016c00685c90902008c069804b02e6017c0ac810d090a0eec04580ac80bf099c0258053810e0184311808f107615740098efb014649040618053028a0f7c2d0852d0fe6282404b40538882017c271865105e9012e006805b02c2172401180d300a60564034812b074a012c005402380b6044c02d802500fa008c41880848047016c0398023021a01f400588ad014101f6133802301de01ce02d807301020092039c05b0046035c086807d00e6002a03ec02300b6120403482688047008c03e405380b6014c0124085810a3dc4a0a40859442027a040c081018e033c357809f295a21dc060865d1dda038203dc0a700de125c4428089018901de04280b080d700e401f8079145612ac08580bb0eaa02340d983971cca62b40a98aeb00f60b5a023c03f106209ec3dd816f0f8d010e3118697016e01aa018c04700ee22b403c809d0086011a001c07900de024404380c9092e258405d8a090846000c103400f8c461a5c7af80b70106003c1278fad1ce6088c1439311282a219443387a6805f01bc01790bd00610196043806480a703b402940c580de031450480c88113406c044400383ce000a077c1dd0005020e041800281db03e400140a98152000a075ca570005039e778800281cb424400140e395ae000a070cb3d0005037e0d0800281b70ccc00140d781c2000a06acb4b0005034619d8002819f1b4c00140cb9bd2000a064cdbd0005031e36b80028187037c00140c1b17a000a05fcadb000502dec3c8002816361ec00140af85e2000a055d6530005029e1ed80028147527c001409fab36000a04cd55b0005025e9238002812b118c00140919972000a046cdb70005022669e8002810f0f14001408581ce000a040c0e5000501fe197800280f70d8400140798662000a03bc459000501be228800280db0f24001404783d2000c1ec8331008d00de01b8280808f02740368413008e02ac20a8aac80db000c04e82ad2c9a0594968404f80060cbc027406b8c461a5ca5f404fa24a066ca0298951fda096cc5681031b86013a034c0b100050196030808f14550186001832f012d017e2088441202501061f98016800f001c00180411b1a01e449a82d88043000c6db87bb29d200e40f487bd0f76104c0098171094e008417a80710a5e054a02cc10d160100b600188a50059009e01f89371b2a009c02c405d800600fcc56982d03e1016650d825e8013000c311869721264bcc0048656800b000c31188310d2e0f5470580950ab6020c15485590009015e09c80d103e50156001805500ae1c842314057800620c44a6869700aa505419092ab27aa1e24041855b1f0d0156029862310621a5c32b92590fe6147495e40538c460c8c048807a809f000c56d940504b6021406b9504809b000c418803308221f1c5a18b911f5a35c4c5e8249244613bc33c81c7250213ec097879d031d012e0018411106200cc8488b4300b100fe6c68002807b001c020403b80060f1419780970066055a01cd76d000500de30b88311cb2457c03b97a90d1900860f484a7039500460018039065e1aac0108037009e0224051803b028a0044324887a8023000c355832f0c2e004412d97b33166064c3d484391ff500ee3558617088e030400884a72f6500e604c8002806f000c30b86ab31160cbc95e825b0022037ca0a96b11cb100860018c95065e00e4010402babea015a013c003065e20e41e28cab154652a40e18b1730e9008607283c902862cda00dc0031b8e07c200cc411002f00cc009401580060f14197806b08ca4f84ac38326802738bc001401180061aac11d400f800608bc112941500bd001e1a1800380b6036c007817f002e016c00980e901b6000c007813d003204ac07b8159002a120417486f73006033c06980c304fa4ea455b8977000e00440928753018e1a8c1bc81af02e604b4029830d2a4204fa009c05b002a1204003801302c222a431186970ea654b42ad86768027016c0088c9501ea005424080071152006409582e900060494007815901b603dc09e86f10c0a3eacc018ab5018629a4b3180d30c461a74a2385312a59001e008805b003204ac00a848105d2000c092800f02b2036c07b813d0b92001c23f8a11220a05cc0b6801301d21bdcc0180cf01a606bc00b401380b61724007815901b603dc0038a110006049409e8019025611fc8828173002e004464a805b002a12040b68019001e365c34b83d5039e3d7c009814f00a206e4911401980b60054240801b00b6005424082e90006049407b800f04fa056406d815b027a17240038a11003203a49d486f700ca2ac4555821113e23504067809f01a613fc0b9830d0866135c00b876b03b6159c4df401980b6004400a8481002e003c013854f05220f5443b913b219e020200bc05b002a120407b800f000603bc8df804a802b09a4001805b024a03dc007815901b60044010817300320c3401585c9002a28449c7847d002d00ae001805b024a) (q (ReplayFast.packedGroup 4 0x157494a40118002016c0068003090217240b0810f002203d400981590862005407480190e7e072200ac05b0902016c006816100821bc4003800f02e6034406983bb2aa5004e000805b001a000c07a8161000e005401d86f10e7e004c07480b5009207245328429149a338406f40138162001a008c001001a016c001810f02c212040038c95003203a439f801102b202e45558e431aa6208474240118002001c00a900b01c5003e001800d00b6203401f80bc8017000402d800302b204f448c40078006016c033400387c20006001800704ce00040018075011a62b4007800b008e01ac00981450041003e02d800f0017016c001803f007202cc2b98831257a00bc5b2400380b6000c005801f04cd000e006805b00ca0564000800b007a61340528173006e03d4171800500b600341cd80bd0fb6000400580a50ed6205c07480030dee214c06980af0776011431d80cd149e03ec51a8ae6800b016c03680bf02d2013a001c05b002e000c0128411006600142ad80c110f5000e02d8003002e004401282e9006212e4026401780b6104400b80248023016c001800f82b200040984005806620c4078400385d2099c006805b017a200c01d81508003000c01c80430006001c000800300724ad464a803f00b1000600180390086000c64a8077256a) (ReplayFast.packedGroup 3 0x35000e0024000800300b600340078173001605641868005115a01e4003805703aa62d47b280ab055a03a412d8259097e0a2410a98cc8017001403788ad00f2001cc5a887b1eca032c075809a800b001c0028009807a00b2002c2670006003402d84810b92003c0b980110026056424284310032002407480b9156e25dc005800501a50026006800300b6000400885c9023e004c08a848102b212142188019001e05cc07a87e100fe001c05480d3008a0eec0058a1306a23c4c120804301aa002434b8623036e039c32a83051c1605ac04c8182802700440438061108a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  intro h54 h59 h107 h113 h115 h116 h122
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u54 Z2757 54),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),Z3591,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4074,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2023⟩,⟨⟨(R u71 Z301 71),(R u59 (R u57 Z3012 57) 59),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z988,Z3806,Z988,Z988⟩,⟨Z1536,Z4163,Z1536,Z1536⟩,Z2223⟩,⟨⟨(R u107 Z507 107),Z3267,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1163,Z3925,Z1163,Z1163⟩,(R u1 Z1647 1),Z2342⟩,⟨⟨(R u6 Z650 6),Z3372,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1351,Z4000,Z1351,Z1351⟩,(R Z1849 u116 116),Z2459⟩⟩,⟨⟨⟨Z35,Z2806,Z35,Z35⟩,⟨Z870,Z3629,Z870,Z870⟩,⟨Z1477,Z4093,Z1477,Z1477⟩,Z2063⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3137 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z3862,Z1035,Z1035⟩,Z1566,(R u107 Z2255 107)⟩,⟨⟨Z552,Z3283,Z552,Z552⟩,⟨Z1204,Z3945,Z1204,Z1204⟩,Z1707,Z2366⟩,⟨⟨(R u7 Z691 7),Z3422,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1379,Z4018,Z1379,Z1379⟩,Z1890,Z2476⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2841,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3683,Z898,Z898⟩,⟨Z1494,Z4112,Z1494,Z1494⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨Z417,Z3194,Z417,Z417⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3884,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1586,Z2276⟩,⟨⟨Z580,Z3304,Z580,Z580⟩,⟨Z1263,Z3963,Z1263,Z1263⟩,Z1744,Z2386⟩,⟨⟨(R u71 Z729 71),Z3472,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1395,Z4036,Z1395,Z1395⟩,(R u70 Z1935 70),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2884,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3758,Z951,Z951⟩,⟨Z1517,Z4140,Z1517,Z1517⟩,(R Z2169 u122 122)⟩,⟨⟨Z459,Z3241,Z459,Z459⟩,⟨(R u7 Z1122 7),Z3907,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1622,Z2323⟩,⟨⟨Z619,Z3320,Z619,Z619⟩,⟨Z1307,Z3982,Z1307,Z1307⟩,Z1811,Z2422⟩,⟨⟨Z772,Z3517,Z772,Z772⟩,⟨Z1416,Z4055,Z1416,Z1416⟩,Z1979,Z2666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u54 Z2761 54),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z835 65),Z3602,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1456,Z4078,Z1456,Z1456⟩,Z2035⟩,⟨⟨(R u71 Z309 71),(R u59 Z3059 59),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1001 u116 116),Z3826,(R Z1001 u116 116),(R Z1001 u116 116)⟩,⟨Z1540,Z4167,Z1540,Z1540⟩,Z2237⟩,⟨⟨(R u107 Z516 107),Z3271,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1174,Z3931,Z1174,Z1174⟩,(R u65 Z1673 65),Z2348⟩,⟨⟨(R u70 Z664 70),Z3378,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1360,Z4006,Z1360,Z1360⟩,Z1855,Z2463⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2814,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3644,Z876,Z876⟩,⟨Z1481,Z4098,Z1481,Z1481⟩,(R u121 Z2100 121)⟩,⟨⟨(R u1 Z370 1),(R u121 Z3144 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z3868,Z1043,Z1043⟩,Z1571,(R u107 Z2259 107)⟩,⟨⟨Z561,Z3292,Z561,Z561⟩,⟨Z1213,Z3949,Z1213,Z1213⟩,Z1721,Z2371⟩,⟨⟨(R u7 Z701 7),Z3430,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1383,Z4023,Z1383,Z1383⟩,(R Z1901 u69 69),Z2483⟩⟩,⟨⟨⟨Z163,Z2846,Z163,Z163⟩,⟨(R Z924 u51 51),Z3707,(R Z924 u51 51),(R Z924 u51 51)⟩,⟨Z1500,Z4118,Z1500,Z1500⟩,Z2148⟩,⟨⟨Z431,(R Z3207 u122 122),Z431,Z431⟩,⟨(R u70 Z1086 70),Z3895,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1603,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z590,Z3308,Z590,Z590⟩,⟨(R (R Z1291 u25 25) u58 58),Z3970,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R (R Z1770 u43 43) u51 51),(R u107 Z2409 107)⟩,⟨⟨Z739,Z3488,Z739,Z739⟩,⟨Z1404,Z4041,Z1404,Z1404⟩,(R u70 Z1946 70),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z2906 u116 116) u118 118),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z964,Z3762,Z964,Z964⟩,⟨Z1522,Z4145,Z1522,Z1522⟩,(R u107 Z2201 107)⟩,⟨⟨Z468,Z3251,Z468,Z468⟩,⟨(R u7 Z1129 7),Z3911,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1626,Z2327⟩,⟨⟨(R Z628 u69 69),Z3324,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1317 u122 122),Z3986,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1822,Z2432⟩,⟨⟨Z781,Z3546,Z781,Z781⟩,⟨Z1421,Z4060,Z1421,Z1421⟩,(R u71 Z1994 71),(R u54 Z2704 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u54 Z2766 54),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3615,Z849,Z849⟩,⟨Z1460,Z4083,Z1460,Z1460⟩,Z2045⟩,⟨⟨(R u71 Z313 71),Z3097,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z3830,Z1013,Z1013⟩,Z1547,Z2241⟩,⟨⟨Z528,Z3275,Z528,Z528⟩,⟨Z1187,Z3935,Z1187,Z1187⟩,(R Z1687 u113 113),Z2357⟩,⟨⟨(R u70 Z673 70),Z3385,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1371 u123 123),Z4010,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R Z1875 u5 5),Z2467⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u115 Z2833 115),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3653,Z884,Z884⟩,⟨Z1485,Z4102,Z1485,Z1485⟩,(R u121 Z2107 121)⟩,⟨⟨(R u65 Z396 65),Z3155,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z3876,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1576,Z2263⟩,⟨⟨Z567,Z3296,Z567,Z567⟩,⟨(R u121 Z1249 121),Z3953,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1727,Z2377⟩,⟨⟨Z709,Z3437,Z709,Z709⟩,⟨Z1387,Z4028,Z1387,Z1387⟩,Z1905,Z2487⟩⟩,⟨⟨⟨Z189,Z2856,Z189,Z189⟩,⟨Z929,Z3713,Z929,Z929⟩,⟨Z1508,Z4122,Z1508,Z1508⟩,Z2156⟩,⟨⟨Z440,(R u59 Z3216 59),Z440,Z440⟩,⟨(R u70 Z1097 70),Z3899,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1610,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R Z602 u5 5),Z3312,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1295 u58 58),Z3974,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u107 Z1777 107),(R u107 Z2413 107)⟩,⟨⟨Z751,Z3500,Z751,Z751⟩,⟨Z1408,Z4046,Z1408,Z1408⟩,(R u7 Z1962 7),Z2658⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2910 u116 116),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z974,Z3776,Z974,Z974⟩,⟨Z1528,Z4150,Z1528,Z1528⟩,(R u107 Z2209 107)⟩,⟨⟨Z473,(R Z3258 u123 123),Z473,Z473⟩,⟨(R u71 Z1146 71),Z3915,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1634,Z2332⟩,⟨⟨Z633,Z3333,Z633,Z633⟩,⟨(R Z1321 u122 122),Z3990,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1826,Z2443⟩,⟨⟨Z789,Z3566,Z789,Z789⟩,⟨Z1426,Z4064,Z1426,Z1426⟩,(R u71 Z2002 71),(R (R Z2748 u113 113) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u54 Z2771 54),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3619,Z858,Z858⟩,⟨Z1470,Z4088,Z1470,Z1470⟩,Z2059⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z3858,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1562,(R u107 Z2251 107)⟩,⟨⟨Z540,Z3279,Z540,Z540⟩,⟨Z1196,Z3940,Z1196,Z1196⟩,Z1698,Z2361⟩,⟨⟨(R u70 Z679 70),Z3403,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1375,Z4014,Z1375,Z1375⟩,Z1883,Z2472⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u115 Z2837 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3660,Z894,Z894⟩,⟨Z1490,Z4108,Z1490,Z1490⟩,Z2135⟩,⟨⟨(R u65 Z405 65),(R u54 Z3178 54),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z3880,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1582,Z2267⟩,⟨⟨Z576,Z3300,Z576,Z576⟩,⟨(R u121 Z1257 121),Z3957,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1736,Z2381⟩,⟨⟨(R u71 Z721 71),Z3445,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1391,Z4032,Z1391,Z1391⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2565 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u54 Z2862 54),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u115 Z937 115),Z3737,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1512,Z4136,Z1512,Z1512⟩,Z2165⟩,⟨⟨Z451,Z3231,Z451,Z451⟩,⟨(R u7 Z1113 7),Z3903,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1614,Z2307⟩,⟨⟨Z612,Z3316,Z612,Z612⟩,⟨Z1300,Z3978,Z1300,Z1300⟩,(R u115 Z1784 115),Z2418⟩,⟨⟨Z760,Z3510,Z760,Z760⟩,⟨Z1412,Z4050,Z1412,Z1412⟩,(R u7 Z1973 7),Z2662⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z2944 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z3783,Z978,Z978⟩,⟨Z1532,Z4159,Z1532,Z1532⟩,(R (R u107 Z2219 107) u123 123)⟩,⟨⟨(R Z500 u43 43),(R Z3263 u123 123),(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u71 Z1153 71),Z3921,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1638,Z2336⟩,⟨⟨(R u6 Z642 6),Z3341,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u59 Z1341 59),Z3994,(R u59 Z1341 59),(R u59 Z1341 59)⟩,Z1836,Z2450⟩,⟨⟨(R u1 Z795 1),Z3574,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1431,Z4069,Z1431,Z1431⟩,Z2011,(R Z2752 u113 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u54 Z2758 54),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z826 65),Z3593,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1452 u61 61),Z4075,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2025⟩,⟨⟨(R u71 Z302 71),Z3052,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z3816,Z998,Z998⟩,⟨Z1537,Z4164,Z1537,Z1537⟩,Z2234⟩,⟨⟨(R u107 Z510 107),Z3268,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1168,Z3926,Z1168,Z1168⟩,(R u1 Z1653 1),Z2343⟩,⟨⟨(R u6 Z651 6),Z3373,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1353,Z4001,Z1353,Z1353⟩,(R Z1850 u116 116),Z2460⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2808,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3632,Z872,Z872⟩,⟨Z1478,Z4094,Z1478,Z1478⟩,(R u121 (R u107 Z2093 107) 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3138 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z3863,Z1037,Z1037⟩,Z1567,(R u107 Z2256 107)⟩,⟨⟨Z553,Z3284,Z553,Z553⟩,⟨Z1207,Z3946,Z1207,Z1207⟩,Z1710,Z2367⟩,⟨⟨(R u7 Z695 7),Z3424,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1380,Z4019,Z1380,Z1380⟩,Z1892,Z2478⟩⟩,⟨⟨⟨Z141,(R u115 Z2843 115),Z141,Z141⟩,⟨Z900,Z3688,Z900,Z900⟩,⟨Z1496,Z4114,Z1496,Z1496⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨Z421,Z3200,Z421,Z421⟩,⟨(R u6 Z1074 6),Z3885,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1587,Z2280⟩,⟨⟨Z584,Z3305,Z584,Z584⟩,⟨Z1269,Z3964,Z1269,Z1269⟩,Z1745,Z2390⟩,⟨⟨(R u71 Z730 71),Z3473,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1400,Z4037,Z1400,Z1400⟩,(R u70 Z1938 70),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2893,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z952,Z3759,Z952,Z952⟩,⟨Z1518,Z4142,Z1518,Z1518⟩,(R u107 Z2197 107)⟩,⟨⟨Z460,Z3245,Z460,Z460⟩,⟨(R u7 Z1124 7),Z3908,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1623,Z2324⟩,⟨⟨Z622,Z3321,Z622,Z622⟩,⟨Z1309,Z3983,Z1309,Z1309⟩,Z1812,Z2424⟩,⟨⟨Z775,Z3519,Z775,Z775⟩,⟨Z1417,Z4056,Z1417,Z1417⟩,(R u71 Z1988 71),Z2667⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u54 Z2762 54),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z840 u113 113),Z3603,(R Z840 u113 113),(R Z840 u113 113)⟩,⟨Z1457,Z4079,Z1457,Z1457⟩,Z2039⟩,⟨⟨(R u71 Z310 71),(R u59 Z3060 59),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1002 u116 116),Z3827,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1541,Z2238⟩,⟨⟨(R u107 Z519 107),Z3272,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1178,Z3932,Z1178,Z1178⟩,(R u65 Z1675 65),Z2351⟩,⟨⟨(R u70 Z667 70),Z3380,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1362,Z4007,Z1362,Z1362⟩,Z1860,Z2464⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2815,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3647,Z878,Z878⟩,⟨Z1482,Z4099,Z1482,Z1482⟩,(R u121 (R u107 Z2102 107) 121)⟩,⟨⟨(R u1 Z373 1),(R u121 Z3148 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z3873,Z1045,Z1045⟩,Z1572,Z2260⟩,⟨⟨Z563,Z3293,Z563,Z563⟩,⟨Z1214,Z3950,Z1214,Z1214⟩,Z1722,Z2372⟩,⟨⟨(R u7 Z703 7),Z3433,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1384,Z4024,Z1384,Z1384⟩,(R Z1902 u69 69),Z2484⟩⟩,⟨⟨⟨Z164,Z2847,Z164,Z164⟩,⟨Z925,Z3708,Z925,Z925⟩,⟨Z1502,Z4119,Z1502,Z1502⟩,Z2150⟩,⟨⟨Z433,(R (R Z3209 u118 118) u122 122),Z433,Z433⟩,⟨(R u70 Z1089 70),Z3896,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1607,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z596,Z3309,Z596,Z596⟩,⟨(R (R Z1292 u25 25) u58 58),Z3971,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R (R Z1772 u43 43) u51 51),Z2410⟩,⟨⟨Z745,Z3491,Z745,Z745⟩,⟨Z1405,Z4043,Z1405,Z1405⟩,(R u70 Z1949 70),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z2907 u116 116) u118 118),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z970,Z3763,Z970,Z970⟩,⟨Z1523,Z4146,Z1523,Z1523⟩,(R u107 Z2203 107)⟩,⟨⟨Z469,Z3252,Z469,Z469⟩,⟨(R u71 Z1139 71),Z3912,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1627,Z2328⟩,⟨⟨(R Z630 u69 69),Z3327,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1318 u122 122),Z3987,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1823,Z2435⟩,⟨⟨Z784,Z3550,Z784,Z784⟩,⟨Z1422,Z4061,Z1422,Z1422⟩,(R u71 Z1997 71),(R u54 Z2710 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u54 Z2767 54),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z850,Z3616,Z850,Z850⟩,⟨Z1462,Z4085,Z1462,Z1462⟩,Z2049⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1017,Z3831,Z1017,Z1017⟩,Z1549,Z2242⟩,⟨⟨Z533,Z3276,Z533,Z533⟩,⟨Z1191,Z3936,Z1191,Z1191⟩,Z1693,Z2358⟩,⟨⟨(R u70 Z674 70),Z3386,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1372 u123 123),Z4011,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R Z1877 u5 5),Z2469⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2834,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3654,Z886,Z886⟩,⟨Z1486,Z4104,Z1486,Z1486⟩,(R u121 Z2109 121)⟩,⟨⟨(R u65 Z399 65),Z3158,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z3877,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1578,Z2264⟩,⟨⟨Z569,Z3297,Z569,Z569⟩,⟨(R u121 Z1251 121),Z3954,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1730,Z2378⟩,⟨⟨(R u71 Z714 71),Z3439,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1388,Z4029,Z1388,Z1388⟩,(R u54 (R u6 Z1915 6) 54),Z2541⟩⟩,⟨⟨⟨Z190,Z2859,Z190,Z190⟩,⟨(R u115 Z931 115),Z3715,(R u115 Z931 115),(R u115 Z931 115)⟩,⟨Z1509,Z4132,Z1509,Z1509⟩,Z2158⟩,⟨⟨Z443,(R u59 Z3228 59),Z443,Z443⟩,⟨(R u70 Z1100 70),Z3900,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1611,Z2304⟩,⟨⟨Z607,Z3313,Z607,Z607⟩,⟨Z1296,Z3975,Z1296,Z1296⟩,(R u115 Z1778 115),(R u107 Z2414 107)⟩,⟨⟨Z752,Z3503,Z752,Z752⟩,⟨Z1409,Z4047,Z1409,Z1409⟩,(R u7 Z1965 7),Z2659⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z2911 u116 116) u118 118),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z975,Z3778,Z975,Z975⟩,⟨Z1529,Z4151,Z1529,Z1529⟩,(R u107 Z2211 107)⟩,⟨⟨Z474,(R Z3259 u123 123),Z474,Z474⟩,⟨(R u71 Z1148 71),Z3916,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1635,Z2333⟩,⟨⟨(R u6 Z635 6),Z3335,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1322,Z3991,Z1322,Z1322⟩,Z1827,Z2444⟩,⟨⟨Z790,Z3568,Z790,Z790⟩,⟨Z1427,Z4065,Z1427,Z1427⟩,(R u71 Z2003 71),(R (R Z2749 u113 113) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u54 Z2776 54),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3620,Z860,Z860⟩,⟨Z1471,Z4089,Z1471,Z1471⟩,Z2060⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3103 u116 116) u123 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z3859,Z1031,Z1031⟩,Z1563,(R u107 Z2252 107)⟩,⟨⟨Z549,Z3280,Z549,Z549⟩,⟨Z1198,Z3942,Z1198,Z1198⟩,Z1701,Z2362⟩,⟨⟨Z682,Z3412,Z682,Z682⟩,⟨Z1376,Z4015,Z1376,Z1376⟩,Z1884,Z2473⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u115 Z2838 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3661,Z895,Z895⟩,⟨Z1491,Z4109,Z1491,Z1491⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨(R u65 Z408 65),(R (R Z3181 u58 58) u61 61),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3881,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1583,Z2268⟩,⟨⟨Z577,Z3301,Z577,Z577⟩,⟨(R u121 Z1258 121),Z3958,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1741,Z2382⟩,⟨⟨(R u71 Z723 71),Z3446,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1392,Z4033,Z1392,Z1392⟩,(R u6 Z1923 6),(R (R (R (R Z2588 u113 113) u116 116) u118 118) u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u54 Z2863 54),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u115 Z939 115),Z3739,(R u115 Z939 115),(R u115 Z939 115)⟩,⟨Z1513,Z4137,Z1513,Z1513⟩,(R Z2166 u122 122)⟩,⟨⟨Z453,(R Z3235 u61 61),Z453,Z453⟩,⟨(R u7 Z1116 7),Z3904,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1617,Z2309⟩,⟨⟨Z613,Z3317,Z613,Z613⟩,⟨Z1301,Z3979,Z1301,Z1301⟩,(R u115 (R u107 Z1786 107) 115),(R u107 Z2419 107)⟩,⟨⟨Z761,Z3512,Z761,Z761⟩,⟨Z1413,Z4051,Z1413,Z1413⟩,(R u7 Z1976 7),Z2663⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z979,Z3801,Z979,Z979⟩,⟨Z1533,Z4160,Z1533,Z1533⟩,(R (R u107 Z2220 107) u123 123)⟩,⟨⟨Z503,Z3264,Z503,Z503⟩,⟨(R u71 Z1155 71),Z3922,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1639,Z2339⟩,⟨⟨(R u6 Z644 6),Z3351,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u59 Z1342 59),Z3997,(R u59 Z1342 59),(R u59 Z1342 59)⟩,(R Z1846 u116 116),Z2456⟩,⟨⟨(R u1 Z798 1),Z3575,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1436,Z4070,Z1436,Z1436⟩,Z2016,(R u54 Z2754 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u54 Z2759 54),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z830 65),Z3595,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4076,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2028⟩,⟨⟨(R u71 Z303 71),(R u59 Z3057 59),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z999 u116 116),Z3817,(R Z999 u116 116),(R Z999 u116 116)⟩,⟨Z1538,Z4165,Z1538,Z1538⟩,Z2235⟩,⟨⟨Z512,Z3269,Z512,Z512⟩,⟨Z1170,Z3929,Z1170,Z1170⟩,(R (R Z1661 u41 41) u49 49),Z2345⟩,⟨⟨(R u6 Z653 6),Z3375,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1354,Z4002,Z1354,Z1354⟩,(R Z1851 u116 116),Z2461⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2809,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3635,Z873,Z873⟩,⟨Z1479,Z4095,Z1479,Z1479⟩,(R u121 Z2096 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3142 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z3864,Z1039,Z1039⟩,Z1569,(R u107 Z2257 107)⟩,⟨⟨Z556,Z3288,Z556,Z556⟩,⟨Z1210,Z3947,Z1210,Z1210⟩,Z1716,Z2368⟩,⟨⟨(R u7 Z697 7),Z3425,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1381,Z4020,Z1381,Z1381⟩,Z1895,Z2479⟩⟩,⟨⟨⟨Z161,(R u115 Z2844 115),Z161,Z161⟩,⟨(R Z921 u51 51),Z3690,(R Z921 u51 51),(R Z921 u51 51)⟩,⟨Z1497,Z4115,Z1497,Z1497⟩,(R Z2143 u58 58)⟩,⟨⟨Z424,(R (R Z3205 u118 118) u122 122),Z424,Z424⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3886,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1589,Z2285⟩,⟨⟨Z586,Z3306,Z586,Z586⟩,⟨Z1286,Z3965,Z1286,Z1286⟩,Z1746,Z2392⟩,⟨⟨(R u71 Z732 71),Z3479,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1402,Z4039,Z1402,Z1402⟩,(R u70 Z1940 70),(R u115 Z2639 115)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2894,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z958,Z3760,Z958,Z958⟩,⟨Z1519,Z4143,Z1519,Z1519⟩,(R u107 Z2198 107)⟩,⟨⟨Z463,Z3246,Z463,Z463⟩,⟨(R u7 Z1126 7),Z3909,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1624,Z2325⟩,⟨⟨Z625,Z3322,Z625,Z625⟩,⟨Z1312,Z3984,Z1312,Z1312⟩,Z1820,(R u107 Z2425 107)⟩,⟨⟨Z777,Z3524,Z777,Z777⟩,⟨Z1419,Z4058,Z1419,Z1419⟩,(R u71 Z1991 71),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u54 Z2764 54),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3613,Z845,Z845⟩,⟨Z1458,Z4081,Z1458,Z1458⟩,Z2042⟩,⟨⟨(R u71 Z311 71),(R u59 Z3062 59),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1003 u116 116),Z3828,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1543,Z2239⟩,⟨⟨Z521,Z3273,Z521,Z521⟩,⟨Z1181,Z3933,Z1181,Z1181⟩,(R u65 Z1679 65),Z2354⟩,⟨⟨(R u70 Z668 70),Z3382,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1365,Z4008,Z1365,Z1365⟩,Z1866,Z2465⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2820,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3651,Z880,Z880⟩,⟨Z1483,Z4100,Z1483,Z1483⟩,(R u121 (R u107 Z2104 107) 121)⟩,⟨⟨(R u1 Z379 1),(R u121 Z3149 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,Z3874,Z1048,Z1048⟩,Z1573,Z2261⟩,⟨⟨Z565,Z3294,Z565,Z565⟩,⟨Z1215,Z3951,Z1215,Z1215⟩,Z1724,Z2374⟩,⟨⟨(R u7 Z704 7),Z3434,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1385,Z4025,Z1385,Z1385⟩,(R Z1903 u69 69),Z2485⟩⟩,⟨⟨⟨Z187,(R u115 Z2849 115),Z187,Z187⟩,⟨Z926,Z3710,Z926,Z926⟩,⟨Z1505,Z4120,Z1505,Z1505⟩,Z2152⟩,⟨⟨Z434,(R (R Z3210 u118 118) u122 122),Z434,Z434⟩,⟨(R u70 Z1091 70),Z3897,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1608,(R Z2300 u61 61)⟩,⟨⟨Z599,Z3310,Z599,Z599⟩,⟨(R (R Z1293 u25 25) u58 58),Z3972,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u107 Z1774 107),Z2411⟩,⟨⟨Z746,Z3495,Z746,Z746⟩,⟨Z1406,Z4044,Z1406,Z1406⟩,(R Z1952 u118 118),(R (R (R u115 Z2645 115) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z2908 u116 116) u118 118),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3764,Z972,Z972⟩,⟨Z1525,Z4148,Z1525,Z1525⟩,(R u107 Z2205 107)⟩,⟨⟨Z471,Z3253,Z471,Z471⟩,⟨(R u71 Z1142 71),Z3913,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1629,Z2329⟩,⟨⟨(R Z631 u69 69),Z3328,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1319 u122 122),Z3988,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1824,Z2437⟩,⟨⟨Z786,Z3563,Z786,Z786⟩,⟨Z1423,Z4062,Z1423,Z1423⟩,(R u71 Z1999 71),(R (R Z2726 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u54 Z2768 54),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3617,Z854,Z854⟩,⟨Z1465,Z4086,Z1465,Z1465⟩,Z2051⟩,⟨⟨Z315,(R (R (R Z3100 u116 116) u122 122) u123 123),Z315,Z315⟩,⟨Z1019,Z3832,Z1019,Z1019⟩,Z1550,Z2243⟩,⟨⟨Z534,Z3277,Z534,Z534⟩,⟨Z1193,Z3937,Z1193,Z1193⟩,Z1695,Z2359⟩,⟨⟨(R u70 Z676 70),Z3388,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1373 u123 123),Z4012,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1880,Z2470⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3656,Z889,Z889⟩,⟨Z1487,Z4105,Z1487,Z1487⟩,Z2117⟩,⟨⟨(R u65 Z402 65),(R u54 Z3172 54),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1057,Z3878,Z1057,Z1057⟩,Z1579,Z2265⟩,⟨⟨Z574,Z3298,Z574,Z574⟩,⟨(R u121 Z1252 121),Z3955,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1731,Z2379⟩,⟨⟨(R u71 Z717 71),Z3441,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1389,Z4030,Z1389,Z1389⟩,(R u6 Z1918 6),(R u54 Z2553 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u54 Z2860 54),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u115 Z933 115),Z3733,(R u115 Z933 115),(R u115 Z933 115)⟩,⟨Z1510,Z4133,Z1510,Z1510⟩,Z2161⟩,⟨⟨Z446,(R u59 Z3229 59),Z446,Z446⟩,⟨(R Z1105 u118 118),Z3901,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1612,Z2305⟩,⟨⟨Z609,Z3314,Z609,Z609⟩,⟨Z1297,Z3976,Z1297,Z1297⟩,(R u115 (R u107 Z1780 107) 115),(R u107 Z2415 107)⟩,⟨⟨Z755,Z3505,Z755,Z755⟩,⟨Z1410,Z4048,Z1410,Z1410⟩,(R u7 Z1967 7),Z2660⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2940 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z976,Z3780,Z976,Z976⟩,⟨Z1530,Z4152,Z1530,Z1530⟩,(R u107 Z2214 107)⟩,⟨⟨Z480,(R Z3260 u123 123),Z480,Z480⟩,⟨(R u71 Z1150 71),Z3917,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1636,Z2334⟩,⟨⟨(R u6 Z638 6),Z3337,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u59 Z1332 59),Z3992,(R u59 Z1332 59),(R u59 Z1332 59)⟩,Z1830,Z2448⟩,⟨⟨Z791,Z3569,Z791,Z791⟩,⟨Z1428,Z4066,Z1428,Z1428⟩,(R u71 Z2004 71),(R Z2750 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u54 Z2778 54),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3623,Z863,Z863⟩,⟨Z1475,Z4090,Z1475,Z1475⟩,Z2061⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z3132 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z3860,Z1032,Z1032⟩,Z1564,(R u107 Z2253 107)⟩,⟨⟨Z550,Z3281,Z550,Z550⟩,⟨Z1200,Z3943,Z1200,Z1200⟩,Z1704,Z2363⟩,⟨⟨Z686,Z3415,Z686,Z686⟩,⟨Z1377,Z4016,Z1377,Z1377⟩,Z1886,Z2474⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u115 Z2839 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3663,Z896,Z896⟩,⟨Z1492,Z4110,Z1492,Z1492⟩,(R Z2139 u41 41)⟩,⟨⟨(R u65 Z411 65),Z3187,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1069 6),Z3882,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1584,Z2269⟩,⟨⟨Z578,Z3302,Z578,Z578⟩,⟨(R u121 Z1260 121),Z3961,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1742,Z2384⟩,⟨⟨(R u71 Z726 71),Z3467,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1393,Z4034,Z1393,Z1393⟩,(R u54 (R u6 Z1924 6) 54),(R (R (R (R Z2589 u113 113) u116 116) u118 118) u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u54 Z2872 54),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u115 Z942 115),Z3746,(R u115 Z942 115),(R u115 Z942 115)⟩,⟨Z1514,Z4138,Z1514,Z1514⟩,(R Z2167 u122 122)⟩,⟨⟨Z454,Z3239,Z454,Z454⟩,⟨(R u7 Z1118 7),Z3905,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1619,Z2311⟩,⟨⟨Z616,Z3318,Z616,Z616⟩,⟨Z1303,Z3980,Z1303,Z1303⟩,(R u115 (R u107 Z1789 107) 115),(R u107 Z2420 107)⟩,⟨⟨Z763,Z3514,Z763,Z763⟩,⟨Z1414,Z4052,Z1414,Z1414⟩,(R u7 Z1977 7),Z2664⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u59 (R u57 Z3000 57) 59),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z982,Z3803,Z982,Z982⟩,⟨Z1534,Z4161,Z1534,Z1534⟩,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨(R u107 Z504 107),Z3265,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1156 71),Z3923,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1640,Z2340⟩,⟨⟨(R u6 Z647 6),Z3352,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1343 u25 25),Z3998,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1847,Z2457⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3585,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1442,Z4072,Z1442,Z1442⟩,Z2019,(R u54 Z2755 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u54 Z2760 54),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3596,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4077,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2034⟩,⟨⟨(R u71 Z308 71),(R u59 Z3058 59),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1000 u116 116),Z3823,(R Z1000 u116 116),(R Z1000 u116 116)⟩,⟨Z1539,Z4166,Z1539,Z1539⟩,Z2236⟩,⟨⟨(R u107 Z513 107),Z3270,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1172,Z3930,Z1172,Z1172⟩,(R u65 Z1670 65),Z2346⟩,⟨⟨(R u70 Z661 70),Z3376,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1356,Z4005,Z1356,Z1356⟩,Z1852,Z2462⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2810,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3641,Z875,Z875⟩,⟨Z1480,Z4097,Z1480,Z1480⟩,(R u121 Z2098 121)⟩,⟨⟨Z368,(R u121 Z3143 121),Z368,Z368⟩,⟨Z1041,Z3866,Z1041,Z1041⟩,Z1570,(R u107 Z2258 107)⟩,⟨⟨Z559,Z3291,Z559,Z559⟩,⟨Z1212,Z3948,Z1212,Z1212⟩,Z1718,Z2369⟩,⟨⟨(R u7 Z700 7),Z3427,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1382,Z4021,Z1382,Z1382⟩,(R Z1900 u69 69),Z2482⟩⟩,⟨⟨⟨Z162,(R u115 Z2845 115),Z162,Z162⟩,⟨(R Z922 u51 51),Z3696,(R Z922 u51 51),(R Z922 u51 51)⟩,⟨Z1499,Z4116,Z1499,Z1499⟩,Z2145⟩,⟨⟨Z425,(R (R Z3206 u118 118) u122 122),Z425,Z425⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3891,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1601,Z2291⟩,⟨⟨Z587,Z3307,Z587,Z587⟩,⟨(R Z1290 u25 25),Z3969,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1747,Z2396⟩,⟨⟨Z735,Z3481,Z735,Z735⟩,⟨Z1403,Z4040,Z1403,Z1403⟩,(R u70 Z1944 70),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2895,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z963,Z3761,Z963,Z963⟩,⟨Z1520,Z4144,Z1520,Z1520⟩,(R u107 Z2200 107)⟩,⟨⟨Z466,Z3247,Z466,Z466⟩,⟨(R u7 Z1127 7),Z3910,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1625,Z2326⟩,⟨⟨(R Z627 u69 69),Z3323,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1316,Z3985,Z1316,Z1316⟩,Z1821,(R u107 Z2427 107)⟩,⟨⟨Z778,Z3545,Z778,Z778⟩,⟨Z1420,Z4059,Z1420,Z1420⟩,(R u71 Z1993 71),(R u54 Z2703 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u54 Z2765 54),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3614,Z847,Z847⟩,⟨Z1459,Z4082,Z1459,Z1459⟩,Z2043⟩,⟨⟨(R u71 Z312 71),(R Z3078 u58 58),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z3829,Z1004,Z1004⟩,Z1544,Z2240⟩,⟨⟨Z527,Z3274,Z527,Z527⟩,⟨Z1186,Z3934,Z1186,Z1186⟩,(R u65 Z1684 65),Z2356⟩,⟨⟨(R u70 Z670 70),Z3384,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1370 u123 123),Z4009,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1869,Z2466⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2821,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3652,Z882,Z882⟩,⟨Z1484,Z4101,Z1484,Z1484⟩,(R u121 (R u107 Z2106 107) 121)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u121 Z3150 121),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R Z1051 u69 69),Z3875,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1575,Z2262⟩,⟨⟨Z566,Z3295,Z566,Z566⟩,⟨(R u121 Z1246 121),Z3952,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1725,Z2376⟩,⟨⟨(R u7 Z706 7),Z3436,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1386,Z4027,Z1386,Z1386⟩,(R Z1904 u69 69),Z2486⟩⟩,⟨⟨⟨Z188,(R u115 Z2850 115),Z188,Z188⟩,⟨(R u115 Z928 115),Z3712,(R u115 Z928 115),(R u115 Z928 115)⟩,⟨Z1506,Z4121,Z1506,Z1506⟩,Z2154⟩,⟨⟨Z437,Z3211,Z437,Z437⟩,⟨(R u70 Z1095 70),Z3898,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1609,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R Z601 u5 5),Z3311,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1294 u25 25) u58 58),Z3973,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u115 Z1775 115),Z2412⟩,⟨⟨Z749,Z3498,Z749,Z749⟩,⟨Z1407,Z4045,Z1407,Z1407⟩,Z1958,(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2909 u118 118),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z973,Z3775,Z973,Z973⟩,⟨Z1526,Z4149,Z1526,Z1526⟩,(R u107 Z2207 107)⟩,⟨⟨Z472,Z3257,Z472,Z472⟩,⟨(R u71 Z1144 71),Z3914,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1632,Z2330⟩,⟨⟨(R Z632 u69 69),Z3331,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1320 u122 122),Z3989,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1825,Z2439⟩,⟨⟨Z787,Z3564,Z787,Z787⟩,⟨Z1424,Z4063,Z1424,Z1424⟩,(R u71 Z2000 71),(R (R Z2747 u113 113) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u54 Z2770 54),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3618,Z856,Z856⟩,⟨Z1466,Z4087,Z1466,Z1466⟩,Z2054⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1022,Z3854,Z1022,Z1022⟩,Z1561,(R u107 Z2250 107)⟩,⟨⟨Z537,Z3278,Z537,Z537⟩,⟨Z1194,Z3938,Z1194,Z1194⟩,Z1696,Z2360⟩,⟨⟨(R u70 Z677 70),Z3390,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1374 u123 123),Z4013,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1881,Z2471⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2836,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3658,Z892,Z892⟩,⟨Z1488,Z4106,Z1488,Z1488⟩,Z2132⟩,⟨⟨(R u65 Z403 65),(R u54 Z3173 54),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1060 6),Z3879,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1581,Z2266⟩,⟨⟨Z575,Z3299,Z575,Z575⟩,⟨(R u121 Z1255 121),Z3956,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1733,Z2380⟩,⟨⟨(R u71 Z720 71),Z3443,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1390,Z4031,Z1390,Z1390⟩,(R u6 Z1920 6),(R u54 Z2560 54)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u54 Z2861 54),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z935,Z3735,Z935,Z935⟩,⟨Z1511,Z4135,Z1511,Z1511⟩,(R Z2164 u122 122)⟩,⟨⟨Z450,(R u59 Z3230 59),Z450,Z450⟩,⟨Z1110,Z3902,Z1110,Z1110⟩,Z1613,Z2306⟩,⟨⟨Z610,Z3315,Z610,Z610⟩,⟨Z1298,Z3977,Z1298,Z1298⟩,(R u107 Z1783 107),Z2416⟩,⟨⟨Z758,Z3509,Z758,Z758⟩,⟨Z1411,Z4049,Z1411,Z1411⟩,(R u7 Z1971 7),Z2661⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2941 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z977,Z3782,Z977,Z977⟩,⟨Z1531,Z4158,Z1531,Z1531⟩,(R (R u107 Z2217 107) u123 123)⟩,⟨⟨(R Z496 u43 43),(R Z3262 u123 123),(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1152 71),Z3918,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1637,Z2335⟩,⟨⟨(R u6 Z641 6),Z3339,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1339,Z3993,Z1339,Z1339⟩,Z1834,Z2449⟩,⟨⟨Z792,Z3570,Z792,Z792⟩,⟨Z1430,Z4068,Z1430,Z1430⟩,Z2005,(R (R Z2751 u113 113) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u54 Z2779 54),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3625,Z868,Z868⟩,⟨Z1476,Z4091,Z1476,Z1476⟩,Z2062⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3136 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z3861,Z1034,Z1034⟩,Z1565,(R u107 Z2254 107)⟩,⟨⟨Z551,Z3282,Z551,Z551⟩,⟨Z1202,Z3944,Z1202,Z1202⟩,Z1705,Z2365⟩,⟨⟨(R u7 Z688 7),Z3417,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1378,Z4017,Z1378,Z1378⟩,Z1889,Z2475⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3670,Z897,Z897⟩,⟨Z1493,Z4111,Z1493,Z1493⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨(R u65 Z412 65),Z3188,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1071 6),Z3883,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1585,Z2275⟩,⟨⟨Z579,Z3303,Z579,Z579⟩,⟨(R u121 Z1261 121),Z3962,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1743,Z2385⟩,⟨⟨(R u71 Z727 71),Z3470,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1394,Z4035,Z1394,Z1394⟩,(R u54 (R u6 Z1925 6) 54),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u54 Z2875 54),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z945,Z3756,Z945,Z945⟩,⟨Z1516,Z4139,Z1516,Z1516⟩,(R Z2168 u122 122)⟩,⟨⟨Z457,Z3240,Z457,Z457⟩,⟨(R u7 Z1120 7),Z3906,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1620,Z2315⟩,⟨⟨Z618,Z3319,Z618,Z618⟩,⟨Z1306,Z3981,Z1306,Z1306⟩,Z1799,(R u107 Z2421 107)⟩,⟨⟨Z769,Z3515,Z769,Z769⟩,⟨Z1415,Z4054,Z1415,Z1415⟩,(R u7 Z1978 7),Z2665⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u59 (R u57 Z3003 57) 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z985,Z3805,Z985,Z985⟩,⟨Z1535,Z4162,Z1535,Z1535⟩,(R (R u107 Z2222 107) u123 123)⟩,⟨⟨Z506,Z3266,Z506,Z506⟩,⟨Z1158,Z3924,Z1158,Z1158⟩,(R u1 Z1644 1),Z2341⟩,⟨⟨(R u6 Z648 6),Z3353,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1349,Z3999,Z1349,Z1349⟩,(R Z1848 u116 116),Z2458⟩,⟨⟨(R u65 Z821 65),Z3589,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4073,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2022,(R u54 Z2756 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
