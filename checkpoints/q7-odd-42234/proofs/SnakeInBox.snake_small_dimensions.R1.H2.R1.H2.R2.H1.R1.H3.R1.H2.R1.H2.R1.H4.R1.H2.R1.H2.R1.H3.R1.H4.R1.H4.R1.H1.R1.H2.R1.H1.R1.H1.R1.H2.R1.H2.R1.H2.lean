import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15638257865) (lf 155653) (lf 155653)) (node (lf 87046201075363972919820304) (lf 3293535) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136902151184565) (lf 136355146301546) (lf 136902151184565) (lf 136902151184565)) (lf 15906480331)) (node (node (lf 1679533) (lf 17114652879) (lf 1679533) (lf 1679533)) (node (lf 100616656707747) (lf 12214255623) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401697948) (lf 118761685827734)) (node (node (lf 47830836387863) (lf 140754602934462) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094042157) (lf 100065759117336) (lf 4094042157) (lf 4094042157)) (lf 141300197728433) (lf 139103053766869)) (node (node (lf 102815008792731) (lf 3227927) (lf 102815008792731) (lf 102815008792731)) (node (lf 270246767524986900) (lf 128655343566906) (lf 270246767524986900) (lf 270246767524986900)) (lf 127008023109831) (lf 141302345474265))) (node (node (node (lf 1597587) (lf 59930565173291) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 139269) (lf 2885984291) (lf 2885984291)) (lf 34638576115755) (lf 1712335)) (node (node (lf 1695879) (lf 17248919761) (lf 1695879) (lf 1695879)) (node (lf 22542605918217) (lf 15301640199) (lf 22542605918217) (lf 22542605918217)) (lf 69823216705583) (lf 136903762026697)) (node (node (lf 118209782145171) (lf 17249067257) (lf 118209782145171) (lf 118209782145171)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 5570650179) (lf 69825498701915)) (node (node (lf 2214830101) (lf 3260711) (lf 2214830101) (lf 2214830101)) (node (lf 279253966913945622) (lf 117661166649416) (lf 279253966913945622) (lf 279253966913945622)) (lf 119310502125765) (lf 6913024035))) (node (node (node (lf 581639) (lf 68726792429645) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 13422362629) (lf 55528894341157) (lf 55528894341157)) (lf 1548349) (lf 15101206735)) (node (node (lf 1812111379) (lf 2072757) (lf 1812111379) (lf 1812111379)) (node (lf 6789194545579406164104) (lf 12080021521) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309471) (lf 51133398278171)) (node (node (lf 252219172996694024) (lf 3195139) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 1564847) (lf 109963242962996) (lf 1564847) (lf 1564847)) (lf 125907571876035) (lf 123710025195727)) (node (node (lf 1302559) (lf 3277113) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 16913170556) (lf 31339772813337) (lf 31339772813337)) (lf 58829979623499) (lf 15638241445))) (node (node (node (lf 630801) (lf 16980484269) (lf 630801) (lf 630801)) (node (lf 8412526037914533249156) (lf 16643981317) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 95509714830349899919622172) (lf 14832803989)) (node (node (lf 10182728842672787832836) (lf 70377133539388) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102815948431523) (lf 15033171985) (lf 102815948431523) (lf 102815948431523)) (lf 70922862469153) (lf 122060489179290)) (node (node (lf 119307817394313) (lf 3244301) (lf 119307817394313) (lf 119307817394313)) (node (lf 3691421747) (lf 119858981978166) (lf 3691421747) (lf 3691421747)) (lf 56630151028807) (lf 9371954918371161129118)) (node (node (lf 12819095707) (lf 3293515) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023577) (lf 139652607492186) (lf 66524816023577) (lf 66524816023577)) (lf 981897982156300482) (lf 1908841)))) (node (node (node (node (lf 286727) (lf 128108608430249) (lf 286727) (lf 286727)) (node (lf 123708011454623) (lf 3178861) (lf 123708011454623) (lf 123708011454623)) (node (lf 136902151184553) (lf 139654620758136) (lf 136902151184553) (lf 136902151184553)) (lf 15906480325)) (node (node (lf 647185) (lf 2105581) (lf 647185) (lf 647185)) (node (lf 127005875314855) (lf 12885426183) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244535) (lf 119311441764553)) (node (node (lf 47832447049751) (lf 70927023841345) (lf 47832447049751) (lf 47832447049751)) (node (lf 7315365933) (lf 14228324376) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595545776) (lf 123709890928845)) (node (node (lf 120409073885339) (lf 3244315) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685090997) (lf 109964048269376) (lf 12685090997) (lf 12685090997)) (lf 8486466157489704943750) (lf 9445746397716005191888))) (node (node (node (lf 73733) (lf 59380809154602) (lf 73733) (lf 73733)) (node (lf 3615787041520735256611) (lf 10200743941) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 279256166205636650) (lf 14966972615)) (node (node (lf 927837191354318982) (lf 15638077617) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3837174991453258285064) (lf 15704342535) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 96111964126363120197550110) (lf 123709622395033)) (node (node (lf 7896026202252887867526) (lf 17249067201) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3154468903) (lf 117659019165736) (lf 3154468903) (lf 3154468903)) (lf 13624713411) (lf 53332690001951)) (node (node (lf 6241361941) (lf 3244331) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091735) (lf 126457259802696) (lf 105015777091735) (lf 105015777091735)) (lf 128107132035269) (lf 59930430972003))) (node (node (node (lf 1630343) (lf 15906726117) (lf 1630343) (lf 1630343)) (node (lf 95119098552483) (lf 14362001413) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 15101206729)) (node (node (lf 3422740499) (lf 1135043460841767092) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034123400) (lf 12482723857) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833775) (lf 423388948615282714)) (node (node (lf 101715094462613) (lf 3260675) (lf 101715094462613) (lf 101715094462613)) (node (lf 11215841098488869093392) (lf 123157382692916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 125907840344261) (lf 140202833862871)) (node (node (lf 6375612447) (lf 3309887) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023607) (lf 125358687682646) (lf 66524816023607) (lf 66524816023607)) (lf 12175256455500821782594) (lf 1062977070777794724))) (node (node (node (lf 368669) (lf 1925327) (lf 368669) (lf 368669)) (node (lf 30239321546787) (lf 17046683653) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472891) (lf 52232641470487)) (node (node (lf 117108257235091) (lf 16980353213) (lf 117108257235091) (lf 117108257235091)) (node (lf 129204361715875) (lf 15435874321) (lf 129204361715875) (lf 129204361715875)) (lf 4722659250934043246624) (lf 53332555816989)) (node (node (lf 7969822190145161576596) (lf 3162383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959873587) (lf 128655075131446) (lf 3959873587) (lf 3959873587)) (lf 56630687883331) (lf 53332690051105)) (node (node (lf 14966841503) (lf 3293521) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719541) (lf 136354475212896) (lf 106115288719541) (lf 106115288719541)) (lf 5167996997) (lf 66527500755017)))) (node (node (node (node (lf 9518817198302440767492) (lf 128108474212521) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454617) (lf 3285391) (lf 123708011454617) (lf 123708011454617)) (lf 9150449853405433594024) (lf 5436465223)) (node (node (lf 647199) (lf 1908945) (lf 647199) (lf 647199)) (node (lf 127005875364007) (lf 1736711) (lf 127005875364007) (lf 127005875364007)) (lf 35738356211759) (lf 136904298930391)) (node (node (lf 87421443301523) (lf 70926889590881) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906218155) (lf 125354526933016) (lf 15906218155) (lf 15906218155)) (lf 9445602263833815416992) (lf 139103322218653)) (node (node (lf 120409073868947) (lf 3277089) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 123158187999296) (lf 846777897163456660) (lf 846777897163456660)) (lf 57729796874309) (lf 9445746397715736690848))) (node (node (node (lf 1122437) (lf 15772246187) (lf 1122437) (lf 1122437)) (node (lf 93469629776035) (lf 12080021509) (lf 93469629776035) (lf 93469629776035)) (lf 105016045559963) (lf 53331750412365)) (node (node (lf 401425) (lf 679987) (lf 401425) (lf 401425)) (node (lf 101716168335525) (lf 16912449543) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405471) (lf 9150593986187843240088)) (node (node (lf 18143619768341) (lf 141304224555201) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702695) (lf 126455112319016) (lf 11879702695) (lf 11879702695)) (lf 55530236715075) (lf 69825364451415)) (node (node (lf 12684861595) (lf 3211569) (lf 12684861595) (lf 12684861595)) (node (lf 104465954168998) (lf 139651399532616) (lf 104465954168998) (lf 104465954168998)) (lf 128107132035209) (lf 59930162274341))) (node (node (node (lf 79791760533807327459983364) (lf 130307900350669) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 15033171973) (lf 125905692565667) (lf 125905692565667)) (lf 35738221977645) (lf 5839151123)) (node (node (lf 3025491222364862709779) (lf 16711884985) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 58827831877675) (lf 13422362641) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588483047582) (lf 122610379350219)) (node (node (lf 119307817394327) (lf 3350935) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751783081) (lf 136351522422836) (lf 106114751783081) (lf 106114751783081)) (lf 8412634141899923931268) (lf 122610245099727)) (node (node (lf 4228112407) (lf 3227973) (lf 4228112407) (lf 4228112407)) (node (lf 35737953542185) (lf 138552827412566) (lf 35737953542185) (lf 35737953542185)) (lf 129206509478091) (lf 57181517660230))) (node (node (node (lf 1286289) (lf 1892527) (lf 1286289) (lf 1286289)) (node (lf 56628540153895) (lf 1105937) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021021) (lf 51682885648406)) (node (node (lf 6641530511650192507012) (lf 8590975070) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1053937981860438178) (lf 16643981329) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691389089) (lf 68725987057693)) (node (node (lf 1269787) (lf 3293455) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 105565599039546) (lf 3959840787) (lf 3959840787)) (lf 113812943986883) (lf 576514084926259232)) (node (node (lf 53328528793625) (lf 3277139) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288719529) (lf 128658162139236) (lf 106115288719529) (lf 106115288719529)) (lf 6241787981) (lf 66527500738601)))) (node (node (node (node (lf 1204359) (lf 136904835670185) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624741008) (lf 57349) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1531963) (lf 423382350740144198)) (node (node (lf 1433745) (lf 1712305) (lf 1433745) (lf 1433745)) (node (lf 8486322024707295297670) (lf 14630469639) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823350956063) (lf 136903762043033)) (node (node (lf 118208171548823) (lf 141304359002361) (lf 118208171548823) (lf 118208171548823)) (node (lf 12684992677) (lf 138548666662936) (lf 12684992677) (lf 12684992677)) (lf 5570601027) (lf 9298167940976408625308)) (node (node (lf 2214830107) (lf 3309861) (lf 2214830107) (lf 2214830107)) (node (lf 34638307680279) (lf 136352327729216) (lf 34638307680279) (lf 34638307680279)) (lf 468414498119122952) (lf 6778806339))) (node (node (node (lf 1105927) (lf 59930565189709) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 12482723845) (lf 55528894275619) (lf 55528894275619)) (lf 104466222637210) (lf 12396644407632502292496)) (node (node (lf 1450129) (lf 2040021) (lf 1450129) (lf 1450129)) (node (lf 101716705222821) (lf 10200743953) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117047) (lf 1794139)) (node (node (lf 31338296188951) (lf 17248821441) (lf 31338296188951) (lf 31338296188951)) (node (lf 12819226795) (lf 139649252048936) (lf 12819226795) (lf 12819226795)) (lf 11953940561512599404548) (lf 69825364418639)) (node (node (lf 14832378013) (lf 3195187) (lf 14832378013) (lf 14832378013)) (node (lf 104465886920854) (lf 15302557796) (lf 104465886920854) (lf 104465886920854)) (lf 8560262138234951729288) (lf 486444291670442020))) (node (node (node (lf 7379382255801213173892) (lf 16980484325) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229469349) (lf 15435874309) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311901) (lf 14832836821)) (node (node (lf 84672462880915) (lf 70926889492541) (lf 84672462880915) (lf 84672462880915)) (node (lf 10994736874783114616866) (lf 14362001425) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356260897) (lf 122060556427466)) (node (node (lf 101715094446217) (lf 3260681) (lf 101715094446217) (lf 101715094446217)) (node (lf 11879686313) (lf 105565330604086) (lf 11879686313) (lf 11879686313)) (lf 1630279) (lf 140202699612319)) (node (node (lf 10805829783) (lf 3227975) (lf 10805829783) (lf 10805829783)) (node (lf 66524279119913) (lf 126458467762266) (lf 66524279119913) (lf 66524279119913)) (lf 120410416439491) (lf 56631426072614))) (node (node (node (lf 1417349) (lf 15772475599) (lf 1417349) (lf 1417349)) (node (lf 88858040197222780681601030) (lf 11274616839) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139101174472877) (lf 122610110881943)) (node (node (lf 1237015) (lf 8523595838) (lf 1237015) (lf 1237015)) (node (lf 3020251173) (lf 17046683665) (lf 3020251173) (lf 3020251173)) (lf 106115557171377) (lf 123709890977997)) (node (node (lf 50031738707987) (lf 3227925) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286629) (lf 119859250413626) (lf 33538930286629) (lf 33538930286629)) (lf 127007486189767) (lf 141302345490649)) (node (node (lf 53330676293661) (lf 3244381) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614297257) (lf 128658296356966) (lf 136901614297257) (lf 136901614297257)) (lf 7315628109) (lf 15638257893))))) (node (node (node (node (node (lf 286725) (lf 15638257833) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 3318163) (lf 106113677910173) (lf 106113677910173)) (node (lf 101716973658265) (lf 138554169589866) (lf 101716973658265) (lf 101716973658265)) (lf 14027432133)) (node (node (lf 918828892453732484) (lf 17114652847) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127004935774371) (lf 12214919222) (lf 127004935774371) (lf 127004935774371)) (lf 9298010295745849426076) (lf 999917878962077846)) (node (node (lf 47832447000599) (lf 2105473) (lf 47832447000599) (lf 47832447000599)) (node (lf 7315267629) (lf 102264782405656) (lf 7315267629) (lf 7315267629)) (lf 141300197728417) (lf 121510733455517)) (node (node (lf 120407194837147) (lf 3277079) (lf 120407194837147) (lf 120407194837147)) (node (lf 252230719546621972) (lf 136351925076026) (lf 252230719546621972) (lf 252230719546621972)) (lf 7896134315035445444742) (lf 123709890961569))) (node (node (node (lf 1597603) (lf 59930564976683) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 1187845) (lf 6644080675) (lf 6644080675)) (lf 34638576115739) (lf 13893198023)) (node (node (lf 1433759) (lf 17248919729) (lf 1433759) (lf 1433759)) (node (lf 57727649128487) (lf 15301927012) (lf 57727649128487) (lf 57727649128487)) (lf 69823216705567) (lf 119311307448473)) (node (node (lf 118209782210711) (lf 141304358969569) (lf 118209782210711) (lf 118209782210711)) (node (lf 3288719403) (lf 105564391079976) (lf 3288719403) (lf 3288719403)) (lf 6644392003) (lf 53332690034719)) (node (node (lf 4093911069) (lf 3309863) (lf 4093911069) (lf 4093911069)) (node (lf 252231819058266134) (lf 119860189937736) (lf 252231819058266134) (lf 252231819058266134)) (lf 128106595147973) (lf 7181459523))) (node (node (node (lf 1122439) (lf 68726792429613) (lf 1122439) (lf 1122439)) (node (lf 88253503491431971867082756) (lf 13422862408) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738222026805) (lf 123709085556937)) (node (node (lf 3422724115) (lf 1876181) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123428) (lf 12080783412) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866551) (lf 52232909905995)) (node (node (lf 252219172996677640) (lf 3219847) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 1450033) (lf 14228553780) (lf 1450033) (lf 1450033)) (lf 117111747289283) (lf 140202833862875)) (node (node (lf 2214846491) (lf 3277117) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136309) (lf 17047388286) (lf 66524279136309) (lf 66524279136309)) (lf 50033081278531) (lf 128108474179749))) (node (node (node (lf 237573) (lf 9298226494919463764140) (lf 237573) (lf 237573)) (node (lf 8412526040113556504708) (lf 16644087928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187765) (lf 990910679573102740)) (node (node (lf 10182836931262867980292) (lf 68726725247036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 129204227498147) (lf 15033573472) (lf 129204227498147) (lf 129204227498147)) (lf 2398355985748246003744) (lf 1810525)) (node (node (lf 119309428072601) (lf 3260685) (lf 119309428072601) (lf 119309428072601)) (node (lf 3959857203) (lf 123157516910646) (lf 3959857203) (lf 3959857203)) (lf 56630687899719) (lf 9371954918370892693662)) (node (node (lf 14966579355) (lf 3342667) (lf 14966579355) (lf 14966579355)) (node (lf 66524279021593) (lf 125359358771296) (lf 66524279021593) (lf 66524279021593)) (lf 1053955576194228418) (lf 66527500755045)))) (node (node (node (node (lf 286739) (lf 16712016101) (lf 286739) (lf 286739)) (node (lf 106113677893785) (lf 3195245) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184537) (lf 139654889193596) (lf 136902151184537) (lf 136902151184537)) (lf 15906611405)) (node (node (lf 253959) (lf 1941713) (lf 253959) (lf 253959)) (node (lf 100617059360931) (lf 12886007872) (lf 100617059360931) (lf 100617059360931)) (lf 35738356244527) (lf 136903762043093)) (node (node (lf 84022336846697872777953286) (lf 70927023808609) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686315) (lf 117657945423896) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545760) (lf 139103322218709)) (node (node (lf 102815008776339) (lf 3277083) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 14228652096) (lf 103915996881045) (lf 103915996881045)) (lf 1646665) (lf 8302034753247350751392))) (node (node (node (lf 172037) (lf 486447590205374506) (lf 172037) (lf 172037)) (node (lf 11208532131) (lf 10201636888) (lf 11208532131) (lf 11208532131)) (lf 279256166205636634) (lf 1695943)) (node (node (lf 1187857) (lf 1153051262549885104) (lf 1187857) (lf 1187857)) (node (lf 3837174995301750325256) (lf 15704580202) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 96114251527134608856825886) (lf 136904298930329)) (node (node (lf 7896026205551489900678) (lf 141304358772929) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228243499) (lf 119858042454056) (lf 4228243499) (lf 4228243499)) (lf 13624729795) (lf 69825498701903)) (node (node (lf 6241624093) (lf 3260715) (lf 6241624093) (lf 6241624093)) (node (lf 101717107859607) (lf 128656283091016) (lf 101717107859607) (lf 101717107859607)) (lf 128107668906181) (lf 57731139264549))) (node (node (node (lf 1122313) (lf 16980484331) (lf 1122313) (lf 1122313)) (node (lf 99517145063587) (lf 14362386518) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 8265082710607389065360)) (node (node (lf 5570224147) (lf 2039929) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034107016) (lf 12483436602) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551833759) (lf 423388948615217178)) (node (node (lf 119307280507029) (lf 3285391) (lf 119307280507029) (lf 119307280507029)) (node (lf 11215908654132681342992) (lf 125356405981236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 125908377215173) (lf 123710025162911)) (node (node (lf 2080595991) (lf 3350935) (lf 2080595991) (lf 2080595991)) (node (lf 31339772715033) (lf 126458199326806) (lf 31339772715033) (lf 31339772715033)) (lf 12175328513094859710530) (lf 1892455))) (node (node (node (lf 630813) (lf 1925295) (lf 630813) (lf 630813)) (node (lf 56627600613411) (lf 17046741118) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665325) (lf 47834326425623)) (node (node (lf 99516339658901) (lf 1153060608667254972) (lf 99516339658901) (lf 99516339658901)) (node (lf 129205167055019) (lf 15436226662) (lf 129205167055019) (lf 129205167055019)) (lf 4722659249834531618848) (lf 68725718605901)) (node (node (lf 7969822186296669536392) (lf 3211535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691405347) (lf 136351656640566) (lf 3691405347) (lf 3691405347)) (lf 56630687948871) (lf 53332689952801)) (node (node (lf 8191210140627843104918) (lf 3342673) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974313) (lf 138553498501216) (lf 101717107974313) (lf 101717107974313)) (lf 6241755211) (lf 66527500754985)))) (node (node (node (node (lf 1204357) (lf 16712016073) (lf 1204357) (lf 1204357)) (node (lf 7084274890716363292816) (lf 3252619) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9150449853405433594008) (lf 6376005711)) (node (node (lf 647215) (lf 1908913) (lf 647215) (lf 647215)) (node (lf 6715398561535624495238) (lf 1736839) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356211743) (lf 123709622509721)) (node (node (lf 100615582834835) (lf 70926889590849) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686309) (lf 126454038577176) (lf 11879686309) (lf 11879686309)) (lf 1597507) (lf 8265136760400524181660)) (node (node (lf 837756402579759250) (lf 3178789) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1499191) (lf 125357211287616) (lf 1499191) (lf 1499191)) (lf 44535120437257) (lf 9445746396616225063072))) (node (node (node (lf 1220741) (lf 129758144315562) (lf 1220741) (lf 1220741)) (node (lf 1351717) (lf 12080685108) (lf 1351717) (lf 1351717)) (lf 103916399583387) (lf 53331750412361)) (node (node (lf 663569) (lf 6577340466) (lf 663569) (lf 663569)) (node (lf 128104984289447) (lf 16912539772) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117051) (lf 9150562459341049888920)) (node (node (lf 13745439023113) (lf 17249018081) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819243183) (lf 128654135607336) (lf 12819243183) (lf 12819243183)) (lf 55530505150531) (lf 52232909938719)) (node (node (lf 14832345243) (lf 3244337) (lf 14832345243) (lf 14832345243)) (node (lf 104465954168982) (lf 14363033686) (lf 104465954168982) (lf 104465954168982)) (lf 8560262142083443769540) (lf 486445941139456068))) (node (node (node (lf 79791760605864921497911300) (lf 130307900350637) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229436579) (lf 15033475168) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977629) (lf 6107586627)) (node (node (lf 10134659219) (lf 1153058409375531192) (lf 10134659219) (lf 10134659219)) (node (lf 58827831894059) (lf 13422960712) (lf 58827831894059) (lf 58827831894059)) (lf 9371806279240076607646) (lf 122610379350171)) (node (node (lf 101715094462601) (lf 3178761) (lf 101715094462601) (lf 101715094462601)) (node (lf 11879702697) (lf 138550545711156) (lf 11879702697) (lf 11879702697)) (lf 8412670170696942895236) (lf 140202699612375)) (node (node (lf 6375596055) (lf 3260741) (lf 6375596055) (lf 6375596055)) (node (lf 35737953542169) (lf 139652339056726) (lf 35737953542169) (lf 35737953542169)) (lf 120410282221763) (lf 57181517660198))) (node (node (node (lf 1417361) (lf 2089167) (lf 1417361) (lf 1417361)) (node (lf 56628003266595) (lf 1187975) (lf 56628003266595) (lf 56628003266595)) (lf 106115557138605) (lf 47834259308566)) (node (node (lf 7822122132367603810436) (lf 8590975038) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1053944579064430763) (lf 16644186232) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744825) (lf 12839366271999406604316)) (node (node (lf 32437539397651) (lf 3326223) (lf 32437539397651) (lf 32437539397651)) (node (lf 92484965266054652776169490) (lf 109963645616186) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 118210990497987) (lf 576514084792041504)) (node (node (lf 53330676293663) (lf 3342675) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288719513) (lf 136354743648356) (lf 106115288719513) (lf 106115288719513)) (lf 7315529805) (lf 57731139051561)))) (node (node (node (node (lf 1335431) (lf 9150634525732254580904) (lf 1335431) (lf 1335431)) (node (lf 8265006124671490523280) (lf 1105925) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 34638710399019) (lf 14027448523)) (node (node (lf 1695889) (lf 17248919785) (lf 1695889) (lf 1695889)) (node (lf 1384489) (lf 14630838362) (lf 1384489) (lf 1384489)) (lf 34638576148527) (lf 123709622493385)) (node (node (lf 118209782161559) (lf 17249067261) (lf 118209782161559) (lf 118209782161559)) (node (lf 15906218149) (lf 139648178307096) (lf 15906218149) (lf 15906218149)) (lf 6644342851) (lf 1826911)) (node (node (lf 1946378261) (lf 3162407) (lf 1946378261) (lf 1946378261)) (node (lf 30239992635415) (lf 138551351017536) (lf 30239992635415) (lf 30239992635415)) (lf 468418346611163144) (lf 6778806307))) (node (node (node (lf 73735) (lf 59930565189677) (lf 73735) (lf 73735)) (node (lf 29140078370853) (lf 12483338298) (lf 29140078370853) (lf 29140078370853)) (lf 855787295844155546) (lf 114912858317001)) (node (node (lf 1712273) (lf 2039989) (lf 1712273) (lf 1712273)) (node (lf 128105521160357) (lf 10201735192) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117039) (lf 52233044189259)) (node (node (lf 18143619751945) (lf 9482770506747171569856) (lf 18143619751945) (lf 18143619751945)) (node (lf 1433771) (lf 100067638165556) (lf 1433771) (lf 1433771)) (lf 11953940561512800755716) (lf 69825364418591)) (node (node (lf 12684861589) (lf 3309875) (lf 12684861589) (lf 12684861589)) (node (lf 1515577) (lf 15436775526) (lf 1515577) (lf 1515577)) (lf 8560262142083443769480) (lf 486445941139210276))) (node (node (node (lf 7379454313395251101828) (lf 15906676941) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125906229502117) (lf 15436128358) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810925) (lf 121510599237781)) (node (node (lf 1220629) (lf 68726792364093) (lf 1220629) (lf 1220629)) (node (lf 10994736881380318609451) (lf 14362484822) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 35738356228129) (lf 999920078253801626)) (node (node (lf 119307280490633) (lf 3326217) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953460909) (lf 109963377180726) (lf 12953460909) (lf 12953460909)) (lf 47833655337027) (lf 140202699579599)) (node (node (lf 12819112095) (lf 3342663) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119897) (lf 128657491050586) (lf 66524279119897) (lf 66524279119897)) (lf 129206509461699) (lf 128108608413863))) (node (node (node (lf 1679493) (lf 15772475567) (lf 1679493) (lf 1679493)) (node (lf 88859811084653856798556166) (lf 11275395112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139101174472861) (lf 122609976533143)) (node (node (lf 30238247673875) (lf 17249067231) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094009387) (lf 17046839422) (lf 4094009387) (lf 4094009387)) (lf 106115557171361) (lf 139103322218715)) (node (node (lf 10404224882845128286226) (lf 3277077) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661720085) (lf 123157785346106) (lf 33538661720085) (lf 33538661720085)) (lf 127008023060679) (lf 123710025179297)) (node (node (lf 53330676293657) (lf 3277149) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614297241) (lf 136354877866086) (lf 136901614297241) (lf 136901614297241)) (lf 14027432139) (lf 128108608659657))))) (node (node (node (node (node (lf 548869) (lf 136904835915977) (lf 548869) (lf 548869)) (node (lf 106113677910169) (lf 3342687) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614280857) (lf 139653681234026) (lf 136901614280857) (lf 136901614280857)) (lf 14832771277)) (node (node (lf 253969) (lf 1144042963649282222) (lf 253969) (lf 253969)) (node (lf 100617059377319) (lf 12482723847) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808193998979228) (lf 122060220711062)) (node (node (lf 30238650327059) (lf 70927023841401) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094009381) (lf 105563317338136) (lf 4094009381) (lf 4094009381)) (lf 141300197630113) (lf 139103053766861)) (node (node (lf 102814874558611) (lf 3162395) (lf 102814874558611) (lf 102814874558611)) (node (lf 270245118056103956) (lf 138550948364346) (lf 270245118056103956) (lf 270245118056103956)) (lf 8486430125394151096454) (lf 123709890896033))) (node (node (node (lf 873787397950718084) (lf 59380809351242) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 1089553) (lf 2886000675) (lf 2886000675)) (lf 34638576050203) (lf 14966972619)) (node (node (lf 1695903) (lf 17248886993) (lf 1695903) (lf 1695903)) (node (lf 2066251531580122365960) (lf 15435874311) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 69823216672815) (lf 136903762026649)) (node (node (lf 6715326495144419672198) (lf 141304358969537) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3288719399) (lf 109962437656616) (lf 3288719399) (lf 3288719399)) (lf 3615931174303144902723) (lf 53332690001999)) (node (node (lf 6241394717) (lf 3162411) (lf 6241394717) (lf 6241394717)) (node (lf 279253966913847318) (lf 123158724870216) (lf 279253966913847318) (lf 279253966913847318)) (lf 119311039013063) (lf 7181459491))) (node (node (node (lf 1237127) (lf 13429720636300764741676) (lf 1237127) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 1736709) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311931) (lf 14027432137)) (node (node (lf 5570207763) (lf 1876149) (lf 5570207763) (lf 5570207763)) (node (lf 8560081976655523119240) (lf 12214255633) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866543) (lf 52232909905947)) (node (node (lf 88520954929301) (lf 3227907) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416622121) (lf 117659824472116) (lf 35737416622121) (lf 35737416622121)) (lf 125907840311491) (lf 123710025195679)) (node (node (lf 2214846487) (lf 3162431) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558569) (lf 119861129461846) (lf 35737953558569) (lf 35737953558569)) (lf 58829979639883) (lf 130307497435301))) (node (node (node (lf 368645) (lf 1925351) (lf 368645) (lf 368645)) (node (lf 8412526040113757855876) (lf 16912449541) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557187757) (lf 1761367)) (node (node (lf 86321931657363) (lf 576529479028670524) (lf 86321931657363) (lf 86321931657363)) (node (lf 129205167038635) (lf 15301640209) (lf 129205167038635) (lf 129205167038635)) (lf 4722659250934311747632) (lf 53332555817037)) (node (node (lf 6789122479188201341064) (lf 3293453) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187619) (lf 125356540198966) (lf 3557187619) (lf 3557187619)) (lf 47834057990211) (lf 9371950412022486253726)) (node (node (lf 12819095703) (lf 3178833) (lf 12819095703) (lf 12819095703)) (node (lf 94298575369917379513745432) (lf 126458870415456) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 1053962173398212802) (lf 57731273498697)))) (node (node (node (node (lf 548883) (lf 15638241481) (lf 548883) (lf 548883)) (node (lf 123705863938201) (lf 3309933) (lf 123705863938201) (lf 123705863938201)) (lf 136901614182553) (lf 8707854109071898132676)) (node (node (lf 647175) (lf 1941681) (lf 647175) (lf 647175)) (node (lf 127005338427555) (lf 13422362631) (lf 127005338427555) (lf 127005338427555)) (lf 35738356244511) (lf 119311441764505)) (node (node (lf 84023517438318590189256710) (lf 70927023808577) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11611234469) (lf 119856968712216) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595480224) (lf 123709890928797)) (node (node (lf 120407194820755) (lf 3178785) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685058197) (lf 117660629778496) (lf 12685058197) (lf 12685058197)) (lf 40136939708425) (lf 9445746397716005191840))) (node (node (node (lf 303109) (lf 58830449360938) (lf 303109) (lf 303109)) (node (lf 11476967587) (lf 11274616837) (lf 11476967587) (lf 11476967587)) (lf 270248416591036442) (lf 1827023)) (node (node (lf 139273) (lf 811091) (lf 139273) (lf 139273)) (node (lf 3837174995301750308872) (lf 16643981319) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691405495) (lf 136903761928345)) (node (node (lf 7896026205551422750854) (lf 17249050849) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243495) (lf 123156577386536) (lf 4228243495) (lf 4228243495)) (lf 111063963566275) (lf 69825498701855)) (node (node (lf 10805813403) (lf 3309867) (lf 10805813403) (lf 10805813403)) (node (lf 105015642742935) (lf 136352864600136) (lf 105015642742935) (lf 105015642742935)) (lf 128106595131529) (lf 59930162520101))) (node (node (node (lf 40134926082057) (lf 15906726093) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905424130211) (lf 14630469637) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860077) (lf 6107619411)) (node (node (lf 3422773267) (lf 70926621024313) (lf 3422773267) (lf 3422773267)) (node (lf 1400875) (lf 12885426193) (lf 1400875) (lf 1400875)) (lf 7084410014100092207262) (lf 414381199000682522)) (node (node (lf 88520954929289) (lf 3293443) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783085) (lf 126455917625396) (lf 106114751783085) (lf 106114751783085)) (lf 125908377247941) (lf 140202833862863)) (node (node (lf 4228112411) (lf 3178821) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136297) (lf 128657222615126) (lf 66524279136297) (lf 66524279136297)) (lf 12175328519692063703115) (lf 57731273482279))) (node (node (node (lf 630829) (lf 2089191) (lf 630829) (lf 630829)) (node (lf 30239724216359) (lf 139271) (lf 30239724216359) (lf 30239724216359)) (lf 103916399665309) (lf 52232641372183)) (node (node (lf 117108525703317) (lf 2089087) (lf 117108525703317) (lf 117108525703317)) (node (lf 129205167022243) (lf 15704342545) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421881) (lf 68725718605853)) (node (node (lf 7969822190145161576584) (lf 3244303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405331) (lf 138550679928886) (lf 3691405331) (lf 3691405331)) (lf 98530627489893313900199942) (lf 576514084926357584)) (node (node (lf 1318945) (lf 3162451) (lf 1318945) (lf 1318945)) (node (lf 101717107974297) (lf 139653010145376) (lf 101717107974297) (lf 101717107974297)) (lf 7315497035) (lf 57731273269289)))) (node (node (node (node (lf 1335429) (lf 16712016041) (lf 1335429) (lf 1335429)) (node (lf 8264866511433774596240) (lf 3187075) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9150418326558640242840) (lf 6375989323)) (node (node (lf 9961593105864873607174) (lf 2105553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8486285992611741450374) (lf 14362001415) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823350956087) (lf 136903762043081)) (node (node (lf 118207768879251) (lf 70926889394241) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685025453) (lf 128653061865496) (lf 12685025453) (lf 12685025453)) (lf 4765294659) (lf 9298167940976811278492)) (node (node (lf 981871590655615122) (lf 3195173) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638441930791) (lf 126456722931776) (lf 34638441930791) (lf 34638441930791)) (lf 468418346611163204) (lf 6913040483))) (node (node (node (lf 1351813) (lf 1941613) (lf 1351813) (lf 1351813)) (node (lf 29139809902627) (lf 12214255621) (lf 29139809902627) (lf 29139809902627)) (lf 105015911211163) (lf 53331750395977)) (node (node (lf 1187977) (lf 2072825) (lf 1187977) (lf 1187977)) (node (lf 128105521160359) (lf 17046683655) (lf 128105521160359) (lf 128105521160359)) (lf 106115691372719) (lf 9150593986187843141784)) (node (node (lf 31337759301653) (lf 17249018049) (lf 31337759301653) (lf 31337759301653)) (node (lf 1450159) (lf 136350717116456) (lf 1450159) (lf 1450159)) (lf 55530505183301) (lf 69825364451407)) (node (node (lf 10805813397) (lf 3260721) (lf 10805813397) (lf 10805813397)) (node (lf 101167352037526) (lf 14631469146) (lf 101167352037526) (lf 101167352037526)) (lf 7969930299079227113608) (lf 486445941139456036))) (node (node (node (lf 110512261243017) (lf 139104127639757) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517413531813) (lf 15301640197) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311925) (lf 6107586579)) (node (node (lf 10403094675) (lf 2072701) (lf 10403094675) (lf 10403094675)) (node (lf 58827831861283) (lf 1736721) (lf 58827831861283) (lf 58827831861283)) (lf 1581121) (lf 121510733373595)) (node (node (lf 119309428007063) (lf 3211529) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953460911) (lf 139650057355316) (lf 12953460911) (lf 12953460911)) (lf 8412670172895966150788) (lf 122610245099679)) (node (node (lf 6375858207) (lf 3342661) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023605) (lf 123159932829786) (lf 66524816023605) (lf 66524816023605)) (lf 129206375243971) (lf 468430992672604198))) (node (node (node (lf 1679505) (lf 2089135) (lf 1679505) (lf 1679505)) (node (lf 56628540137507) (lf 10200743943) (lf 56628540137507) (lf 56628540137507)) (lf 106115557138589) (lf 51682885550102)) (node (node (lf 7822230220957683957892) (lf 70377267773502) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1053944579064422562) (lf 16912449553) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691323553) (lf 12839492374438441746460)) (node (node (lf 50031738724379) (lf 3178773) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 14228602938) (lf 1482805) (lf 1482805)) (lf 127007083520195) (lf 141302345490653)) (node (node (lf 35736342732825) (lf 3178845) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184567) (lf 138553766936676) (lf 136902151184567) (lf 136902151184567)) (lf 6241755205) (lf 66527500509225)))) (node (node (node (node (lf 1597575) (lf 1925227) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 1089543) (lf 1335331) (lf 1335331)) (lf 34638710399003) (lf 14027448519)) (node (node (lf 1302663) (lf 15906709713) (lf 1302663) (lf 1302663)) (node (lf 26940786663461) (lf 15033171975) (lf 26940786663461) (lf 26940786663461)) (lf 34638576148511) (lf 136904298930389)) (node (node (lf 100615985488019) (lf 141304359002337) (lf 100615985488019) (lf 100615985488019)) (node (lf 15906349229) (lf 98967321215016) (lf 15906349229) (lf 15906349229)) (lf 5033746499) (lf 53332690034775)) (node (node (lf 4093878299) (lf 3211559) (lf 4093878299) (lf 4093878299)) (node (lf 34638307581975) (lf 139650862661696) (lf 34638307581975) (lf 34638307581975)) (lf 468418346611146760) (lf 7181492323))) (node (node (node (lf 188423) (lf 68726792478797) (lf 188423) (lf 188423)) (node (lf 55528357437477) (lf 12885426181) (lf 55528357437477) (lf 55528357437477)) (lf 103366643761306) (lf 123709085573321)) (node (node (lf 1204243) (lf 2072805) (lf 1204243) (lf 1204243)) (node (lf 101716705222793) (lf 11274616849) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117023) (lf 52233044189211)) (node (node (lf 252219172996694036) (lf 3162371) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 12819226791) (lf 102266661453876) (lf 12819226791) (lf 12819226791)) (lf 112713432342723) (lf 105784551419033653416149022)) (node (node (lf 14832345237) (lf 3178809) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558581) (lf 15705210986) (lf 35737953558581) (lf 35737953558581)) (lf 8560262142083443753096) (lf 15906709733))) (node (node (node (lf 237585) (lf 15906676909) (lf 237585) (lf 237585)) (node (lf 6641602578041397330052) (lf 15704342533) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570810909) (lf 14564368581)) (node (node (lf 29138736029715) (lf 70377133670492) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816082665643) (lf 14630469649) (lf 102816082665643) (lf 102816082665643)) (lf 35738356162593) (lf 122060556427418)) (node (node (lf 119309428007061) (lf 3178765) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953460905) (lf 14228570166) (lf 12953460905) (lf 12953460905)) (lf 56629748359235) (lf 140202699579551)) (node (node (lf 14966595743) (lf 3162443) (lf 14966595743) (lf 14966595743)) (node (lf 35737953443865) (lf 136354072559706) (lf 35737953443865) (lf 35737953443865)) (lf 129207314800843) (lf 15503777959))) (node (node (node (lf 1417373) (lf 17114685647) (lf 1417373) (lf 1417373)) (node (lf 88859811120685952352403462) (lf 12080021511) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7084401006900703232156) (lf 122060287959238)) (node (node (lf 47830433718291) (lf 141304358756543) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315234859) (lf 92369177608216) (lf 7315234859) (lf 7315234859)) (lf 141300197728441) (lf 123709890977949)) (node (node (lf 10404368998033204142098) (lf 3162391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 2213861519564692815892) (lf 125356808634426) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 118211393151171) (lf 123710025113761)) (node (node (lf 87045020344130017658339344) (lf 3342685) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288703145) (lf 138553901154406) (lf 106115288703145) (lf 106115288703145)) (lf 13758980293) (lf 128108608659625))))) (node (node (node (node (node (lf 155655) (lf 136904835915945) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 3178857) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288604825) (lf 138555109113976) (lf 106115288604825) (lf 106115288604825)) (lf 14832738501)) (node (node (lf 385041) (lf 1941737) (lf 385041) (lf 385041)) (node (lf 127005338443943) (lf 12483354682) (lf 127005338443943) (lf 127005338443943)) (lf 1564735) (lf 123709622509781)) (node (node (lf 47832446984211) (lf 70927023841377) (lf 47832446984211) (lf 47832446984211)) (node (lf 7315234853) (lf 109961363914776) (lf 7315234853) (lf 7315234853)) (lf 7121298999747529801888) (lf 139103053766813)) (node (node (lf 120407060603027) (lf 3195163) (lf 120407060603027) (lf 120407060603027)) (node (lf 270246767524872212) (lf 139650460008506) (lf 270246767524872212) (lf 270246767524872212)) (lf 8486466157489772093574) (lf 123709622460577))) (node (node (node (lf 1089541) (lf 59380809351210) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 1187973) (lf 3422871587) (lf 3422871587)) (lf 32439015923739) (lf 1695947)) (node (node (lf 1695919) (lf 17248886961) (lf 1695919) (lf 1695919)) (node (lf 3837174995301750325284) (lf 15436144742) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 69823216672799) (lf 136904298930377)) (node (node (lf 7895918115861830975622) (lf 17249067233) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228259887) (lf 14228455464) (lf 4228259887) (lf 4228259887)) (lf 13356277955) (lf 69825498701911)) (node (node (lf 4093878293) (lf 3195179) (lf 4093878293) (lf 4093878293)) (node (lf 105015777091751) (lf 125357748158536) (lf 105015777091751) (lf 105015777091751)) (lf 128107668906183) (lf 1876069))) (node (node (node (lf 1368199) (lf 13429788191944845393964) (lf 1368199) (lf 1368199)) (node (lf 88255274414894044026257412) (lf 1736837) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 33539064504365) (lf 15101206733)) (node (node (lf 1812127763) (lf 1745077) (lf 1812127763) (lf 1812127763)) (node (lf 8560118005452542083208) (lf 12215001142) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866527) (lf 423388948615282762)) (node (node (lf 84122774184073) (lf 3252619) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416605737) (lf 119858847760436) (lf 35737416605737) (lf 35737416605737)) (lf 117111747322053) (lf 123710025162959)) (node (node (lf 4228128799) (lf 3277119) (lf 4228128799) (lf 4228128799)) (node (lf 35737953558553) (lf 123159664394326) (lf 35737953558553) (lf 35737953558553)) (lf 58829979607107) (lf 15369543845))) (node (node (node (lf 630789) (lf 2089195) (lf 630789) (lf 630789)) (node (lf 1368103) (lf 16912523388) (lf 1368103) (lf 1368103)) (lf 106115557187741) (lf 52232641470535)) (node (node (lf 99516071190675) (lf 16980484285) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816082649251) (lf 15302008932) (lf 102816082649251) (lf 102816082649251)) (lf 4722659250934311747616) (lf 68725987057755)) (node (node (lf 7969714099905612644488) (lf 3326221) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187603) (lf 126456051843126) (lf 3557187603) (lf 3557187603)) (lf 56630151012419) (lf 1843297)) (node (node (lf 14966579351) (lf 3211601) (lf 14966579351) (lf 14966579351)) (node (lf 94300641436780481776779288) (lf 128657893703776) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 1679437) (lf 57731273498665)))) (node (node (node (node (lf 548899) (lf 15638241449) (lf 548899) (lf 548899)) (node (lf 123708011454621) (lf 3342701) (lf 123708011454621) (lf 123708011454621)) (lf 7084382990303170461848) (lf 1695823)) (node (node (lf 385055) (lf 2105577) (lf 385055) (lf 385055)) (node (lf 127005875298467) (lf 13422878792) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956091) (lf 123709622509769)) (node (node (lf 84023517546408279781031942) (lf 70927023611969) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992683) (lf 123155503644696) (lf 12684992683) (lf 12684992683)) (lf 9445602264933327044768) (lf 139103322218701)) (node (node (lf 120409073901723) (lf 3211553) (lf 120409073901723) (lf 120409073901723)) (node (lf 12148056213) (lf 119859653066816) (lf 12148056213) (lf 12148056213)) (lf 44535120453641) (lf 9445746397716005126304))) (node (node (node (lf 565253) (lf 130307900137643) (lf 565253) (lf 565253)) (node (lf 11476983971) (lf 11275378728) (lf 11476983971) (lf 11476983971)) (lf 279255615845777434) (lf 1712209)) (node (node (lf 270353) (lf 811059) (lf 270353) (lf 270353)) (node (lf 97318121824421) (lf 16644104312) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405487) (lf 8265118743802991411352)) (node (node (lf 1253401) (lf 17249050817) (lf 1253401) (lf 1253401)) (node (lf 11879702699) (lf 125355600674856) (lf 11879702699) (lf 11879702699)) (lf 1613893) (lf 52232909938767)) (node (node (lf 10537361557) (lf 3178801) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552431766) (lf 138551887888456) (lf 855785096552431766) (lf 855785096552431766)) (lf 128107668971721) (lf 55531981545509))) (node (node (node (lf 79790579942186610048679940) (lf 15906726061) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413499043) (lf 14630821978) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860061) (lf 5839151171)) (node (node (lf 5570256915) (lf 16712016089) (lf 5570256915) (lf 5570256915)) (node (lf 25841543503907) (lf 12886089792) (lf 25841543503907) (lf 25841543503907)) (lf 9371810785588751483038) (lf 423388398255423514)) (node (node (lf 101715631349911) (lf 3326211) (lf 101715631349911) (lf 101715631349911)) (node (lf 11879702701) (lf 128654940913716) (lf 11879702701) (lf 11879702701)) (lf 7822338331541218279556) (lf 140202833862815)) (node (node (lf 6375596059) (lf 3195205) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136281) (lf 136353804124246) (lf 66524279136281) (lf 66524279136281)) (lf 120410416455883) (lf 56631493189671))) (node (node (node (lf 9887797121271134814212) (lf 1892559) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628003282983) (lf 1187847) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021037) (lf 51682885648454)) (node (node (lf 117110136316053) (lf 70927023595583) (lf 117110136316053) (lf 117110136316053)) (node (lf 837765199746654370) (lf 15704662122) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421857) (lf 68725987057741)) (node (node (lf 7969822190145161560200) (lf 3260687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840803) (lf 139650191573046) (lf 3959840803) (lf 3959840803)) (lf 98531217821735768159698950) (lf 576514084926357536)) (node (node (lf 35736342749209) (lf 3227987) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614297269) (lf 126459138850916) (lf 136901614297269) (lf 136901614297269)) (lf 5436448837) (lf 66527500738633)))) (node (node (node (node (lf 1597573) (lf 15638012073) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773776) (lf 3219847) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9150449853405299277976) (lf 6375989319)) (node (node (lf 1302673) (lf 2105521) (lf 1302673) (lf 1302673)) (node (lf 8486322024707362447494) (lf 14362402902) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823350956079) (lf 119311441666201)) (node (node (lf 100615985504407) (lf 70926620958785) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906250925) (lf 136349643374616) (lf 15906250925) (lf 15906250925)) (lf 5033730115) (lf 9298154428528259072156)) (node (node (lf 1286173) (lf 3227941) (lf 1286173) (lf 1286173)) (node (lf 34638307680295) (lf 128655746220096) (lf 34638307680295) (lf 34638307680295)) (lf 360328107062231048) (lf 7181475939))) (node (node (node (lf 1613957) (lf 68726792478821) (lf 1613957) (lf 1613957)) (node (lf 55528088969251) (lf 12214902838) (lf 55528088969251) (lf 55528088969251)) (lf 104466222637226) (lf 12396576851988690042896)) (node (node (lf 1319057) (lf 2040037) (lf 1319057) (lf 1319057)) (node (lf 128104447402121) (lf 17046757502) (lf 128104447402121) (lf 128104447402121)) (lf 106115691372703) (lf 9150593986187708924056)) (node (node (lf 18143619768329) (lf 141303956119745) (lf 18143619768329) (lf 18143619768329)) (node (lf 11745452199) (lf 138549740404776) (lf 11745452199) (lf 11745452199)) (lf 11953832472922519257092) (lf 69825364451359)) (node (node (lf 12684894365) (lf 3309873) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552431766) (lf 15034122336) (lf 855785096552431766) (lf 855785096552431766)) (lf 8560226109437932765320) (lf 468429893160960036))) (node (node (node (lf 6198790635083801870468) (lf 139104127639725) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905692598437) (lf 15301910628) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311917) (lf 12470404365078690807826)) (node (node (lf 10403111059) (lf 70926889492573) (lf 10403111059) (lf 10403111059)) (node (lf 10994520702001000833058) (lf 1736849) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356260913) (lf 122610245001371)) (node (node (lf 88520954912905) (lf 3227913) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751766697) (lf 102266795671606) (lf 106114751766697) (lf 106114751766697)) (lf 8412670172896167501956) (lf 140202699612367)) (node (node (lf 10805829787) (lf 3211591) (lf 10805829787) (lf 10805829787)) (node (lf 31339638497305) (lf 125358956118106) (lf 31339638497305) (lf 31339638497305)) (lf 129207314784459) (lf 57181517430822))) (node (node (node (lf 1286277) (lf 17114685671) (lf 1286277) (lf 1286277)) (node (lf 56628540203047) (lf 10201653272) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472885) (lf 423386199232135190)) (node (node (lf 7822230220957885309060) (lf 70377267773502) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1417261) (lf 16912621692) (lf 1417261) (lf 1417261)) (lf 141300197744801) (lf 123709890978005)) (node (node (lf 50031738740763) (lf 3195157) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 117660227125306) (lf 33538661834789) (lf 33538661834789)) (lf 118211393167559) (lf 123710025212065)) (node (node (lf 53328528777241) (lf 3195229) (lf 53328528777241) (lf 53328528777241)) (node (lf 101717107875993) (lf 139653278580836) (lf 101717107875993) (lf 101717107875993)) (lf 7315497029) (lf 13282128667113555558440)))) (node (node (node (node (lf 1335443) (lf 59930565173323) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 1106053) (lf 2617548835) (lf 2617548835)) (lf 33539064487963) (lf 14966989007)) (node (node (lf 1433735) (lf 15906709681) (lf 1433735) (lf 1433735)) (node (lf 31338833174565) (lf 15033491552) (lf 31338833174565) (lf 31338833174565)) (lf 69823216705591) (lf 123709622493337)) (node (node (lf 118208171532435) (lf 141304359002305) (lf 118208171532435) (lf 118208171532435)) (node (lf 8707709976289488486564) (lf 100066832859176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570617411) (lf 53332690034767)) (node (node (lf 6241361947) (lf 3227943) (lf 6241361947) (lf 6241361947)) (node (lf 279253966913945638) (lf 14228717640) (lf 279253966913945638) (lf 279253966913945638)) (lf 114912455614661) (lf 6913024067))) (node (node (node (lf 319495) (lf 68726792478765) (lf 319495) (lf 319495)) (node (lf 55528894308389) (lf 12885991488) (lf 55528894308389) (lf 55528894308389)) (lf 104466155389082) (lf 14027448521)) (node (node (lf 1543675923) (lf 2072789) (lf 1543675923) (lf 1543675923)) (node (lf 128105521225897) (lf 11275477032) (lf 128105521225897) (lf 128105521225897)) (lf 105015911309487) (lf 51133398278219)) (node (node (lf 252215324504653832) (lf 3187075) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 1433767) (lf 105565196386356) (lf 1433767) (lf 1433767)) (lf 117111478853827) (lf 123710025195735)) (node (node (lf 14832607389) (lf 3211577) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813353) (lf 16644735096) (lf 31339772813353) (lf 31339772813353)) (lf 1663051) (lf 15638241477))) (node (node (node (lf 368657) (lf 16980484301) (lf 368657) (lf 368657)) (node (lf 8412490009117514285188) (lf 15704563818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 95507501207548606221221916) (lf 14832804037)) (node (node (lf 29139004497941) (lf 70377133670460) (lf 29139004497941) (lf 29139004497941)) (node (lf 129204361732267) (lf 14630920282) (lf 129204361732267) (lf 129204361732267)) (lf 35738221944865) (lf 120960977551514)) (node (node (lf 101715631349897) (lf 3195149) (lf 101715631349897) (lf 101715631349897)) (node (lf 7084346957107568115856) (lf 117659958689846) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 47834058006599) (lf 8265145767599913156766)) (node (node (lf 10671579287) (lf 3195211) (lf 10671579287) (lf 10671579287)) (node (lf 66524816023593) (lf 138553095848026) (lf 66524816023593) (lf 66524816023593)) (lf 129207314768067) (lf 127558852591782))) (node (node (node (lf 1679517) (lf 17114685615) (lf 1679517) (lf 1679517)) (node (lf 96218610196643) (lf 12080701492) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697964) (lf 122060287959190)) (node (node (lf 30238650343447) (lf 17114587327) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288703013) (lf 98966247473176) (lf 3288703013) (lf 3288703013)) (lf 106115557105825) (lf 121510733455565)) (node (node (lf 10404369013426501156891) (lf 3211543) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 270246767524986916) (lf 126456320278586) (lf 270246767524986916) (lf 270246767524986916)) (lf 127008023044291) (lf 123709890961617)) (node (node (lf 87046200935750735069642768) (lf 3277151) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288703129) (lf 139653412798566) (lf 106115288703129) (lf 106115288703129)) (lf 14832738507) (lf 16712016103))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x28646408cb1946a043c4bf8943130e05ec6588ca987d60ed2640c067027203e41cd8c80993f32b45184c95870628c2641ca2314361d2462b843f03d60cec054425987fa09641614c819492099c016802b1902320c52c8383146232366428c8b918a2952642c79518f5320e01780291922290464a8598990328b401780291006296440b8a410b321f3c63d880f14a931fe1ae82c298f700bc01687b693431d4c34249818dce2382270c35d0591024e2b087d080cf099c09c81cb01f2019c2708103146a024c530898104ce07b46598a39076a0ee41fa8487098628f453481fb14a2267e47c88f30e361cc44818909149a299437d899b8c821e3a4c0c4df196628e2397c4870771024e51a87e104ce288c50d87eb0fea296452087df0af221b443880a914d2024c397832d077212dc51e8947921a23ca397ca210006286404a827d12da15be509899e81271fac52c826710da29a4031800300022864049873904fa26744a1898702fa193464f44e180ce099c09c81cb01f2018c0008a1914921384530856f146a043c642897f1462250c4c38caf02f515be13384e114c209c463f8a5889c31fac6458a5889bf10941dc4067827200b401482ad0ade040c51a81ed039605c407c8a231436018c5108003000228641928067147205ec4c3894312d625fc4ce809504fa183c4a38c9718f607ec5268a5d14a2109421f82eb01521d140f544259446286c26084bf0151019e192856f020628d4212812f1436288c013829b00ae072c07c806700c62884017802d0052000450c872f012a25a44b5893f128626344f284e1130e05f44c084dd09be07ec2148a510c7222bc2ce87b71482291452a86490d3632a24c0c26700c6288451e82010e3a23c453484b907711cbe0e5872f128e137426f8429115e328a4a3c325039601940318a210002325c0be8c8113091cbe19280630006000450c8a5904fa266c4ce893f128613844c3817d0e5e23c4646456f884a04e40e58063000228642b7810f12fa25fc4c08983127e250c4a3894b130e25b44d08c8302f532ce6428cb1946232be1b18cad805a00ac1c14cab948232962bd8c8e99072924510802d00522864652826f012a0ab44d78c7d1482320c26e812f1436288c013829b00ae00bc01684df03f610a452888af0d1e19243db8a55148a32a64068ca78a9616f2652c02d0052000c50c827d064a0ab2650ca61005a00ac644c383190d15be07c81cb04da09c452c8a491922290463e8005944200bc014800514323222212c425194215bc3f387eb14aa22dc530456f827215ba651c56b0fa1328621281cb0652099c09c80631442000c0008a1914b2327413e899d133e26844a189471296261c4b6898302fa0254087872f0c9a15bc64fc7e10fbe15643374c9d94b2099c09c8103149215bc6458a6118ff31fc52087f3116e2952649c74b0f21322e3f087f518ef29044d5c57b0fbd15be01680290559109e50989d8884b072c1948c77084e109407c806500c628840018001143226ac0be856f192629243268c8b192e02544b58943134e0b6464dc79d116532662b18598992f1934397856b0cdd322e51a832904ce28840018a1904fa266c4cf893f128e25b404a860f0e5e322a64ac5590fbd322e5118a1b09c20ee447a8c8a992728d4194826701f228840008a190cca043c4be8981127e251c4b680950c1e288c50d84e1077223cc645ca6909961324054456f80c6072c000832918ee26ac0be82a3084a03e4510802f0052001450c810304e2292452c8c8b012a25b44a389d90ade16645208c918af62914647c6890d01322e0818271054603e46458c7d1481322e5248a590af6322c47c8c8d90da29a2645c71b0e3e1a0c3478a50991302544b6894713b215bc2cc4c87917628c2640c93f135e0d2a63ec02f005232024d5c2a3065201945108003143226144c3898b127e250c4a5896b12fe26744d5809505b231f463d4c8587de0ed263ec2a301f200bc014810304e2292452c8c7d1902290263ec9af0af631f4641c06514420d2a270c9af00ca2884270834a86fb00b4015837c99031664308859c98ff15ec40287de98fb07ec2708a51185a1a3c53487490d0531ee00180011432043c13e856b18f31e743e84c7780ca018c001800102f60b5c63ac98b142226aa639c36308960dfa638c361077e0e0a637c7950f69318e3158c6298db0d04635c86f015131a648288f298cf1e5c41b882498cb20dc6304c63868202a2630c4551212237a62fc1890322063c62f802505c20b9c04185cf0151317e0c4818f0ba6176404182dd015131762ef82ed0049316e3cb882c98b3189c36c4c57898e13140544c5592362402629c27504ee3086610801098a3060421c4c4f81b60e0a626c1910db9312e08183a0989309c41cf4c4791fe10e2622c7590eae02a2621c705010531061198230987f21fc43e80a8987b25ac61dc06f1286257a61cc93d002130de2ef8832986b0044037893d142a257242bc8610105215642b8855010530ce2ee8c318eae1b62617c463087130b624f88f29857115446f4c298af619f2613c571184b17642964c23886a1b72610c0951282285c4b54c1f928630764b5809498370a1405480b5016e2aec60cc3f702d9305e08d8680982b15ec609c2890fbd30461ea8b58981f30345ac83d5167530361e183c9167d) (ReplayFast.packedGroup 6 0x23c261fc3fd187d1dae01780290e361dac522867f0d0a1a242ac8cf6940b320c07c8d1c92e728144a8c09512a225ca68ec029005629841e7814303f629445248d1f14d2125468e4d1f999a291268ecccf1489346e225842a9a3323d433685989a2f06443704d15999628d2659ccb31499344e29385849a2312541d98a3499f7216c0414ce599ca19fc66bc71b11e9307e5118a1b0522335c054406780ce03e460f8103146a320c5308cfb090e261c1ed83e11462334451e4d0f84ce0ee2686c85f1155342e42d88aa90af217c42b4d0989723342683cce3148934163ca88b29a071e543e84d018f2a1f5267fc4ad076533f6261843899e729a466fc72711e9307e03380f919be33cc60f8cfb930e0f6c1f08a31147a334425c8a6911e633e648288c114c933de2cb8a40983f121c60f8cf587760eca679ca6119be292403380f9130e0eec679868b148933ce5118a1b0cfe1a041da83b303d218a4678c33d015133be39a88f899bf337c51a4ced921633ae39588f099d31a3c33f4ce78e7e19fa672c90519c722fc5324cdf80ce261c1e083cf146222ec5304cbd918e28c2658c93914a1261650a8984983f019c4c3c02b0052050a4a1c1e909a113f63ad80a889bb1d244804399942e261a09cc92d14a1019e0e580f90272019c1cc810309ba28f451a81ed1286294427e8487097229a43938c1f14c222d4532890711e9307e393890b11e913f651e8a35005a00ac01484fd19a228c41c384410a1614341f88343191113f651a8a3d183e05c46588a39076613f421c4cb19962299260fc171125e307c5188cad06c6107451c4943947a28d40318a2100021d9c100898d127e26140bd817d128612e45348731197a337c5304cbd897229a42438cbd14ca337648288f4997b00b401588c119b932c60168cd118e628c264ac73111e9250e51e89431469307e23b83e90a15250e016802b19a2337226ec399020628d4033813901f2250c26e84d9183d32261528a2c983f121c016802b00520e1c1528a31183e28b24a1c139005a00ac4a18a61116a299445d8cb11461250e4a18399020628d45118a1b191229a426484cb10e602a24a1c39901f204e40818a3503f629444a18a69005a00ac6448a61192a28c445a8a65196311541c34c9587de0eca644c39902e232c45224c77888a23824a1c9271446286c480874d0e9e31da211c7510bba1b8220ec46908710e66211848701f210744a18a3d073228d41fa83b2873304e4016802b07323222641c8b91489250e52480f903f629444a18cbd14d1250e0e5806300022864247849502f6043c4c38a1712fd10762118a49083a2964530848703da05c407c8a23143621c4437886d015229a40f5871b0e9623c44858a50883b298424380670272072c07c8943147a330c516841d146a0fc41d9441d8272019c5308cc3145a03e40e58943073200b40158c95147a121c0f683fd19061074534849f1472118c61fc35d0a0d107624381ed02e230fc5268c87083a30bc51c4c3f9446286c3a986dd0dc21a140f5852b0bfe188c61f85e2990f0ff40f68c8719c30d742874c879206247c4c08a64990728f424381ed02e2288c50d80631442000450c8a510402263449f8969130a05ec24f849b14d202543a4892b0c1e07ac28783510151250e24381ed005a00ac01484dd03f613645288387054a28c45168943146a307e1f583b2928705c40318a210002286424a8489092229a451c817b1906261c3078c1e8847108c53081390396018c0008a19190e043c4bf8943130e05ec66fc02d005622ec66eca3106c60e0a66dca5919b30a241da4cd78e9619fa643cc8719ab00b40158ccb86c20e0a663c4b3185d32f63488cca884729240338139039603e40318001143232f451a810f12fa25fc49f8943131a261c0bd8cc708462962669c90b0e4223d2667c1fb121a294447a86870e3619fa211c423199e28b2668c3e90765333e66087f5148215ec342886d0e3623e45344423851232a45188363084533363438ccb8e9219fa211c02d00560a242114cc79492331c664ccc31459331e0f680631442320451e820107e2331453484b906ba24a42874cc5921623ca661c7eb198300b401482a8997f1d543424cbd873e0d8465dca31196f231c5224c8183f6137c5284c7b99161f8c63d499f8fc6322a26fca450d0e32dc33f437d86ba144212cca23143609643ad875d015109663ee868480cf04e40e580f900ce0964081837d01f2019c12c8103146a28b4640826703da32a41dc83b514620fc41b18a3d147207ec26f84c314a2267c5344c818272019c12c8103146a28b413380f91901108e6548c94875f0fe41da437d946a28b413380630006000450c8487065a09e44ce8943130e05ec211841d06fa28c41f583ae996307ec4868a5111ea1c6c3988a4d19431bdc36e4c81995a32a4518425980ce28b41338139039603e40318001143232c46408a4900ce04e41cd839d04b2328265ac40909c132ce3a9890098ef21d405442598fc228b41338cb314b232d451e825914aa1fbc63b42598fc200b40158258996b29644368cb499671f84133802d00561f8c3f48a55148232cc51e825986ba096464a4cb988f2020a659c1ed03f62944347864919661e4465bc749196b251c5344cb39206249c4798a689903019c51682670272072c07c80630002)) (q (ReplayFast.packedGroup 6 0x205c07c8ccf146233dc0008a2900aa05ac0748c7b02da06d42128a3d1a220f0c51a8c8d0a7e306c2dc4c8d9436009c6464c1b999e28c463d8c99149204e467b8c1b14a20004514805501f205b40b581b5084a28f468883c3146a08140f68a231436348466d8a591a4a242c53484b91202348c1db4d25990a1dc452a862f194d344607c8d249837000451480f900aa333c5188cf702d603a463d8a1b004e1f8469383c3146a306c2dc853f191b32ac0124c1b999e28c463d8d27078628d40008a2900aa03e467b816d02d606d46888425147a08143f08a1b1a422964646861d06ba306c1644d27800228a402a80f9199e28c467b816d02d606d46888425147a349666a8a3519fe32be6578a389a4718ac19f8c450ebd34463f08001145203e402a8ccf146233dc0b68c7b040e344452c8d151a43288c50d857901520a1c19a82c8884b31ec1ea84d51446085c66a80a5084a28d267bc00119ee28a268ac6490b7534463248c8c9933333c51880011452015463d80f91446286c34b8d1502da1a0433f857703ba02a46888a3d1932347e1e18cd49a23288c07c800114521a5c02a8d1502da05ac0da867f03ba31ec26a82170e9229a44a384871a21347619f82c89a2b00045148ccf146233de016802b07760fdc68a4ce5866a22aa667c0011452333c671c6a31489333e0008a290806015407c8cce99b71c6c5118a1b040a0844528872714d2318c4804ccf82d603bc5224cc9902e0b2a65ec24b196709fc163413982722912655c281076931b663d80f91446286c3f48a5905120edc25b8c6c99171a045208559197a29043f78c8a940b1fa465e4139827231ec6558139077631ec0008a2901f228145248cb30d4629044638c8194620f0c6408cc199b628d265ec02f00521662659cc7b140a292409c83bb01f2231c51883c3146a32cc5208cbb9902336a659c13918f6231c6598a30940b32f407c800114521a34340855918f600bc0148cbb148216643f78a04997704e463d8cb3878628d41ea8a3d0776000451480f900aa05b427b83b299631d1c2bb8682995728b41ec8cbc993b0eec63d8001145203e40b6816b042203bc51e83d51461326651a84b518360eda09cca451932240c65b8a3119aa28d407c802d005632745248387195e28e41d98cff090e130c51e8a6908aa337c09c8a64993b32dc5188cd5146a000451480f90d1a1a0433f8629084b03e42124c99920632dc5188cd5146a0004514802d00560fcc1fb8a3d145a019c524838708aa2994496891b14a229a4644c72711e1019e63d8001145203e434680670cfe1c6c6444c8d8fc21f8c2de854b14a9322607c802d005600a41c18caf05520d8451c8267146a0ee424384c311ea29a2643c49f19bd320e52e883714a9320601780290fd2326263ec49511e531ee6418a60983f335451a4a198e4e0a92212ccaf147210941d9499f88aa2602152c49511e9018e4cf8a58800303e46418a610002040c51a82a507c60f6c51680631461267e6428a5480c7018c65444df812a12a44b78a11138d0a960008103146a320c53080f909be28f44cf8a6909723344518802d005600a41c38143088207b41d983b907e2099c51682a5068624a4286499f933e2414683499f947a29144cf8a31195e28e467f84ad07e20ee4516826719821fc4502c8c314a9267e51e8cd112fb121c479476b8ac61f4226fc02d0056291465d8065870e115467140058df623aa000c0f9190629845248001000a28d40328a3d07b632bc51c8cff095a0fc41dc8a45145a099c0338cc080cb0f6c016802b00520e1c0a184d9190100166418a6107b63352000cc8314c2001451a8065147a03e451883e9076a00041f18a2d00c70a2452c899f191900066418a61000a28d40328a3d01f228c466884b914d233e40028a3500ca28f407c8a311492334425c8a69090e018c510802b0052000450c88f50286074c3b5810f040225f450a898c80cf1fac3fa8caa80cb320c53083e1149203e4015802900ca29a40a181fb09bd01966418a6107c228c40028a35149203e40158029121a050c0328a5900ce29124a5c61311e1019e0fd8a51199e1a1c243867f07721d1c60f406591e6121c1dc83b304ce0fac664400581f2320c5308a3101fe2814033806514d2292400284df9a3e294212cc3fd19c10016014802b079e292426f8a3d028607b40978a45000a330c4a58a2d090e0ff42858441190e32ca002ca4903da288c50d802714b23294520800500b228b41fe835d1006143c16484bb04b100163fa8c7d198209b4002494b83da0f3c6618c7b145a0df42208463085628e2032c0f91906298451880ff140a137c51e83cf149204bc5118a1b00ca018c510802b0052009c0a181ed191224144858a6514a2080423b8991129626d41be8a2d00ae330c52c8cb1198209b41a58c9c99631f843fa8a410d1e19242bd85ba86fb0ff41be4c89805200ac6418a61079e292407c84df147a050c0f68c8911ea1dac5288a450d0e3392644c02d0052121c1ce849f1472118c286850b06860ff464444df879e2924015802909be29a40a181fb14a21d2448084871901137e014802b079e050c0fd8a511492125426f4a05949228146584cab99562962658ca3d196224a45344c7b915e31ea661c271198532c651e8cb1005200ac6418a61079e240c0a180f90ed6) (ReplayFast.packedGroup 6 0x3716326871d1af5360e05d80b91b05370e0fd89170edd34961f18d25157d370648f81389b7f00840c88d6c9b7b03e41d04db381f219d26d0c64d1af5366e69f8da115ae1b8c6cd892112522bcc57b8acf118e34645614d9b8dc62b5c6d08d3f1b3636cc5678af711c211544638ac29b6723fc6d94dbb8896238a6d9caf7017202dc6d94db790ce2bba6d9cd330a19366e69f8af71b42366c56d8ad70e361b8c05c80b700e601c44818da315e6244c4888acf15c61bdc56f864d1b661b240b88db7158e12e4286867101f236ec1f484829b770264039843f10ce0ee46dcc22f05e136de3268db50d9222cc0b8836106d22b0c6638aca9b6b21b44338aeb0f3a2bba6d9c0b9016e23fc2874d598f2a35626d8c4870882141a6d7c0b7016a0eec1e183cf15862aec3468dad81de05ba6d5c48711e936a641a88dc9b37366c6d0cda115ee368c5798afb1b4f24146d2c71b11e1368e45c8ad69b432b5c04d80970e021c2c3b04d9f86c20dfa6cec5590fa1366e03880750e921d4c69f87149b33046c6454d97847e31ba6cac23f0f6d364e41a87b29b2302ec05a857b100a1a542dd4d8f84e21f4a6c6c3611165362e11f837e9b13046c1f9816c9b0f02dc05a83bb07b62aec6c2c11b02d9360e3f088ab10da216457587e315cd360648288e09aff11546bec23f070d35ee08186709af311041bf4d778dc61e3a6bac7430f1d35ce05c80b507f2338a50cc90f143135c60f887709a4b02e405a83bb079e34926b7c28f0fbd35b62f186e09ad702e405a87e10fe20b2c55f4d6986d20e826b3c0b9016a0fe41654d658ac61f526b1c5350f653586327893e9abf20dc4714d5d9226356e41b88de9ab309c43ea4d4387760e941d1849506c2350a6abc1f501be04f24a0ca17128130f661e80949aab040c3394d53860a0bfc2754d5182060e8a6a7c3610741353641688270bda17226a5c1f3092613a26a4c0df0701351e0fd87709a8b110c2734d4395860ff45674d4187aa0d8c221837e919f233c69fc8bf15ad34f64ae806e9a771e3c69bc71b11f1233e5778af7119e2b8c56b88b91186231c5798ae7158624443cb883711be110422a844b159e2b2c69b8d39886e0b344134d37890e12cc6348afa9a6b11544704d3388822382698c44b11c134a6259850c9a4b0b241448ac6919f233c690cadb0d0e2b5a648c92715f5233e69088cf0ef2240c6948aef15ee2b9c4938afb18ce23c42df87310db22b7a61cc939159d233e05c8c3915e6233c45b8c90987330e46928d2191862b5a688c86d15d530e669480bb016e1e3c38d8aef15ee29bc51180ab15ae230c34388c70d3e1a6c5738adb15862aec5698797106e1ecc3da8d210a6208e41208d3115f61d0c56f864d1a2219c44ae80fd127f24fc61c4d31817202dc4828c6111ea237c5678d2f890e34b6220850c9a57158c3374d298cb22b5a693c835115534963f080b91921348e25c850e9a4302e405b8d19159e237447189050882112c57d850d09662b2a68cc45512262382688c6eb0dda01ba685c2d105aa1b24363817502f2171c2e08c3493bb28544ee44818a5217f42aa447f890201f423f4cf98f2a1e5c5fd8865180133de3238d0a99e70fc4671c289059132e623d8cb899b70fc41d84cd5841e1c443c64ccf8c16020c3888862998708246354cc18c0e153a65dc57f19761a14438886f024602a265dc0230afe1f7c4388292996f181c2aa4c9d816e02ec56d8ae30d221e42648c07300ea02ec43188aa98870f5c60dc04d028528165028ba90fe62cc2502c7e50fce2c922d2c67f0b4a1a1231ec1d903ca1432212c707188504e625c890080cf101c108816c80cb31ec07c8425145a019451e8a05079a0f6451a8a311a1229a467c80f900ca28f463d8425145a28141ec8a31079a28d46848a6919a2121c0338a49005e00a409c8a410fea346209cc0f900ca28f463d8425145a28141ec8a31079a28d46848a691446286c66884b5096e02a42438067149204e40008a2911ea306c38d8a51042218f4636c6a90f21281665b8a3100ca28f40008a2919aa2812033cc9100ca28f42128a2d18f60004514806714620f646368a05946a0fcc688406780ce019451e8425145a31ec07c8a05079a28d46848cf914d131b663d80f9198631b2648ca4118f610946488a2c80cf019c5224a0580ca28f40008a2907fe2812033c425145a31ec4638a3107b2019a64cc6490f2532463fa8001145203e401780290b3215645228c8b8d1a1a02032c425145a31ec65b8a3107be00b401580651489019e2128a2d00ce2912640c7470f1131ae4388c6a940b03e434b8a0514b2307e2bd8680940b10945168c7b0fd6109451680f9005a00a45028a35183e0ed2636cc9114b1307e13382a8940b1094516802d005209c4154442598f603e42128a41140a292460f83bb196e320260fccb71462335451a800114520fdc63d84251482281452480f9197528160008a29140a1a345224a0598f6322c51884251482307c07c802f00521a042ac8a0507aa0f0c51e8a3518da1662502cc1f0ab231ec2128a4101f233545028cc0991731ec21280f91915307e0008a290776100c1fb8c1f146110960008a2919c61092646c35d0a1110962128a449837121c25c8cf2884b0004514805501f2333c5188cf702da00b40158425193a08440328a3c884b))) (q (q (ReplayFast.packedGroup 6 0x22dc5df83c30a0a2b5c52389391cd61104233846506fe33ec04182330a921f22282c69700aa05ac0b680db0a0a0e0c11982ca9b5f2ecc5498ad7148e36bc73b8e79177e39ec5e18e3f06ba205c2848d27888211a423384651782020c3228d2711bd39f672f84389cf72404316875d0e92315c1a885090a1e119c10a4e7990321a544694e779b5e2ee449a8bbf12522f0c1ae8939176e24bc5e0890315ae291c735844108ce11944708d5b01061b8c3738bbd176a39bc2eb86d89ceb1c846f04e7185da10da737c71b1bc139b631680a89cd710e472f85069ccb15cc3404daf989e2ecc52380551cde1a5c02a816d18ba1f2c54985050a06205c16482cb04560a6419b8436989f31745ae8bb301f236bc40888c516860d8445b8bbf189e0f0c1d1826706ba14241618e558882371e119837e989f204462e8b5d118a2d0c1b080f9189e2c241e083a304ce371c1ae82c90a0e012c0f68140989f23145a188110d2e015445b8bbf07860d841d1826705920b1c2828233189e05ba6e3c4410a0239aa6d7cc5d16ba2a4c56b8bb90f2a39545df8e65178638fc6e38e7116120f3c6d78bc106ba205c736850903b2110423388df042a20d4739c649115536be234850b1b5e07640924e719b8e291c02a8e6f86ba205c28482cb0592118c2328e678456098a6e3cc5d16ba2ee472a8bbf1cca2f0c3ca8a931cce2c241e78dc71cdb205c1ae8e3f18ba2d74283844108c61f4c4798b4304ce0e5c735c37f04660b0a6e3c1d90a06371a734c71b0cf9399e5dc879517662a4c523869700aa04541ae881705960b24119822b004a15cc2dc852f0f6d39965d98a9315ae24a4731c9010eb621d462b4e6184ce0b0272ace5517653906324820f1c81397e0eb81ad042939762a480829cb308240c781ea9c8b39143e84e578c5e16d262ece5907e233fc62e8bbf15ae2a4c1d88281148e24d472b88b7102a0d74469850902a222ec0db8465042a098c35380590595396e22088de9cb30fc467f81d91caf0fc462e8bbf126a338272ac8190d2a24d44694e538afa19f2725c75b1201317662e8bb315262b5c1f883b1050a33fc09180a905122eec1338e4b173e1fa43e9879d1ca321a45de4e4b98ba2ecc5498ad707e20ec41428cff024602a45238281024200942be82891776392c3f18bb90a82189c2964e4f8dce2372725c3f107620a245dd8a4715260a0462e8bb315ae0a1467f812301520484012857d1c96393613387d29c971e543ce8bb9177a15042ed852c98bb31745e183f107620a1467f8a9315ae24a41ae850f10e607640544e4992522402723c64d17693916456867298bb0fc462e8e3f920624145e0835d08d2142262ec3f107620a245dd8281050a33fc62e87e10fc61fa41ae8bb9173e38fc4784e438c7e16da71fcad7148e1c9c71f8bb7041e24e43248e4199f622aa62ec3b104ce2a4c56b8a4711e21c6c3988bb50fa61f5c3ca879d0ac62ee45de8b9f1c8202a40c7811d087e31743704e418bba1b840c880250a82309a71fcad7148e1c6c3938731176e2ed449c850b08ce119404186470df21e3a71ec3bb07862d0c231850699f7217467d4e3b95ae291c481890b11d638845db4e39812a37fc4d74e378f6a1eec3cc85369c6b0a241d84e3386d2127c2154e31985a23cc717c48f16b138b614783b89c57158c33a4e29820619d26f9c6f11be62382713c4a70e7623d2712c4c118c5388e19d82f09c431c3c38880829c3f1c943b886110cdd387603f808108f9386e0f484ce9c331f8c3ea4e17896e045c1d94e15970211145cb4e1390ce21d446780a89c23245469a4e0f878a38361b48489073d33c60238cf09c17132c4804e0986c60d845ab4c578152315c703c75d1201381655780a89c0707943424e018f2a1e5c5fc4dff942a25a26fec5290bc537ee1b1837e994f130c1dc4c9d906e237203acca715e622d46538af31b3601d43b38933193901d66538af300e201d445c87189bf31e543f38d94994f2b6c6908ca69b071a246144ca795ee366c03880751bda1c646c18aeb194e230c32c8ae70cfa37de3ca8d9c9b07360c57d89050dc623744618ddd15cd37d64618ae69be7068c3b74de98f3a363a6dac36107860e82690cd210e022b5a6c1cd9b1bd2246c4338d8310da2bac6da87d10ab237c6467867c9bdf03e43424de99bd237b669086f715ad37a66cd807100ea1c646f4886d1b6a2bac3e885590cb219f26f5c02101ae35b26f4cd11194f1f8c3f48ae715a61a246534de784ce336a6f2c4070a0d371e0928daf81ae10e2690cd9b017602dc03880751a4236bc3898dc70e2d378e11f83829bc3242c4784ddf9b7a19fa6d7c8bf1b5d377641b886515dd36be6cd80bb1a4202dc03880750e2a1e4457b86e3118e2b0c4818ddc994f1f843f48ca69b0f36bc6c38ac69bbb34d461c4ca7994e2b4a6edc8c30e2d37264998af2994f02ec05a8ca69b8f24b43c84d219b8e37246904dd9891e23ca6ebc865119d37266e48af300ea01c46e3869d116a1c5a6e4cdc915ad37563cb87b49ba70e743eb4dcf92da02526e4cadf1b921cc457d8dc70d36373c5694dd18ac619ca6e7c86d1b6a2bac6e5c7e90ed537266e38dcb15f623c44828dc915ed37363d288b29b97371c56f864d00e201d43378dc90e2e1a6c56985631a2137263858ad69b8f01c403a86590e25) (ReplayFast.packedGroup 6 0x13f2728cc5d16ba00145cf8903125224bc49c8bc317822edc72883bb080e0ff45848b4312bb257475b83611d620a6c56a8a45152223cc47884a50e5602544b58a1712be265475c8ebd11c2116c03785f30bee1dcc2ce813702760e8c1c1821f048925767588ad5148a2a44759895d1d8328544b488f311e2129439580949ca3240c49c8bb712522f0c7288ebf99122eca728cc5d16ba18045df890312522f0c49c8bb7125e2f04758835d15aa291454888f311e21294395809512d6285c4af8e5116860d841e18eb71d663af4470845b00de11042f9850703da1dca75ec6ef11b601bc756c30706fd39461ae8c5d16ba2a4c56b8463187e2314617843717720cec0eb8ead106e39440544ebb8b36167428a85389d732104421806e9d6f1bc475ac45d11c13ace46f88dd08ba116c377806e9d63129c757c72d11e93ab62318bb715262b545488ad7148e237437186ef0dce2ed47358c2f086e081462f8191059a1b6438d875111ea02a425284a705d60b9c04a8bbd004a25ac3cb8513142e20ac4ef85c89d57037c22e83809d53129461e4ea79b8e1f22744c1a9070125960378a0312c9384e398864d0cdd25b635b867e8f0f1b9c5da4601800a31745ae8a9315ae291c204896d126a22d45e088151c262f0c1ae85090a1e1104231846708ca2d0c0418601120e2edc1088b0900b20f04744460186ba2ecc20488d311e2322438d8731176e2ed43c187870db218044554ea58f0e22aa751c8c51685384e40a893508122a4c48088d30c5a0d747098e7383ba143a4b6c409000a2a4c56b8a47126a22dc40a835d11a6142428786910d3222ec2328e5f11f7016421f8e910595141607c83a2800b31745ae84d505362b545228a9115ae291c2c585050776102420383fd177e2c245a1836111f625b45e18e7302060e8425284a71cfa35ec3268bb506ba23c4482890b17822edc2348e9d000939f63938739012a25bc4b48a11142a26444a98053027e050406f82009ce70a6c62e8b5d0b1614141dd8409177e101c58483fd168623ec4b68bc315262b5c7398bbb10120d7473e8e9f920a242c5e08bb708d2330c2864e7d95262b5c693850d19863a7a739cbb3053631745ae858b0a0a0eec2048bbf080e2c241fe8b4311f625b45e18ad7148e0d7440b8e7d120a242c5e08bb71d3a39ca750c51f0fa139f62c58b0912da2f0c6938e9f0d1e192473e88aa9d3f2b5c6274d2795ae291c6934e9d88d2215c107850c9cfb20d473e844108d2237c5e04e7d95ae291c2868e7d041e1f4467d8e9b8f2a2ee273ec5591cd223c2622c73f0cf925b61b0896d02060e8c62283a0928325040084c4f9cfa1432622c10315262b545228a9115ae240438d8d7b0cea193c328864d176a31144418bbb1cee15ac0088c53127a071c50a814112a6014a4b6ca9315ae398c5d948fb9206313c2828409177e101c5848c5d16ba0ff45a183bb120625b45dc8bb306c2162c14d8ad5148a2a4447d8bbb12522f0c49c8bb711e223cc396872b094a025474c8969073a28544a98053027e0374629879f0fa2147c4594e9987461f5c07c8e858ab22766478871b0d0923ee408857b0fbe099c47d496d9206313c40b8505077631745ae83fd1686240c1b0858b15aa2a445d9892912722f0c5db88f311e21294253871b0e5602544b68a1313b23a5c5dd857b0d0a03e47424e978f2a1f44459851f0ad939fe37785191cdf01bc29b896113a3284c4e84e61864e0c941cf4c5785d610da282c35d18ba2d7462b88c51686398458483c10a0a204473f85090a1e11040f68e891cde22dc5df4e95888210da730ce7f00aa31745ae8c57118a2d0c1b08811116e2efc1e1835d1cab142472a82ca939f285c4e74c5786ba31745ae850518ae2c240818e7f0a12143c220846303da2d0c1b083c11d262efc1bf83a31cde08cc7304e9398ba2d74584850908c62d0c1e0850f03da110408188191d12012c0a04c5786ba315a664c8190d5a234a62bc0551cfe31745ae8a470a1211042318b4306c2315c5df83c306fe08cc6644c579032315a748c22d04c53a3e02a81649d1b08bc21b4e8b85e210da744c3611b8e0b2a743c103161139fe4818505189f24a45e18939189d39be02580551612040c1e7814098af015416582c9117608ac1318319061a10da627cc89176d141662e8b5d15262b5c5d98505177615ec4048c4f118a22dc3ef8b43177e099c1b083c311f6315c5e183a301f21a04342868f1cde2eda47dc3a301f21a04342868f11f62edc7378bc2989f2ecc2828bbb0af62b5c73f8c4f0d021a1434b868f06ba1424287846703ba0852627cbb31cfe2b5c549850517763174523835d0af62024284850f189e118c233846503b2049410a801f0d1e098c33e82c30e8e0a1c0544e7f86ba39fa742c7df04ce0e8a73fc90317722ecc2828bbb15262b5c6278e7f178224e473584411d07356c740c865177939fe56b8469126239aa6d7cd5b1779313e404857b0d2e015416485bb050e1a0433e81190c3e02a2282cbb318ba2d745498ad7189e36bc40888c5116e2d0c5df83610786141462b8bc31c7e34746464e7784ea1e843e94e5d90221a5c02a820b1cba16f268ecad7148e1104234846708ca0dfc5e080830466152446f88350f91315e4808e7b0eb6015462b83511a3914161ae8811118a2d0c62e8b5d06c2)) (q (ReplayFast.packedGroup 6 0xa5602382948aab00dc2aa4551806e15422abc0370aad098e01a826284bf00d412f4261806a098212ec03504b934ee05b8e5e9a3b17f46fe4481806e1202661c6910cf924f63ca879f0f420044122893d142a264a635c8af06d6090c3da4c5d83f60f4c273495f837e1c64040848492bb01540b644ed8bba1b62002c00515262b5c2588c6b09d91b0e3c7878904221aca276c95f000a12b45ae84b317862a4c56b84af096202a42438bbb06ba257462e840909e20ff42768bbf1686242c5db8641120a2f044858bb715ae291c36188570e2234ea361c9051782242c5db836115262b5c71d88ab11d6203c15d8ecd0df62ee418f8bbd176a0b3462d88f90d86326a62ec95d06ba2eec4af800509662f0c5498ad7095e12c40548a471a3a2edc3208c5d19862efc4828bc108d2215c28888ab11d6205c631862d0df61e0c5cf8bb50cfa2ecc693c5631c2534764858907177e22d45e04cc388ce317e107851098bb0d7420488b7102a234c4b588bb0d561a9c02c82cb05920c6c733495d92ba00124b6c20b0a2125ae31088aa92bf0014481895d8966216e4be8bc28a0701542dd45018782312a002c35d000a14044818a9315ae140c5df886d1d3e2f0a281c0050a02240c5498ad7081222d42878bc10a062f0c4838cc3176d00165dd8501000a22dc5df885b1786241447dc8bd1781216e2808903116e2efc5498ad710ea21cc48080a90e9e2edc761891108d22f02002c85b173e1404481800517721f8c7288bbe8a030d742808b9f10b62eec00287e118ba2d745498ad7148e257447d8bbf0fde2ee4436886f10e231ac71f8bc312be0ff45a1836111e225ac220846708ca0dfc67d8083046622ac30187c892d72a4c56b8a470a1a080c1048cfb176e22ac390864b176a181462f495f8a022e7c42d8bbb11f621b45e18ad7152631ac4ae850f041207740ec820512da395247dc95d0a022e7c42d8bbb000a1f845498ad7148e1024284850f116e22ec2328c6b03ae081447d495d8a022e7c42d8bbb18ba2d745498ad5148a2a4456b886d10ca31ac497893917862ef40e08bc1176e23cc47884a50e561c8404a8bb512d6063c50b8c2f12be2d0c7598eb712b9216e00287e90fca2efc3fbc8b7177114061ae87f70a0200143f08d268fef0d7442d85010fee0ff45a1840716120eec62e8b5d1a3a1432281c8830a0534765498ad710da31ac5e1863d03ba39b42bd86848fef14046464503910202a40ee89008a031fdc002885b088214042348bc1126a31745ae8bbf0a0638f47418bb908c62d0c1b087e11a391fde42d87cb0b16001462e8b5d125224bc49c886517862f045db8bbd1cd623cc47884a50e561fda735cad71526216c635835d0a0e08147354e6d8b16135414d8ad5148a2a445d9810311e21cec73e8e5d894a23ca62fc439086e317c0c78e6d0db1390602a816e90b7001456b8a471cba3904220846908ce11945e080830fc20d7432288ab10b621346d7cdaf1771390672e8bbb000a1f8456b8a471d3a2efc3f1835d177214347208ec29d3b10246464e5d98ba2d745dd80050fc22b5c5238935177e1f8c4448bb91c7e3974220846308ce11945a1808306c215247534e5d800a24d45df893912522f0c5dd87e31772395444a835d18ba2edc00287e115262b5c5238439086e0cec72e840711e21c6c3908bb50322063c09280a91d2718ac3424e5d8a0e39ac02a8e5d1cf3095c1654e559d7e2eda728c4091cf233247498bb29c7f0f0c7514c4f831e10e2503c731176925a60d6850a92bb20fc41e806e8fef0a6c56a8a4515220ff45a18eb1012a25ac4b48a17142a257c5038eb3106e1fda300c5410a5913f60f18438800b31745ae8ad7148e18045df8e5109fa001471f890512160ff45e08bb716860d742348e9d06c21434475820f041222f437d87770f063b2421c8bb9176a06545de80d70f2e19fc459839d8c9a2eca002c4fd1ca231745ae8005173e2b5c72a83bb080e0ff45848b4306ba25745e084690a1a07b4627820911e6129c1ce495d800a2e7c72a840716120ff45a18c5d16ba0eec27e8e5115ae291c478871b12ba2edc768844108ce13ec23288e101061b8c769c6470f1d3b4662e8b5d000a2e7c27e8e550776101c58483fd16860d744ae8bb711e6129c728850d03da08241cec36115262b545228a9115ae3b345de8c6b17761e7464d87d30fa2147c1ce856118a63b3e06e813c9d9b21ac43480a89d97213442780829d9321544758e211d530b9421b4e559ca231745ae8601177e00145498ad7148e3aa45db835d0a12143c220846308d208445a18bc100b20d841e188df06fe3954119880f10060b045dc8bbb04ce1eb43e94ec783522382754c601177e13f47288c5d16ba2b545228a9115ae291c1ae85090882118c234846708ca2d0c5e0808306c20f0c1bf88df0bce0c1c7588eb711e633b47544dff9bfe0252761c509080e313a731c31105e113f65e18e5118ba2d7427e84071612398c5db84dd17663b0c3268bb51d8b1d0c4804ec39af61c6c4804e63800a2e7c5e184fd080e2c241fe8b4318ba2d741dd8e5106c22a4c56b8a4700b21d9c1ae8e631766040c1d18267189e11041bf8233058a200c5dd8ebd8ac6391227ece51000a2e7c5498ad709fa2ecc433886d1d732ef45dd8e7b8ac631e227ec35d0a1e39ec102890110ea) (ReplayFast.packedGroup 6 0x143428482a707e6099c10a863d07713d863cb8839104d06661b1848f088606627afc23f1bf53d7611f87ba9eb722d47acc8b9178106661c0842b09ca317427380c103320d1407089791b9d3d5e6ea8bbc9eab189468e4f5193ca18da79acf351ea22eda7a9c79f0f4230827a8cf3517863cd4478872117693d3e1ec8f2186c63c827a6c8bd17bd3d2e08d83f307653d2608d81689e6b3cd47a3c8bf17d53d1645f8b529e8719544a24f41891e23d279fc84700de283a79ec2d504513cd679a88bf17be3cee39088f09e732ba45528c3c9e6f1fd45d34f35917e302a799c1fb02813cc63468f2f823619fa796c7a31e57194c4594f2983fa1dca793c26f04d6308231ac6350ed93c966c18ca50c5a079c3b04f2382360eca790c4471e3f08ec1bf4f1d855a0aac10f827c9e371954329817718413c662e589dd1a79342e68584289e2f127c1d045838c56160a78ac8f118153c4e25184a118793c46070894912f53c3e07c83b29e1b05e461a4f0b92f22582784c3d71bf53c1e05980af0ee12b7e56f801d0032006c4fb4f0591ea2f0a781c36311650e661cc817a9e0307f477fc94f13213bf65a3871d16893bee77788f087330e6460e4ef9964e0f645a14ef78c9a19c277acef507be0f5458e4ef596460f6459f4ef39de60f341ec8b3a9de72c741e18b1e9de3397c5ae4a9788862a5a777ceef1de22f543988bc69de31c843938bc49ddf2fb45e9871d17c13bb61b4839e9dd72fa43738bdc9dd31d6c3ae801c8c3f187c31485ba9dcf122422284e49dcb2e045cb848908553b8e5278a771416357450d4ee19dc22c7c1f18b009dc30f3c1e68afc9dbf14a436f4edd96d220dc5b24edb87c601341564ed997da1b9c5f04ed797ee1fc459c4ed583ba0852768c33b067e08c2766c049008a1a02764c6290b113b0e3ce87d29d7f2f9c3738bda9cdb38bc7364eb3891e127c5ac4e2f91ea397c7174e9d9d3a3a9e602883717ed3a7e0f181929d3b30147338bf69d23380473ec8370f6539b65b882a516ad39ae50d8a0b1ccf1e5c3d94e5f893e23d26accbf716722ffc6ac8b6e9ca3028c3b14e3f83ce049a71ec5470b6937f60f3812c98d702d402d4ab797c61b9c5eb4ab382420eca557c9f70dce29c2555c033006e198a553c07f03252a8e3ca8271153f22cc3ea866b8cd60e8a547c22d151d2a6e11f8c72952f0d8c1e88d8a952707ec1ee84ea951f0c3412e4a8b847a31ba543c36118d52a0e4838c8894ff1f8c64240259496009253dca47150d29de51f8a8294e728dc53f4a6794ce29ea538ca5314ed293e5318a72944f29ac5384a1b94be286a50bca43142d28565198a14942728ac5094a1194b62842505ca571415280e5178a02940328ec50049f7949e27da20ec4ad083902a651380a893e7289c4f949f1944a27c2021c031008500e650e80389397009c4e54a1f806a37f202dc03100b5015e018805680b300c402c4051815a0142027c0ad009d014e056805280a300ec028404f8076013a029c03b00a502a650f80a8803b0074054401b803602a200cc0190151009654b8024950f2a4c0124a839516009253fca83004929ee559802494ef2a7c0124a73955e0092538cab70049286e5558024942f2a3c0124a1594fe0092509ca7700492846553802494172a8c0124a0394f60092500ca87004927de54d802493e729cc01249f194e2009204fc09f0049027604e8024809301240124047808e0092021c043004900e601c80249397286c01240a181420092022c045004901be4e5806e8023272c008495b9396256a04aca0301292536501894c93d3280c4f449e1940627824f7ca031401258e5088962929f28444a74949942225224e9ca1113a526d650889b492b328444ac496f942625ba4a2ca131289265e509899692f3284c4bc49579426255a1b9ca1706e527b650b8a0a93bf285c4fb49c5942e277a4d3ca17134d265650b899492ef285c4bb49b9942a26e24ddca151389269650a89a48caf27c432b49b993da195a4b8c9f30cad25be4f7865686e726e41b9496793760dca04ac9710129258e4b7809480df259c037496192c201ba4a7c96300dd00464a78010929b25340084949929200424a2c945002132ee00e8cba98a700fc629493d805a24f270cc7951c31355e1e98d569c77243463e47d98f3a1f62664c40d199138960248e249c2f0fcc70b4d978fce365a66ac93119a9043601e810c869702c41a5434981620d220fec0af03f90806057820083ff02bc0ff40e180560382071c02b01c5091e0168246848700b41214245805a0912087c03d021d042e01e810a84f700fc13d4279807e09e213ec03f04f915b6020856c8a6f00bc29b4539805e14e2028c02900a1013e014804e8c7302cc31c4637816618da029c02900a514ee017853a9bfb0c347484d138092344a660c037198135ce4038d72996f00dc65b4589809216222c1c0490b05161e02485868b0b01242c24553806e154a02dc04300b5192e05d864a81e300cc07840f3806603ca07ac03301e90d7e05c835e842702dc1094219816e086202bc04300ad086e05b821a80b3010c02c4215816e0852631c04918c504960228124824f0114093412b808a04aa094c04502510a5e02382968527011c149412d808a04b22a7c0370a9d03de01980f684cb00d41324217816e085a14cc0470531)))) (q (q (q (ReplayFast.packedGroup 6 0x19fa6efc1991bbe40444798b371e9e376457a8ab10e561cb42508095136e0d2c74b87f51db6230c11f8bf49d2f2bd4396872b156212846e784270e4e2f4459b871b06c62ebc6c18bfd0fd63a5c809c8c317e9404645f8198a01f09c47764ddf9bbe0662806c0e10705402e1b1900a9bbf1c9c38d8363117e2cdc58c8bd107b23cc43468ddf16d906660cc8bb6a01711247445009888610aa803c2d9085d401611a83829a930d8c2248d4883332c9c3ed819911ea123c8028bc083331f6c396872b17822b545488bbf07b20664802c92f1715400e05980af0ee5400622688df05fa10a27ffc8b916853ff625184a118393fee319855f0b353bfe3b7876d03fa17cc77f4ff583ba1d8a78bc84315153c561b48f168fb71f6c78a8b5516862d247fa88f116a93fe647a84a10946238446e876d1ee211347fbc5f318793fd6396872b1fee1bbc37888f3158229f451884a11fea30727fbc8e111ba113422788f30e561cb45608a7d1462128460e8c3b10823fc27facc3b089a237c4218ff09bbf127c6ef4ff381f219fa7f8c8c316953f8e6168b3a9e532b0c00c801d0036285276ccf711bfe3c044c685f31e511f6e78a87db1fc63b627f3c8c317853b6676c8d309fc71f6c78a8ff11fce0f647f18fed9fda2fa27f1c7db1e2a3f8c45c8fe707b23c543ed8eeb1a613f9e3ed8f151fce3fc65968fef9fba2caa7f3cf151fce3faa35ec42b0d7a23d27f6c8b9176d3fae2258f5f1fd32f8c4618bb69fcf1f6c78a8fe71fba3e765268add1f393f9e7ee8fa595ba2a645268fa49fcb172c4f1806f14da00427f1cbb51fbb1b9c69847db8fb62ce45e18fe307b23f720e5c1cb018e05f27f1c7db1fbe3c527f0c8b917853f7e7e98b389fbb22e46044fdb83a2071c0a04fd98c66157c2cb4fd783aa1c9460e4fd58f2a1f9c3db4fd388962f0c7af8fcd91862fda3edc6b91e2a1f6c7e68b2c9fa334c446f85f91e423f3c0cf842a9f9b2edc7e683d911722fa27e7c6f3129e27ea7e6c44b15c229441b18d3111be3a247e5c5f90de627f4790806e8fb71f6c4794fc98036280a7dbcef307b63edc57e4fc5818203827ddc01b149d3ebe5b58fbb162d261e4c386b91f5e3e745308d1f9a3e28d24c3c6b91f5e23d4698871b0e4e1da47ce898714923cc45144f0b9e1603827dfcad5148a1ae45df83d91f3b0d8c2258d311d6e10ac47a86ef0e5a3e723edcf150fb62c9c7df88b9166918d637786349f7f1ae476783db093e123c25084a3164e3e5e2258d3111be1bbc75b8b1f15fa3edc53c8a2d157a3e5c61d884311862cba7dbc71b0e4e3cc45944ecf94f22af424784a10946112c7db8d311d6e237c3778ecf11e13ede53c8a2d157a112c6988eb711be37ec37783071e011f6e78a8fbf11723edc1eb848f093e2b5c5ae8b8b16121f6c7e28bb29f8f02fc32886709e0330ec7808c1c9f8b1c9c2478ad5148a3ed425084a3089634c475b88df0dde3f1461d8f969f8b210c3fb4fc3801603827e0c35b11553efe78a8fb71f530f641eb8fa9177d3ef631987709f53127c5b58b171f762bc45568a61091e1284251844b1be63e5c69888df0dde3ea461d4fbb8e361c9c7988bce9f6f3e647db8fb991722b527bfc8b90fed3c063958f7112961bbc7808770800300ac0148001027d3b3e250849f09460d8c39587270ed2258c60e89871316260c61d82fd085a05f47bf8ece9f6f0d8c6568fa51f6b22e45484fb38a961f227d8c11b02d53e667cc8faf88962b547af8fad91862b927ccc363195a3e646988fa5007a00ec0a08fab8ed223c27d4c8431f3d3e9669886ef1d6e12842518f2118763e8e6758c1c9f3334c43778eb71f463e6453a8a29091e12842518fa49f470d8c3938fa9195a3e8a7d4c041007a19d27d1cd310dde3adc7d14fa7846a30d27d1c727091e12842518fa29f3334c43778eb7091e12842518f9914922a547d2cf21187630743958f969f33123c24f84871f4a3e645448f4b15013e9651e8f4b14693e761b18f210702253c060898b02f93e6624f844b1f3a128c250848f1d6e34c43778f991f473e5c7d0cf2118753e7e4618bf29f3b2d747af88c316c93e6e005800f0cad3e5e4c78f9718393e6625084a30e361cac7988c1d177e3d3c61d4f97929607f43b84f95930a34f27c9c6991e5d3e46356880511a53e3e39c88f09f1b204c4694f8b9e462ca27b8c72b1ee13c5678a8f8996a63e1e45f8b429f0b1e5c5a74f838f361e644a04f159e2a2fac7c0c8bf176d3dfe063810e8fb7102c34c88d31c2e046c33f868107660ed43a887db096a006c14a4f7d888631727bdcb9d09122dba60fc697183d3de614785811ed93dde05680b105593dd60b886dc8a37146c4594f738dba05c42154f7192961db263ac17d18ea0b627b4c6950b793d8e2218f3583e6139a78ac3631e6a3d6c7b18bc1166e302c60383d91bb2230c5fa823f1ebe111c78a871b0e5a1cac3938f689edf07742864f6d803a00640234f6b904e17b44164f698fe22f4457a8ab111e630b42508b6d1bfe25444d789db1e620d2c58c8edb175e3a5c6c18bfc9ecf01342ce4f639ec63d9645f8bc29ec722fc56b8a47164e291456a8a91177e0f6445e8bb9047e1fc47af8441088611242238b8b11e21cb439588f3185a121c250841b16ba30746ff8c3b135e3d845de884b11d61c1c212835b0696) (ReplayFast.packedGroup 6 0x5c00a8013102a362c50150ad8c4a1b7a855c0330062081408b8164a153086c109877b214f076c4804dd583ba085a429c2411ba92146429885101054296138879f0746041c4a2486380fe01f443150a38fda1f52850c8130b79427e2b4856b184142762938588a1371c94714509988720c3c21f43298652089416b509788b207d427550958f6a424e457837ea1230774109508f898610da846c5e90a6d3c66571801b003229c2291c8b30d921b34291881f0e6a17b478c508b8dba1b840df85ff0105422622d884311bd421e3cd8365116542160208c3b20f9420e45983a1073e1e7c07d80ff18a5420649584dca0ff077c092507d8c2e075460e507787420cb41d1455b8c9e156c339506d85120fe4163504181ba0d9c1c04f5780aa16e202dcf5708961f6c836805a9f971a7c5df4faf80360074022405b8fb610647ab88d51f9611fc49c844b093e121c6cd90411f5e3d7c02d8b6a9f5f41043ed84191eae23547e5847f1272366c225849f090e2d9402dcfaf00b641da7d7d0411eae3ebc3ed507b842205ba83cc1bf09054106820907591862efa820c7db1eae1d9c4619040a0db41b47d790770d3e2efc1ec9074a0ef2c5c5888f5f87b23d7a822c64d11653f2e7ab844b091e3f2c81c8b8b1ebe230c5c94fcb9eae112c247849f090e1f6c49c906d208a3ebe22583630ece0f5c54d8faf1e422fcc5508ae51f9541b63b388c3177e41065228f4f20814116822906d1ebd41d67af8bb8a0db0eec1ec850b04222c5a640c641190141065df8ad515223f2e7e588f09eaf3d6c223c7db088e3d5c8368c0717823d3c1ec869f16323524820506da0da341a839c0b3015a1674568506d88820f647af88bd117e2ee2835c73511e13d5e247849f090e3d5c603906b07b23d3c6a48bc12083299457a8ab1091e128424f84a30d361a1c5d78bd10fea013482085630abe373c04a856f136e0d2c78e50418b3616644a590409eaf341c496848f090e22fc45e8ad7148e2e2c5dc823f0fe23d5c475878320d93d5e41a884b1ead41b6286835b1c4141a63988bc880b708441f9850f062a120c0df81bb0f2605bc324805aa0cb191c3c9505f84220fcc0b7504597262d948228b10a0bb0d6c2864447888e301c683c8bf177d335606980f0888f123c3ed83d911e21c6c6838bc115ae291c5c58cd510ae111c7af905e888f2f044968a4515222b541ec848f093e121c1b184410892111c83288bd177208fc3f8838301ba23ac37d90751769341e1ec906d0e360f64247849f090e0d8c2208449088e41a46839013047e1fc41c18f7701b622fc5cd906b12720374839905d20eb1cd47fe8f131f061ed42fb87b6a0e71e24331862f0c9214bc7b38baea0e32bd4837c8bf15a941b67af9012a0d72db45cd8b1912724112834cab120cf22fc548506597822c245ae8b8b125a4112831cbd1208e2c62830c27d06960a9a82fc8bd177123ee80988fb1771404e45f9012a0bb1c2c37b8bdea0b710a482cc22105f20b6282bc22304893f2e698844b11be17e41ec900b1e261cd47e54f4984223d2282ac6e31a61414e4c281ca9e930fcc7a4505184221e324b9c9730e79413e3a587471ed9413601d803f1542412e11f82a8a0933ddc11f8ae4a08b08441f9850a9b37411405b80bb1b361e4a823c2110d263622822c0b701761e42821c041007a19ca028c95300a141062f78f12a07f0ab481ec2a9064a0d2a81dc06f13d5401e4d680c7200d40e61ec83d1173140de3478c288fb73f7c7ff87daa0673d0459f50318ac640be3e888ad0cdd40963789023889e23827f8c9d112c124ee6f986351a791f6e81288d51fbe2d543ed893b11e613545a88ac114fa28c45a48b1d0946127c2508b3b11e21c6c39587271ffa37fc6e78b45132a26bc2b7902f20462bfc1f18ff1168201348188edb1e3a0aac80f90330f2a091c2269035860e237a819c04d0fa215642ae86851e4e03e41b8813f018a22ca818c34b060640b622688de9fe340bc8168b4d16861a2433e85590fa21e547f8502d95862004816502f95862c743f087f50fd62d045a6902d8af632ec6b7868502422852815c83f11bd40a65a5902791862d0a812cfdf1f11408e243849f1e962cea810c6971e5d407e3d0826b0fa5406e29485fd0aa13f7e3ed81991672406c7e98c091fbe0f4449a8b9c9fa70f647e9495792ae258280ec1fb01c1406e0cc8c0b16721f6c80d8bf7152e24bc5ce501b833222f460550198ab63eda7f7c1f903521dba7f5c32705553efe4e88536833306643ed8fbf11e6123c49a8b8a9f7f22e40cc4fb78c9e19ba7d7c02b005a0e127d4cf3115b13e962258d311d6e237c37788431a793e860b5816d036a085a7cec69518513e661eb8d491f413b3e80c86d883333b3c0cc8bbe9f2f25e40704987847e3e7a0cccecf03322cd44c383bf07ae2fa47d78fa911e9261e5df8be9166a261c7ee8bdc9d9f06647678b2d07b23faa767cecf07b22c9c76787db0332235449d84d507b23edc1ed83c311ea12842518f969d9f06647cc8fef0d723b3c4794f9983323e747cc8fdd1f7e2ed27cec19920361c844c38fa51f39261e7cc8986a0373e6447a4f478ab236626efcc010f2e2fca0ccc1991e8e377c478501983c61b7a80bc1fd12c6264280ac7710be21dba808c1af01aa03c26efc1991bbe22fc6034e978d12)) (q (ReplayFast.packedGroup 6 0x442e8858a46a24b0d841de849302120e827d3c23b1f4d0a8e1a18267006200d43f082a3058a28ba891c7390abe19ba6a2c3bd09123512890c33b015221f4178511f935e0d2288eca370cca0d840688a3f077a005c00a801301f204b40ef83a103ca122488bc4391401443e3cc8944a2173fdc51580d1147e005c00a80130d3e43ac5338aab0dc622e468c8a4e9fef28dc7fb8a5322161b8c0098017002a034451f83bd06c2438452790eb14ce29ec88a8a4b02061154820837f1d560e8483b83a30926087c37191151496289450e80370066009c33188c30d36295c52182410fde156c4a08945183a25842af910ea22b00dc01986870cc5442e52380d1147e004c00b801521c2293c45f90f79a32299a877d10114cd3fde0098015002e43dc00b8015002643845278a3701a228fc48b81fb0ece0d841de8375144a287403c8077004e235422a8eab090a0dfc62e8a7b1aa6121c24484910926280421b84391fee1bbc5578c3b031e230c60e90ef1dc53fde0fd8917144a28740138dc311ca1dcc3098ff69f7b1c947de40d1802a004c00b80d121fb43f453150af88161ab4735c9351f191c4e40a90b481a303445194133906e39aa068ca370e2629ac8578017002a004c0998a0301a24472881c44102ff1b8c47040d1a1f608fc3f883c306c2106426a8a25004e2414844838306fe11747d58c3b1a7a25844d8898513a243240bf80dd02f6034445687b70a3214dc76d8e610695432625383a103a623d27d5c8411eba148e2fa88dc82ff0f0c11f836106fe11741c18419130a05fc29189b9818205ea291c90507864224013836106fe117451288dd108225844bc838309aa28742918a5301c202fc83b8ed88a4728ac51280370066005c00a8027002629ec070869f018a148c4fb86f70cc505fe51583c3047e0d843f8837f08ba11041c18905211213545128a1d006600c400b8015004e004c46d90c31eba1e5c3cd879914f617d450d893f187602fc1d09077090e3c0460e84370872294c30782eb04221a7c05481df02cd04ce51b83c3119642bc20c871314d613545128a1d006e00cc00b8015004e004c87d890521921b8c8858a432206294c37786f10dce29ec461866314ae1fbc8448eb11a7a26140bf813314563c0434684a519be292a099ca2514a61bc401386ef002a004c00b8a7b1186295c844806f12c234f461d86e3006e00cc33186e7148604bc35a866501a204cc005800f12e104ce1b08a25143a009c4dc80c5128a146428f85950b3218cc0999116937322b437383610702236c3d98531137203ec7d5813c81a30d8450e80271166421c3cc893f01f603740685103a19228dc8819115223b295c88dc8c3148d43be30790eea233063c36e5115a22a291a88bd077183944568858a430fde0f0c1b08031002e005400980350d0e1a7c5258a1302060e8c133835d058a200c50891138f2a1daa881c6e3006e00cc00b80150026440a888c4a701fe0e82887c5350be21652886c40720f5442e37183c306c200dc0198031002e0054009803506ba205c85a82c5080e099c50983a30206009453d86890cc5442601b80310c921a3c2de50c9a1f61c4c5358a37002e00540098a7b2192230c52b50c9920a005c00a801311c22374844845d108220dc8648a1aa20f1c8447a86c9090e05c421c510588c2253c4e14c8d925e3232857c017002a004c85790f6a20322fc53d50fb802e005400990f7a1d6299a857ca3b21ee28dc3898a330ece29ac00b8015002643ec8579101149d440e3318a7aa2032414225849f06d2289401388df1a62400435e90ffa01617e47e750afa1f629ac24f8369002e005400990af0d221aac5258c4b142542be49b90fb06d242bc00b80150026102450190fb116e2a6c52b50af889642bc46950fd917229ea83dc033006241ea87dc03300620eec1e083c31456298c87cc6ab20f543de3898a6b147628dc24f8a53120e23ca87ad0b5145d43ce28b85c8a1e334cc21c50ef85d602a2876c3550a1943ae45f8a46a1d31e5c45944f189e21e32873c1090ce11c4e3898a33946642ce4638a4688bf253c4e1845e8e27005c00a8013216612f438980250eba3922871c18f21a61b8286dc7591c91434e418843e8e2728dc85990db0e253bfe3a789008e27005c00a801321c2293c1e18361097a070426a8077006600c403d90e31456081449489010e361d3c3ac81e702ca101c5018eff14ce22f445f8a570e26434c3f8823f21cb1ed41bf8835088223aa77fc013002e00545298a25004e24445578df311c223741848efea1c712f4724871b1af5438645c8a46a1b742cc86d90df897a392286dc017002a004c3ac875d21b543762348436a1b727dc3268a4aa1b3118c21b50d7802e005400986e30db22aba7b1c48d1ec53abe2518eaea1ab1a5c33f50d3802e005400987970f2a286c43b8a5aa1a3220c05450cf8896237a866c285096a0eda865c24108a20dfa864ca25002e0054013801310ca23cc4788a11094a42143f18d02a18f18dc0fb8772a18b084428750b5806200d485a50c38fe208fc3da50c1920221d4439874f0151429e6ea90a7042d42fe0f684e6a16721d485950bd8fbe21c414950bb8f321e6c49f50b9942237e450150b784e20a9a7d8c03300623ec285ac35d059542be40590af14ad42ce43980a8a16312cc4928900a15f) (ReplayFast.packedGroup 6 0x22fc53384551ab6286c787848709ce07d48958a6b1a6a318464a9089226721047e7512b80f6132c264887d01513c3e00b80150026292c509807b1e1e29ac1d98e3f124e2402787c767002a004c00b88c7142a446c52b807b144a009c69a8c6121121b8c4208aab0d36290c8958fcf1e1e355a895ca25143a009c3268c950dda448c24b84991879435e00b8013002a293c0188a13118e285451f8a5303f6435c352803700f6115427384870765435e5298017002600540188a13118e285451f90d7221b121c45f8a6708aa317286bc07b0026005c00a88c70062294c72b80250246284c35290bf802a004c00b8a15147e01e403b88d5090a42fc5578d18a17f1154529911b14ae005c00a80131ab6317450d90bf140210dc17580a90bba1d4486b8d34a17f01dc0098419091e31dc0c98a6b0dc61d4c36e4e5781f200540098017142a01e403b8665024e38fc0f281df226227dc45f8a67090a1b7421c86e31a6228ea018d11b14ae00540098017118e285451f807b006600c472b8a5b221a1a7c3468a53149644ac0b280f9022e44c44fb88bf14ce11546ad8a1b22660ec414890bf015144ce88d8a57006e01ec0188017002a004c01a8487075a13941a182c114062a5c5008cdf098629aa898c64d0e3a19c2895c07b00ee054410b81db0765443600a8013002e231c50a910d147d395e00a8013002e231c50a8a3f1cae443655586e321d643da72bd11b14ae1e543f186a30d1a290c3b58a4a806f005c00a801314f622e452788c7142a00dc1ea8a3e806f005c00a801314f622e452783bb118e28541ed8a2b07b228bc88d8a57006200d48958a110fc61e541ae82c104ce1f5401b86a30d1a290c2b18a4a806f446c52b8017002a004c53d88b9149e44ac50887e30776231c50a83d9145e1e54018803507b628ac1ae82c104ce1f542ac910d14a601ec01b803302de3ec455581ed14961b8c2b187731cae285a895c3bb002e00540098a7b1172293c4638a1507b228bc03d91251c69443634f910ca1a300548688dfca0db201c836512580f6447624384b911e629aa88bc11b0d261a02885c6a920f542fe2ee88e10dc6429e31686d89ff7071c0e488f49fef223c4804fd987e63ef608d8cfe9e3f046c3498ce69c730cf414a4dfd867e0a526eac3f30422141a51bc0f919fd274e14a83b892b30ec41dc811b082d255637188dc923308243c5455f865a157a113c227043e0dfa2afc32509c911f6308863885471dcc309863681a3231c53d407b946601ec525910b14a60a8c53580d1147e286451b42a381a20dd48858013002e005423e8a010546157c7fb8a2b006600c448c816711a2059248cc2a3002601ec525837501a201e403b812d1bfa079488e89191201157e03c8077042e076c0eb9131214d0a8e0098017002a11f4500910b14a63fdc51580d1147e0dd403c8077006600c452789170546157c2438a7b12aa445c0b349558546004c00b801514f62aac068807b14960dd403c8077223a23a4242455f946e442c7fb8a2b06c2034451f83bd00ee00cc01883a101f237540b342a38546291a29cc4511e3d1366228837f05ff0bfc27242a3946e034451f807b1496442c5298017002a004c52783bd224a3fdc5158361144a28743518a430546124485f84d90016194408383a30ce219cc39285632256373a26cc917144a28744ac89551fae307402786330abe3ef47fd8fd90eda19bc26c87ef0bea193c4bd89d30a7125665128a1d12ee13647de8e3912b113660fc84d901c20e024acc977002e0054009913301c225641c0513380d2114c1a484eaa17f0dd4068829b0822004c00b801508fa2804151848722163fdc515807900ee00cc01890bf01f2059488bc21703ae10e445f8484a17f28dc0688a3f077a0d841d1827110da296a151ca372216294c00b80150026293c0688a3f122e0ef47fb8a2b06c20dd403b803300620e8407c8e6105460a6c20881651bab07b410b81db03ae3752730c9171b7b114c0fc84e68547034451f8017002a004c151895988aa1a9645f8a66854701ec5258a3706c2034451f83bd2216294c48b83a1020e0e7c8928ff7144a28741c082a309c911f651b807b1496442c5298ff714560d840688a3f077a289450e8017002a004c244844314f611f435286a3149e290c48b84e703f207cc6fd83811dda0e8427280bf053a0a8e1518e6101c225d44bd8dff12b2013c7fd447d8026005c00a8a7b1172293c068837500f201dc20c847d147e110c51b848900f6292c8858a531fee28ac1de80330062245c85f407b9fee28ac068910b00f604646de8a469bab034451f8a37077a005c00a801309ce351422091169b7b01dc01980310d1a059c6ea867e80f7442c5298ff71456034451f80370066005c00a801300f629ac4878a7b0d1a22fc3318a670e2b1b8c69a407b9fee28ac8858dbd0ea6291c03b8037006601ec34688bf0e2a198a898c43912332464242512185d610fa6ded12101a2442c03b82171b7a121c62a512f8c2e1f426decff71b7a28aa890c0d1221601dc10b8ff714560dd403c8485224236f66de868d148d36f60688a3f1fee28ac51b8361077a00cc0188dbd02cd434644090d0a243034451f8a3700f2005c00a8013090e12245009121086d44b6349867ea25715bc13d512986821342893c6e30f1942fe88e90bf02cd))) (q (q (ReplayFast.packedGroup 6 0x284c0198a3f117e299c22a8c5d090e290c8558a4b1cae005c0098015006201ec38a911b14ae0fe452790b58fc61e54859ce4d077142ae51f80150026005c50a8a53117e299c22a8c5d090e01ec85f868902461d5433f4a43806628fc00a8013002e01ec018871507d628545558a5307ee284c1fc8a4f117e299c22a8c5d090e1f2c52190bf014a048c3aa8d0f8b0a1a12521ca43006628fc00a8013002e01ec018871507d628545558a5307ee284c88d8a5707f2293c533845518ba121c5258e570ac6343c70c4aaba236295c00b8015002601ec018871507f2293c3f183eb142a00cc51f8795215644545558a4b0d361dac52150ab802e005400986e30e1643da83dc0f907711c5600b8015002629ec45c8013002e005453d871514a6280c0198a3f006200dc88d8a5700f6289401388bf14ce41ec09783ed142a08fc6cb84551082210c1c3837f1d6e0d9c785507ba0f600c238ac033147e00c400b8015002629ec45c88c7142a105c875869f14ce1c54555507b918e105a82ac11b1e5e1a1434b8584a01b19242da4ff188b23ec637688e08d431cdc47a4033a1f6004c00b8015006201ec1f48a1507e2280c88d8a5707ea293c3ca90c3106e286c435807b0026005c00a803107d228541f88a032236295c01b8a9b140212b401980250f960a543508a2f82460ee2350c07b0026005c00a803107d228541f88a032236295c1fa8a4f0f2a430c41b913b14350ace39688f08067005c00a8013006201ec1f48a1507e20fcc5098665006629ac35082b313ed1a8603d84b921b601ec25c8013024e43441dc42b380f612e488d8a570f2a193484388b306ce1a84338810105651a8603d84b90e361c74480892b14a50ace3e5807b144a287400a80270ce219bc07c909f07720c8414a4033a236295c00b8015002600c403d83f5149e13541f48a1507e6284c1f88a03047e1e5401b90c31f1e1a847ea85f7144a009c01982b302023fec7158675027a15a429b80df1fe11a86018807b07ea0fa41f884d50e721cec019d11b14ae005c00a8013149e1e5450187e300f60e4c5128a1d00661f4c479826f09bd0ace88d8a57002e0054009908921dd01de22e80df070d00ce4768017002a004c5018a1500b623ca018c03100f600cc53584b907660ec403b8929015324040f390d080ef00c40548076806701dc01880330153205c85a4033802e00540098a0321f601dc01880372236295c03d8033100242cc50a8a9b140212b46fe83b0806743ec03b803109aa00dc03d8017002a004c15990af149e02a450084ad00660ec450a82670d42442c52942b3a1f601dc01884d5006e446c52b807b002e005400980a9140212b467f83b104ce0acc52787f10066285411f86a1054e294c1a191091272049c01ac2090a1d00ce019803508c60e42350d11b14ae1fc45128027047e3eac8448eb7054e25944db834b064e31a2159ce6b0d42291a054d0fb2236295c01b8a9b146501de03b8a4680f3064c36e4077a1ea005c00a8013006201ec03b807901521a1c52982b3090e12b425b84b9032629ac47a871b0e4227dc32c86dc856702a4343801700260054517807b00ee0ecc1d881230cf208543528017002a004c71f844111c20acc5574e3f8a16229c28340a9802a004c00b88c7142a01ec55586e3117e299c6988a01095a33fc1d881230026005400b88bf14ce2aac371807711c2110421c8437032a1b4c19b867d0c5602a2517cfb100f501e6018807b00f203e489283b280f300c403c900d14a601ec8558017002a004c52588c7142a290c5178a6b09720ec48988e3f13ed403634f907a9c7f290c71f807b0e361d5c71580a90522296a71fc07b147712e47244a2f8ab604bc01b911b14ae289450e8017002a009c00990d713ee22fc5339089145e2aac34f8a530e4e3adc338893b0c6a253c4588651127e25ec11c900c945f1bdc6448a528567004c00a8017117e299c88d8a570882356c4708a1b0dc61b642ee833f015101e600b80150026292c87a803100f6284c88e913301f2049c71f83ad03be076403c841d14ce392453590d713ee1b7437190f080f300540098017118e285401880372236295c03d807900ee28ec82a8a6b1b82299c2418a9b0a0e0acc5175055802e005400990d713ee22fc36e905514cd435e32690d6a267005c00a8013118e285401b911b14ae00c403d8a25004e33fc1d98a3b090e12e46a48a6b192a337c45f8a672112112c4709133219d447603d801307620ed425b8126a1eb43d4870d0e114c543d601890f51466290c01b911b14ae1fbc018823f2272447489b87b4a23b446c52b823f14861fbc03d8017002a004c41a913d14be20dc533892f223a296c89f83b30762099c14882a7068625ac28781d9015144fe03d84b5096e21bc054511da236295c03d913f04ce44741d8513f8fde44fa89ec013002e005488d8a5714861fbc03d8865142244f41d88267227f38642c682a8a27b01ec25a84b7227721a40545137a236295c00b801500261e5489b4fb18d1a3ec289cd11b14ae08fc00b801500261edc7ea91378f2e296c89ac865143544ae29887990f6d435e39886709e1f254c0274031948e22e400a8013002e231c50a8a3f21ae00c488a86e30e1634d45334031a1ae1d9c00b8013002a293c0188a132236295c4638a15147e00dc51280271496) (ReplayFast.packedGroup 6 0x1a3433f47799a22372456b877915a61a6c6f680b701761e2c8ad809b012e2bec8ae876511862b9c38d8d111aea24e45678c390ab219ec2bd8aeb1c32099c15288f50e5e2b1a61ccd1115ae1de4569869b017602d444785ba8ef31de48ad8afa8ef344ec5798c391b5a34fc57b8779159611146ba8ad70ece02ac511848f22d2324456d516995ae1de45658c391aea37b405d80b70d0e1e2c38d8f40a2c30694273515b924e3442561c0db070203bc561513b92663442648d1370d3e139c46f8abb03ea31dc64a84e50bf20c0c7e747799a221de46484dad95ae02dc05a83bb07c20f5455d8ac30d3e36b23bccd111b9235d46f68ad7017602dc3bc8adb0d0e44ea84bc45506c20e023bccd111a7e30e457b8d751bda2b5c3b38a6f0156026404b809b226e1a7c3bc8abb07c223c46348a530e721cc4243849722d237fc56f89df135e1b64626916122b623842fc86f300d2425c0d481a518360d228adc0ab1446110422c8457086e30ec41e915b15dd45866f68d110ef2313436c8d3f15ee31a42438d7511be11048b0915b086d30e661c8d109b37007c0c94d11817602dc6f6878f1a221d0c57d871b1aea23c2688cad71b361a1c56d80970132026c56f864d017602dc6f6878f0eca1a6c569871b1a2135d66f68ad71a7e2bdc05d80b70132025c04d89031b361a74343869b15e62b6c569890515f635d43c78adf0e361934688cd2b1a2145ee47a81d10ce145e62438c68a2ef115c46f830309d545d606d80f902cd45ce117843ea2e30f1c1b09164a2df1294634516d82021cec338516b87e238d28b4ca6f0156125c24c8c1ca2b7177c8ad5167888a237a8b2c4951895458e2ef86d898271ff4609516195de23cc6ec8487159610dc166882922bf16fc36c515d817602dc3c5873f226e2b6a8adc2ed13e545660f8876ea2af0c0c272515587720ad41d95153832210f28a8c8370f69453e51180ab12c229bc8a7826b12893b1e22e8ec7070d453e53780ab1446258469e8945134a0d948a6c2db045140ee81d8636a297279c31b514983221b7a6dbc8371b6d451e05c80b71a5140161b29004a28b231c56b514382de05b4069812ca27b32245714de387b2378a89bd13d15c61c9c89b88f0a28318dc3b8513f8f6e22bc1c1513d9bda44dc05d80b7227542762dd909d0b7944ee6d2878aa27302544d18278a26f240c4858d9b15c519ae458866aa26b2d5c6f48b80a2670ed471c83b2a24b0bb4419511d88d611b40414de18e4e378288dc755031a1b7288ac60b037e020a7a1c6531e8544361b788b287331b3c36381cd033e0e62885c6490d361e226b1c8411ac518d6225845b095226ec69e46338c6a1db43b78633034630f2884c4bd120143f6563801b0032007453950fb925e0d7445550f791c243d63b484e6a1e343ac5cd890d181543ae48289131739438632489390f25436e017802d0f7543460378a0f108943063d69092a15b42b436e4a139576006c00e8019142542fe1b08d04a1570d841de839ea1172f2c8078b769f6f14547db40138026422a827c013209d3ebe0098fae90a3004c4284f7980263de27b6c0131ed9027e009809e813b004c04e404580260112050c0130141011e00980469d9b004c76640498026012267dc01319f538860098e209d97004c7654ccf8026333a42bc01310ad32e60098cb8884b004c21240838026020a42ac01310a935d605d80b71ae939fe45988dd1d6e39fa81ec6090aa1395e39888f095571a8c0b34a6b8362064a531c2f5063d297e0da850c94b706e410a4a578786367a529c73b1497126447b48e588aa2392523c7e310ca28422e6c5cd0a4928fe32488010b6d28ce13787d28e2708f411b8c3481530fc42568e3480f7004c023804506c20d8c5398ca71401009e11c83650705005e25c801587e20eda009d0eb002a004c00b802714ce01ec51f891321f901ee0098015002e299c013807b14d62414870407b8152294c03d84b9004e240c86040a980f612e40098015002e299c01389031222298c1fa8713076202a41d94a2b82460eca019c3f9006320544694027a236295c03d8017002a004c018802714560fec1f683f7149e2854501803314be1e5c861883721dd00ce019886514b5009e0138a32806f210c22b88de804f005c00a801314f6009c88d8a57002e005400988bf2112299a013c013002e005453d8037004d1a960ef8126806f00dc3524a2591161e3a01bc03314b6292c6154027806e005c00a8013006201ec53b911b14ae0fc4501823f14f6291c1c180df01ba009a50ecc3b12c226c44e88537009a40f476d4027802e00540098a770d4a005c00a8013006201ec1fa8a4f2236295c1f88a030fe208fc0198a5b144a28740138a4b0f6a1e6c3cc8fab1869292e0098017002a446c5258a56948f005c00a8013006201ec53b83f5149e446c52b83f114061fc411f8a7b0066296c45787b5148e292e41b9134948f005400b80130d4900ce0198a4694871144120838693ef158c38ac64d0e3a19ba019c013002e005452189f7006201ec38a83f7142600cc51f8aab14a60fe452783eb142a292c72b8dc30e361c845358c5521ed395e00b801500261b9c3524a4b9556294c00b8015002601ec018871507d628541fb8a130066443451f4a439556294c00b8015002601ec018871507f2293c1f58a1507ee)) (q (ReplayFast.packedGroup 6 0x8640da805502d5427e0dd8484a1370fe421f822f052942360f38f00a0ff1d6c83ec5770cf9405e038801b003a00645334fdf8b123e962dc85bb0c0615527b6c92309ba01c434887490cfe19f479cc1e518c53c9e02a82ca9e2f01541644f01867e2bba76dc1230cfd2bbe0388aee9db3241c7804aa38fce2a8a223c375088d18d622a863480b70dd402d4e91920e3f720ccc375033137d61e391649be3207474848539076214a6f6c071035e020a223c8ed088d18d622e863480b70a6c02d4713805a1c4a6eec041213d066647681989b6f00fc7934db1815e405a6d1ca591e7114e61e8853895171f9c5454d9f8fea3b6a6b9c7e71e2d35ae020907c9ad3242469a4d4387e2433269fc517211934463118d109a4b035c83f4d218b7218742de4cf180e2006c00c801d14212bee038801b0032007453b46a581ae1a9257bcb3505122fea579c07119e12bbe00d8f6c95af2c2445f8b1880e301c456b4aeb87d212e41d84ae3893e3bb256dc7210edd2b4e1de8d9e959f1c84373876c95970dfc1c3836701c12b1e68e86d8957f130c1d84abb82360fb41da4a6f8042064a511c90711b901c60388df4943b08b412f49f385020ec2467c01f01e902ae2448d688137100c35180ef1c81026636b8438812f15ac84d40719a7e2bdc56b807115f6026404b809b1172231c5798f291b6e02aa3bcc1fb08aa02ee27384eb064e0d22055c77915c6244486788df18562b2c22080ab159d02e61b083a2816b1e6c10f87b4815724a48a340758972336a039c803059101c63d380b9016a026404b809b1b462bcc8a28f2900e21f843f887e30fde2bbc6b98abf15d62b4c5638abb1a4a0d84039837f08822b5c03a83a10746121c24f826715960b1450f843680eb03e40818ca515b501ce0388d7315762bbc5638da315e61fbc56987e315d61fc455f87e1017602e405a82331ad60b141338d4302062b6c2bd8865119e16ea038c09b0132025c8a28f291b462bcc4f980ab144601d455d83db00e22afc11f8073115a22c486187b706fe0e0c18485f70a32037c50e407380e62bac04d8099012e45147948071157e368c5798d3f15ee29bc4578ddd218529be51180ab1b462bcc04d8099012e4514794877915c601d455d83db121634fc57b90891d6e01c455f8fab12c2421c11f8a6f070622cc06e910e80e7368c579809b0132025c8a28f290ef22b8c48588ed00e23f7c5658abf13e62b3c6cb883500e62bdc6908d8788d237b2039c0730136026404b91451e5201c455f8d97047e368c5798fd50bee1e543bc8ae3121629bc0558a231d6e422484388b31a7a0d9c2c9c93f016f14543e840738136026404b91451e5201c455f8d97047e368c5798fd50bee01d455d83db0f2a28cc3bc8ae3121623b47ef89f3159e22c428c837f0706110418480df01ba453c6f8883715ed01c604d8099012e45147948da315e61de4571890b13e62b3c3d38a6f0156288c2c984191d5e36c46c38ed9158e01c457b8fa5226e37fa038c3f10f9602e405b807111ea121c497850e80e334843bc8ae3017202d404c809700e601c404d871b0e4e1c8456d8adf0dba1b640c9801f0242098c33f86850596169c6884ed99b462bcc2c9877915c6242c6164d878ef22b8c6d18af31216164c5758d87185a2b1a6c3c9f3159e02e405a8d869b631de46758ae29b0f200c67945939b462bcc3bc8ae3159633b46d18af30136026404b91451e521de4571807515760f6c4858d3f15ee422475b829b13e62b3c53780ab14463b64420806f12ca30ec4f589a31b622b1c1f884ad1b0e38d42208aeb218244dc60e81f10e5a1dc447a86371fb6164c2c787b70faa08e413c513798d20cb48b44db187b629bc0558db09db31de4571890b1d6e0f6c53780ab1446237c46e84410dde361c61d8ac71b630d84888916f1839361e05c80b707e212b4283407580ea2b5a561c0f919b101d63bc8ae31b462bcc48580750d1a2b6c3bc913c80eb04bc04d8099012e45147948da315e61de4571890b13e62b3c53780b7016a02ac511913715b601d46c48d87158e0d845618407157e08fc52b838301b6069c3318167117e14bc07c8af70f7641dc1d0908911b6129c76c4ac3817202dc05a816d02de03e45618db1074135ce8a28da315e627cc56787a700e61f843f88abf080e35cc6b54df19a4220d46f6c92f11d514061b085009baf00840784dad824e44ca6c8c303061213aa6b3c5f90be61dca648c301069130e64878c158e5a292a4f9cc9113e62bbe5778adb1b462bcc3f191371bae2baa577c7e10f4e01cc5778c1515e630e457587e7157e0fe46b38d739bda098a61ccc1515e635cc6c88abf0fe62b4a60ac7e10fe21f8c3f78abf15d630545694aef8fc202e405a88bb15e61fc43f18abf15d60fac67149f38ef22b8c4878c890ef22b8c48788f10ef22b8c6488c39091e2b2c2438adb00ea135404c809701361c6c3908adf0dba1b640c885bf13e60ec46f88437059a316c57785df1b5937c60398071071234fc24249f384ce45a4575828f13e6177c2bf8df0a2d31e543e9515d84ca08c28adc6e7193944ee3ca87e71b1d37b605c80b5059608ac1644dc985960b2411582629b5b025c0388dad003e0bb40c94dad813201cc4f9819105dd35d6487872105493446295858499232b1c24a8c398ef22b8c48788f295cf) (ReplayFast.packedGroup 6 0x42b405380230fc2130c6188c330b9e154440088171c020a5c96152c5924e1e22961c4c3086a121c29788c720a608c411992bd0f6e2fcc5978b651de64aa2960c7bf0902429a95dd2bb16a94ad695a8c0aa57f1edc5fb52bd966236545f752bb967236545fb52b9920e2fa295bcc011be22fca95acc0916722fdc75390c316a937e65fa8bfd166e37e45a952b398162f443938beaa55b4ab45e452b197ca1c9c5e54e019c022fc43ce8beea55f2f3c3938be8a55b1c9c5f152ab8f2e1eda954c36118914a9e6158b8aa54b22fc841c7bf0aa917c62f88fce9ea7420c45984a51ea54a8e0f281df087d4a860ef80d702594a7e03f8081090546be49c91aea53b1f8c8b4529b8936127460e52998e961d1c929c01b24a5419649c9064a52f180c3038792a52b12d4287407386ba01ca949d0ad1a3a1b7a948c86910d644f2947c44108e62384946d0eb17322424604528b8a7a16dc944c5fb0a594a1e125919298db192463652858eb61d7487e528384aa0e42940c67d0cfe160408c913c9e1b05d4786527f8eba1d6c577527d83c610fc27e830f05e149ee0c78cf0a4f326140bd527782360fcc1db52758d1241f2939c4c909960072938c351058149be14489aaa4db132c935c117076d49a62bf8048a44b048c9125267899628ba932c45509cd498e78087dea4c31ff43ef525f824612dc1dc52478b0212dc25a9246a4bb0fc466c525b895a10e292cc28907e2200c92bcf3922d5495640187dea4a7006400e8a26a4a318b40f4924f8682006a926c8031e71492e25b8af307d212d4924d13d0769491e00d923aa48b21bc438913ca487265c4b052418bbe0bba91fc9290a1548f61f58e34a47715fc2c08019009148e60db8212a46f007400c801b004948d648b8afaa4672e3448b8bc6a463244c5fe522f85223de4342522d817e043a7d7c8731e0111d623a82148b3b21d44398fae88fb166423e859ca4570fac8665229974e2ebc5d58d5d171104fe1f1804d027d489e1f1804d0551489644088832279488e635816ca3971d148e55221880e08440b4521f87e633fa90ec80321f5486e4858198a43321d4439913ca42f229c44d831e88e711d42398082a42b1b7436c81892427175c0415211921231f2907c90911e548361fd83f900ad482e2378ea8923b247426e50918f2642443c452098e1a3b2a2c1c5830fbd481e22583630d7a34c2902c6ed1879480e02b85b485d30ba400d520189de23fc3c751ff914a1e328fec46708ca020a238c47108de020a8fdc4ad0761455e184915685ff0c1417f51f990d221ac00c51f7a3ee2cbc3f58beea3ef1f8c3f88b30a22b2fd43f88b3680e301c488a401380e2004a827c071209d3ebe0388fae90a301c44284f7980e23de200dc071003500660388018803b01c400e4cfb80e233ea712c0711c4938860388e209d9701c47654cbb80e232ea667c071199d215e0388856997301c465c442580e2109202bc07100ad0166038805898c701c4631408380e2020a42ac07110a947d6184845ea3e701c421b843905ca062404151f186fe0e0c3db81a70bee25828f7c7e3048231bc184837ea3db1e543f187b29b0b0fdc6c251eb80e21c0c37f8082a2a31e5c8a851e98632098a8f3c3f71e4547961e99040a3c7249c26e4fbb80e200747dd4e0580e21d5c3ac8e049dd301c4774875d0eb600628f0c94118760d9429c4ee980e21d743ad801b1dd2293a8efd0a3115e0e8a8eecb6304e22f928edc0710e9213742638c630cf94476038911ca3b325dc4c74a25911228927e4c071003a3f2279cc071076a3ce43ef51d78366451a8eac33b086d13f60f484fca3a7008400f85550102098a8e8c0710e121c3404142ef90660cec17751cf80e2006c00c801d140143c68788c06a39b2dc44868b82a14709c48514031881224d401845db8046176c17851cb80e2175c04186fd2393060c36e49ab901226aa8e3c121077147161268ed0a28f077c8a348a18f1a22843c551c39ffe2d448d98b55090e22fc6348b52a38346cc5aa8487231a23ca8dfc7e3169946f61ac82c8a377205c2dd51b9902e187a78bc8171e2d46de1e78b3aa36b07a40f086dca3673e1c82951b184e209d412151af84221e42829cb53090e46347ff8b51158228c41a0886710da21cc5a78b4d1e5212f426384cb167e2cf459d844506d2303464d8c7722ce400421583a10bf2067c69e86c120a526e636686c7039e26e28c6cfff16a246a45aa8f8716a6244c4888b3f169246348d6c4bd097621cc79451ab902e22aa8c6d1a916aa240c8c68900a3533ffc5a889051f11469e1ad8510a34b099c8b451a39cce2d3a7ffc8bb1ffd047e08f809c98a3079406c44f9814601f41af84b109f231428d0c4a111e5467e088809ca33b0fd48cc519b920e23c28ccc1e703d20eca8cbc28519b50336066817aa32b1a54688519385060b1a8c8c319086d19de39d88f503a219da8c7cc9d169d4636316874f231721d47944e7d8f2e39f28c4c071102619243538e6b0f12102c2048057214216ec2938cb6a30f158c3f28d02a30b204c35385b2a3072cf41b48b3aa30317fc2f1517f96fa08fc590517d8dc21b640d98192a2cb16cc2958588a29f01f438c514781ae064a8a2c0711e72240289ec07100323eba3c3c787176d443e24086e10db206cc3038718a19b0a141d84219842e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19760f4865ca5db2dbc5aa836125d94d6641985dd18d2494a9abd35709a207940f48682a6af130433e8751262f006c98b534f98c64d3a9aad35317d6301c48b8b9aa69b0ccc32f934ca6a74d445cc891517d14d46488891317214d3e3a9867ca69b0ccc660ccc1196d4d2e0f2913ca6931054288534795062dda9a2cb831a622d429a1cc7717154d061e68c48a67f1f6c5c3533d8dfa020a99dc8f317854ce65e09337920a2f0a619c0a5186513c63df84f09983203466053358fb62dd2999cbcf16d62d442808b16a66307940f080d901394cbe2258445167d4cb65c28b6d17fa403c59b532b96fa31dc5c95309a6122fac4878b9aa61324244838b90a0a74b6c3ed8b8116fa2e148bf91509867029c2694aa7a02e04ce00e801b003204ca278c4f111ff197c199465d814a078468e86e089e30ccc2408cb7004213c437081e9068218b400e44f1836607840c943338f7e2a9c45f88ff154e46d42788c3306824b0c1999053090e197429f88132645197680d865c91ff23fc619caa7236a13c4199905322c6313436c901b117e30cc513809f0142405c243881318d23eea619c86706652a9e27883330902197641984350dbd13c63df84f089db13b400c44f1954e22fc1a08333154e46d461988c7117219748e084f1261218b400c44f189a6133c36c85dd15e6473c00c913d202e494c7dd83b5120a0fc42788198a6131c6c1a0905306662a9c8da8c33090e3dcc29f8a2711724c227b9d01b0dbe064c03e82ee98670d048298333154e46d42438c33239e007400c9017118e470403d844b11fe3dca994cb65079e2c42993c48126090cce3df8332a647289c38d930989e623d2977cc4d25de1b62961c0190c4a452295fcc0316da2ff46f48b36a5271a1433e86991a4944d64828bc0a1172dfc89a8b2089e74b6c3a09253003a0064984901689e313cc27850098bfa14a42a74cdda28e1b6a608cb5f21162ca2563cb8316a20d8c2154001800228a247ec36320110ea60b383a902dd0cce82984870fc223f48da8ac72526064445f92ef0db20ccc25784b311721c6c608874119ba494a608c71b25850cce47e8ac720a64a4c0c892ef0db210c445f8189086a46d4243852f0fc24c8c60884d10666027c2a18083063e4afc40a9326a57f08cc38d87e121e24afc4019327918e0982608c7e1098a30c400e8c10a64b231c79453238e36121c25f84c326461d04929901715f6242447a532391721c6c24392c38a5e4b0a977cd1d0a520282563c8fd117e2b1a8bfd17f16792b1e8da92ef158e4c861a084d2a63f2fcc5d68bcf22262fea98ec3c307014c6e5a98bd10a022c62989cb6f07862d52563d313158e4bbc47e91b5090e12d445c931b0e361d04929801919bb405c66e8fbaa63723f456393131272442c80d86d8a6332fdc5e98bb122262ffa989d2ef11fa121c29793130e3622e43f092c2a62f1d4400e931580323b32989c8b9090e14bc3f092db258e4c4c70092eb118e470436c92e7102e406a989d2db0a5e1f844019312a6234c4459e5313918e47043ed8b8116fa4c468bf92aaa61f44f409092f78afa0122563c8fd117246d497784cf158e1c6c29787e1090e4bda563c0a7158d4c3606b8126a56f241495b52ef91fe4b6636c92d78c4e347247ecaa709024b5c36c92d911fa240c38d92eea60f098418f52ef890e3c1295dcbf7180a1e5c95d52d9a5de23aa96bd05306824c1c96b848125b2121c29787e1102620543ff8553003a1b643a0871b117637e496a88f52617241c5db5307a5ae120496c84870a5e1f84983871b25d2494c00c90171f7624149275309920a293a983c4810db14b5e24092d90a5e1f84618801d0032304680b8133943604cc5054c0d981a2dac1de8b98981b30346084aa789024b641a092d7214e2a9a982c6df154f007400c8aa70aa929be47588c11c3a06c45378554a5cb03549725303970a2d4c5cd8a97166d4c062a9855700422a9a97fc5a90c06155a97ecb9308aa2d2a97dcbf716aa2ce45ff92f99d4e365a97bd0f1249f493c47a8c0aa49f23d474e5053a0a646d492752bf9c0223d495f52f585ce08c2979c4c5098e006a978c43111d54bbe21886dea5db2ce46048b5507b22ce45ff8c4916dd4b8670092e0a5d723cc60452e18f6e23cc5fb52d983d2078436d52c18996132400d50538a5e4b0496c905325c216ac2d4854b25d6177492886d8a5d7029400f84870fc242b40c981ad117e22e497592e98e824ba2975c78b25d34b1c95c88f2a5cf06645c28b2116fa4b245c052e5835e064a970c7bf25c14b6e95c8c0925b6302a970c0a52582008c00f855100fe064c8564d6597a62ffc6b28bb0a5a72d244838b54a0a74b64960852f0eae30cc36c90ad0b9e05c445f92e10a96231c82988011c02121c3f0881725a62fd46ca8b36a5a74b4c5be92e386c6346a970c0230f7e154296fcbbd0f3a2eea8eed1dd16594b765de8ec317754b663df92d8a5b724445f652d9a582029400f80230aaa01fc0c992d789021b7a961d2c7257223d2960c7bf258222e496152d5980a302c6f88bf6a5a7380496652d197e22f245f792cf9cf62e9a966c7b71be22d3c11f8b32a5874b0445f8c590c4a44943f0852f25861d0496392b925971c6c6d552b9a5964ae460352cb920a242c5f552c9906e430a878d28d21e14b1e74e8c0aa587) (ReplayFast.packedGroup 6 0x4bd400d52eb96d62e6424a92eaa58b1d0c96253e38f7e1202728c0a71ca14f7614883b08b47168c45c93dca7c32c746c78b3a99bb337433f53df97de2cc45ca8a9716994f762d193dd1026154a9eec80b0b453b164918ec4a7b72fa46048cdf179d4f66470932f170e2cf46b48b70a7af2e945e38be51cf62f9a707c2711c1d4f56470932f16f62cf47088b70a7274cbc9c98b3ca7a7045c89e53d18e7e1b629e7cdb70fa94f366028bff16722ec45b78bd30f3a428a9e5cc01166a2fec6f48b6a93ff22a428749c78f3a31e476188f100820cb430b81d512c627fc4e3873d09521dac592805b168105261d8814907714f260d284eaa78f016c5a853c580364f0e00c8a7aa7830d8c64d53bf95de44f41db53bd96fe433c5a653a780024e9a9ddcb811d862dfa9dcc0d700893dee7bd8b86a76f30145ff879d1ac94ed65bf848f17294dce24a8b70a55f4abc6045347a6e637645c2934716f54ece3a286dd03ae223c448878e857f38fc15f850ca14f177485353b185be4ebe1a6831ea7030da41e69380a75b0ba41184015808a011c00a53ab96f61c9c5bb53a996aa0f545ce53a7a0163f3a9d2c5dd0e821b622d1c7bf0b454e8e36e86df0eae34729d0c1cd02f94e7e5f2939d8ed62e929cdc05908260b029ccc42d08560cac16c53978306020a9cac75906663fda9c9c45516e125a60d88968a147158c851539185160ee29c7c911202d297e0dd8a5ea71b3c1c570538b8a1214342038d3aa713490c1215387a70e2d72717cb751c5e2f0a069c0d300894e1e2448b8aa6c30cec4194b0187860f6c580532796fa30b45b2531d96fe397c5b352b796ca4c745a551a9849208c28c1c18d013916a640b92b68b47168c9b085a9117e1554240807f0db21b7c76791f91d3d3dce5b8849516ad168e98285a3235216a42978f731d9e175c240901b26b616ac4009323118e460a991c20921c1460e9c291829ee746a42d4833310d6223c8fc88691e024a4400d9253202e473c52783b9264e3dcc4828a73118e205c3ed849f26464dba9c2d2db0fb54e0e225842ca703127c62445a3a60a168a9bec2e31065168e2d485a326b6205c03f80810bfa4d9c36f8e9f26f3007c17745a3a35216a4199933310024e047678481118e223c2d1871b0e8a4df22d1c5a30b5643c433e936f26f14e0643591f910d23c04948801b1f9233c450583b926ff44ec87e537da1e21f6c4788b86a6f31f6c5bb8b7b19122e1a9b9cb9d171a32245c8533390ca206a982c65f196d46a643385a8a3072df4590917f1faa2dfa73ecbd117fa34ac5d74d95927e24ea537ce092305186e1d983b1008a0a2c89e45a9a60a0ccc29787e10c364d8473e93730b5616a440b88bf0aaa120403f86df228e05c40f18d95125a1cfc3c988eb14de0844460844109f60ecc5e18f8723522e0c5b5849f266546a677991a8a623127c5ae51a9a62237ec7198b65047e2c7a6cac61b26e622fc40093051c02205c29787e1178623045df93110fb6242c8d48be31b2a2cb29bbc8c10fb54dce30d92b7917e154a73ec6d9117e120230dd3050fc2186c9bb8e7d0b5616a440088170e7e4ce438d852f258e4dcc48190f10f2607b41089379256e301a9bcce01120a2e145fa8a6515ea2ff459b8bd116320f8c81787b722d223e42b4856b0542128c6db8fc702854dce2978da5258d39f6982861b26ee1cfc99c871b066614bc3f0855100fe4de473e88031c024b1c9b992b726f72ebc5fe924f8ed62f4273ec7410e8a1c6c3f0881b258e39f4438801b09e539f69278e7d20a54de639f87411a3a1d1438d87e126f2206c36f9147269a350c87888f126314de636f9147269a0a441dc53778c364c1496d93758e3614bc3f088f1258d4dce9b48e7d11e9414e5c2849f16d939f690b849f1cf9186e982861b26ce205c829893926724dba9b8c6691165414e829910ea6df16ac2d48788a6d32e146168b6c9cfb39f45be5217a42e2d9273ece7d1701485e5b48edd1ccd186e9b493390db21b749b38d1d0bfa186c24085ab102e0294053910b0f16231c0d6847f0106064c00f826105ea485a988cb7d26222e029b6c68719cd4dae5be848f17254da69b3910f102e4c14829c7e1118e414a9b3d01b0aa2181c36c5365970a123c5cd53639702123c5cb535f847e2d4a982c33326be4d8445f8ff710ea12043ac875726094d863808cb6a6bf0ccc29787e11fee4d5e43a8aa78eae1d64553534d8032064a99cc6f7196d4cb65c28c07166e2db45cd83cd09124cb2995c87515de4ba689e83b8a5c32f045de8df11771385643a80189b5b08fc95548ff89122e4a1d4d32b11c2327470a43338752202c199865f07520ccc30388130aad0ea63df83a88cbb13143ab801c875323fc1d444f196ca0f0c5a543a9a69a14a4278833325c210941d485ad85ca20ca1d4d2e109e20ccc212846f0e0e1bec3038557102e20042d685ab269a149c29480230cba0ea4257801d118218b413086e1086a4d821d4d35f06824d5c26880230042130410b88c101ea0ea420b8daca5c30ccc3038557100213c49a6852926be121c29787e125d2443c37086fd086a10c40418c371c024d8411992e126721edc5f9536191260c7a974c4f1269a4d7c29781e925d20d04434801ca5d307a424387e125d20d0400e535f898a131c9aec87300394d6e40788170aa1)) (q (ReplayFast.packedGroup 6 0x3dea82ec6fd0f061e0482e8082a80f2ca45e58bcd1bd22d7aa02c8e117814ffe5e09367a6862dd23c2c7850a194d86593827116b94c266028b4f1ad22e5a980c93906b647f42868509042210528a4cb451a6a2e32869cec30fae158c5d55083906e2e4a7fac049008a1a0a130d1fd05ca39c41308ed586b647f418f4e2fa3fa10ea1a7c34f0da30264303880b102622e42ab45a396e62c945d48b5b1c1e2e22294c33721a50d3e04c85a30df61c1c21285530a52149c30383331c5e1b44963834f1fea4dd445e8ed50b56155a7face2f0aa64ffa76ac92f197214342848ed5029e1a02368ce2f0132168c37d84250aa61b4c30383330da2240c9ba8cb906b614343168ff49c5f14a43ab875922911b463df8557102e426446093348b47026430385530b4614bc3f087bf26ce155a2d1c52900460264368871b0c0e0ccc61b862d26c247fc00e875903ce07742a985a305de01f4187830b0e32223c43288bd0a1a155c9ba8817052a0ee471745a38eb21c6c172842525b64ff22a9c65f013114a604c83330b46181c84186d3213247aa04cc0990aa614a436c52c78ea21d5400e51ff8e821d1400e51a3a346399c7ae8b32a2bb10dc19785089bf31f6c5c245538aa622d46fc50b9a612302c5f68915173937e62a9880b013214a41468ecf22ba14bc3f092c70aa6205440591ff11764c0485c87ff0a5e4c2c6fc5301813214a48ff8ecf22ba4ffa8ffc8b90aa542e62a988b5013214a43a28741003a4d842a987ff102a202c29787e1117222ec6fc8e01259a2ee2553c9091715154e04c85290aa61b62535c35d07e2141a3e1d1ff0f15154e04c8529004214bc3e18aa70dbe3b3c1468a6b11d622fc3df88c12602240c38d87e11236154a74fd135177d2a9e55387c3013214a401083330dbe3b3c74f8a6b22ba06b496d90b921e14f1e1e68b5ca75f17e446f53a3970623cc9e38b349aa32d746a88b08a6cf200497048ff91fe2df285cc9390e8214341aa801c8f8702642948ecf0f8622fc85c890311d611a48ae9366a6eb4dd46048b99121e2fa29bad375121a242c5c8537597da245c5ce5367977e4d6e5e19319921a2e2a85cc0990a523b3c8ae90b8a5ab2d0c95ec23f164d4aee44788eaa173026485c854327fd42e604c85290f861efc460828d0e3614bc3f088bf0aa6155a3e1c0990a521b7c0c48ecf00462a9c8ae84f310e21f0c8ae92db0e7e008c3f090b9257614f498c9135263d4aee27990f106760ccc8fe8436a1731f0c011915d09e643c41aa8903066614fc2a1881b010647f485c82bb0a111f0e8ae80230f86151404190b9a1e213cc8fe90b8954f02642948aa71d9e45763ab914990ea0072869c331063d42e616e93ae9eab2dac24a8b989b5b08fc59a4cc190e20072553c0990a520a343df93748b530b7421b4553902e4aea146cecf214e4d8400e40998132202c40988b90aa5026614685a90b460ccc04c8aa7242a36b4232886721e12a9e19985a30b520a3404c87bf154e17f424088bf23fa43c43a193548133240c73888eb013231345278a67120a219c51340999ce202648a48ecf149e299c04f891109e61d0c538428d99820ccc2d185a91eaa0a3236bd1250dae4f927aacaa70dae434a660c5a90b460ccc738828d0b52168c19988670e3633042fe91f2998345244788a26954f1b7c2198832851b1b642fe935b0f7e33042d485a3242a0b9436e818f0db2177414683330a5e10dc626831927de285485c8a0a8b53168c66087bf154e16a448192bd1eaa3b3c8ae88eb08de22fc2a9881704ca18b49f7515d8b464af47aa8ecf0b520a349d18aa70f7e330419987e125b643c43a0873f00360b9c21b84651e02457440b9319263e24149f145a98f7e4b542d492bd0e364e8c3df8cc10a5e1f8495dc8f125754b563df93a3257a1c6c146852f0fc223c496a52bd851a168c55387bf19820ccc29787e126ce4ccc40b82e1086e0c6495e826727e94af670087d3257a2d32a01c28107620aec11853a38b464e8c0c78aa725b21d5ca00c87500354bbe08180b8954f168c977871b1eaa45247678a4f013e2a9c51388f1120613cc48688eb08d229da553c5a30f7e4bbc7aa9149013e14bc3f09101154d4ffe38d93fd91e22f0a9fdcd2b115a1f52999c6d90dba17f40c48082a54b2da424a8b96851b0a343fc880110064cca6d6c6d90bfa4a92146c7f90b46200480d8ecf0fc2330440191491b5a1544040826510de0a32955d2ab1cce20dc9af53f998022fc45a78b3316d208fc52b53f7877e35426d6c52f1b590a3697a828d00354fd617082309b5b28545058a031b5a286a9afd35f166d1b0e49c86c2a7e339ec9f853f3972a12545b353f1971238ec5ad53e585da10fa660c8c719814e565c98837172d33066609394a7c72ff45e88c031cf62eba9cac7bf0aa6204c3df855310021efc2d193e30fc24f949ca88c10a5e452453d912525b64b1c6d286d8a7df3b4400d53e780360a2c97a53958f7e0ccc2d193e3118245249f28a7b224a30c49ca801b05ce10dc2319355177211045de8d5b17814f963df85a327c6452429787e127ce4f9470082330f6e2ee29f2c52f0b464f8c46091490f7e4f9c9f291490fc22ee436c874127de286c6f88a66a7df4bd49f6c26725b94fae89b8c3ca7d32eec593913b16b94f9e8928a7aa7cb063c3a286daa5eb) (ReplayFast.packedGroup 6 0x47ac36e4635898e130c26280191f7516ae406880f05c218d446187c1118a4f5c24384c50986131c14b914f0b5630c43ab8c2304614f5e7fb87570eb24d76a0087570eb221d4961801d14f5453e9618c4c986330c400e90fd19e23f2489e8a1b142e01243ce89a1214600927ddc487098a131c2d54c31a29e30c22d5d0fd19e23eec7e485ab1e5118d640782e111861f0446293d70c694aa668c8b9516464aa45ac4635a5c221d4439863512be12cc7fb86d30eb210fc00d82f08c6b21cc9ed84870986131c979887505e2454c9ae8634a7b710e43698ff6a7af020482e87431fee21d424384c3098e21cc9f78dbf003a18d29e6cbaf0ac62f42170c8bd05c14f0e26084bf00354ede2b9852ca67b1b7436c81890ba6020a8afc6e322bd45260c88c4d213210e437091eb25c206fc815c5ff0e312a3e84c8a8e984f4b842d74a8f802610e22d7c78f0b5e1e321a7cc2701410b867f382e1069e1c6c547874525b623c2547c86909e721ac38d801b09e623c2170c34f101a203c8a488c510d221ac95f818f180e2d448158a8f0dba1b842eb933d25b643c497084b105c14cf6434886b257e063c37085d70dba1b8c99e8013239647cc24393daa67b0b9476a8d3517312a3e0c78a8f10664cf42eb93b7242940ae434886b257e063c3708d111c0640aa9dbca8f267a020c9a4c1bf08794cf618c843ca57f00647dd5149918a0d3c435886922924b6c4829017031e32845e05149869e21ac43492bf11864c040c786dd0dc2175c5e086e3031e238422091f3087a121c8e084b105ca23d46b4914925c21c9c5c8530180364bfe00e93c2a5db4b8490a52eb877229ca62bc34118ad4b8637c933ca5bb1a4c8d752bf901a21a44be902aa1db3444342502b90d6438c687c01d227a343a1a7c34f1fcd3a7e25790ec869f0d3c38d88c31d3e23c274ac45b20550d3e461834e8e7b37fc4d7834a869f20343f0834f1d2a231439e8bc29bab08d41b2826b045125662ac82670cfa49dc35b473d92b20d3c96d880d101e02643f0873d0db234446ea867d0d0a046c35b4dd58fc20d3c96d880d101e02644ac873d0dba1b646888c4d0cfa1a1435b81510f8205546ea8e3f23fa10cc2e9804527da08c26eac18f095e10d414b8dd4a29f17640504f4b8bb2007239ec73d095a3d2c35b867d0ab22ef463c8bbaa0bb02048a7473d8dc64afc47088f3090e110421c81b30e3202042f384870dc623842208437151e10e40c786d503222374184905d1d1a4bd4307873d169a2d9c5f2845d1d6212946d1473d8e7a2ef282ec8dd11c20c241788321013e14b42ac905d169a2d9c5f2845d1d623dc46d1505d98f22ef24acc7e1101a0d3c4ac8e9597864f8c5d98a8327ad25661a7880d101e1f844ac86d91a224b6c342867d0d6e046c5e188f327e61cf49524959869e203c3f088c50dc64b6c4ac8c0b16aa34d45ce4959a5b63a544be895f087210dc0d9871901020cec1788e8d12b13a5696d86e3257e23cc98493f30e7b4d847614529887210f419c82f0869f0d3c74f8bc2869f0d3c406880f1d2a1cf436186470dba062429480828e7b3a541a7880d101e1f8482e88c527a234442df86dd0cca13543b384190d721a14692873d1785271e4e388f28e7b0e4c5de8bbb11e6271c3ce88f1010a2bd439e8824a0bb1a4c4f7c2110f851cf63ce8ec318f220b441f861706521cf44f789ac9d2b0d3c406880f1d2a231482e510fa2ae237a82ed33b090e443c82e8bbea21f1f849e693b704ce443a82ec7e120ba4fb4887c3b10772105c0aa814f0f85417647992bf27e6501c9f88b6924222e5a74ac8c5069e1b740c7880d27a23444626880f0fc21a1433e8693082e04943e092dd04ce0ec421a84bf1bab08c489e85d9008930965fe8b37180e2e6c5b68b5307be4aa2368c31909090d3e406880f0df21bf4041834f21e21b4446290f105c212b474f93cc8f7f39ec5e8434f8df21bf4041880f069e1b44294c8c505c2121c25688f325d90b861ad893923fa4c042868dd50412426421b930d05c20c3429483b88da3231437c86fd0106203440786d10cfa34442a987c11da91b4637c86fd01060d6c49c91fd20ba1e0c34984ad269118d650a8a731422293c50185ab879a4aa21a7cbc10fc2203c40686e3069e23148a493090b560e4c5e188dd107a238447988f10e7629145938ad525be2eec5a18a330c6916ae98493cd25d623cc9f893f2869f231440686f90dfa020c371834f1a2216ac24388f318122d5468c8b9c8b57154c74a88e08aa71b840c882e105ba01242be8332869f1be437e8083101e026433e86850d260d3c0f2834109a244f409083ad0f824fd46128044869f105c371909903221b5469283b10a5a01146998e8c866700740c786e08133026432f83330132181c18788010aad0cce3fc830f8da20d3c1998ff70aa61efc24080990c0e15541a785ab0dc20084383910f0326075c05180a50df6155c2128333102e22144478c371182224c187850d26ea4cd2887c5530f7e120404c86070b5610942d685570a5e1f8440b88c11c022ee496a87b68b57026430385530f7e15541a7910f0dfa120437080210aae16ac97f86e325c2064c0eb8791120624e49ff52e18132181c2a987bf09020d3c88786fd010616b429787e125c1502e1f683b0a8132e6422a8b508a5314a414a4eb39d66))) (q (q (ReplayFast.packedGroup 6 0x4f22a1ac041007e1f52824cac107b24122a17c13f177150b62129214a593212c37d892d0c9223ac2d78789036e1aa436e86d903ae175c65c8212861f1f842978d93061d28761868a1c80db01b496488c7177901b6964813f00da23c45f787e10d7250b44608bfca85b296457491511be232746ad83050bea06ac03789e318ce3d8630a90f280db4b2409f881b0fc250b403688f111822af45168b3713af45446f88c9d1ab631e489b88f3060a17d40d5908480db2304478871b00da457c57a406d86ea38042c586b900d90dce7b5851d0ada17244e289d680db32147618c7911e6075430b826b04e209bc01f8d6b1b9e0dcc4d384271bb250cc03688b286e7075430b827104de00fc04a8dcf1392109c2549433285e22ca036c37300da0b5c7b054338c2e199c28f856ca8630fa41d8542f86e210846db851d18b50dce4e289a706e550b609f92c92857231c5dc5429927250361088c6ca5934b24a0688bf17795036964940d284f22fc5dd54258d5250860eb81ad04255056324868f0f11503609f92c91c021f84a1084d5117e2d0ca0a86b9281a2c9aa11c97d076150361ec88f1253a31e4a0688f2a82b2b945508b2f169623c463c8a331bd25052a10d2c9027e1f8445f8ec311e623c463c8ef51c021ae45dc942116850dce1b9800d0b922094416883b06515086593940d90a60cb430b904900b6430c11f940ca7eb0ca441652c9827e1f849fa84d525922ac457a8bfd17ea300c59b8b5311e24a741378271282a31e2964d3f509aa04fc700881b0b161f849648aed17e22fe45a78b33218621049668a33282d507e0378fb7283b275429b541b8dee442aa0bc8f10fa231a46b58515139e14da8a0c9eb22815046478941b0fa14b2670092c928220e4c700858b0d72505c9669151190a32746ad8c670bea0c140d58d3f139a27544ee806f011243caa0dc5590e365002a0cc83710a64b348a88c9d1ab617d40d583771cfe3f3aa0bcae515422cbc5a588f118f228cca0ac8f30c2e075402d84dea5932cc45a692c917dd5046a088b31169a2fbca09c23f22a1504670088f10e36457ca07cb2f1b1e2d929fac13f1c021f8435c88f327ea2bd45fe8bf518064d945cd8b3711e22d4c7618c7926be106424b88532186185ca06cd6b0f6e20e44d389c50a2a0ca42e48c5aa7eb1f8409f88f31dea380440d93f327ea2bb45548a5d17e22fe45cb8b4f16664c249669137093242247d58455047e1b8c297838701b606a43318c3b0d1230747c78bcca7eb4fcc3f0813f10364fc463c88f10ab21c6ca00871b27ea457c95654018d1219f28afcc9d22be319a9facca10c921a6c37b910b0f86226c0eb81ad0132084c2da81570cc54fce09f88c8a7e32d345ca8bef27df11546ae53ed81f205029ddc121274715cc0245139a4960eca87fc647010542963b386b6a1170f7c1f08afca00f2dd46ec8b8a9f331d1436e413f917a04fa7bacf7525c53c8649e88b29d7b044c0224dd38f3e1f422d3c6850b4e19fa624c5631ba63af2309cb4107862d6a2cccb4307862d7209fcfe7118a04fa223c09d14ee027c1f493be85c3061c36e413f827e41d20e4c95113d6422a09fc2e1027e21a440e880d101e1f8422392db231a242c486890514ca2ac457a8bfd170a2cdc5d7836307b23c844e381c917a2158c817901f0ed63af43eb88ef0e761ce43cf826f012a401c6db41c9975e2ff478f8b19009a19941ec8af51562299435c859911f231240e489730ac2184c2cd41c983a60722624c32104de405c3eb81230ab232fa2ccc3d9203e35240268f210942128c62485610b32166c3e885ef0f3e3e644b08945131e03741008142989301341ec8951012a37fc4f589b7131a43fc1a582010aba0aac62180dd1b6d271e5b690531891111e35c844727ae4e143b393a3214a2ba452c8bfd1662271c5a650a58726429453c8abd164a2ca47c7856311e61dac3eb84a109461e8489c53a788960d8c21450a591e6121c251848f00b62b045188b41167e2d142b1876b1f1e3af43eb879f01f2099c6db83b701fa0fcc57f4e998f424292223ce99170a2cdc5a9844711e53a6635c8e9927762ba45988b4d16fe0f649c287671e3e34c48678f210bf24e9a9ddce990cca1ae49eb93850ece3c7c9dd88c3164d4eee479805b27762d029f1c3d907c62bfa9ddc4a10946016c5608a7d15fe01349dd88f0a7af230c5ba53bb92e6252c2b0859a9fd709bc7f54e99a7463a645bf53a391e630b458f805b16753a665378ef316422d5c1388e98839307240a050ff809a422e2cc859b0bde18e209fc8c5027d3eee0fa8c3c9eab2c841e68b56827f1f84170880f101a04fc96d8fe71eaa301c6018bfd175e31e473d855917a21cfc33e868722693d564618fba827f1ae409f8af914d230245c3933f18162ce45aa8767138f0f6469890cf1e9e43fa09fd3a30d72422c1c9813f15822cf45a78b4d270a1d9c4e3413fa1160e4c35c813f270a1d9c9f18f55157a2ccc4e3cdd9138d04fe51c8ac916e62dfc5908b81277623cc63c88f11cf6156430b855d0e3607545bb8db706ce1a1464d80f90236031409f8b02a117422c9eb8b4f169a2cec6f48b1ca7c73d5459853d791e630b402d8b1e9f7724145df4f5580b623ca618d1fd24b51ef68fe86df105e10f2188c465062210da170c7bd05c1308e7aa8c088f83) (ReplayFast.packedGroup 6 0xaee38d813f00da50cc15d8bf5186e51844e98b4b142a1b8c62686dd0db24aec5054c37827e0aec5dc4a718bae449250ac08105ca34d44708b9308823b548a9824914150aee38d943300da205c3f08c370576518417289d3142a2ff45a68a710dc6313436e86d914224aee0c785dd286d29c60408d3511c22e542208ed522a609245084a158e365184172945d0e3651844e9835905ca0bdca198a15032245248a986e108ca0c642ee834123f2314426080e905324e6a50aca71142a00e44e589f114ce1cac396852314ef3adc9f542bb8e3650cc40b87e10d721d9c37b8ca1274a313490a818f05ee274ca1b8a110072272c50a8a1713e2299c15d91a514ed0aee37b93a5286e027c1ac82e5013235c449c84651daa0aec284848726b146963ca8c6107aa34d44208fcf139e075424b87d10ed6185c4b94c378fc201b438d8c37234a4aec90a5349890e10fa95dc71b28664aec17682eb26921c642eb86e1032229ea9a4c1bd03121b842ee8a7b18a345246288018a5774d2495d8718a69306249a454338bbe21a44358332a577175c41951a5a0ba458c6268bbb05ca29ec8d291a8986f2eec38d806d25764bb438d82e5186e0014a198c4d14f65176124823128b3099c94e543790d6006aa19c6e317822e2c69a8b42a577274c9764d718c8e50da4e9c46b06b20b9412a831e84c3062436e406d80da098441a8b35027e2fcc5fd8769977e0a7e46387bc84c3098445f829e84c301b4130876911e11ef66cb8b508ed304fc5f98c01180e1b5e38d915e84c301b409f8b3517e6206c3b48b51047e4aec13086d70f7a2e0c6b893848f7b1b5c09f881b00da1da459a8bf316a208fc95d826128651b5e09f881b00da1da459a8bf316a208fc95d8c071732502454b87bd17065174a2c945f1ca221a43b181e903ce1b5c4e9545fa8be21a443592bf031e42643e0545f898212fc43492bea8b351643aa8751276d517637b945b274a1d149dbc86b257d09868248c0701321c6ca2d87db255e2e0c434945928ba47f41308e71276d51765a894090f7951662d393f382464a429dbd3b7149e4b260c89149084610fc3aa82eb00314aee3b493f29ae323d46b8805b170535c6324944923fa517c47a47bd97322b4c5b54769918e0a7a279c06f187627ac60e86371ae1109e7db8536853f01b45df4261895e12c495f406d827e206c036829f2092109c13088351096213c7658bf523d6231c5a58c2b219e2e4c3de8b7c84c3109c09f881b00da0a7c82482610e024b2446092bb28b10986478813f084e5174036829f09e61f6c5be8bf51036412438d876918d2121c1309461a3d648523b4c13f084e2cbca2e8b4b07b201b414f84f317c62fd45508ae514aa2e4c4798c2b1ad2125c3b486ef1b22510aa2ec8c7053d4ede2ef93b6884f0a7c45f84268f7b06243de543391ea121ca194427884e23c2a19d04923e747f48f954119d6e30f2279c13f10361bdca2d93a50e8a13ca213c13f103601b414f9049084e1c6ca2d8bfd2822511c5bf54118e3621a44358c6919e2121c8715049909a175c32285470dfe1832213c13f10360a7c38d945b0fc2412459b8b2d28221cb43958abd14f244dc04a8dcf1392109ca198b21288f231c9c2543389aa1e542c5841922d223cc3e884a9072f50cc1cb88b2a8232af453c8a2d164650062918037226e510a824c795027e206c14f871b28b6162c3f086b9190a50d4a1e904909aa23cc80f87d11b1e1564a2e8d730a465044570872728022b62a08c61703aa02546e789c9084e12a4a19927b116625cc1b88ddca0931f84a1e8795286a321409f881b053e1c6ca2d858b20922e6c5c88acd1ae6148ca2350498f2a04fc40d829f0e36516c3f0904928224d1aa0bc0af016213a2824c3df00da04fc3f09417015e02c482484e9223a517e24391f2a82f1f84a1e8795286a321409f881b00da0a7c38d945b0b1623cc24387d10ab247cc88e945d1ae6148ca0b94431faa08fc5a4545d8e365004959545b8dee223c88552bb88e2212c95d54598fb62df2964d2c90e8a1d0443591f923fe006c505545780323f22a2ac6110fa14dde3ed8b7aa4f74094789429f91e204fc036881b0e3650bc14f92c928aa49ec9bb8b7ea4f750b4172846f10d2315c93d843ca8ab1c6c964945528ae4ddc5905457a85a0b94237915310d2315c21e818f1f9151563f0943d0f2a50d438d92c911aa207456a8bb70e561cb460e89ed11821f6c5a192d516ea430c7ea942d0bee0bdc4235453890e123c5ba920b285951464608b42a89f07ec6b387730bde47b214fc29f177551366348327065a0a9a881d1030f1d51264268099286d0a7e14f8b26a18f2794863429f853e50bc09f94491035512e31b8772a8932f0456a8d730a461f84a1e8795286a32142c58bb7288f1cac3968c1d1bfe30ec4f286f10c6e511647081a30ee5510e395872d183a30eca20c6f108b22382a1fc8dd0dc6485214fc13f103650bc14f8bc0a87b09bc8b4543b8bf21eca14fc7e1053d309e041820f184d50e61728082a86f21342eb86f90c190a7e29191370ece162c35c829f11e5273e22c916111c10a7e56a8795286a32140ea91691b1e407c3e886171ad625cc04a89cf0ad2377433389c90a6e22cc7ea8371053e50dc25445239082148c8f6543795aa35cc64290850a6e11647ea9405053a)) (q (ReplayFast.packedGroup 6 0x30b45c58b5d19720fc46464ed58f6e17dc423446f909650cca16846f06b20b9476a915314f5470e32888b2a353069405d51a590861ed418288dea18b40c45e45033a0662cf2816c6f70e7e38a634393d11ae3344433e4a77816602b456c85630b35293e2b18e28914b20bc93d46d786ba0ff449c84730a11061e323944881e323c409f80f117e6301c0c386d71801061e0788c070e3601b453b8d71205a22948f587c122c61b642eb80830306061c4478a4e914b1c6c17b84ed17d22e0c5788aad14c24d1437788a4a05b301c38d9461109e0d64a2f9433056a11945cc8c23241d2b9e573939a9ae3231c53b4c418dde210446e4a7781e22efa524d16913af0cb447949d3909e274a452c72b24f623ca15ac2e522a63b5452740f1827e01b440b829b0fc21ae415a8e0101e22b945508bef174e2fc45fa8ec318f223cc19686171ad615740ea8dcf134e27142b78d4d044a09e424f8329107e0bec46f40f1856a04fc700806d102e0a6c3f086b901e22ac457a8bfd18062ebc15fcec318f223cc19686171ad615740ea8dcf134e27142b78d4d044a09e424f832910760be43da40f1857e0ad409f806d1c0203c22fdcb4f08962e02078c30f102e1f8435c80f1118e17ec41b93bd106e436c6ad89d711e6209c20d8ac88bf7205c3f08aed155229745fc8bab17022d3c41785fb06ba2e5ca0091a4905f210c81645fb8fc22bb45548a5d17f22eac5c08b4f0a4644dc4178d310dc60d8c225852314ba2aa457687e10ece29248d28fcf114a2e5c805819f07760f6c2158b15090e4312078c71b0d721b5c5768aa914ba2fe45d58523226e03c48f587c10db2062404185fb118e2d3c844882f149329745548aed0e361d9c8d28b9712721e24343876b179903c636b88c705ee2bb45548a5d17f22eac5a78523226e03c4417c82f0e561cb4a0840f1969e29745548aed06b201f417b871b0d721d9c37b91a5189a2e5c2328939142a03c433186871423444c5e642bf827e2ee415a87e1057d20be5f28be714a22b844eb42bf97822eec5de8ad5148a275a15dc0a10bc50ad609f82bb056a20d415f8bf516fa2ee446390cf16950afe15a8ecb109e227444d883505761c6c03687e1142247ac3e086d922c606c40c18187035a1774417878f057e2ff4533901718de09fc62042bf918e1f8446f88dd1492433c99791c3057d29265bd8b3d0e561cb4377908914ed28460cb871b05d2436c5e08b7511be23742268bb70e561cb43778bbb15222b549f542e9a5c20b863c782df835a1b7215ac2bb0e3604fc16f82e9056a28448f582e10f81284609f82b517710b8636c85d70106060c0c3888f14150ad616f82bb0e3601b440b87e1004a0ad45e0402585d247ac3e086d90bae17740418183030e223c5088a17013e1e54687876b00490ad615d82df05d21c6c3f082b505c229243718b75242629ec44781c1176e1cac81286ef17762a4456a8a45168644dc6ff8c37a11234f2524c8e111ba0c248d442e185d2026438d8d7125c2020c170871b149229ea15ac2df05761c6c0368c37056a4724909c6dd0db2061c90951c98fc20ba438d8bb714f62eec5488ad5148a223ca0086dd0db22e2c0f081d70bae11cc61f4a49a392223e4349436856b01b440b82bb05be30dc174871b0fc21b8c15a88e111ba0c244208b75089e2edc393872b0e5a4de42eb8d110daa020c0de80d9111e4ac456c8a49152a4faa447c1150d6e19f2174c02324810ad615d86e311c21f84036881705be30dc46e8b75089e210418484410e362edc395872d26b2092c434858505d206cc0de83910dc20ad4418823085d321a404185d71066223c44982e918d21b842439147271632fc9a35359942200e44f889cb27d530de5ba871b25c202646b88083102e30dc44788910f121e3c8e5c20d0d6530de97093d1274a1b748e581b1035a0b8c6ec886b15f50b8e49c837c85bf0aec40e871b027e0bdc16f8a5515ca2fd45be82e317c64094a1788c7169634c486786ef21a10b8e2768bb885bf026415d871b00da205c3f082df09da30dc5fe92b30f2a4aec1718a6726d2048434288690b090b8e17188f3090e500c82952bb8bbe36742964c378e360aec16f806d25761b744638c3704931b748b1835900fa064c9ac81e103ae09241718ed5111e11fc28782b504614aee38d82bb05be13b417b87e10dc6231c8d4c8e111ba21048d4872b0e5a29dc698844f169a2b045188a7d27d529de51c8a76a3532dec6988b4894ef2cf45428ac914ee2dfa276c07d0dee32849d991f903250b7e15d871b05be01b482e916300fa13b4947935889db0b8c5ba8c2d16ba0a048d442df97820b7c15d806d09da1c6c947871b22c60d6403e92bb12724d64434889110d61e3c104801aa6b3027403c52bb88fe29ec76ac24905c60c7a276c71b257609541ac807d01020ff449c84731daa28549d8839109da03ca95dc71b22c61f849478a7b05c646a41338c6922d24ed2947c6dd186f06348fc42df85761b8c16f8bc10dc62dd46988b42942b101c108851085bf01b415d8bc104aa0d64040928f142a0c7c16f88692576007250ac25506b201f4040871b251e0c7c17182df142a30dc37085dd00324aee9b38ed5927208241be4c37831a21a49a64a15940202740508043008e31dc16083fd15f50aee38d82bb109e51845e08835287d) (ReplayFast.packedGroup 6 0x30245348af90fc20c3c27692db226a231c5aa92b5047e0f648619049106a210442191fd01321edc95d87bd17a63edc44ecec71cdd1ef63a887550f7913b6187806d027e206c60580250e821d1449c864924a60d542778b3917ee2ffc2768d9716a913be4358ea689db1d043a29253095e2fdc5ff87950fc2118c8ae84ef07d215646ac430f827e206c2c5806d1672302c012871b17ee2ffc3ca8c0914d22be43f08b9d21e20f7c1878d7309da2fb45e1889d1636231c3518b5508aa08fc1c380db113f34643718662913b370c0fd86ef0de21dc461d89e728aa18da276cc0917ee2ce45ce83df181613b45e1869b0cc6231c06d8d7f16a913b63a0874524a61b8c4358c26804b01b47b28024849324bc47585110416215a012c13f00da2fdc3f08c0b113a2e1c89a84ed25b6227c40b911916aa433c69888351d4e1b8c012928f0491227e03684ed226a2274a238b8689db44d4036889d170e302c276813f17ee302449c86f728362ec44638b55144e227c58d4a2786c6112c37b8bff0f2a2ad45348af90fc20f6c459830f1ac647bc8208d4918e60e0469e823901b624fc331864f0d0e2f4a44ec06d09da2ffc3f0889d12064b6c9018a27180a44d4a0d8bb1205a39ec5e95203913a4b6c03686f71785345e5fb8bff1b2e2ce244ec06d09da04fc44e8a2717ee302c8af8c04944f313468b916323fa289c7b7c84d14e122760368c0b09da04fc3718bc323d62274232884f05ca50cc7b75119918e44d27b7cf6f08793f0e69e8c3b1bfe279c0f9944a89db13b43bdc06d1ec9061e496818689db01b409f8bf709da1dec89a88c708fd1dee60590f10882356c60294330ef643c40bf8c0a9edf1b540c8937d144d1dee6268a272232223a276c06d181643c45ce813f17ee30245348af90ef63dbc5c3844522ce356c41a8ea71082210c89a86dd02e213b45f690251a7a258461d89a512f226c44638b5527523d7c1b183810ef23f0c9cc44ed8fc2516c2768024a26b01b45e1502b885210b4246817c9edf04fc036877b1a2e04fc0368c0b1d4e43c45ce8c2b16aa371e4638bc29a6f0b5c4134d17989a458c51382ed1ce210f40f0888e8ef7302c8788b9d0dc6309c63b877b170d309e60590f1113b3a9c46e477b8ef650cc44e888f0f7a289c2ee8d16913b063c44e87c113df0b9421e489d831e10e421e81e505da289c06c86e1037a40aa3dec88f24a6289c17591528ef74b84172886910d6494c0c7843c8ed3365c5fd42bf83d23dba036c2bf1a0e01b20c3c6fb11d622740c3885685c30ce421c41878df60b82036c13f057e2fcc03687e125b6301c0c3873f263e2fec40b8b350f7a300441b876885d31b8c4714187857e301c03692db027e2fcc0c38c01106e27bc5df4187857e01b496d90f1030e1dec5df418780da43c496d813f057e2fcc5fd89030fc2061c39f8bcf05d22eb43de8e7b18011ef63a28741276d0ba63a28741257e0d546038bfb0fc2205c59a886b180220dc3de418780da4b6c17482bf180e43c409f8bf31206506c40d8187180220dc4f7c6f717e62fec3ca86d9056b16fc412418786ba1bdc0c382b50dba27bc10784ed010527be1ae85110a1a0fc40f093208f7b4f2c25a850907d21ef2174c2bf177d0ad61749163242a213c15a42e98dfa4b84765943305690afe15f88bf05d1227e34f89ee8ef7061c65091fd08e606c4276848285d301b448290f112064b6c09f82e9057d11be4638b5285d32fd41748baf17fa1e543f0902d249d0ba65fe87950dee1f8440b941b0c921a6c38d873f0f262f44817830f0ab21dea15fc06d12162edc23782e9057e04fc036890311821cfc3a08745226a463444f844108d232e44738647013218342e98c2710364f141ae83411e02336c5378d37042213ec02c8b011b8e0b0269bc35d20ca143c20386b2984f110409f881717722c9c5ba92d507b237ea3bdc77b0422480a44fc06d12060afc237913505d223ac44f8857041e14342438d3689df14343bd821100ae0c3c2da42e980da242c5db846f057e01b448191350dba1b6498c84ef05d234444758469197211ec8a386470d0a1b0a277d3190dba05c432485af184e1e24108820910be1a3c475930d088211a427d84ef07662dd47198b5ca633218423c88eaa26b4c6403642e9913a0ba442b50a5803a3c624acd1fd095e1432237d13500d90afe036890b120a2f0437d8bb681e30ff412a82c080db369423780f100da205c09f87e112b20afc9b388bf17e22e9c5f78aa115ca380435c8ec318f24b443b588f111e64c9c133832d0ab2185c24381d526d619f493b90a512e54d9e3f0841917e22e9c5f78ae51c021ae47618c7911e223cc19686170aba35ac4d389c50db235342df832905fa209215fc0f1284e23c4078813f00da11bc70088bf102e0a6c3f086b9057d2566700829b0d72109437d870105ee4e949b38bef17e24b4499388f31d861f44243895926d54d9e14d86b926cd4e96700841926ce2b945f78ba717e22f8c4798ec30fa223c4395832d0aba35ac9bcc9a7138a0ca46a65367977623c415fd435173e2ef456a82bea6b311c4475446f91e203c4237806ca68f05c447e527b87e227cc5598014a483110c1ea84e4a4272ddc1b18b44a3932dec1b18b4888df22fc38d846f24261b642eb91c8a4271c6c2378705239323cc2438b7528a6)))) (q (q (q (ReplayFast.packedGroup 6 0x42231ac4c3265504260848ddc8b4f231c213c02508de0b7c95a87e1084e169c31a858b102e22745dc4a1180360074505489d8e861c6c5de87590eae2274371935c913b2ecc5dd8a45271a2e2c5db8b4325aa2c9c3b7876d10a63f540fc85ef283d18d63f080250b4e1d643ab846f1cf9169e16f85a7102e18d401245a7804a11bc16f87e11fee131c4398e7c88df1d4c2d3846e884f00948c58743004a462c3ac8757117e109c29dc875202d109e3f092b5004a22fc50888172032162c8c5871b113a1ae42138a5515ca2e4c5f18b4b1a6a1bbc3788c2b107e25844e8853b26ad109e2138c9ca317284440b802505be18d643986351fed284601290190fc24aec3f08025117e406495a8a112396009480c92b51c021f849f8915f174e1dac5e44a1197e22fe45088baa9a7320ec5454c859ab620dc2208d38884f38049f892cd1ab632142fa81ab1ab6454418292cd271a50644b08b4513a2109a44ecef51c022fc45fc8c03169e2bb452e8b9716662f349668d73185608fc7db8841113924ee5cb845527f110962128b9f17662f046f88d5b22a22d746b1802f03560c145dd8ad512c2158c4cb91b10fa90e6e3ea839b1165229e13a839e884b32745e042f58df624ea16fc02505be109440b82f50eae1d6445f88c116ea462c5dc8b2711272a5c5c542f5804a229c16f92b5117e224c17a45a78b4e21cc7fb88752695109601287e108de109495dc757218b1d6473ec87519e2006c00c801d246e387650b91131415109601288a710360b7c45f92b5127610941ac82f585ea2dd2474cbbb1766444c5cf42f5927610944608861117e21cc7fb88750e0e1c142128d6d03c21b842f1802305ea23a418f91c1046635045c54d6da69a00746b6493b90e63fdc443887511d6230470e86d9236a3d2c2f1446f8ea621cc7fb88751cfa343a16fc8a7256a009423787431276205c16f86e307524cb4854c87325750b7e32487430b5e4b1435482df215124ee01288a708de43143f0893b23972ff45fa8baf22262f4249dc02508de1d0c95a83a90dc61b7401292b5114e11bc49d90c507521b8c3a188731fee224443a81e1258a1e3c00c91cb032548a60b888731fee21d424381e11e524b8c8e750c58e86137473e934f10e621d43478d0e927700942378743256a1bdc862446fa56a4c7c49d8bf517362e149148817166e2a5c23752bb9fee21d42659016a4534ad4700893b0fc2009480c937aa4071dac5d7493ba4061c6c0129019256a24ea901c025256a0ea437190c5918e4aea80cc75310e63fdc43a8e7d269e1a246874e7d8ea607940f093190dc1229e95a802512364c7c01288a70ea61c6c95a891b124e380480c8c03118e2fac5e88b8517362fd457a8ab114ca1f845a9836307aa110c54b8d4110a622cc1c08b370472193c3288fef102e251473e883912c1406601288a70ea61c6c95a891b124e24ee35c88c7075238043f0893b0b16205c77a901914aa2b945508b2f17262df45f18bc916963d3c2218d411d6e1bbc1b19049870208d469e88b31f8e358280cd2cd2032480c99788370f6237ec5a75019a59a00bc59e8ac928322e0249dc3a9226a236c9c69229127643145f7493b906e210c5fc8b4f155229745cb8b8117ce2f346958d411276406482448a7a56a009448d88a7263f2f04986cb7517722ef441b902c914f231c012891b1136229c95a930d25771b740b8931f17362e145a992bb11f94c7e36e81711fee121c8d992e316fa2e049f78b70a633169c876530d88fe1b8c1d48b9b170a2d4c2218d4106c608cc5e091eb063e0b3421492bb890e3fda95ac86700494a3e107878ea49f493c80b5271880e143a927d1cf219e3ca273ed38d226a29945588bfd17ea2e6c5c28baf16a639f45e887950f6a47b41ea836323de193c32882390a6a30d289ad13524074cbc46f5135967a30ac5b8511988963d7a824c2390ca224fa146c5df051940c65ba902da2ce2e2a73fc4c725e64bfa737c115008936560e281fe9aff2cf41ed8b029acb0cdc1178298984f2e541ea8b4c8ef7237c1bb8e7e89db09fc938430f85da08c209fc3d515fd02665818b0518ee2c62036c469095e4e2c21c40258ef6009438d813f00da2fdc5ff879518122ad45348af90fc21ae46058099102e2ec418792db17da13b45e18c27170e37cc4638b5508960d8c8448d5b116624ec4c289a51afe2f4c6b28e2b203219440e5893f044a4e0a6bfcb550d721d443aa9253064235fc1dd931307b612d47918b1a9aff0d8c2258c73070208e482c80c527324e849d34c2797ee2ffc3ca8c0b17624b6c5f68bc30e362ad45348af9118e2d546138bd31aca34ac71590190ca2099c07c9089127624fc13a8b6f07e212b41db4c2788322ec45fb8c0b0f2a4b6c5f6871b14d22be43a8875524a60c844358ea7180a42243da893b0472269469b4a2791660e043dec0c501c113b63f0806d027e2fdc012871b0132205c5d8830f18124b6c5f68c0b17fe1e545ce8ab514d22be46e38b552752115484484ed17a635946959019044e19446ca44ed88aa357460287510eaa21ac929430f813201b401288170e7e1c6c3f08bb117fe40c45e9409980da302c012813f167202645c3830f1b8e4e12187cbf717fe1d043a2925309de2f0c6cb88c716a9026609f881b0b1601b459c8c0b004a1c6c5fb8bff0f2a) (ReplayFast.packedGroup 6 0x48a491b44cd853e0bd445e881a85eb205c14f8d07004a02dc481829f030e203c17a84cd17ca14ee48b8b948213240c0848ff710e6315448b84cb24e63c62266c025016e240c14f818708de203c17a9233004a02dc481829f030e203c70087e1273e1dac48b8b8885eb11bc439853a830f061c17a429f816e240c01287e1053e11bc85484cd21a64b342d78f74a59b434c26688c310353dd695592bb25863dd495452c397a224445e352bb96da24445b14f759eea244495d8c029eeb2cb47ba8be6a1a7009405b829f2152133423787e121a620345dd8bb316ea3804927d22916b9434e14f80b70fc2009423790a9099a4b0c48890d317ce2dec5f28bc7249e2d8a961cb8517a22ff46018b6d25773dd459b50d3804a02dc14f891321a62e5443a8873229e33c2869c29f016e009485484cd08de1f8495d8bcd16d22ccc13890d2a577009405b829f21521334237879d25762ddc5908b7321462d5a95dc025016e0a7c85484cd08de1f84a038b5d249f1e74914c7bf164d42a648190a912263fda266d229101e380401280b7120611bc14f84cd249e4aa2955cb8512222dea954cbe512222ff2927c8170fc2493c9018bd0a49f205c48184cd0fc224449ce8bc6899b1bdc43a889110e613327fbc13902123fdc43984cb15f548a6012846f102e203c3f088e91771444e3238472853f2fec6008c0722262cd45df88c317e620dc14f5201877e2d42889c02508de2f3c5fd87e1102e203c5d6911317e5475e36c91d70dc1472e25d84bd257d3e5631385e298eb3ca457d8d41239d072e7ca81ca838713942738323038631d28d9c5f5287546c65a587951699462e57d848921f9453e49591089bd708343c5465d81ae37ac37085ff0db916be37b8ca126de16bc0eb865ca18b076c0f2816ca0930ff41258390910f0d5c283465d8dee328434d92e50cc502de32e80b7177d04262648ff6816f02dc45e81088b5721aca1b92fe821302dc084802510ce221c2d54d51898e452404e4109804a042405b880d0ea61f8446188671aa13ae6287850b06b6120a6a8cb9f1d722eca084c0b7117a00940848ff6899b1b743c781ad83ae06b49a64109816e203c01287e108de219c0848bfd170a300c59b8bd121521e743df8b6c8213009405b8109099a35427bac79d0f7d1336462886708de20343f084cd097a12ec7ba44cd8fc2203c237880d090e3bd48d9886720924aa4371889110ea1e3c0ed84cca093132c2648f749aa3009405b88c51aa140662ff86e09eeb21cc91b801919e2006c00e8a1b1cf6285a6a8c87310ea219c91486dd0dc21b8c2ff85e327aa12f47a54c8597764d846a84aa39e52112c8e741098cba2f0401280b70cba121c46291b302121b8c7ba8b748cbb230c05b4109804a24a449393d4816f009405b81091546169c32e46d38da6426232ec91b0cba2402551c0b7004a04245518e0510d630042628c0717f62fcc3ca8c849f9330ac5a84aa3804a3fdc05b80250212197626284c705bd042605b8d07016e009432e8025021202dc54fc4bd09760b7a44ec6510e52314a084c0b71706301c5cc844517e6356c084465d9fee169e43a8e0485bf21cc95f4109816e00944338c00816f02dc0848bb8830f1d0c49481870df632e47fb86472401042601282df1252042425985a708d24f6c44388ea8b4f0b7c0128109096602dc95a8e01177a32145e04109816e009416f846f0212230443985a7102e2ecc32e866b8eb221d4980465d9b8221d47fb8ef3097a473c67890fd003219747e445a790e611bc3f090c50a771f847fb84bd1cf9042605b802505be11bc95a8e01177a04245e0442590ea44f2084c7e1176624a441b91511be232746ad90db16ea17d42208305089e112c5dd8ad5168601bc4ea810910362c9c2c587bf0a6e2d747db871b0271042649487e1102e0d741fe84250972142205bc02505be24a423792b51c021f8445f80b70a762fbc5e48bf502121d0ca0d92ce82132f245728a5512521f845f1866b16fa39ec5d38817165e169c38d87570eb2042431a8b64821328cc1e68271021119ae3f08aa115ca295449490251cf62e9c40b8b2f0b4e1c6c3ab87590cd62d2c3df8b6507d212e443a93be8f7f0f341388369153d19ae1ec90cf08960d8c7a78c73107a41222d3c139281d14ee16f80250f7e169c05b8929117e4ad470087e10cd62ff459b889d0eae1d6429d489d8272363c5b6466b804a106426a87e1106e45446f88c9d1ab6436c37185f503560c148af87570eb219ac961801d00363f244f8823f08bd1efe95a8025117e169c40d858b016e11bc70087e10f7e2ff45c28bd1166e34e44638b3715ea29949558b5326be0f64861836323e220e445989d10c9e14da3dfc025117e02dc41b915f0eae1d6433588c7249d19ae43a80248b4f009445f87e108de205c05b85a717fa1efc5d745a7804a1f842378817016e4aec8af40b7a56a22fc6018bf11c021f842d3881b0b16231c5fc8b331ae629745768b4f259a0f6411f90c31d8e210403789d5016e14da32ec3691545169e01292b517e21f842378bcd17f2205c8898baa884f2ba453b8ad085bf009416f84271182169c95a8e010cd622745dc8bc10eb21d5c64e8c850dc6131432e92f3229e29ea44ec66b0b4e109c4608bb922be2f02335c5a7256a2ef2084c7d50cd6326c338836b06da)) (q (ReplayFast.packedGroup 6 0x4e7a784ca5f10261a9c32480311c3b015c84e4a5f926e0fbc108840b0d5642bc40a8c6b228605bc0b68113227a03d41aa84b514bd1fde9808bc10fee0d5449b87a71c3a3c241f7821108161aac40a850f18d612d48a14f098f4e016478488151d4b102475280309c3b1a9c018886b1c39339649988130c9233929cfcb8b17862f044848f40a33b24d4204835d0c5a1d8c0f48e72a3132e0443f91ce8cd74dec9cf8b75116a19ac5d98bc1231218b48ce87628cd71d5c3354a178032007400d8a16a73f4dec7ad8b75273e235485c871b17163d045e1539f90ce22dc9c5d30d27072e2c48a8bb6a6fb02e43e786728a071aa43248502a6f703cc5df4d0d8c8a34327fcc9071ff11dee016877a8ef324543bc4c498fd231229b7c917289d148e4828522a44f1fd4913521b8ece486a93ec1e924f900de48480369ff33c1c7fc44f39e0e13ca319cf070c65229648388a4a6cf243ca21477987a61de2246c91709193a9649c8ea48f7f1fac3df4c518322314287bc91121ed38de86d8e3680db0d44036535d91823e1a02dc8ed00b52a1e86d8a868c370fa430d49ff93fe0fba39ec0b10e794576257915ca4fb028c93e51df84e2477a89bc7e3226d4d5e3f3943c84c31c1c13044478142111a9a6c79d14652b3e4838ace9cc30f54730514f8e9e453a078c35701e137563d08dd4a5330d8c9c14c458d0e31127a4c6931e9146163249184a00b0f648024f7985223de2759c4191d653db639f8f6c9ec317a47b04c0d86ea3032879c7492531176e05385da9e6b17a48794071863a01c2793c4071e4d12362468f34a68f02bc05884ea91ef125c47b534384ee3b0a99cc0c127314cbe70088b2a32b19fc8ca8684a65b1a5433f93bb0cf944ee89d8be4a65722ac4b5864a81e722d40794e879d0e2eca079c8b701e54c9e5db89071785346e480887310ea346a988cf01059135863288d60a3132f0c5db8b5d120e321a876c6ab21d945f616582c706a60a62202c6ab080a234a876c40d11a503ce0798bc098e32db459b935f18e1100649986490802234a854c93723113db6348867f1986248c8a243ef926e1aac20588d281e703cc1f790ec880310043c8878903720764109489390ea473a266ca6f11651006499864918da1e240af90a10b76149c99c43ef92662eec1f783f523121004204840b14de4ad42668bb287df2dd45c583ef1eda4c421f7cb7517720fbc5ba90a917722dd4202840d11250fbe1f783f9112543b65ba80f3021224cc46990ed0d561a9c02c88bb1d4a2ee445d8f089d4b0d7416482cb045647a4131851106363a92876c0f321da45f45c593119fee2f0a8becec510ce21cc26484cb00f143b607981091266234c355869121510f1e24483c6a1532e2c584938716ba2ecc1e3c369078e312a68dc6951a1e07840f290ed0dc103ce079887510ce2484439890111763ffc7ad807903c212f436e86e3261a346c48a845517c6357c5f34d1b96e22e4c5cb932f1abd01e600c801d22fa3e5403f85ff00f103ce45d80f32622346c5c28c0b17364d945a993470db9346e5e188bb01e64c445ba8b8b16860d8c24786dd02e2346a0d7c7271e8103ce45d80f30776102417a8beb17c62dec5a48a9b165903ce98880f3021224d446986950dba1b649668d110d0a048c8a38969096a189c89e40f3a1522f0206ac0d5035e03ca988d311126a240c37193fea6234c9c3718b7521724c42993c8bb02124c9c20482f5176d4c9e985835d176e22ec17a531997363df45a95311a6862f0289dcbe3165a44ec5b1530ba5fe4c2c38c52ff8c164bfa985c1bf0372144297fc60511554b4e3ed8907259e4b4c5fb8d8b1671202e5bf880b17f94b3e22592d285eb2f045ba82f51785061e3f68b2e8213042445a8186a59b1b7436c8d1125254b0619e8298a4e72e146058beb16322e6c5a993651ef9493e9938bf6942300645084187821222e40c38bbaa1a74f7c5bf480b97fe2f9417ac9070fb5061e08488b9030e219c5e1810911722f0408488b90212202c17a8bb8a01f493c4ff42f58212434c80782f516ea2054449cb2711262d0a807cb750212204c26688bb102a49cc53789ff201e205495acb2716ba4d845a193f7161127fe4998813102a31ac20582110d5605b43c8914303ca27fa939d24f102a3c265938b4325aa2c242258f08a49f0fd4409881518d60844355816d02de1f0c08986fd01e9403e5948b5f201e2c2a919c22b008d434e98590d2a453321c594461ba496186a237c46f0cfd434e084818710ce205445d933485eb22ec0844187821222e45e081091016061c17a90d2a01f127c1e5900ea1a72edc5de8bb91786241c8af50a9976e2ecc5418bc29fef24246ec4f7592122e4a70ecbbd17722c9c5a185af906e365a2d1d31116e90bd60848813099a22e45d9810911720bd45dd44cd8d22339c237c67d1a22475a17ac1091016380440987e111721dac5cf429f97de2fe46338bfc830f042445c8109124221d4439846f1202202c40987e1030e0a7c26592c124e633c491b80191c390a7e4058e01102a204c3f0940717761dac2d14187897a33c491b801b0032007450b91871415042695a829f1a0e02dc481829f117e13344068e01004a061c23782f50fc204242d7923311823c6492793de9e332dec48b8b708b5f22fc43a887318aa12f467890fd239e) (ReplayFast.packedGroup 6 0x39aa1afc7550ea200840c880191f4a0b8433d90cc824b29c4009869506be005417a90af262d004e1af88b50cf20054009871b1ffe22dc5e0913b27fa241c5ff8b3925f22fda009c8b50cf2005417a8a71259a417445d88b704ca004c00f8f6f096212bc14b8231086a1b848ca8d11024a1a6433e4f6f8026008c00a8a71151e4a4c31585849da329745548aed1879314652a8aa115ca30f2009c8b514e20054966905d06be0bd462884b1095e343c1788013081a3d2c2be940680270644009915298a30d7c45b8e01002a22d417a893514e24b3482e914908462a3c206818925261c642ac857d003a0d5497f87e10fa22eea206c049008a1a121afc8b5002a0bd4538835f0d2a42bc62887510eaa4b1c20694371d99314633f907d280234946288a8f003e12c40924e6b84ca3b42628cff501a64b242578c5086bf22d433c801505ea29c445b835f0ea21d54963840d286e29ea206c7550ea24b24257801886bf29c4966905d081a0d7c01182ed1ede21a4132858504624a4c14b801305c10d7e538835f0bae501ca19804886bf29c41af92cc8cf322ec53882f5081222dc33c87510eaa39ac204803106ba205434c805905920b2c5798aef066e09fc8f484368cf329c417a88b50812005433c8a7105ea1024735c6951cd5433606c846701ed19e6966893506ba20549854423814a028c0c7809d06660bc42ff8e2e881b4b240c884b1095e108c687435f8e32062437091950bbe011200ac2f5095a29c41fa8cff02460ec479180150ea210349df401585ea12b400a88b5116e3ffc1fa83b114e233fc0918f23151e34ec33c8bc1219a240c287850b06aa11048fe8aef0b9e1b64371835f17ca241c5ff435f91c63a9c483835ea19b005417a84ad116a22dc1fa8a711e462f041d88679151e34ec49a850b214711046d74679a3e602042eb92150c1644946fe440d86620cdc21f8d3b126a143a00aca7105ea0fd467f8123095a2acc1d88679078a27cc57780150bb21b8436c8189116a1c64302860b126a0d7440a88aa85eb29c420680f30e3622ec45a82f5217222dc7ff875521464c34a078c0aa14742e485190b9254e4f6441a86e3111e0a348fc8a7aa14739b460542f5916a42e445d840d21460bd49bb45af82360fec2d750a394e2103407987550ea20fe48518285219a0ec2899d30d24e543361a090a3899e4efa728c3531a8f0a1416445af9ca23c8a2d5c5af181510362d5840d226516ae45a90b9116e22ec7ff93bd102629c434a840d2146015c2d591910e36433425f940325ee15cc2dd862f1a8e36bc953845511b650ba6a3cbeb1736351c58c52f79f4a3b3433d9390a32322dc45d88b50d2a4cb483e93b327864f9c50f919104c90b86170843ca58f21ac9635133a7d23dfa2d7d3b724a50d7e5968be70b5e2f8a19ac8ab066a0d7a206cbc314e24ef4a0f88b525ee42e46d288b50d2a22ec899907d0cfa19fc20693b30ae6045489e8ecd06a609fc78b542f972632745cb542d906e2d3aa0fca71277a1a5445d88b50b5716ac435907d0cfe4ecc89e52f78d2a0fe433c92f7078a41f4a0cc1232279399676681251cc94ef645d93bca8232ef441b8bb8a80f4a4c37053bd916e22d485c94071ffe2e2c5dc8bbd277a2f02a07cb9b18fa2db2a03c8b514e2501c2d5c7510eaa16aaa03c86b280d4bde33c83f9075e1a148ca83b305021b842608af303224bda33cc3f9078a19e4866540790d24ecc687467987f20f1433c53178cfa19fca008577262d4ffe33e867f1a224ffa9b9c3a11e2a4dca98bcd2523031b848c086dca26719fc83e865d226519e63a887550cf22bbc1d750cd8ea21d5498b43c5897e43321dec3bd078a2c726a7c3bd1a9d500e0c890a3024212fc06c8439037603daa00c67d0cfe14ac9ffcd250dc14fe618c8264a76319f468886d8a26719fc83e93b30249438e18e84849957046c65550a39f26046c1fd8f230ea24f0c8994e5195e60ed2642c50f0a1206dc10a4a719766232c9bd93a5177629c49d888b711964dec642800517722ef459393610fce3b0a642ca71276222dc465937b095a0fd41d88267190a00145dc8bbd140a3b0a642c4ad07ea0ecc1d890af0d4a2a3c21f90991ca236e2538c8b72762232c9bd8a7117763ffc64288b5126a0d7440a8409233a4c2c43492150dba020403e884f08ca063c43588ab0a222bbc3258f17042932165dc8b2716ba0efc1b090a3215e3212851cb5d0f2a428c5cf4a71a762232c9bd84ad07ea0ec41d991f3109a29c46fe9291233a438a7b7c2ed10d621a400d818f087a3dbc88e4529a23a020c0c48528a7ef19142db4ca795de44f465390fca7d742641784dd38ad2374a9efc10701714f6e3ac84c712014f4626284c715f54eee2ef83329cff131473f509b8766426c1dc4c6598ca2ef29d8c8b5276242e45e193bb27974acc47853bba7762eca9e2d2ad11e14ef622a8d5aa7772a0c5db53b790d64bea9d9c0a3031e1b7437085ff12be417438c843d037a31449d985e300460bc29d9c5df05da02729d8c8cb26f64e9643a8873274a1d6498053a5924221d473f8900a2871aac8a145a78b4e24a454f8900a6f72efc9bd8ffea73f2c446bd8b64a6f719ac5df481988122064469466b8cd62eea64cc8b517f919ae5ba88b50cd51fde3538c988cd74dec33587430e821d1438d83750fee))) (q (q (ReplayFast.packedGroup 6 0xc7e1ab850705620c7a732cbd117360f1c5b64e5987524c0c5fa4e099bca30ac8678b709bcb2e1447e8b9a9277463c64e893a9b7f08146f24d5198022fcc41b8c069a372fd497e92b699871fbc3f88b249983405c79484551dc531962ba85b28cb7475c2f1918100fe451a095c021032235440958c4d0cb60362094c4c7031e04a2553c7570eb20072547c019003a010a538d18b239d297e5f289151729281614483f913ff3ce471a49c78c4e14ac931495fa74a0492335c18f098e2562092c66b024a1d1445a871b17862f0499388f092b3028c369466b81e60494316866b10a321c400d466b81e61ffc092862d0cd621c4428466b8c5a21c400d866a8efb1df44ac45578c0e155a185c30b05e123a65cd849516d921463b1923b24c51b4e9f5843e8cd71d148ff801907790496079886f024918765a5850197922d942808b108b57160466143af87de24dc35385bb1032015a149c23f164904960798865024a008c438801b031e4602092c0f3024a219449987ff08460ef41d78a710df20a4c8fe835b0c3a0074258863d1cb10a4e09280f30ffe219421183bd14e216ac30e83330a560a4a30ec7ff01460b742008436852716ac07987ff024a21942118553116a22ec93187df10e2063c21c848709820a4c87690cc8b5703cc3ff812510ca108c1d786e3077a154c45a88bb088221c400e8333116e063c2958a8f0fbe121c260829321da28147328f748aa749a466144238322154c626412581e621bc45a812501e61ffc20084b10845154e80c8dbe884722ec9d9440198c6498a092c0f310de049215ed2b30cde2f42092c0f3057a100445a914901e61ffc09283bd075e41742118cc0857b03cc15e840190e2006c10dc18f151d04a6094821b03d50af645a914901e61ffc09283bd075e0af4295887106650ef602380490fbd0ebe36c86dd031e498c2958048857b22d482e80f30ffe1f7c4388f0105e2063c45d895f0875084e00e801b0819061e5a5836116c904968a4835f10f6007400d804924c503ce00981251eda1d0c76280f3098a131c7ff88bb116e3d6c439886725e60074508801919e2061c50d90ed106e365ca2b4187898e13142438f29194e48dc2808a12824b004c4658fff024a19ac39f80f2824b22dc00981250e7e1a446618187126e42a439f867f04264ec468886f925c247f42a98437095a12bc9ff8d0f042218743c841878026049439f86910cfe22dc0c388130801084e0c781e5151d061e09280130e7e330c348867f116e22ec7ff88b52762344437186e1031e084c9ff90ed2522061c5e082bd08aa39aa15ece6525f5084e00981250e7e330c68886e1031e1a449d886fd0dc6156433f88b71ffe22d47c9821312664a443c88e010c820ebc0c382bd171635a45e142bd8fa22ff2092c8bb0026049415e83bd0e821d1478488b711763a9452f8f6e877b049400988b72152049415e88bb00260ef463589ff1edd0ef609288b711763a9400942bd802624dc25683f519fe0ec41de82bd0e821d149df440fa3fa142a1dec337066210fc28782110d490af61fa84ad002622ec1de900f07dd049645b88bb116a004c49981250e821d1447485ab0d4e204c32488d3213a44a415e840f02be1fdc36992e0857b44a484182bc8b57004c09287450e821c6c45b88bb116a21445e085ab154e23c2428c8e9002604943a28741117643b402c885122520d4c40a88bb116a271a474c013024a1d0449988e90d4e204c32488d3241a4272474c013024a1d043a283af116e061c4748f7e875f42c41d74125824a2f0c45a8fff17822e2c6328f7e877b2a3c35283b2875f44f41d74125916e22ec45a801310d2049443590e321da2f041de8d1b06be121c70450ed9266205487650e390d221441af8487219b28147048f74824b004c4358125260142c61fc83c49c3b188c2d94cc9926e1a9c40c83ef1c390af64098cc9057a2144455833b10c6438c21b5083999221ac4284f998f3a209a7bacbd316de2d542808b1a940b302c5b68b9b092a4c6a0c3ca05030e2e9a7b7cb5d16860d845d992b5177527fe4ff87450cf13a9649988151d4a43b402c4187830e2fba735cb9516462e5c6f48b589ccb4c2447188e1106e3dd26c5cedd254a125484143bd973a2fdc5b78b55167211541de83611b15382655388f29a37515c508937f19e1321618d82628b5316a40414a71a5c24cf24e3c0a3014e0cec780843f086e0b140c486d090a32bec91b925321fa284c8b88f2890170d344ac4679881608448a144ef85ca214441943af87f20ebc57983b2886b3fec273435f86be063c8a493e501390d7e05180a5277504960c784c121324b847cc401394e2004c3a980f3216222d445d81251242346c9a7890085eb12cc4804125814a4eca009ca7105ea004c07987510eaa22d47ff88bb116e0d7c34a81250062202c99a84351672302c5fb925309de365a21ac80b086a241c89d435f916e22ec7ff88b514e2004c07987550ea20bd4092835f10164cd47048679170e2fb459c8c0b16de0efc96946799c1210d44838b7b16c62cb45f192cf077e362a21ace0916da2cdc1df89c686bf1024018835d102a1a6402c9310824b24d41fa85af002a2bbc924401586aa12d4642401385ea29c400a867900261a5409287510eaa22ec45b90af1026015c1af8e6500360b9c257843708ca) (ReplayFast.packedGroup 6 0x403a099ca5b0a190266463813301324b5c32f86d8825301545554099826621d40948099125221cc70487030dfe04ae8848d6c8133230c10b812b23d60bdc37f87030dc604a443a8133117e035c2c588b9056221b44398d6d01321a2476d409988220d3c04c83a914ca2bd45588beb17ea2e145e88b5317362ff46e183db09164dbc3928d491f8510469a28c06869f02641d48ee2856322fc0998e151b75085e46180d70d4604ac37f87030dc604a443a8133117202dc45f88731cb235b470280550b7a2254480914503b619845554193869e1b82095c129117e11fc43a81331172035c05b86d90dba04ac80886630d121a9410b887300f206340f0890107720ecc4448897082e0a041588a630325085e06b81330dba22e405b81290db204ac80886630d12230c0b888bf14de1ad4280915f16d217ec772412b8d46198c70e80ed25ca451c0f0867f120222544369164825304cc46190e310ea04cc45c80d7016e22fc10b88e50e0647ac6e58e15025621cc0948cc0825722fc06b812b0821239643a8133117222fc36c86dd189a063c3138cc0842f04cc45c80d7016e1a8c2088217031e131c3708901069e22542d944118846064470e86e0842f04cc06b88b9016e21d43518a8f23d6372c38186e3117e1a8c10b8cc10c7e16f402a88e524ea104406d812d02d123964728d1b127631c45a94cc1803a3302547c6d90dba31340c78f4b1c3a006c2f18049151e191471e4e1d8c7e387270ac0d70d124c5a6ddc099075236ea702c6a31ead23965a88c071aa223945cc47699aa21da2501c055058902de40080b682671d5c3ac8e15118e1d643ab88bf01ae22e4501852f0a9621d47029017026628443f18d2990da33c23b4cb5117e61da459a4aa79802356c5f94a038eb21d5c38d88bf01ae22e443a8e05154e429480b801b1436167400d8a8f00923ca43cb88372186280c40b85b70c5e237c2208aa308aa1dc457d81ed12520d746944e7987ee01547284d1b830e346a732c055213938a65fa8fd5166d1f069cb87c08a0314045a54dbb9cca2e12687cbf51a062ff2612cbd116322d4c5b683db25dd303e20982c292bb30346078b508ba72c048db8afe869f188c29591808577101c4ae4193869e064c04182bb030600720c9c07f0ba602740c9412b81ae1a24351801f025517be2fa85ef0ed923fe601879717e914065b288ff0a012b9e5b98b7d230e2dda380cbc7230e2f8a2cec8c3142111be9d0842c81af219c06b429f87da0eca06bc86d11723c2406b8903117e11bc48083410b3a0a7c9aa459d8dee38a2237cf0901ae240c237887505ea1c02237cf090b3a1bdc36c8ca101ae240c2374ad3a4622e522cec8b901ae22fc9aa85a71e12035c45f92c309ae2b4c463859c95a7035c45f88b926aa21d4809459d91723c2406b8903117e4d5426b92ab10da042495486e30e0647ac37f835b265620d467d8e010b3a24446dd8b488b3b42c490144d7920622fc45c82f526a9035e06b84d71e1221d42ce870190e6437c03c46598d3e41422cec92b05e9135e78480d70dee1b64650892708df11bc32386410bc621d47a581e1120111be4938ca10dee4b143c7869f2841035e45c80d70b4e035c45c8b99117e301c46188c71aa23f2206bc8c70b3a3c2443680d710ea24a4480829f90e612f4687415586ae39e206bc0d70b3a3c2443681550cb211ba0aac0d70dc60554461829e82ab3c2406b91eb10da1c042ce8dcb11722ff45d78c0317362d4c3f483d516da0554573823317ea2b4c12b8c25166e135c85b4dcb8986372a573cb9b16a60f545d7886d17fa1fa43ce8af514ca199417b86b916da0d840aa8233070644ac3da91f1116603144b7415596da21b45fe8baf0fd22d4c5cd88b9016e05542438c25215636d41ac826701f22b9a0aacb6d10da2ff43ce88b91202225c3e88ec31b1e15641338b370d0a19f49cd815505851676463859c9edb0d6412a82ca8b3b035c380859d10da3c2408486ff23d61b8c859892906b63db46d4932aa1674f547b6cbfd17a22ebc6018e7d8fd239ea2cecf0921c6035c38086e30b390a7e14f942e8b3b21b4463859c9b970e4c84c887510e6063c653459d9186372c7b6859d11c2327497e459d979a2eac8c38bf0853f238446e8d19285a4bf206bcf0910da1b6436e8d11053e1a1406b81df0b390a7e43a8e7d053e404e7848e098dba39240f08de590e601e214fcf090db2433414f46b597362db45a98b850912379214fc8bf1cfa3c2436e8171118e230c14f84872382379470483a925c6236c5be8d5b17010a7e43688b91cfa230c70088bf10ea3c2436c85bf0dba21cc03c829f03be42c485986d90b7e0a7c8588e01118e29bc45990130d6a1f443338bc922be2f32809cbd1175e461c80950e392520bd2866c8c3203539f64618f090dba063c4368e7ca1631f8c3f48ba69983006c6608afa9cfb21cc73e5083906e44d235ac8c71c0229bc607913511664f5464f938d0bf2236c84180db0352031433186b5025e03844bd894f108620fc5f85083981e346c1c0942ca0333814807d38f21493c263ac875711723c2443a92be9f27158c3f4902e9edf2e4c6158b4a9edb4fc45fc4f0991861d4c43687570eb239f643a8e7d14221f8c6784dcb9c022ff45e88dcb175d3b8e5f5931917093b165fa8b5321862cda735c18d2301)) (q (ReplayFast.packedGroup 6 0x444203805506a23c9c164824b050a316408a85730cf61032069c1110296101c02a80ef01ce03ac0a28cb301a618842dc85710ae644f409683511a8d32ce011824b118a32cc00d8cc10aee3e92310c0d30a7a11cc04183571b9504460a5840700aa20247078111227a0abe2bc86210b750446404840700aa4a1c0a5811103ca081404e8e410aea03ac2dd85b90c0611cc44380828297101c02a8cbd10124a1c0a580a51b7611cc6f28e0a829701542038cbd1012383c0a586970d4644f42bc8e0908e633cc157839099e72024707913d0af22314679812d004215547214e09997a202402a8de51c11383e14383510591382e088809d0aea4fda6ddc14b197a20242038055250e05441c88dbb227a04440f2809d0a0e15d4157c2af0fbd38262bc863b0b6d37960a58cbd1012101c02a92870a7a01145559244997b0544203805506ba205c78b8f270456372c239824b1bca011429e8055102e191465e85b69bcb101c02a8113102e092c1ae82c9067e0a626e5cdbb0592141c1d682989b77029c051835105922bcc2834d6d880e015472085bb0b72082c3018d1b88e64a0c0414cbd880e015468d81150aee15cc08c8045197a44f268dc40700aa0d741648f270456316470b8113050a44f42b88cc098b30a6405380a318b13306022812d18ef092c14082c698e318244554c598b1200840964aab822208147474a8f8caa22ca531c3db06ce03741c1493ba2a208e44298797193a356c8d9837708ba22cc4b08f431f9d2226310862d0f211c9633f81190425159613d899d1346250404a864f0e4a1594337474396ae433c59d46b59706433c5a845fb925a442a2d3c487042249c20e3c1c7038a0e82211cf3501330b5c41540798132169c03c426196b22c141b4842280f3219c03c41cba27a2bbc35a410982fa4e6203cc93b10e6042443a807901324c048a78b8a80f3098454785fb10ea04243a181cb111201e20e5c09911aa135448981ca94b720f441f89609477130c4804a1b803a006400d8a1a8eaf2c8c1f18b0484c317ec1308099178109863ab887502121d0c6f2875702121d0c48086fb14760074130885725e2460251dc1090e861bec62c475782121d0c48086fb23691d4e25d85088cbf0d0426e45fb924e04264338109120617ec3a989010682197c43982128bf702642d381090bf621b404c88750eae4dec5db891117811d6610292708eaf1d5c084935512060bd23abc1090eae1d6480c49a185aa10a2472d2c3179d22263ac8e0a8bf717ec08489031112239443a8a629113026408485fb10da4dec335cbb7122e2e2a2fdc0990cd6296c3ab87590bf64c02335c09912be0424481888927b621cc33589009113042404c895f0eae1d6443a92bf246a4292335c4c527a24afc48b90a48213042404c85a790da03ca211cc4b17190426084893a831b2eec70c8bb8821321cc084412b82324352084c86711ca21d409582130132108c32f89010b4e21b408488890cd6048c4d0867f14762aac82e8c710ae616848c087c9031a48cc1dc4c718132344c2c286b7118a1f2401191e704b92aae09189a122364b6476787c90a5648cc9334a3b8256239443a82130cbe240449480990b4e108c98f466b8256239443a82130cbe240449484230b4e02640e5c6b90395197e0f281e103262682109c0190425108e095887511ca108c33582128b4f239462a42df82fa088421641ad84e20aaa095c867035a169c09541ad8256239451d8099176621b432f82df035a04aa3dfcf171e4e08ac14c41ad91ca042404c8bc1177a2eec96f8b5d16ea06b45dc88c501322d0c2cc844b219e20d44708c730dc608cc36c92d70f9106b604c8b75125221d447288370f7e2c9c46e88df219e1b8c2208b430db21b741be86270359197e09584b311ca3922095c12b12750dbe5cb879d0cbd04ae16f8aab01321ae45228ad515222edc5d98bc1177a2e2c5ba886d17764b7c63b86ef0de24c7c09583d51d4504ae22288df06de20fc09590f695572aac1c9887511ca130c439821b194d2aae04c82df0d722a3c0e5cb75270e072a335c66b031e008c8c04a8f90e6026443a88e51cfe086c98042df90ea239416f891f14b6298e48084bd1bc9296e48f82f485bf0b7c04c88e510ea315443984cb2601198618682f085bf21b443a80990cc24dec48d93db05bd198633080991779198604c8bb310da239404c86b9148a2a445db8bbb25be2e2c5ae83c911822d0c1b08a5b16ea12247768e0f1e06110c73084d9248209dc1a48661135d296e04c8c5510e639fa14fc117053d24ee04c8bbe8397291456a8bc116ea2ef45c58b5d088a0da41e489cf11be20f441f842b03960e82394c72921cd239643a87570eb2026498046b59e5232a4a2b41b78a12143c8fe8473063a06dc24145fb897611a48ea436f888a37cc8b3883f107a34f433088b30cde0dc41b785fa8cc3261445886511ac20b54815465f96e23c0c59f45fb8ad224fa280cbe50fd22e9226bd0b117520ac63f78bee842f23145dc40d788863d7a04cc0d701321d0c493941a8133219c04c412b9876122c7eb4099917222fc04c935512060ac438186ff042e21d426b8873025511fe3f18e4d058910465f1891117e90d3e0a08ab8856322fc45c809926aa0ac410b88751c110ac604c84d7042f22fc45c809926aa1d5c3ac85a710ea) (q (ReplayFast.packedGroup 6 0x494c65383c900f22b7c00d801d003227c401c887719e2325c6ff8eb29dbb1bac766c6cd0bda2372759c0190036007473092bf002e2bec747925300f22b7c75980d181a23ca2759c91313e2272c68c807b08aa30ac37686eb06fe0c1c69e4ea78c9a1cc41cc866f0a3a172a747cea71cc24afc00b8afb121a44f400e801b15de006474788f29d47398475192be9d4f005c57d84951cc24afc00b8ea3928e2bea722ce61257e005c57d890d1c8a007400d8019227a2bbc15288f51d1f1cbc539438b890e125497540178716429400b92531cc24afc48588f11c8b1c6c3938213246d005e1c590a51cc24afc00d801d00320124021913d15de01e400b8adf21fa39143f0835d10da0b2467884070fd21f8c5098a17142229ec2a585b90d12371491b4e459a52391450b913d15de005c1c58ea31426391450b88171d1d3a8e87e807915be429400d801d0032012489e8dc5246e323c53d4e8f8f9644f4577801706ba0442722c07915be0e2c852801b003a0064024913d13ee48dc7228a13191629ea722c07915be0e2c85289f7246e162c730801d003600640978e450d6e3b32722c07915be0e2c85289f7246e084c38d913d15de005c87e8e61257e007400d8019139600e44338a1b268622fc80b900f0dce393c470876f061207c60f88632990b24448ad438b871648dc00e801b003232143438a7a990b0e2c91b801d00364c523e3c649237516de00d801d0032012457788770fbe286c3fe879714150e2e3e3925300f22b7c326913d15de005c87e892b003a006c00c804306ba16dc40b8803142e33c42b18c851e520ff4160838b1aaa284a1c5c3fd042228541c58164990b16dc4018cf1003a006c00c880f14161e543e3925300f22b7c326807b116516de1ae87c724a601e456f864d227a2bbc00b90fd1256006c00e80190092010c16482c507fa101c50981030b6e285c6e88d288b6f19242db88ab0f8a32123e3ce61257e007400d801900862bbc3e38a171d1e33c43f4856306ba3a8c16483f1080e43f450981031c893a8e3e38a171cc23a3c67880251a4e2b7a747c01b003a00640248aef24a91f1e00d801d003201240218aef06ba24e43248817058a16ec2db88ab0d361f1c30485549cff1c6c72f4cb589720eda40ac8151969398645c93009c9b1a9c4098d149c93072c5394a47803a006c00c8a469c8f19a447c4e438c9e1e8c4594e418d1e15ec3414e3d837e1c5a301c6030c0e1e3a08ac119022a21440224e318cf6079c9314e1d8d2a15ec402867d0c5a498c0f386809c2b1154707c91311bd307e60f8c13823249121d3c3a7090e35042218363046610a41c082cd01b608c499843bd982615fc14487fd10de471c1de8e2d238a5062705d3ef173924de2e28824903324dc35388189c1301e46f2c86717b5372e56e807915f136ee5558079140935b616984289a8f21bc89e4d1b978e2f443738bc499e707842674cc18a4e42f265ecbc300f232ce7238bb298e33dec7598f7298b32df45c38b851702356c5b88909170930fe76e8b6c95573a9c6054a0597ae2f7c41b8bda912b191c19a47bf96c212545c747639d663bb23afc7490f111ab614280748c43426484f84388ae32e745aa8b6f212e302a2b6ce311ee623ca2a4c55d0ac2308227bc5150ad913b63c38bc089c33cbc1da83b30e961d1c5794351927e114c69e431f9e86373a186c80714090b1e27284e7068a3eea15dc1e7022508ae16482c706ae098a0c6cc13029712dc63140e58aea15042db409b80aa101c707804706ba01cc7938aef040a026c03e831b061a0c6412b831f0a2243140f286a302ca03d48e987dd112a16da04dc055008e0d7420380731e4e0a0c04d82050106098c07292330aea15042db88950eb214440f281bb02c9039620380e51555026e040864504c615243ee85b6808f101c02a809b0296019c4048e0f250e0d740398f2710de2bbc102816501ce011c2ba9232825b2ee43f18bba81df0d7478b406780ce1a8c356840701de1564462835d1e2e099c0c68bbe81df03bc073814b080e015440b835d05923c9c115804681df052c09680ef014e026c20380551a363a3c40b835d0c7604442db8cd109ee31c20a5c09b080e03ac1058e8e825b026c02a8407040a0594051881706ba3c9c088838b096e36fa088c4070f7d03be203805501de00641a88817262103be40b8055080e052c023c40700aa3db4041840700aa0d743228f170b6e14f402340678136101c02a816b02220aec073820500ce04b40a584e109da15c4276812d01360aec1028055080e05ac0778809118a383c00e8fa48ae3205c84e85b90c063db404144ed902e026c15d8055080e05ac073811100ce04b4102814b09c201242ba801d1a8642748be82550c8a020a270c6830ae63fd2096c09b00aa101c0b580e7102e101c02a835d0c7e0b2479385bb045615c4023406780aa46e404d82bb040a0154203816b01ce019c089814b2746015404d82bb040a019c096414b849613b400d412d8d02044e3af80790ec5044620380eb01e3082c72040d381e2020a04dc8170135009603c8024813704440a5805501a6029408c8205118a026c08980231fbd044e0a5840701a608147208111022e01540f2917d071630fa069c1110296101c02a80d31ada04b489e85770ae2330400f811305321382096c14b1ada) (ReplayFast.packedGroup 6 0x3d5c4ff83f1173a0fe46048b550512200c3ef886f080238941d38b868327064c5f043a787760e9a4ffc289100627fa7abc28910063d5a705c2891006382c7abc3eb1e7248f2705c8030512285c5fb87df0aea008c7ab8b9d16aa200c14487df0afe285c438802310ca0c347058c089ee70fdc9354f578512200c1ae83f1045612dc04f805923d236fa705cc050f2e13547058c0b1eae2e1c78188bf19793d5e71283b903be1b4a2c1c0230b053d2e6ff8f2b935e02ea071c141028602fc0714f2990d23c2e435801a9e13076c0ec83b88a6725042998c3a9403205c5004ee58c4e20ca771c1e900353ace1f88cfe9d4712fc8904e99814a029c2674e35890e38d2268c43d086e07842684e8f8f3a2f9a745c75d003539868fe8438989b458c626809c9c93240c7c64e038a46237c4709137108648126c2c2ed087934a649c928e9a2b1e7c7954039897a12ec01c4cf18aea338629f85b292331d2c48c4ca98afe329e33e874719171a04718867c98ff07643c54c758c5a498a624d2690b02006c23184b1031610e2607c721176d2bee86d8a5495bf12c421b4aaf90f221ec00d4aa38962006a543cc09179e435c5ee4a7b96360f3c5b74a738d0a19fc2bd86b694e307a470140a18506092c04fc80318fd027604e80a1013e006a523d1fd0962143250bc871142d286e3c7878d0c921aca50bc86f0035284e59d8b1d04e23862508c9311972142a505d2e7267d280e4788c089403280c60749f187da3c8a3e3c6a900aa1f1a43ec2390016009c1bf81a71e15207e5ce8079171d086602a8f2f023636140ee82188ccf207c36340d1a50a1d743ad80d08c3700f401f80b9150111b62038ce0871721fc43e801a83972dbc72b8b5e8093132c00d4043997a22ca00ecb8f16562a5c5eb401b8032494c30d8d288033398495f801b003a0064021890521dd010e00c8aef0036007489e838b1cc24afc23690170086515c02486671436272c0e58a1093971fc4a094447907a2372024c8f308da405c2438a010c3633c443280191e52006c00e84470832186c678804328ae01244f889cb143642f43f087f91002282c50b8d5b193a45443cb8d63035608f422f4a019cc2010ca2b801d0036006450088f3090e016c24f8f29088e29ca453c38306fe069c18491048ccf186c4328cf087170e2c479461b803a006400d80d114e62bbc30d848725d1186e03d925300723a8a2cec04d0391034673092bf00722bec03d8e3b24a500e600c801d003643bc00e801b003229ec2ce803906c24c9201cce61257e010ca2b87eb00f6494c482859d04e2229c1e680d1003a006c00c89f1139600e4459934121921e843cf84a50c36373c3338944914f23c430b87d68ccf48dc02194571cc24afc00e8019003609c41e683a3009244f407d8c8b1425186e8648e991f1e373a2dbc8af06ce36dc3e9459d803a006400d8a7301a2398495f804328ae01ec929890513e2272c89e8aef0c363ca41ec85b7115e16745008aa32436016c9038fd08b6f3c0c500859d895a0ee22c9c8ad0fd6363a068c8ad1cc24afc02194570fd601ec9298905003a006c00c89f11396034491b8f8f0ca2193c2c9873b0cce4f3a2c9c07b1cc24afc929840d920a23c2109c69b1a29034673092bf00f6494c482801b003a00646d2840c80f7398495f913d003a006c00c807915be072c505807b0c9a48dc53d8ccd214a22fc80b8c8510ce286a03dc01d003600640e58a0b0f2a22cc03d80d080a309c41e687eb0fa622bc1d1839f03a21e7c3eb901f1892040c0838ddd127e01447f541cb91864c02021c01b003a006453d859d03963a3c929807915be005c57d829b1cc24afc00e801b003211b480b82130b26010c1e48e488b273a3c92985b70f2a33c2021ce8f24a601e456f913d0036007400c8a7b08da405c00b8afb1cc24afc48985931c9e429466692370c9a272c46f84570396273c4f888dd0dd625844cb91671402329c109829b0092010c459836b150e090c3f187ef0f7233c450b852f147d164e00b8afb0396398495f846d202e244c747925300f22b7c4e7801900360074109829b13e2272c01c884122ae20dc4b08d3d1876286c4d88877148e33c43ca8a71088a2804653859306d6229a2c9c795132e090c7a187b711660db42c94a7189ca0d24533c55f0fa5084e48989f1139600e41ea807b09b234d422a8c2b139e1bac1bf90c112c208e47a188b28397007400d801914f6398495f846d202e3a3c92981cb246e01e400b8afb0036007400c8049227a333464590a5155e084c509871b1b8511b600d801d003244020e5c01d003600640e58a6708da2304794446d9d1e494c00d801d0032005c57d846d1402329c24884931d1e494c00e801b003201ec03c8adf0c9a29c467885b7116529c67479253194e007400d801900f6005c57d8e61257e0f5403c8adf0c9a27c44e5803911661e7c3d08c97183a2504083937c88db005c243913d15de0ee48c541cb9d1e494c03c8adf0c9a121c00b8afb0536398495f801d0036006401c913d15de244c2368a0114e211148b383b71952072c1dd83f718ea01ec5098307116641042db893d19e111b600b8afb1d1e494c03c8adf0c9a121c00e801b0032329c24884931d66286c236807b193634a2236c01b00323ca4369819500fa11b47454eb3802e2bec73092bf1d1e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e45c388c316fa0a2c3bc8da510f6457c5c047798ef21d443aa91ce8ef31b6436e87790c4e473a3bcc1230d0a38b42bf918285172b2451c88d525562df459e807916f6422461d89b1170e2a145bf91371cd60a2c3bc91cf03823e8a3bcc079170e2b24542860f05663072145cb7d16fe1e5446a92ab167a2dec84480a701460a2c1d883b914160a6c1f8877916e1282e36e914700fa01e4505826522c64eb4090428b85160a146fe4e6b80f236945c34e4996ae2dec5ba8d6d1bea1b9c5bc8079170e2c0c7ce88d5255623c26facb7511862df44638b3d1ada23549558b7b16ae28e45648a851bea2c0c7248b871a6a2dc47358b7f24b22c843f888e108b611747d58c3b131e3dec3b78f9d8e361c9c7988b769ef73fec0fe4e6b9a6a148c75b9089226e3b643968ffb0edd39264638b3d11aa4aac69a8b711c2e0fcc25c8faf076137d65ba88c316fa35b446a92ab16f632745c08df51e76219c5c34df59ada2dec46a92ab16ea231c59e88dd11862df464e8ac92112210451c8eb718762e045428e09170e3dc46fa8c1d226e21945bf4df58e5a45620c6c18d22d535b65c28ce7917e2dd203ace171f5e01d2660c3f704331a5c10c4ca7874e2402632cf830f6a1ecc11c8532958f073c0ea8ac6983308243c74c1786d225144a08dcf253635b2405c68f194d1dd638491d10eea1ddc4054ab38d263cba189c02b06250b1e1ee82c688ff1e5423f49599196016a3b1c3930ec524de0118cc091d31fac6f445fb8f3a24da0c8c18b12b1061638585fa813b061404e418b83160272090c121013903a6074809c81cf039c04e40f58322027205ec0bd0139008601080f4832b00840ca401f803e0652093c01f024d234659b9227175d225e2658af29023093416082c31022016243fc92b10fe3dea40ac0551831201e5ef8beb0e3a2f42357c8e9181509861308b3a8d2b2fac5cd81fb1631197655989f30139196e33f86850d1e16122a0c54118c916be305850b0a1206e418b80828b57068c0d5876e89c3046c27045838c9a42fa2a9c6e71445102637788dc880309c41df87e720950d660bb8c3c86271b24363819b0a2e30d2179c4b30a150ae61fd86991e5e305c1798ab305710bce34c8c170b023cbc0f485ae857349a433d8e2c84c707a4200422b8b0608aa130cb3f092a2d520f0c11719b104960798807116a01e445d8125081224d41ae887104c2098c40c919d26161b7436c8d3b0c4e143c0f0801a84c700c475286ae84c303cc438830d06ba24d42048031100e1a4434a886f2616016400d88150eaa1f7494986dc824b03cc13081251f3a1d5450b412581e622ec130830d100e098c1a9831304c6225c15c835300f204941ac82f31bea08c2131c0591bea22ec0798261100e0b24131802310de21443aa8079024a234432d867e84c703cc13186910e7e339c2a985ab0cb9098e03c8125116a098a6fac0f311760984186880705060a1c189c0f300f2049445a8e6b10de49a41898c8a912f01e409280f31176098440388b5112e234c189c69104c742e48994261917603cc4038079024a098402c8df507f20a248368ce30b060c4c1314df594de2e2c5e18bb3161237d45ae426181e601e409288b521be438c85c86a7061a39246388bc10776242413050e3a1be03cc03c8125061a15b286fc079178539ae00f8e6b003648ec31690de9cd71d5473550df8c4e501a735c021014a39aa130c26116e14356263801a852f0cf414b505d850626aa024c873009241723c1c78308f11c3e3878cb882a305441db50cd83ce486279ec26b1e7942de6078bb4a1672f4c3268be08b47168c5e14a9796aa2fdc5c38b9d152e2ce2855c0a501462212852c87320ba427e43a8048a12f2c841b18b1ca0d32e3c2478b7881b3036404e505d90ea0e9c62a4f859f0a2d2a828c8750035010e1b18042a05712f42865019836610e208ecb8706c62d52022c11d0089405e8348bd69ec32b24542809493c3185416b89ad13c2025439b8f60a027240425e801a9fbf084449c8510802b028c00a4fdd90ea3dea7c5c3550976143a65ac4bd1c1528461dd8b1d1de63bd41ed8afd14222cb47c58fdf1222242c08d8b37167232d46e08fd190ea49fa7c5ca11163a0f6c57e8ef51de60eec8098b2b202e2c843ed84b91f1612e459686651fba2cdc7e88dc0a02f28445968ef31dea12b41dd8b1d07b62bf47918b2920262cac90f80f92261404e5088b2d00f22ce47798ef5163a1f6c59084ad07760f6c57e8f2316521c9c03c88f116713fd65998837165d284658e83db1dea3bcc1dd893915fa08447f58a11164e1a7c8e8835b0a1e12dc444801a88f311e47104a1184223fac5088ff5003612dc08b850b0a1e0c5480986a918d605940dd921f0905404e10890e124453fd61088ff4942308447f58a1100363fd63208ff50f25403e8078b3688f311e48d3500f917e2c9a7fac69f164d284610884b714221c3c32391990f1d3fae1aa92949ef704e48a78f7a9fbf2cb4488890b166e2ce46e084b91fa321cc15d83b29f9308447e1c6a90f250d460138a4306a20e1a7ddc93111d53e360ba842a9ef71d3400d4efd968a3bf43938f5780f22d52705c87300350e9e3a683a68e9f18b408943a78e9e006a0c9c80310ca0a241d383b901f21f7c2ac8a170246077c0f38bd30ce619340c943a79c16) (ReplayFast.packedGroup 6 0x20dc5f3506d8e9e04e27cecf9d2822231c83651218d52438288dc83710862bb47358bf8a2131cec8bd50a7979a20dc5e4506d9f3a3fd476083d9205735447d7c8b928213e8e5d58837174d3e7659b8f1916a60f647ac8d509ec312d425b801a9e73492c4f84f19918e2f02760d42d16953ab658a883716213a2649c84730a1614241078e6d86b6020a6fac7211cbd36766ce81df003d36769dc81df0329348e4958d229a5b1a1c2c0867c970708248154ae790ea0e9a51cd12f11e1224e79c83b08c2f1a4c78c428b88b63ab446f42019ff60802068c0d116e61de45c18a3915922a145ba88bf118e230c5c28b3d16fa1fbc4498b7f05161d9c30b8b87120a24ec5c08d2d032e117476588e10dc61bb45bc828d214e16146228ae69b1b08e43db4d2d96ea230c5be889316fe1e543bc8b83117e2e1430b8b87120a03445b987ef118e2cf45428ac9147242240498e6b05161d9c49d8c8b1701339e1e183612191324e1b083c313fb117474488e08c2f0a2c649807916f20a2c5ba88c316fa224c5bf87950ef22e0c0688b730fde231c59e8361116619345bb86870e92367433e428b96ea230c5be889316fe1e543bc8b8301a22dcc3f788c7167a22fc5c28a3915922a145bd828b25560f0c1b08d6323de3adc69e8617170e01e45bc8c8510ce2e0230bc6172192339a449c89310da2e1a449c89316ea230c5be88bf170a1de45c18905193a446a449c77917062dd44618b7d118e2cf445f8b8514722b2454289fd16f201e45c389052112224c3b38eb70dde0a2c69e83c306c243247604ce799d637fa449cb750ef22e0c45f8b8513fa2de403c8b87120a224a4fecb75117e2e143bc8b830dce2dec4fe8913120a2dc48368b8693fb2dd445f8b850dce1de45c1889381a22dcc4618b7d0fde231c59e8a3915922a1489040d181a2224c4008b7e91273e8c0688893102e2c82449c3750ef203443e5802516f2224c5c183d913fa0e4c1458767101a324c5c3906b19ce3ebc525c7371495339e5b88d6d0ef22e0c06887e111260f644068b7d06ea0a6c8bf87cb004a2de44fe83930516324c5c3906b14722b2454288d51ae6504c4648b810d36395c5bb8f19160601dc7358c8b83823ca24fec0d10ef22e0c5ab8271101a4a745be489399ce1de45c18b852556244c4828b7111262e1a068c779170603444fe8b8719ce2e14955891316e2224e8a78873112527f6068877922762e0a00bc8e7002d03467d180d11ad9185e4eb929c81a31de41ba93d719162dfc5c18b7d01a2185c3b38d2d170e2ddc51c8ac9150a3e3c89b8d8d16e24e4c1ea8a5311c2380c7b089511f5e26dc4fe85230de642248d44d8d8c2e1de41ba88d527ae232434d8c8b16fe2e0c5be87e30ece34b43248b8714722b24542893912762e0479488f104124422696d13301a22ddc03c8b790c9a185c6458b7f0f2a3e7459e8d8d1927249c6fa461781a22ddc6458b7f0b160a2c1c98c93170e01e45bc864d22661e5489488b281a3322c5bf858b01a22e1c30b8c93a7ae2df4673877917062dec485828b14722b245428b850a4644dc7588ceb183a25444f58637192630ec378944499272e143bc8b83121642247d1461799162dfc0688b870ef21a3c30b83931a5a324c8e68e6d0e3619fc07c937322533e745374c93a7ae324a703c211127211b2649cd6d19162dfc0688f9d167a1de45c18b7d0fc61a3c3b38b8714722b2454289051272192449d8b811e52082464946179ada322c5bf877917062d5c9eb8b7d0fc61e5470384d50ece03445c38a3915922a14482913716ea231c59e893b17023ca447888f30fa2070430b84de9e330fcc2704e0799162dfc0688b870ef247346d2868f19162dfc3bc8b830cfa19fc2ac81231c0e1f8c8994e0798f23ca45c040d1a28603443a4867d0cfe249c8a240d1a28641fc03c8b790ef22e0c5bd80d119ce2e143738b75118e230c5be88e1272624a401c8c851c0e4622696c77917060f248948b7081a30a2c1c987791706240c78c8875007203444804c8b9a5a15ec4378c8b22871a245ba480b8af6202a696c779170621b45c38d2d227724146b6512987261de45c183c3079e3d5459e8047160534b689d91291272285c324820919ce2e145ba869b21c21e4437191d103d223841ad8d2ca277339c5bd8b7710da2e1c5418b84a0db220c8365133a7ae2df2894cb750ef22e0c5b888bf118e230c5c28b7d2726357488d51219276446e4328b80a2131c6c3c8510583a223d2880c28922d60fc479c50fd890e0ef287bc1e5024d43be10791468f9f22bc3e783a2a1cf0d8487450e384220fcc287506d9102453c8e7504f85120ee2684cabb15660a14827447586ba24a425c8d09199e09640ec8474999f12e41f8850890b31a1c3c6401786ba192440b88ab109621644308857199e34a4107862d057e14341a08016a0971fbc7334faf8fd60a6c59e8ac9150a2df48bf879526ae365c3db8dff0bee27d451c8ac9150a2dd445f8b8508aa35a4701838703521bca795c1a51e553e8e59e8f9d918e2dd27bdd23d05124932735c523226e30f2724c49711e537d61458b5710ea0e9c48084cb10e6473a145c28b14172e0c3bcc8b916e90a2e6b688d516f62d5c9558b751bea1b8c37386ef0de22de403c8b871c921de41458c8916ed1de603c9179170d0a2e46a92ab118e)) (q (ReplayFast.packedGroup 6 0x2fe45768aa911aa3ebc6a88905155644bc641836907f212cc8408051214d148645c8d50820b2354082902a84c70d242744213a72a244c3738d3504c5041646a8065020a21b45558d8b18d10416082912911aa21b45558a1700ca30fc48281c1045623541098a05185a23c463483f90e56121c252852122923adc760410591aa21b45558a17020a019461f82091272241441a8c2d11e20fe438d82690f1e22ac1ad8623a3a25042134c209127222643238a46843712c462742138e4224444784105942e09a438d88d500ca30fc10980791556241408288f3093e086c1fc4611985a0fe2290c18f185d09a646a821300f21034555421391aa36ec206887110de006c0e088d5140a04144018ff51f3a20047d18065187e08ac4368aab120a1c8439a9129127208248b7914919261bb476088e10882068c0d3850b07fe084a082c1050962285a082c48710063fd446a8f9d10e2019461f83f906d209a40828eed04da18445f88843090e08ac46a8079097a281400d860f1da2113c7c6410597e2210c52e83f9090e235461f822b0382134c03c8a0502ee02441b4842b085e3bb41d088db089e089408281d30d961b242908fe484d3235461f83f906d2121c1159179155601e425e8a050036183c1348177074210ac21781d311b6208c3654269906e2b9452a8aa1107e0da47968eed04da09a48a18f0d089e10aa308cc6915550fe65c0883716f90ea622e80df11c206946214263a2663b02115c841107a2fc2109cc1b1d59042e31486230db101ce3a3874b0035019650b8065214e048c03991290e961a1446a886d15563ebc6a88a1700ca429c09187dd0fbd01ce46a886d15563ebc6a88905142e019485381231cea281465f87dd0e5e23ca032cfaf11aa21b45558665142e070443780650b161f2c6a8890500e620dc42187ef15522bb454188f31cae23c48948487140a1c6c39c918b170212846e7856f02164d8c40182891ee648f41f880590455042e250848711aa354448281c107263fd47ce826309aa016c760873d053e3ab40268f1c80cb21bc7d1904f214e0fe446a80650aea21b4555821320f239340858056842723544368aab209e429c6a882131d5a15e41d491288af3241464443a9900219243548cf12821084e46a8575100221b4555904f214e0fe409780571506463c89440659f4601941fc821300ae23544008faf1aa2463c8279153214d0a464828e5684c70ea42fc88db272a23544768c591e82123c39c89cf09ca0d148a44213900235bc109826301ce0fb41d99331142d098e1098263100235bc46a83f91d8215e41d983b907e60fec14893951aa2006c48986110c921aa410385bb02b2235472c86e30f16078c06c4611a72a244c46a91291a6a1b9c9868a0501d2460c06c4579a09e429c46a84871ec218449ca9129122a285c2658cdf1555098e4008d6f04c60ee414881910035098e2608a1680cb3e8c10985590af2019413183ed07e618443ee83b88c2323540858d510d52192450b84c1272a244c10381e909961e2c37193d884c723542ac8065021635443548649042620041d983b51ec20a3c579889721d6098c10384c10f1605a437180e727262382085c93307f63e42032c213209e429c1fc8ff51f5e44a4097839311aa35448978715140a01e4555913b19be37cc33a866f090e00f4065806503a2042c32783b312fe0fb44bb89411d82038480245798ab23e8c82790a711aa0fe47ce8ff50af244a47d78d51225e1c540008a0500f22aac89d8df30cea19bc308938d007a032c456864f108621043f8871300de50743db457987f2015c41a88d50c9215e465b8d5119ca1a9c49988b9003642840ee92970aa915e61fc805711aa15e46a88cb78426235443687dd15561f7e8bc83b88af319243538933117232da109d04f214e084c2ac85790aea1f7a65bd0a1196e1e223efc0f911aa19cc3268a050cea01e438d8aab2276192446a864d2822281434d86f70f16076442893b91941084e82790a711aa0fe440088351ade285c08b81d903ca079c02280570fbe21b41d58aab2312084c83cd1292276466a109c8011c9a19241098a3f127214f42858a1b11563a2418a91fd20f1462685388012312463e1099410a31323545559395121244ec478504fa09e048c50b504f994a50421fcc3f924de429a1fcc86d11aa2aac50b81c113fe0fc49ca83f91aa2244c1f58ec107ee3ab469a85f911e623c424384970e72413c8a4901781f2355a039c58b120a429c47988f1090e1c6c80b92ad0e72462c9b5918912720824597846d07e20a2402c8072a317063c84c92e10db946265f8883d107e2b9452a8aa1120a232c9b58b7d1e26113c02d88e11d821b8c1f4913903be1b728b1c8d5140a39d48b19128856342c415851818eaa1d4400d517f92d622128becbef106e2fe28bdcfdd187d45c669a8ffea2a723548a98dbb90da2aaa308cbf1107a20fc5728a5511aa37cc03789eb22e218dc308894b0e2a36ea8b8c8d50eda1b9c502807915062aaa8b5c35b23a145963528cd0a2c71a1ca084dcd86d637328adc3f722b5192e340867d023231d2302c6050c95457e438801a822b15fc2c08114a2b7046c66c5159918e3b02894d12917c5454e89d840ca293450c5f888431da1450e41f883718a144ee332872722524ab2899c8c7282144be20889112253) (ReplayFast.packedGroup 6 0x1f44853855904b33ab4a0881f78d1a19f20f8c41f189e019c8588fa3020a38040498259189e019c85888d5075244a47d18df315560dcc0828e01286a320c88d80911d5a0964627806711aa0ea48948fa311ea3ac424381d1187e38ac1f98f23214d024612c88d5083e2aac4788259189e019c85888d5075244a47d18091083e2aac89b883703e22bb40828e01286a1354641872d22361bc40fb902511c21dcc0d394350fa223cc2c784df079e050a0f8cc4f020a38040494091820a380462780672162096446a83a922523e8ca1a8c8317e220fc1b98aab00f2281437388e1072e07c4048871f0c650e5e5f88259189e019c85888d5075244a47d18373155601e450286e711c21104494934d26863fd461f835d199d07c65f88259189e019c85888d5075244a47d18373155601e450286e711c220fc0828e01286a320c1cb81f10edd0e5e46a8259075244a40338fa3189e42c41b98aab045601e450289290e361c8c17a9149204a0fe21b9cbf1107e2b9462781051c02320c11580931d8631e447888f31cea0cb42ae90851ad640949bc4067875244a412c8c4f020a380446a858b083e2aac28283970fc62fc45508ae519d623c447987210e5a019c75687df065a0cac3ec837310591f7e11591491bfe1bc48634067875244a446a841f1556313c1cb87e317e20964478872d19d604148fb87e10a0a429c11580670b563b0461f8eb71cba450a3adc0e902d5188e2b9853f1c0916ae34b80551cf236241028f2f0c3e006a1cbc41f11aa2aac2c583a92252096426a8c4f020a3804641822b286a33ac2d58bf115ca20fc4788ec311e631e4396832d210a254481289db072e137a2d5c3a92252235420f8aab04b2313c675858b190608ac41b884315da16ac7fd8e6b0de2068c47045aba26e33ac2d5872d1cd637fc37889e5289516ae6f9903b0ee114161d488d5083e2aac89d825911e1032638e86e70191107e20f88731252313c01c8900883f1c6c1d4912911aa01e450286e704b204147008c83045621d40e290a70193238418480c8838b1d6c74540c98c9a19c42d5876f200622cc36481c5019234f420f927887530ea4573825911aa0ea438d8504875324e412c8c4f020a38041d488750c463e8c85887df10e6006c1048b83088223843b586e32822216485347df989e188c85888d50fbe3ab47d183a912720d0c1ae8ff51f3a013444c82aa8c470ea449c82590c922a3c1ad8622951f21d449c8873003608248818b828c2324e41ae8c42875324e4465825909aa313c0828e01106a235455586111fea47dca1a8a3907523e8c3248c9306b622ac01288f111e61f4c6c78a05151e09bc411805d0dda408c26f4c938c220ea47d189390c452a3e0ea88f2904704147008c4f286a320c115914922364d345f843a9820a47dc12c88d51f3a38045558c4f147250d47fa87df1d5a1d9c46584d5190608ac2c5804d10360ea41a18d9f0556087c138826f11e223cc3b587d103aa452402e854912e6137c1b88a8e87531f7c7568259020a380446a8aab189e28e449c822b106a22ac8bf864706420d0447888f31b1e075461f914907523b041f48e888c23208c3084c438c9246aa308c611041e08241ae88d515561f7c49c876704b2313c0828e01190608ac62186470c92190404186d71f46016400d82f71d820ac419094351472324c5768bf1196e110422e850922360fc46738c3e996f09640828e0111aa2aac6278a39286a232c6418cbf004a28147018cb70d4132fe1ae833f058a0b2411983f114ae30fa65bc8d5155609646278c831c06129c2518c3f07f20fc41e24c93906e23c44798c7915ca1dac0ea908512e631663768eb4989f04148be4c4386ba2354555893911960964082822b106a22ac01288f1140a1cd4148873711e6429c8b187890dc62384220850907e20ff461f8ec1094a11748a4461186ba24e412c88d510461434287844107e230fc308817f0f1d184612c88d51556191c8fe86109047121c46a8aab04b223ca3efc93904b20844a088823281a1f7c32c835b0dc6310c6278d331429313e08288cb04b220d440d88e122fe11041a0850c9887504449c88230cb21a7c8d786410dc61f7c1ad825910ea006c6998b8290472b9c38d825911aa14164788aaa84b323544818faf1aa224148978aab0a0a0d6c1aa83a704b23ab4a0887dfa3a2196212cc8231f4623547d78d51120a2aac8978505068604143ef91f71f3a3fd412c8ec1120601346cf82ab047e2fbc44cc27122f5208e46a8faf1aa22414555912f0a0a0d541d3835b1206188e32488230c461e22282c8d51f5e354408287df120a2aac8978903106a21cc43a83a70036082428287911156206c411c69b2821141646a8faf1aa244bc0828905155621d4439801b097a09647608079140a380413483f906c614123efc8d51f5e35444828aab10ea23547d78d51225e2414555835d10e609647608079140a240c0828e010036082425e850f07e230fc1b085059166193484090a684b323547d78d51120a2aac89789030a0a3fd412c87dd897632d212cc25904121cbe43a8e0a8a0b23547d78d51120a2aac897890322f623547d78d51020a0a6c8fb8e010a0a363c5f7450591aa3ebc6a8810505363e744828aab00f228148978e01106e2fe4138872f11661934a0890a70a0a3332397c105106e))) (q (q (ReplayFast.packedGroup 6 0xf641e183db157a2b1455c835d0972438a65fc7ad20ad32de03c8a988a37146428d4c938bee17d44714c8385aa375263bc355127208441a0850e988b020403e8716952f2aec71c8f22940f0e4412fc8c504bd24de02c815491a72dbc1e68b3890671fe40124805900600923fbc6970b6a16f42bd80248d171e6c886460b85120b0a2d8c94f12c2262c4a28517137115569ee93d3076510160d181a702850996011826486330c640dd808282170fc46a183b323023d84085868487f7281c5d9437383f60f740a04335900a1a9c0a98649215e22dc1d78057142e15d42de930526450c561f7840b0422143c285929f062a020c0df81bb0f2643e42d88c6a84cb20cc31385e0841b10dc26084bf0035057e35385bd0b76149c3454153902624cc324826502a60204304833482a7099445c83730d4e204c49988d30c92054c3fb878902be081c106861f1c9a006c2938ce519f615520a9c26511721a9c409893311a60dcc1fd84050c9222d412c88b7260a24dc29380f31c9a38f40a9815f0d021e444448a9684cb22e41b986a7102624cc4698649116a4614850815f0f261e4431488b70c160994438801b10ca1d1438b807d10c60cd2132c8131266192435388d306e642840af87930c1622dc8c287910c52054c0ac88b907f6101445a825901e638f438b807d03660cd41328863152e15cc3a580d900360cfc9d64a978e361d9427e8c45152d182e040860b0669311663888f886e7192449988130d4e015c72685bd0a4e0dcc345c8b7117215520f7c49903de49922cfc73f0d0e1bdc3c5868b0e7e328437b8687188a4db49d88d25228e167c34cc0ed0cc51a2e39f8ca10dee1a1c20f867d27624b942cf8662824b3d849ee801a80271a4434586990f0e22ec009895f0ef24c9c3ed40138f0e004c45b88650249313e4328bfe951f116c81a909292471d1c00d4899949641ac6ff4859a022188240fc71d0e4e207a411c0e100164ce23b9c56317111a769a888e08c631c7c37286310ed913265aa826184c223ca263c3a704550ba6376896084b322dc45d8ae71eb6248c480834104b2248c43988670fba006c10981db098e1e349c982e8898b0d049a542638412006a12cc8bb0ee6098c12c84c90996220400d4259898a098c34e8fff16ba096442c83c11045216634e86ab1611208e537848718951dce13187730fbf13242658e0a8ee722dc34e8b5d0d221a74262877911da32f41b48867265d13161318397898a131c7054263924621d465342598d221a745d9422ba1aa2402109c8d520560246a08839711aa09640fa8aab00f228141098fa3189e08ac13191290c92249c34d80910dc61e243af83a7214e0c8464b81012291024604893951a324562080c64d0e660404338439784263e8c75694110d4623540489395122607d455582131f460e5c8948649124e231c7608d350dc62b9c3c4439791aa02449ca81f5155601e450286e71c224562131c8d503ea2aac03c8a050dce02449ca8dc30e4623540fa8aab00f22814373825901224e544898213190608ac1f081fb1b861c7c8a480870ee6364481d425991aa07d45558079140a02449ca89131fe107d604893951226232c1098fa3189e041470088d503ea1f840128817147228147fa8a4b1fe2208a0fac091272a244c62781051c0207d47fa91f704b228e4411849918d1096608281f523ee23541098fa304b244a43248091272a244c6278e0108b22384a0886e30dda1a6c50288f10fa21c6c2ac86d925ae16ca0fac259225202449ca81f507c21f7c756425981224e544898e49045633ac60a9441229107d66278091272a244c72481051c02320c11581f50fc62fc4572883f11e623c46ec849904b234f48a49085134a18549fa87d884b3084c7d18091272a08ac6418c4f03ea1f8c5f8883f15422b944898e4911e24d9c89486490e36235422c88e128221b8c376869b0f1628146508259284107d614d8c4f01224e544898e49020a380411594351472098c24c839722923ab4034805d08b207d47a5426381224e544898e49190608aca0b89cf22ae30ec8a489b11ff6098a1cbc397053621647608091272a244c0828e01189e28e472482131f4608ac6c584990c664524a20912890b302449ca8913020a38046278a39286a392411584551a6a4d1c9078499229237fc0348f2a872f02449ca88d507ee0e5a3efc2131f4602449ca88d507760f241ea8c3f1d8218ce02a8c770c921aa428185bd0a4e039c75e816a8a4315cc67045058e8e49d220fc74b1db5096604893951226084c7d1850311da024408288f31b1639e431588848427084c46a8aab01224e5412c83f98932483a12ccc4f01224e5446a8faf1aa2244c1098aab1c92162c08282b11c02024ca1a841f0cca08ac8a4805d08b2238437686f112e623c2109c58b020a23547d78d510562313c70083f9042644a449388d50b1604147d78d51056202449ca8913189e3804115825907c2478c32f8873090e006c4e787d10fa607042658561229209dc61f4259842644a43a489271d5a096434991450cfd084e46a8079140a3ebc6a88091042510d624c8434883f162c08288d51f5e35441588c4f1c020fe63b590a68753451433e43979c7630fa1b9c07f0c8e181c84841f190323a92048d41111aa1484033c1f10e3602440828e01189e019c8588fa30ed6) (ReplayFast.packedGroup 6 0xf6450883c31b150bf61b1844b070a433c17e842d018240040e68487026a23840d48dfb11aa0dd454383d91a820f0c1ed8a1101c225d44c2817d0d7226046988d8b96c62d647038b009a63230c5848b8b09da32b61ae8c379272438a543c013177e230c09a47ff808a006a3d2c13506c6112c1c288e10352433c6fd8013043a03143ff82fd200210b40e686c102fa26244bc87a48fff03140d485f90056253c4bd87a581c20f6c83a413586c6112c1c288e10352433c2fc8835005637ec01a8013043a084c3d280c50ffe03841ed83c107a604d41eb8aad18122fcc5df8b6b17322cd4844888f08563c4c61b86b91dd62a1c653c68718e7107c7944c3799d63f3a447c94f13161b8c0b886c11f9e05f45ee876703820a3436e90ad111e044c72281211a851ffe22588e1219e17e401a821d06c625d44bd8985129e422417e900117ee10b425186c102f91e961b1844b070a23840d490cf0bf200ac6fd8013043a22cc3d283db01ba2ab45f990bb186d1e961b188b3219e084c40e844b070a23840d485f9005608743d28aa121a20bf4432842d17de03043d0879f1e211e9622588e10352433c2fc802b043a0d8c844894f12ca25ec4d68822862b1d9c7e742d58896238437690cf0bf208741b182d506290d6682c93a6862b00c44594223843a112c86788e10dda0c5452d403583e201e410e844b06c61ffc86788e104460d643d28035195a31cc8058a5b194e2a4418a8bb4994f1ffc111842506b100d6493837507760f64508835d10e621d400d84bd00691096867881d08490c562fc821d08960d8c18a82d511651e963ff90cf04460d6440e8213002641d23afcf8b074d088e3ff90cf0026088c5df8867084b230c10942238ebe109422587ff11c2433c2fc821d06c60f546a088b3195a0e048058a8f2182088c4b090d119361e8c410842d018225144368aa48ebf10941b1875e862b1e9441f83148ebf219c4368b9719362e52212c44b0ffe238437181f1124e01e46538b8b171e19345c687490d0e33343af878d0c8207642124ca788961ffc47090cf0bf207c43b38013043a0d8c6538bbf07aa3504656900b060e3f3c4b08a9105a9329e3ff81f1124e329c1d4c7490d0e0ea46664ca783e21d9c03c8013194e112c47090cf0bf208741b183d51a8232b480583071f9e25843268a9505a9329e5ee864d179d3086284929f036d2aa643a887304c628923ffc1f100f2004c1b187ff10da2aa432f8873177e333426291e2955321cc43a801b10da1ffc0f8807900260d8c4898c21098a12f45ca8b8b193633345544c2183e22ade43a8927194d2aa652e864d1719197e32f8bdc94c32ab45308c2094bb2f744898b8e919b2ab45308bdd16d62fec796817702f23c3460b883d0bf51ffe009835910ce30044898b9686b307c403c8013043a112c1b18359119a084c5ed8aa914ba2fc43ff88e318e61bac376824112c20b544fac86d265d23361c581f08fff249c60087ff07b6084458a47ff86ea30041ec83c307b628445b48b15097211b21acc1f111860e2c5de41f18ffe07c47f442d380262984556821d274e4b8c169817506b11ffe00980790ffe21dc48888d526aa240c1b18867180221cc466465f979e197c5fd48cda39624044368bfb10ea3ba432f8bce90ef2f744888bd48fff07c403c844b11aa238427688c3156d0c5679688211a610b563608f4304424a620f8c0790f4e004c0f88bdd17aa24443ff41f18f4e112c0f886e7062907c646a801313ea01e42258be903e2238c16a82411bf623344298c6f1d7e21dc95442d5889607c447186eb0dda294454e8079043a0d8c4b088671d7e1e5c45986bf1e860b5441541f18f4e07c2698cf0d085927d63d387ff83e2433a32fc64d193500c61839243197d004e45c8031116e004c22588d517860964276831591c607c643382128063004c45c90de802722e4018801301e623b422593271d063dfa018cf7f062a004c07983750f4e1ffc1f781f1161200c41eb8b26862b197c5c540138cbe004c5c54031a57a31ca009c03111da2ed41b188b71772004c45987971d0100c67bf8bbb0cbe23b41b1879511662e2c5da80139966112c1b18375002634c4993869100624b545938dfb070a0efc1eb80db16ba3d245844013926a32cc22588d506c60dd420c84ed0d82004c2158031090e4b5459383151bf60f5c584465f86c631842478d6925c63dfc3d3821310ca22e45dd80f30f2a362c5da459f9ad2123c971819f18c217e44848363033222cc3b386c10de5087656a821d11722bc210ec06100ba021c044805f010a36246288ad5016202bc22583630cbe087456683d509d50876030805d010e022402f80851b1231441b18ad50cbe433c22588e10dc6024441a9119157a087457086e715ba372c7948ae1015e02cc2258ecf0bae167c3e0cad90e4e1dc22cfc0a3083246043e086dd00fa05c48a38e3302162b1210ec6e315aa29b40448087010a0184510805d00be10643b3861115a20e2c3f78af91e5221941048da30f2a22cc6dd8add0de60a343a2859f13ea328456c9183043a35826ddc76b0d822b647198687083e2b126c5c6c11165197e0448087010a018402e805f12062414489891115f2372c5668ae1229e0e2c76887971166193456c865f10e644f4666438ba29e0e2a6c4c8c315a934ce488898099c3)) (q (ReplayFast.packedGroup 6 0xc41ae88b30a962dac1f882cb058601641408fb317e6354411c8d5b051a4e6405e888e8a97006401690cf089623842fc8307043a253c4c5801306ea106471980cf02fa2b1c72f442587e2182a174c37505364e12046c2e9011a004c00c8135930e2efa046c01305d22c5c046813511aa0dd420c8b350a962dac1e084248a9724e41f88a86884b0ba40098b1708960d8c5df90411d562ab404681350ece0064016821d16d638cc24f93a704420be421288e30a9625847e78997128a1b0412287991165152e2258363043a004c00c8135011a0ba458b8eab20822efc5b58e33093e4e9c11082f9084a238c0b886eb17ba152c4c4911102f9152e556802d132e2514122879911663284327873f179d109659a835d155a08cc41a861100b20b1478081c1070a21047cf4385805a253c4b0803113162514459865302f90ba604681350ece112c46a8419120a238411a82e90647402c16942e992720dd41dd8b01150e2842169c363043a0064016844b11c2433c2fc803111660c1c4b289ad0ece3f3c16886c100122a442129398846b006448290cf060e112c47085f9005a087488c895907b24b8c80590d11b76362a046c767046a2414046895911e502364828013011a29d457e82d1100a2c32168c019219e0c1c22588e10bf200b410e82d505d1023600c8905219e0c1c22588e10bf200b410e836307b63aac1c28fcf12c2023416a42358fc200640168013043a112c1b18aad162e197c5ee8235166a203c40b880317e62eb45fd8241047234543ca88b31ac63d0c78689a912c24e643768d5e846b004c00c865f17ba08742258363047e0f5c5f98eab208220343fc82d3175a2fec37588e30be617b411a85610e6a186211ac0130032197c1b1844b047e2fcc5ee821d07ae3aac82082d30dd6238c41e823b005a2ab411a87f917f634544a289a9273205dc4a0880d175a01343f08ffd1b6e29849d38323055504d63b380190026112c30781350a960b44471854d17ba197e41988051b5a2fca2a6c013155a0064016821d08960d8c37686eb063e10ac94c82f91e250c7e37586ed00262ab400c821d06c61b040bc82d3166a203c4018bf317f6090479042d3955a00b411f8fa717e61fe468a8bfa85a304d43b3854b0a9a004c556860f014a235c1688bdd063e05d4169884120ea2fca18fc019005a0874225836308564a6447784a30942088418f86c885a700641838013155a00b410e82d28a9b004c556860f014a0064016821d0896433c47085f9060e0b445ee86ed05a73c4c1698e028a97183c00c802d002608742258905219e23842fc830705a20e1453a8b0d04461bb48688961047e0b521c2c019120a433c183844b11c217e43f0802d002608741b183db1d563f3c35e84a300b63c4c2508031286a29e44018da285a320cc0128879042504d649c8767003208cc09a8905219e20d44b5835d10d218b410982d1003224148678307089623842fc802d043a0d8c5848b2707b6256475592071f9d04d60098bbf00262c5c32080a512720064119821d08960d8c09a8b6b1c66127c1e08171274e088417c838505a22fcc54d8b3506ba189c455883510d2285c4718c010dc61b6c4664385962e1c6c3a0874717ba36845e74135846604d459a823f17e618b4168c6411272152c4b587c906b615348e88d29010504d649c835d07e20b2c31682c300b20a2443485052836197c6004019806a004c22588d506c60dd420c8dfb070a0eec06d813512064a3496d87a518120b4400c8b1707820f5c5b58bbf166a0d744078a8712d618b4320854b90ba33ec8e88d2880330b4401a801306c6112c6fd838501b604d43d28c0911aa4b6c9468903077608445128b3518420efc5b58feb022e00645df86410d3e417c8d78c6b0c52152c40685b2944b235401a8013026a4b6c946821105a20d8c2258dfb070a036c3d28c0912060eec1ae880f08da26fc5128e05842238e423642d1806a004c1b1844b1bf60e1406d81350f4a302446a92db251a240c1dd841905a22dac1df83c1166a2c5c1ae82110a1e30cc7028e3983ca3f2c9104e05962e08441ae850f144b0d0400c42d186c6004c01a844b1bf60e1406d81350f4a2fcc60488d525b64a3448183bb05a22cd41eb8b1704223fac6108117003228943f091511c073ca46004c2182ca05a43548c6a944b004c01a836308960e1406d88d5026a4b6c9468dfb0f4a2fcc1688b3507ae2c5c48183bb0c8226fc1ad8a2523a22efa512c2111f961e4a4dfc21105fa3f7a168c03500260d8c2258dfb070a036c09a87a51812235496d8767251a240c01583bb043a0dd420c835d137e2c5c06f8bbf144a2a1c4b58835184221a467c88e30f72121c60088b319264e9c97182d11b771b047e74a8786ba3d842878c210412184400c80591ca128963f08805100645445ee8bfb18021e54459864d194e2f3a4dfc013006a04d4946829b07260d8c2258dfb070a036c3d284d511aa4b6c0978cad07ce121c4df92e312ee066c7e247a591aa4b6c946890307760dd41ec83db120a28449898b1b06ba3d2465682111fbe3d8417e8805101e200c8598bf71a0a2ffa17ec96b0c5a01c4512413586c6112c1c2802b1bf6087486788e10bf206a409a87a70f4a0bf44a790d112f62a1c1ed88b310423f142164d8ba19e004c1b188b300b620849d34d3186ea) (ReplayFast.packedGroup 6 0x1d2c893417581b6184441a88e30dc62f0c461869b17ee198c991852f142e47b45ff408d88960d8c1c080db00b600d400380131812006410e842b2532121c110832b05f2381c58d904117860234104813502ea1844461869b106a285c5fb88e317fe1b8c8f6817d8a5e198a0bac209090e381c1ae802d04662ec402c82cb058a0fc45b7849d02122f4c3438fcd02e7099c55a87ef017203e40b98bff05060a1c91d868082e71524680413585362ad401687e1100a203c40b880317c22fdc0b98bb0811b381c58d8bc3208224e41ae829b156a00b4287850d07e22dbc0468be102b62ec409a87e1101e200c5fb817397fe24f468a8d63186904d60ad835d046604d40848bd282b71844038810a826b1a1c09a861100e2438209ac93906ba016416281350dc6238c7e68c090f4e11fc6278212826b1a1c3c6833f21e5023649c835d100a1bdc17e808d021604245e9873f0d0e2282085c69b21c1042658d81030466016416282670171023637b8b1b12720d74119861100b20b141338f010e8a1e3434392ef17a5016e01a80070026112c46a836300b6240c94692db06ba02341c08d4903362c6c2d3842a811b00d4003801300b64a341ae88d525b6240c604837507760f6c9898b1b195a121c7b092e3137e05d44028be080b700d400380131812112c1b1837511c240940cf900b17da10ac1ed93a92626121c6568b1a800f023402d844b002600d4003928d11c20dd490d8ef5033208d4191408d80b6112c0098035000e4a3447090cf00320d8c20c829b011a067c805842b25320eec1ed8c0d07aa121c1108b0517162a247918b8d0216230c9b5408d802600d4003928d219e112c47085f900320c1c016821d06c6253c018898b1166022c251848f15120b44004800b05bd022e22588e100324e9c97182210d82002202dc013006a001c94690cf089623842fc8019060e00b410e83631732123c9d392e30442067c4b2894f141a27ec02d88b30d82002414d859e80b70c1c3d688211089001e00c802d046600d400988d506ea1064046800700b6240c96d821101162cd41ae840708da3f7c243929f274e4b8c11082f902122fcc122880f132626fc1618f2715e607a409a815b02f22f745df86f70cb1056e108846d06ba101c40782c3137e2bcc0f481c1130a0b2c7ef88d51c0a05f40dd815b0d72376c3c64135955a065c0b9817519f624fc5ee87c90a26153c37b91b48213004c1088b3508da121c9718171080e0d7400c8233089623541ba87a7026a04240cb819f02ea238c5ee8d510cbe26fc1618fcb1ec22bcc2628865244207a49608ca1119d04d624392e300260d8c0678cf91165042600c801304222cd42368487274e0be411092e3006a2ab410e844b06c610640848135038207a40bb88e30dc619645df417790820e1209ac211166a11b419e840706ba2ab457984d3137e2bdc1d6865f056e24f40b6904711661a7c659410980262cd4203801904660d74556821d08960d8c78b82c3013e2eb43f0865f17f62f7449e8177063e358c1c288e28117004c00c80070269016e0098007155a023400c802d043a112c86788e1060e17e4045805b274e0884084829b047e434400c802d219e112c47085f9060e087401a801311aa0dd4111831527090426867844b11c217e400c8307005a08744b08013155a0d8c01882d5001222ca02dc019005a433c22588e10bf20c1c10e808d000e022c4a789c112f6004c09784d506c6127c02d803107ce289a045c013089623541b183750832065c378819f20162fa421583bb127208442438eb8800f023426a80190466004c225836306ea241486788e1106a0c1c2fc80070de21bb40cf900b046a10ac94c83bb1422121c110835d1a6230dc54e8bd5100a3c8c1658f27084a2f1c0258ba50a02042c5f182450f92266429789e908f9001e48290cf089623842fc8019060e00b410e8363129e25844b2898b132e26b41468199053600c4459800705a200240058221085210b4251817c801300648678307089623842fc821d005a25944d68961132e253c4c58363048a356c9cc80cf02fa023c0e68358800f001c0458009153a09146998d5b02110a364828767046a0b4a085c307005a356c3d69399116626b4328864f12990236009844b11aa023495c82e903320a6c085828d13022a74168428d8896004c46a92b911c2066414d90cf0bf20064183802d043a0d8c5868bd507b63aac820894f12c2152c4c589971ab61532085c08d05d21ae408587a71186004c46a92b903320a6c867844b11c217e400c8307005a08741b18bb716120a3475b83db2082296c4a78997131615361228eaf05bd0a362258b0907b641042a5410b8026235404692b9219e084c40e86b905d2066414d844b11c217e400c8307005a08741b1810b16020e04805894f12ca00c44bd89ad1166208c062854a8217004c46a808d2572433c41a844b11c21b8c109828d103a0ba40cc88050d720d742fc8019060e00b4119821d06c60fc41618281017a152c53a8b0f16223adc11c87ad12c22514459864f16160484085454ba19e112c47085f900320c1c016821d06c60f6c755894f12ca3f3c868898b135a08e49cc8eaf02f90ba600988d5011a4ae4867844b11c217e43718019060e20d40168233006a08741b18eeb17d21ae432f8eb7177e25944d682e9166a)))) (q (q (q (ReplayFast.packedGroup 6 0x66405880af09d20be62438495156e2be204bc0ff157a03bc55c809715921f2c0cc80ad015e4fb407f8abd01de2ae405780b305f22b843b881350e362b6474b8ad485f303fc55e88171272192455c813515b21a3c65891db15aa2be429088f10e36196a04bd06f15ea001c04b42e9920603fc55e890b121a24145708acd15ea005e00b861085a70664a0b428d9c0e2ae2077c40701dd027604e8082843b381c5664135811a2b140cc80ad015e04d2046c21d159a02345608199051a0b4c10e8acd121a244c57c90a515e90b7e45f8af485a72b8410e8acd122e02345608199051b0a3483842a3922241c210ecd8900be018404280870112017462882a315f20874570808d1582066407f8abd015a02bc16984ad1ec22b240038af512620b7c574925d01f2050455c811b04222b6486b8add0df61d044cd42df811a2b042568ac9000e2bd449880ff157a0fc43e587e306ba0b7c42f88571972317a16fcf6101fe2af425b86110c5a109c631867d0d0e2b52169c0ff157a0fc48378af5127203fc55e890506ba142428784410412237c79481f48547087457080ff157a0234560892b0d5a0e9c17a8dc11592001c57a421d843a41c2123c6291ec1087607f8abd07e202345608199015a02bc1238ab9043a2b2451b8140848f244405780b3048e2be41518770856f1c743938dca84331d1c83e4199856e2b341e48ac504322be41ea8ac107c22ae40cc8ad913e22aec4398896833308646e582b7159a06645708917015e02cc38e877084330adc566819915c2245c05780b30f820adc56683d515820f2456283e1157206641dd80ff157a0224043808500c2017402f8abb0512368c16987e904322b42169c085010e017c044805d00c203fc55e82b7159a0f2456283e115720f545608abb0512368c1dd8cab050a099c4f8848711da06645708917015e02cc7618aed19a61dc48018add0e361b8c6268cf30db90ade0cc8ae101fe2af41ae808d15820f6c1e18ab9158a0adc57a892f05a6242c57c8139097221d43ac82d5838a1d3a169c19915c2023456083db15720f0c56282b715ea3c1c38d8dc105462be215bc08d15820f0c56283db157206645708911048e2be415b82a385462b5215bc19915c2244478342a38e361c9c7d4424781fe2af41ae88ed1252333c6e584411301088e48886e7200506661dd80ff157a066456283c3079e0f245608ab9159a08441ae8e070026121c23b8af5044631a457c422392723e2c65a419983322ae41ed8096835b203c67b419983320eec0468ac107aa2b3446580ff157a0224043808500c2017402f835d1272381c7ef8ce1090e12b47b0844115f22b244df8363101e200c4028c511b462b743ca8f0308561b1447a41998776023456083d5159a084407f8abd1206381c6708f6115f219044828af508f218b43c7417988f2438207fcfb915e203fc1ec809681ff0214043805f0112017403082231b4602c40568fb915e21fac0d680ff15ea0aac1388ac504ce241463488f10e360664332857915c205e455c8247159a24e4a068426848f121c146940b158105e6042808700be022402e80610446368c7dc8af10fd606b407f8af50332374c48288f1016202b4155826b1eee29b40578a2102f2050405f866d127e1f4463c899314121e54422824706f6237a0ccc1ad010a021c02f808900ba01841118da31f722bc43f580ff15ea31a424380b1015a0aac1388ac504ce241456c82a303322ae2151cabb24ee0adc5604199810a021c02f808900ba01841118da3016202b47dc8af10fd60aac1388ac504ce02bc83d814081ff03fc7dc819915e106b68388fb915e20a8c4888ae112262b344818af9010a021c02f808900ba01841118da30fd602c40568fdd158a0f340d642a38546025a168c0f9069d0a8e57c8085010e017c044805d00c2088c6d18fb915e21fac05880ad07b2001c15182ab15922b1413384c307720a345668929219a0bd215bc28d15990a8e042808700be022402e80610446368c05880ad077e06b2146c455268d088e02f808900c2021c02e808510ca3b440468ac11f722bc41118af5139608d66c48ae4844702345608fb915e20f640ccc05f01120184043805d010a22f4628823f0fe23dda0bcc0ad015e0f8c0a141779226230457a4175842623720b9c7090a8e198a09ac103028104264b48d9c81ff23045604097958202364638ad4811702c4057848909c5016e05680b30b3500c6151876e80330824794401387fe3f7a004c56302060f0405c8d550ab6293c04b889c800f00d40038013181200247e98b38801300d4009829b00b60024046928d05a5002602d829b006a004c0038c09003200b410e844b11aa0d8c5f692db1a66433c47083070bf2253c018898b1166022c004800b044211ba046c035000e0d7402d80131812006410e836306ea24e404683bb07b64c4c58d8cad1ec2121c4df93a725c6201411082f917c205e409a408d806a001c0468fe717ed023601a800708960064119801306c60e0404680c112720d7402d821d048208e409a80ff1636101c70389bf0586121c7b08267073e2dba07fc363043a004c01a8019000e016c11c844b070202340608241026a08cc6048175176224e41ae829b156a00b4097805917860b2c16283f104ce2dbc05c839f021203fc24d8bd302ee1a1c0b988e30412) (ReplayFast.packedGroup 6 0xf454e4061815a0a8c53c8a9100c202ba151c09715221a6c01d8a89007e2a941ae893902b7192450b820902b60a3615f8790812f2a440579067156200ec544803f154a0a3453c809700762a241468a79007e2a947da8aad07864964540428d9f6a2ab41ec8a8d0fea2a44461904c812f001c54280a90c3502463a38d2c80cb0244727406195423ed455687f1209900ee54880af1f6a2ab401d8a810792186a01dc03b152a019455a8079012d00ee0328ab51f6a2ab41468a9d00c229d41f0803a80c300fc5528a910d1a220c030428d80ca2ad401f8aa5152248946664065815a2a440578a91007e2a9445f8ab118c22194032421d8af61a3c2dd41999c2e285a0bbc8090af61a5c325404192563f7201ec03d008219d48988727196e2ad207fc6e31ad102ce4638a90807700ec01e8f3281630fdc65540af918e29f201fcfb5155a00fc3f180ae807f010401f8d01015f2a84056c8c31521025e54c864d2085023677e8b4881130bb4172818b0302175404140878146029410684d0810b22d46834061838a4a0202fc903072e2402014c05b0052255c029405d80b600a401d8c3c80b7016c7dc8af080b70224043808500c2017402f8d8918a2016c3f787e315a22ba404682e910da2be2046c08d15c2017c0308085010e022402e8d8918a2016c3f18ae90fde2b440cc80ad015e0adc56c857b1e0e1c6c33e86850d2e0b42046c05f00c20214043808900ba3624628805b0fc62ba43f78ad101fe2af404b8af5011a2b341ae89390446184457c8a17106a2414104808a811b025c57a808d158a0664058891301662be418f8ee7159102ce04b8af512260b4a04bc05f00c20214043808900ba3624628805b0fde2b4407f8abd125a005c566805f00c20214043808900ba3624628805b0fc62ba44368af9121a0b4a02dc09700b62b34489907080b7025c02d82a315c1016e0598af900b605dc19e8cb482ef03fc55e8097120602cc57c822315a2017c0308085010e022402e886d09ba29dc6d140b3812e02cc564805b04ce0234562819915c502ce0598af9120a41c2059c90300b6023443684b31aca240421f862d03c63c0204bc05b01fe2af4133819900be01840428087011201740598ed1012e3b0c5748283050e0b4c566835d02ee0234562821d090e0e7c1d288f506c203e438d8ac108c60a3456c82b702062b840098ab8851b3124342421da0e2016c07f8abd04ce017c0308085010e022402e8d8918a202cc76880971d862ba4141828702ee32744378a1711e2319c0c8871b0b7e1aec1998adc812f2be402f8061010a021c044805d1b12314402d826710da025a0bbc05f00c20214043808900ba36246288ed10f2e016c133808d158a0664564836915c60e8c4598af91b9603e43268ad515b2333445f8ae1190a2bd2059c05f00c20214043808900ba3624628805b04ce219404bd29d1b45022e46f8d2f18d1016e56a88c301162b4402f8061010a021c044805d18a21fbc04b808d158a02cc57088bf15ea241457c8dcb063e2b241b48177208a2b64343805a82ef1e544368ae880b7025c0598ae1120a2be40458ad10e9219f42ac805a826b190431687888167244416f409795aa3eb456a82df01162b443f780ff157a08740598ab9080e025c0448087010a018402e805f10ca3b448a88233013d02ce56a808b15a2087404b813515b205dc570808d158a066405680af01661a1c0a1814101b603e46668681051a19fc57c85590b021d2c24f859700362b2429787750cc5087609a8ad902ee2b84566821d15722b540cc80ad015e050416980f9199a2be210ec17715c202345628199043a505a146cccd0cfe335c57c42358e12419210ec48701fe2af470382f91599025e0458ad1010a021c02f808900ba01846d187e902ee2b840468ac5012e08d457c831f15920a342438489043a2b32146c08d158a05dc570823515f20c7c5648369026a2b643a4808b15a21fa405980ad0332166c2ac8def074108d60458ad10fd20b4c566897d043b022c0cc90730a5e2b4405980ad0b36156409a8ad902ee2b840468ac501fe2af40578e0706ba24e455c805902860b1416480db04660ff45608a5708822b5428686870cfa1ddc3314097810a021c02f808900ba01846d1808b15a21fa405980ad0332166c2ac813515b205dc570808d158a03fc55e80af101e314404b8ad50e361d243438af90d0203e415288f502822b34243828c826b022c568866501fe2af40568089010e0214030805d0166017c09a8c510fde109c2cd855924a904d60458ad102ee2b8407f8abd015a02cc09a8ab9046a166c3f48ae910da2be447982d3090e087211ac0ff157a15642b1926115d105de15b8f070e3608d404bcad901162b440cc80ad015e02cc3f7859b15aa156433e868d05a21a12045c0ff157a025c574808b02ee2b8415b89ab15b10ade15b8f0682ef03fc55e809715d221b457c808b033202b405782d3159a03bc55c88f1026a050438d8ad901f2390204bc09701170a8c57082e915f2240c0468ac5033203fc55e831f1592088c56681771582110c04542238c9221d41d3861106ba21cc00d8209170601c43c74097812e2b3418a82d31b962be40cc80b1015e13a42438ae1271a088c38d8c5515e90b4e0468ac5092a0b4a18ac31515990c7e493887510e6131a18ac08d158a)) (q (ReplayFast.packedGroup 6 0x16c2a440518076016c028454b80b616da29dc05b00763a9a294c03b00b61592163c03b00b60b1a280c05b007624ea279c05b114d138e01d805b0b39137602d938889a300ec6b044c780b63cfa24dc05b0076229222fc05b08bd11fe02d877a88fb00ec39e4477807613ca237c05b007625ca216c05b00764d9a0e4c05b00760722215c03b2175109e01d805b1ea5109602d91f487cf016c01d91e0873300ec02d8398872f00ec7a1438f8076016c389438d80b635aa1c2c05b1bb90d6601d8f82869f00ec02d8ffc869b016c01d8f128667016c7e7432f8076016c76c4323807636c218ac03b1ff10be601d805b1fad004601d801085e700ec4a442ed80762502174c05b0076342a16fc03b00b63c6a16ec03b12890b4e01d893e85a300ec02d8c1c859300ec02d8dce84db016c01d8dfe84bf00ec02d895084b700ec02d8962812b00ec02d809484a7016c4a7424f80b62592037c05b00dd05e602d896082af016c61d415380b634f20a6c05b1b6d051e02d8c52828b2e4440f8b8c825743b48578152820b1fb43b540b78c5a1d92059ccc31e6e2cba057c10511b902b61da90f70761019e5f2853b17f5018698e8bfe807f205c2d9403187fe00c401f869700cd00fe0308463088200c446388c1015a13b434b80b3007e011c1ff88cb118a0e34068816906d2307c057816b016e03e400d812b10ea4b6a095c8e107462cdc1388bfc815f110434b8c1f016e006c057814d0cfe21d43b040b781a2232c83f907d25b61c6c4708e5f181502be465801b04a6093c33e92db016d018605688c100621a5c059804707fe232c030812b072202bc2ac857b0aee23140bc8157028e19fc12984fd0eba0512129c01b0ec2093e4948f8a82f301fc0bc867f02da08143b0801b12520d543a941798ab2232c08c8d9d003621d41708144815f0ffc095839100c200c44638697015e19f4340814702f2096c4628fa524a238fa0bcc53d251216d2095c0610102011c12f812b071e02b4018869707fe05a40bc821b90ea07120b4c205023205a2095c22d04a6018403f80ad118200c434b80b3008e232c33e812b1852156400f843d0e5e051696d82d280c3051401886970d02018401880ad043604640bcc62d0ec101860a280610061051601880ad0436230434b80b3008e0ffc2ac857b0ae615dc13681790416020c33f81451cde093c1c8417991964b6c1ff88c505a619fc08c8179003509b61ff87610cf608140f481690a0e03ac736421b87fe09b40e284bb0592082c041834d04350b260e284bb07fe48fa136c6970cfa04ac2bb9050843724a428440b78ab20b4a057c26d072102b61ff80af016e11cc01886971182232c03c92db015a086c164801b118e19f438d83550a0e121c03c88cb25b63c12164c6970ea219f210dc1190eaa1a0a056c079006202cc02385590af62314169821b015902de05788c1119601e496d80b684b7039c7378168816f0204018869707fe232c05b864504b6118c10d8179015a46042d986072665096e0188c1f0c8a232c05b807900621a5c059804707fe096c0b482c90b66156446282d2859301fc8a385fd0c0e1b7a12dc645119602dc03c8697118a0b4c2ac85bb028e1a02057c8c1119601e496d80310d2e02cc02380b7015e0b242ac857b04b6051446291f71ab219fc73f80d084b700c42bd8559119602dc057820b00f202cc02383ff05a211cc041839104b60b4e06891f7185a3562168c0310af6156446580b7015e082c34b80b3008e1914168871b0cfe05343fb85fd0c0e3372168c079118a03448fb8e5f1ab10b2603c92db016e02bc34b82c90c8a16ec0a686808593082c34b88c707fe11cc38c808305920e441278681029a451c7378edf0b710b2634b826d828a1a02057c205015a02bc8c08060815f118c02383ff095e0b8421b82dd05d60b9c2948a0701ea055c94540ad88c615cc2bb801b095e0b8421b82e701e9018634b867c8063230401f80b300c2231c03c804707fe04bc26a80ad015e13b40ca82c905a2121c25d84bd00362dd401d805b0c1e32cc2c58eed10de4774608872904da37fc4f282d300d6068c01842d3807636c4169876e84db09b413b8b3085a301e416484411252142c284820506aa382a0cac92900f20ffc2318cc709660b444b48509040a0d6c0ca801f01ce281a169cbb50e3a2eda164c4ed280902b603080b307fe02b416442d188c60bca164c8c7008e4b0c52282a310da4aa2151c05b0076014404bcb3712222cb2030c8c700c22f0c46088cb25b63952030c93900c2025c3218fc90e12084435487910e360a8a15bc62d00350a8e5e0840d1785025e3548473118e0a8c108804707fe192487080970e2e231407582b685470a8ca1442b7872205a450e92a108790a8e1ff87410e8a31dc00d4179895e10dc197850680c31aa403040b3918e2d7201fc8c7278e00fa057c3ff015b24ac108875f2819025e3548211127246bc63b850b00ce0e9c61981e90ec9019e32491af18ee01ca030c21107fe24c40bc403f918e011c593403d8422448201dc0b3007a0eec04b803b15123ed4556803f154a29f41ec83c314f22a04404828924ad00f601e80ad20ce2ac401d8a891f6a2ab401f8aa510ca019a01eca91007e2a9404b803d152a360c38d8fb5155a419c5588061153a24447278a9900f223c455a403d80c2) (ReplayFast.packedGroup 6 0xf5422181f1176a158c2b58d4107022e8c06d8fef08ee2c3409488c3003911de0fd8f7d1aa6405424584768cdf1f7c62a41f18ece07c45ef8bc50cde22fc6594491898621cc3a782bb03c612423e1c86517b11dbe5ff807917b11db65eb807917ed1d5e12985a7138623742304747978234d45c5424d849a1ff48c9471383ce31fa355c2eb00351a9e3cb90448ccf1b9c727866701911a463ca90448d0314c43d9442591722d7218acdf30eda237447083150be61092249ca9f1a0e4d52248d27d22e60ee21bed08b0ead076e13b8491073d071e24981c709cd034e320864712721b5c239837d03b6083c57980d28a671a3c299460988b24f222a5c21107da118c25689390a1514ce2bd88011ade32a4090868087a30f241b0838109b236d462e8179017e3e5a1a2c3c9092a43d4152406780ce0be63048bfa80cf0a6c8fb869117de0dd426a90d300ce19e42fc83d1047e1b8c52c845510860dfc849838711620d941b387b701b606a4297853302f22eec331897905ba038429885151752152c3448be517963174549866f068a0be2348c69105360dd426a86a717f6019c86946a789aa189445a8a5f17f9019e26a88cb121a019c18f8bfe8d232fbc348823f07a2424c8618c2b19322fea348c4550cf3509c5fe462581e63d6a304c8b91775155e324869b10ea0e9c3c882091c15152e34d876711862fbc11f858b07b6296428090891f561f0403b8a6317f2055c0378153172a10ac4ce89b113aa1edc29b800f0a360d845b3906110fe51345ff440b8c7639e400d43fb880e25b21f7c3e90c8e19047b08e88875f0d7450a43a18a0e228c28542ff8fc6455c17f8c6e86e707e43b742598dde20f451140f3917200ce45b82591fc22eec0798b8b06e600cc9088b5c806724cc12c8fe100661a9c3488b9f176632cc1fd8d2a86e709645dc80f3176a0dcc37586ed1fc22eec5c58909148a2c9c9ab8d730b3a054a1b9c2591fc235a45c54339a256152a0ddc49516b905be3988795205e4d5c651916d0d8e15a438940218d5603cc635840b21f20fbc108816d02de079c0dd802112450cd605f83a0852f0bac9a441bd810222520b7c16f0f861e4462281bd21fd08c6103811702d906ee49986ab07de0844205816d037608c486281e70a1e22a48d742318816084449983730cf106ee3558211081605b487c8933014a190433c91af0f2618943148557037a14b44678ebc82bf006c320874725b90086108811b06aa3f7c28793f903760a5c19c8231004239ba095c8130c9204ac40c90a9066a015c3a3874b02be3da219ac8130c920cd485483af0c5233220afc15f00361824672410987ea12b408483b30762119c6ce93e51d460a5240ac3f5095a04241d983b108ca119c6ce843f066e36e23acc97f0e3e1c8c168810d20ed1d4e490822b90ea21cc0e2822a8e67220c0e24729920246643a74635924218d451d45fd924a0fd451d91fb19fe18b484644bd889e0d3219ac81906690e6e4a58728854707a4579405f8362367201cc8d50e3600e415181452172219c02f8779088a01e445c88b70f0e084c47142a380720a8c45c93268547240c38d81398fba240201cc8d50e3617f4472935525b6244403c8bd505461d4c436871b10ea00e4954890302724aec03c8bd50e6619345288867102a207c5f3839b06da0dac9a18384812f12f43ac4039a552240c3f58873012e00e400d835d0eb10a8e32689111206235415192bb05ea21b440a92ab2552208401ac03516912086097847515d6025c13387eb0fa50a8e0978a511206207c1b4836125562d24663886d08c634ec954837d0545207e459881590da219c74792a88e032e943808be482d703a4737816a81e303b407848059b0615ec3aa8c748fef22bc1b283670f6e0044a0e40f1880e03c23f6c24f136d075e0eb81df02d91f0622a83872126036c3db852f113d1d6e08b88148c7701541fb863b0106348429f91bd05023af43ad463b8a8e18ec2de41138c3e0aec08981dd02d91e965ee8b8f14ba24345ef90a517c118ce40b8632877f08fc1b083bf06fd0996040835b05ca0994983410987ea33fc256810924b51dee4838c408eef13440a9477591722ed231ac4c30c5a21d431a81e703c6426a3afc2c90ade09e20b3c207233e059a3aeccb91f750f766c18ca5100221bc71843739fd6006a0a1c1fb07ba0dcc91681428ea72c3438e8b0e83b307641d94299814a028c2c2802305311cf603789d48e271c4c2e5472f93ba054a394c26d1ea11c4e4e282d087570eac06c46c192f205e235ed03316a91ab65e8868717d51a5e5a090cf16e51916322801a8cf708ec22d8a568ceb447417046738bea197a336c3050cbf06ac199464589821b4a321cc01169e0f0c5b4461b907213ca30ccc0917ee4a745ff460b907e20f40a945fd97d22f3c957871d00f22f722f8c6cf0d960e5c37481788bab3bcc59a920116d50e6e1cd86728b730b7416445b797b234ac5d145b5968a19345a345b39d362eea2d8c2d302a50f2e1368152874b47f4284405b82060f2c1d2400980b600222d3c05b21a100ee01d805b0b61167e02d85f08b3b00ec02d88988b3700ec02d8c168b2f016c01d8c6489bf00ec02d84de8acb016c01d8e6a862700ec02d83128ab700ec02d89e08a67016c01d85328a9b016c43e435180b600ec1a845498076))) (q (q (ReplayFast.packedGroup 6 0x2d1c26c83611936379226cc139125200345b08e0914762074248442781f6109a223c6ef088d04e610d8929027112164178564864f06c400f40b79216397a00ec21322cd003605b8b8f0eea00345f08477168e15ac5ef8a5d003a1392006cbb5001a13620fac563030b09b478781c8821b1fd4044c5f30bee3d9a006c0b7171e1dd45ee890d001a2e8c3d387ef0c2a07d44328615016e2e3c3ba8bdd03e200345d187ef006e24341938b790ece29345ec87950a46024c89b8089088223840c28333093206a4168826d13be26bc27c8d7d168e11ac5da877517ba1d9c05b8b8f0c2a2f64526890d0112110447080370a460ccc0cb88d5118e1212044c61517b21dd45ee81f1001a2e8c3f78523016e2e3c01b832716f224343d381f5176a1d9c526810d11c2237c3718185066620d424381971ce210e421b82e50112020c323860d0a86062c79443278eea2f7405b8b8f121a2ed400e8264830b443c4e793af066504363398bb4801b2ed408680b7171e00340c28bdf064e2f843df920e864f04340c28bdf124e442c3718775016e29745c7867311c100365da84d9021a2ed40c28bdf03e21dd45ee80b70f4a0e4c2ab8bd90d36162c5c78767149a1f8c3ca871111be238442188410dc60ccc88589cf034a1824493832717c228e424c848f059202544e889b70176003411f8264801b1f043db8537001a003c4b3851a8e2302dc0868bb5030a2f7c5c7867388aa09922abcbb5021a02dc5c787751186155c0c287a517be2194502867283eb2f5c05b8b8f0ece00dc0fa4673985609920fac77517ba2f5c5268bdb03ea05d46ad86731ccd155e5da810d030a2f7c2ab866d90da2f822abc0b7171e48445b0452991862ed227cc90d11c2148c01b86f306921822272c31f16f109964638b4680bf017c21f410d89f202dc5c7877517ba24346d240b78eea2f7423b8b470ece293449c80b7106a222c15b8bdf04ca1b8c2728aa90f1e34a45f08209021a3b2c67d8905142e2f6c5eb88df17b2148c429865e89cb1c6c27284f995ce2f82272c0b7056e2f7c3ba840d17b90ade445888d1272217c42b8cb90e22083c286878f068207a415b4265816e223449c877517ba09944828be110ea21cc1d3801b155201c45c142659b5202da086c0b70eea2f74107820919f6285c27240b7816e1b8c2b58bdf09f22e8c308864912721dd45ee8477168e001c5bc8bb50aae47445f0835b08ca241446e88ab101a099410940b789f22e8c49c856b17be11dc5a3800716f204345da85570216442c10480b6821b15ac5ef877517ba13e45d1864912721a3c0868da70f1113e627c85290c2b15ac5ef456192723b4c3ae45298eea2f745eb87ef0ece15845f0890511e218545ec88650a522f6a30acc6903aa24143f78795230e44dc51c846e8ac321b44338bd90ac22f6a27cc9390eea2f7423b8b4709f21f843fa87e916562f641ae88bd142e22ac5ef826903b913e627c8f4c835b0d740d6455f9e2a444407d814689f313e45ed89390eea2f7423b8b470ac22f6443687f9142e2f84104890511e21c6c0038b7904d21e3c455835b0abd15863ce877517ba11dc5a38767000e2de473d8ec30fa22f142b0810d120a23c447981d5065a11ba27cc7a712721dd45ee8477168e1354526881d117a219c7948bdf17c2082448288f10e36001c5bc84b104d21e3c37188e10882117422d87570a1614342f3835d06b613e404145db8fd64d343ce8905147237a447988f103aa137a2e8c8f30b6f0cac2db409d9f56197a044c2eb05ca022400d85d10bb602722dbc82710521e8c2f586150e5e17222b5c8bf176912be2578aa28abf47445da45298f2e2f5c6b18a4d17b605d46ad866d22a113965eb87e317b113664618bd6891b0d741fe850889170c141808d9e88ef231c5da41f1976a231c0f8440b9a7629aa1bcc795147215921a1c6e30c1907c61dd877517ba2d1c1ea83c307b62c340f88343168d03c635180f106f20f1e351881708150de6102875a86871dd443b8b61171e001c5bc8fbd06863bec5f0434399fe385c90c42f38f6a0de446f429d890e381a10fc073156507c63ba8bdd07b62c341e18b6107b22cac1ea8b8f195a12b40eec00716f104a61ae8fde821b2f84493822a820f02d41b5839e8157017c21b401d803a37645f0401d883202ac38d812917aa1d2400e8bc48157110c1b184190eea2f741ea810703ba2d84244801d038e35041c08e0d01561364272855f053a02fc098810c83bb19bc0038bde820f001c5ef8d450cde2d8200ec01d020e13545f0906911e5041e5bc800717be1c6c3ba8bdd07aa19bc436886716c22f645ed80ab0f3a19a4781401d96f2001c5ef877517ba0f541b184430702350452681291e822f84433801d17b62d847218e0d015635141e3821f020e06846ca82f3132104a65bc877517ba245c0ee8129000e2f7c7a0801d17c10776332877517ba245c5bc844307aa0d8c0038d4107022f7c7a08f6317c200745b084891c1a02ac26c84e51efa0a742af80bf021b04341a489b5130504a63ba8bdd122e110c1ba8b6109120da41e484d5149a2f142468d410702383426c84e504663f1c133821f053a157c1a18b2b069214a450089af0f9613442db401d89aa2de43ba8bdd149a21d433790a5038a2f545e2891710da2f64439874f057607744608b4706c6) (ReplayFast.packedGroup 6 0x393c006417b87921f8c8f687950f6a0d848618239048222cc68a81db0caa0e5c1768989136605e41a486e526de17a46a5875902f61b2a15cd2c325524aec2c184108157205c73240a9902e0154354909c80f70da4348406580422efa02fc021179e2d442c18bf280a7017c0298903219a28ea029c05f00a621d4261807901560ae455f838905a9014e02f831f098601e4029887501560f1c16688730036048c193405390ea008402f80f9098601e405582b9157e019451d88731252006c08b812300a6105a032c079001a1c6c0e28ef717a1017e436802109860ecc1dc826700be01e4006807b045e3a34140843f01520e240f18a3b063e240c032876880f721d426183b900f60a52167ce01104e2ccc5f890c3169d0aa60108aa7180d02ae36982e7015501ee0108eb3063e4d5426183b307d60ee4144805f00f2003403d80fd84260aa203dcbf500f62ff2032ce0123ee1f4c5fe806517c9017e0108433211e130c02f83b9066e08b47468e6319fa05c41d983bb01fa01e400688ed1186231418f85290f0e0a248aa83f71d661f249aa82cf197a3b345de8bbb176e0aa4000879d01922eca219c4c300be0ee424e822f066e10cc369449d8882017c07e84cb09860ee424e833f0a51127618f84c3087e01e405481e31476240c24e452990da0a52265c021063e11047599355093b230c03c878711c10b3e0e2867f0d0a16844398d1280bf130c03c82cf00be10da167c2cf098601e419d82e78da60bc403e8d9c859f130c03c83c705ce0b3a1e3d2a301510b3e166831f059e048c70542cf81fa0b3c51d8903064f01e41e38d1b064d0f1e07c8079001a3bdc8988be7064e1aec416879d10da2f92193c8e108820b5667e887303be006a167c1e705a903f64618bc0815310dc193843e80f7008485a8c0680a70084603829b16322e6c1f08bd114ca01e4006864d00f64d545f58695100e370c37486e5020219c470f87150ee203f44368bfd1a5615a405486371aa627944f389eb04da0b4c4bb895b0f4209cc167822900a60d94071407b90da2ff41e3887510e601ea1e3c92709963bfa131c3f106ba12e469188751c96098a0dcc055102e0fdc03c86490d520e9c11887910f1216f40dc8607078e1c5a0eec73303b9109625c83f58e5224047e883b0828f12740a34021916a3d640108779117622e40038b4281e701e400640338be21b9436540219ffe03cc212836107ea00cc01088b912be32cc96f88b2845b08b43304033806622dc1fa88b917762c9c5dc87e700660fd401080f3084a22e45de8bbb1bd22c9a019c8b907ea001429480331eb514a60028b8b12be00345db80f3084a1d4c6ba8fe0880326b419443f591723d6c1fa8b8b01e6109443692111fc10fd61fa8e1d173e001459388bb168622d47ac8021177a3dfc3f9941287eb22ec079842512be32cc0108bbd168622dc095d0e71771008645b85571eb622e4010800510ca00ca010c8b907ea155c7ad88b90f960084019c0330a5100862ab88b5117224cc5dc8b2701e61f2c21288bb02562d0c0108b9f1612013420045579172257c45a8f5910ce3f8499390b711e10fd64328bba861b32545d940f3917203ca15cc22f00be3a32154ce4f11be2d2422a8b9081e7257c006830d11763ffc5938f7f25aa03cc2ab8b8b07ea17f48fd8cff1fc2099c07c82a921ae2eca154c2b91c3a2c245cf83d7009a1fcc154455781e622d47ff88b70aae3d647f0890908aa13b646f810990ca084a079c8b51eb2257c7ff8109171603cc2768e11176d0426186895f126a042440a455790da18d22a1c0a501461912186c8b512be3d64002830d270613b48b88b8a861b22ec5a1830d0c4914a645d8b4289f33f8460444e58b8e17042d8447787aa432a0a0c9a513ba0b5c79a88288153055c8a5400d8eea2f740068bd501522e3c48b8477168e15ac5ef8d350eea2f740548b8f0ad62f7c2948bd7028200345ea8917149a1bbc9078037092e10b4478440988aa245c69a88df0de21bbc41f920f02ae305424b84e487570e141b391c284f317dc263422584f208940078d4c821f114c6ab91e5021d057608d8f2f0d0a15fc7128f23077238b40ae83ab03163de219acd6708110996061833482832ed40a08264802300444b8447f8bde14da0a0c61517c205046f242f586ce0b720a0c81d01522e3c22a88d50eea2f740068bd5122e050450288de8283230c46a877517ba00345ea80a9171e245c2768d34815305045ec866d0ad62f7c23f8bdb08ee2d1c3ba800d10ee2f740a08bd905ea001c5bc88ed09f223c472e8c691dde2d8424380a91656272c5eb87f9142e32ec0918e2d032113e60068bd50eea15ac5ef887702822f6423b8b4708fe3adc5268bdb04b23a540ab84e50382285a272c8f10e560b4223fc1410f850bd638d8775001a15ac5ef887702822f6443688f117c107c66f78db483bb247c441888120250746234891f05ea1d3c0f18c468283185423b8b4703ba1dd4006887703e22f7423b8b4717aa293423f8be11d6e33ac2948bd70ef642242b281570e5a3ac47fd89e711ea2d8424381d10ee218dc7158bc51fb22c340a0858f009a38646f38b2a89b30cb426f447f89b222b43ba8bdd02722f145da8477168e219c5ed8e7d17b61dd4006887717ba23545ea88c317ae28143f1915123da422423f44d988ee)) (q (ReplayFast.packedGroup 6 0x40c21fbc3f70ae11d8631b8df8888f244422341ef921207ba0e8c13903a113be03e84ee8d731ae43b247178d721d8236fc6b90e2d007e35c801e8bc31ae42f045e58d721792006c6df00191b7636e800c8eab460c00640f581ea00322ecc5d900191bfe37f800c8e071c0c00647078e0e003236ac6d50019060e0c1800c83130624006418f831e0032382c70500191d463aa800c8e8b1d1400647418e82003239fc73f00191bf637e800c8df71bec00646f98df2003237bc6f7001917762ee800c8bbf1d4400645cf8b9e00322ebc5df001915362eb800c807700ac01d43d1922e0f42045c9050115000e001854c86e724541b94345921e0d123dfc91322ed165e86d859689371dec24d44bd889a12f2351c8051e4918ee351863a8f4b24e44df41ef87a607ba3d1c8d10a5106fe0df90188f0f284c2084783984a14a23c0cec50a511de630a92a68eeb07146ac476987c6306a3adc7f51ecd1d661ea8d308eaf0fb454b408795be021a3a9c90d1c9118ce1f686328b57205c2d547338f021e0a23ac04108e911e649884788137202404d44dd805a137225ac4b5232d074618f81d0855f200415742239252088a290c6890a411cbe1f491388b5f01c42d740b1816234222a0c7fb0a81005e498801681cb1fec07244e18d26138210cc68f04311ca668f8c7a8e2b0c1c65f42b18b160ac2388cad305f11b966bf8a0a8dc34aec2b546dba556282a36cd2a905f118be96184c28c27184c26544f189e20e222ccc59900c916d67aa8a0a8b0f4c4c27c43f7a75213e20f0d1150a51071676b84f8828b29fc63d4079942216c2024ca1707761b0c77a8b3f07b6078458240258d863bd401283d500f22e5414483db160a456c50b8b8d1ee6012431786c680f300941ea86c300f2181c33088750cde07145c680490e9d01e601283d50b0e01e41fb8b8c80f3051401283d500f23e4c5c443f7804a0f541ed8b0517223bd436191e707ee121c2da42a3a3ce0a8c1fb4587828a00941ea80790f961b64314858711e2086c5ce46d9828a00941ea86c30db22e6c33788f127511b660a2802507aa2e4436188d5000e2dc4338919b275119c64338052828b00941ea83db160a1b0c38d81451e622e2a281c6d90019044e36d800c80f33bd440b8ef50d8600941ea83db160a33041dd8503050a01e433880251dea0f541ed8b0500aa0eec05281131f411b2e41a852f0f6519c62818ef50d860a145778ef50d8600941ea83db160a33045c680490d8e001c33884c116e119c667a86c28c5f13042ddc00716e1140e01283d507b62c141dd86c31dea0ed473c8cc100f31f2c08b913d0c7e05145c681130b75009677a86c307762cfc5a483e115fe19c45a2808d0a0618bc03c8b4100aa00944048cd91ca2351a03cc671168a140c03c46719dea1b0c59f83e115fe47048f345b59dea1b0c142811b0d0a49fc8c093a919a6003203ccb49167e245c36183bb0cca02343658b4d0cca3bd436183bb00f22b0c33840799dea1b0c1dd85b500f24ea471a88f48d97199471580f9076e34ac24385b519be3d5a281c665011a3bd436182670512309c2818b410fd2158c9fd45039dea1b0c1448503167d18be36183d507c22bfc08b83bb24da0edc48b83d50d86130435e450387c2009457f41d78dc20032024cef50d860eec1ea83db160a045c0248cd9172901263e586c307aa0f6c5828665028a3bd41dd8f9317120124089c6a31715012640b8e7900aa01242818b91198219845c68113028a16ec317863f0ee2006c0f68117218a075c0f545bb80aa205c05585bb014a15646d98fa08a07205c73c80550462140c315801a804b3e1c0124049902e39e402a80491982044c33741b989820eca012c02510ce4ea43638ef50d8606e45a48cc115062d121afd2ed001906e60dc8867004906e63618ef5167e0f8457f8025006a2d143638913275223cc4788dd91cae121c38d8b3d001a0d7c7944025967e0f8457f8ef50d8600940dc8035956601cc14283f6804b00940068b49167e1b1c48986c3006a3cec9d4403580a600d20dcc025168a2cfc3638c271dea1b0c00683e115fe244c72b8b55169e39f45a088171cf2249c0dc4025969e2cfc363891307c22bfc6138ef50d8601e49d486cb168a1b940128e7d1681009601286e980aa140c32486a90c564272372cb451bc22d22365c11b1e3e33045a087e91d0a31e2363cb530a520f545cd43f782360fdc1da449387620fa41f887da8043008424946438042190a361c02112b9175601085d48c33008430c46b7804229ca35ac0211bbd1ace0108a1a8d630084501469580421ad2348c0211aa1009601080248ce70084611466d80425022330c02126e9191601086c28c6f008496d463580424e12312c0212689185601093528c0f00849aa45fd80424ae22f8c02115ed17be01090f08bd3008481c44178042105a2d8c021166916860108b988b1f0084358458380423002209c0210825105601084148ad700845b5455780422322294c021180d132e0108bac898700845e7449d80421aca219c0210d6d10460108b50878f008458b438980422fca19bc02110350c9e29791ec858b0b142038058839f350c25a8cd10fb5033636386cd039e0332173cb530dce2d2216ac8411c9d035e0108c07170a2fd406b8b36806b01e400693931a6600d45bd41db80f2) (q (ReplayFast.packedGroup 6 0x190c35a80711cce1ee43f087e504660be4161864b05060a1c2bf923b01d205a2038c0711fd900860fb8fed0d8617541e0847b0a520084494858700ca1a34038ca83098500860fb8fed0d8617541e0847b0a5210441ae824907760084433884d1d96161c31b820b07f6119c0d8850700e2282c47a8e91106500860ed86c30baa0f0423d8529077622641ae84f10c86008423681b702c202046e487e1100637c2010c1f71fda1b0c2ea83c108f614a401080650d1a130c1ab86e701e62a0c2c343578d8617541e0847b1b5214a2010c0210c6d07de36185d507820eec1ae8fdf0b3201c410889390d3e222c3c941db877617541e086c306ba14bc03281db127208447ef869f06ae08d403886990105076e44c85d507821b0c23d8529049210441b088351fda0c6c0ed83bb0d8617541e08899049210441b0835d0596019418d8fed099613c423d8529106a161c42f889b114207dc2e98ecb0d6a0bcc34687e50b220be45678871101204522e9c07f0416141c47a41f791320eec2ea83c10d860d74165806511421a3442f889b0b0e0924208836106363fb426584f10e361c8408a82f90fca07dc68885d31d961c0c28141158c96045433f48a18986161c36185d507823fb423d8a830a51217e2c386c30baa0f0444c824908220d8418d847b0a5220d472d83bb0d8617541e08899049210441b0835d063625f4284447b86ba215c497847a86370d74481831b10be18da18dc0f310ce1ad409c88288597015440b8dc906360b2a2e9c8bf0a52226435a841109e220d417943c18492174c1e084109133230c2cc435786ae0c7450a447b88f60fea283c487093e141c8fe8a0a8eb324a41ae896b20a1092644c82488977224c254c5dd0e82140a124c7590ad6174c2ea86c307760d741248b6f1252025c28484bb1c15092645086c30ad6174c1dd87590baa0d747ef8b63121622941248b6d040a3ca425481748b6f1c848cd44a98ad6174c1dd87590d8617541ae8fdf16c622941248b6d0dce13c4485877b146a2cec8448eb702a626ec00384d51e5231a44788643187e07542db84a8916b153428148a58ad6174c1dd87590d8617541ae8fdf16c6242c37188a1040a25f46468b6d1e5205d2450c56b0ba60eec3ac86c30baa0d747ef8b63121625f428347598ad613c459d85d30d8611044508b630eb208444528587114e2db4482817f127222a438d865916b922a62b589051b55229e23d846910ae1c3c61983411dc61582452c7dd0d85228645088a3917e1662450cb6d088215ac59d86c31222356c321800711c22d5c37186e723fa227e2a6800d113b063c794489991862d7244bc0ef102e0d7419f8111013721bc04d4895840a285a42fc85f10ae32e41fd4883831200321ecc37507b201e23efcb6d00a62e12310c4af08710ec637d850286a74f7444143318c42036207ac0f50db9077e3ef8900829f24b41a081df18860cfc0a741df86820d4c198814f8c9224b446083b90762105c0a78fc282c7077c1dc41518f1e1e2491c816302a11c2e385806491271be437e8082911f001c208488d8c220164728917e910728ac00d48818412285a43fc007141521f669384ca835b24e40d648779a56132a3c2c6f90dfa39b449c896b115612bc3c24875831e1d1436e48738c821d043c7485d831607aa41fc4a504d920f6407893906ba082467b8a468b0311cc32392dc87830f041e3452b8e7e140c36e81b1228e33a4342852b1a2216042f148338e361b72416c0070a5120a682284c2901b42f493181230e5d1b4e0eb86dd0bfe3e52162c80d1975078e0c886d30afe077c0f18684813f0d74162809e9047202436e4821901e45fc1a091d484e71e747618e77194609cc112481b8bce206c7b5422d8e0e08b2348c691103f1f641c4481b859a11c421b481986c2282c029856a8923124433748158e420c523ecc8c300c90c2e256843723f645742848e8d061508b63828082810f028c11680868ebf0b444e2879718b63534007851d18f21f643f3875e9027063c21c480d90e22022302c92f08d24874475886f0c0920263a885df00351a463d380850d210f2e1cb817883e707e40f983ca900f230478c47a38f462c623ebcf8705cd1f0e4338411204e2d2c3e18b3f01e63e1c5a988071226084c3eb421b843619ba403cb4f08222cfc5a98913210520163ce8a668ffb1e7404947d791ba0c7c17347c381e61f0c4338b4f1f0e2d4c09c8b49082228c45a2808d0ccd1f0e02084110fae1ff458e822316821fa43e147fd88221f5c3f587c28ff7174c70385d48faf2cec3eb8b1d10ce2d3c4368de916991f5e3eb813916891f5e1118b41167603cc32691ad1c0e2bfc0818dd10f8721b45a6466792221934333883d1c9d1d961ba83db0dca001c58c46e99002224a2ddc28f11250cf610c801a83a72aec19e89f080932cfc01286c31dea0f6c5828049006a2e32024c0251dea012459f83db160a19940e98b8906df205c37441d3804a1b0c59f81d3214a0c7c2dd8b9a83a700943618b3f0bd20f6c0248b951dea2c143b281d30bde22fc5c541d38fd21d9c1b78b9d03a622b43e847738e76441471541d38fd234ac6e8912303a606144eb87d686df03cc433864d063e0dba3b2c559222e1f1c3b98b8c8193244406446158fce407a001c3650005033645880cc86e71bc41b945718c2a) (ReplayFast.packedGroup 6 0xcdc48688c10d06053c2998e01117e29145de8bb917762d0c3f188f10e362acc584885318f24cec3a98559090e1674342881b202e054a19bc8bf0fa6053a123ce57168905465dd8bb31a4e2e7a0a7c5331c021a0c49686fb029e1cfc12386dd156616fca10878f0c8e0cdc29588eb106a05444128b96866f1bec496860526b1053e45f8b8b029e05464868dd901a1053e37d85330d0624b445f86050d6223ac238814f02a22e5c5c98b95171a2e243f18e7a82a3191c4868150837b0cdc0de414f8df624b430288eb08e2191c35886c30e82053c00d4431968a2d343b58b4082a32ee45dd929d11e2099c38d86dd08620542299c5330d05202e2e384f08a6722fc5c585330f4b243445f9006822f0eec09f8ef519b2045c50b45338f4a230445f8a45177a2ee45c58b430f2e24341ea8947090e126424b87d30a662e7c3f788530b3a1fec59392d5218644ac41c815308a60dfc17a906b05911fee1448a2f142d1f4e48686d48f4b1ac450b46058d621bec42b88e703120b8430286dc8d071a0c042479d97162d7424a933a8eb346fc5a54725925a1bec39f82470dba505468886130d0a1a4c69247239002202a381c84b125a1bec44f93588dab23c43988bb28d871e243c794250db91af65de879717711ac637d88748d0722fc9ad86828d332dbc60290e716a91a0e45f8bc3117e06ee5c581bb11e51a061e48b6e8c971cfc55944bfa3ce12fc10f46438bc6044a01ac5a107a617a41e380350b6118c609f80351de913660ea84d88c271cfc33e44e989d2324427346058e82006a2fec2f506fd166e751801a89131d1400d43b1964e00d458442478e7e0ec20e3c1d508dd02fe2448443017e071c12386550ca618c44d0859a81f7037407d813c85eb0d9417a45d59a4e2f1a05fc443038e091c6e68f2d0c620e046a780bf0b35174e0d3837e8b5b2f8c3f78ba48b3308e41cb42b185621a022c8cb450e621af209fc04907c204fa1eac3d50091161e1b0904488430dc42108c5b0b8e17142dc45079cae23c43908bc689e322c436641af87be2cb459481af164113165ce83df167102b614080ac8977099c2f887e51d850fee8c382f88783084434f823482e71a6c23191fd202205ca1cac4ad0422438c34f905f046a0d6c6f68c30807b00f48b590e28633047482242c3955630ac6054299851e02b2124c72305a1091e1ea8dbd07a108167988f23048e36620b4c25313f505862ee85028207040c86b40978df2224c239835b00321442038c2c10586205c02c400b801603cc2c3807102c2025c7f684c315060fea04bc0710d860eec2ea83c10252084400580f31c0e229c2948411053224e437c929f10e612ba005c071078601c40b48a0b0d8617541e0800b049210441b08161012e161c1ae83bb040a0be440183191c0e1e94257431989861cc48cd8fec840b01c43ec80710492058402f416980e2223a04bc35d10ce24a404b8759101e1ad441441618d8604e41ca85d50d8601c41e083bb02c20214432816904090a668fe887e82d31a4c703812906ba3ca443484c50e9612c40b4868325ba4a7c18c829911220b0a102c0710d860f040b08587040a10421d0c84304821ed2102c0850c6e3fb42948f2910d2001c1028119141612bc1d081eb031e1c8435843a18c6e1c6c35841618b0e0e54038800b0782175436183bb0d220e8425d8fed09e218142948895142e21c42a98119096220240b044f18d860f041d080711416141c44a84f08a0f1044497882c89e30eec36185d50782002c1d084bb10060e541ae932b0a22228c94f44bb90060d7470387a5142e13143a5912c874301c420883a11416001c1fd446d914e381a1fdc0710787021429443a180e20e8445185288743161c2ea86c3078223541d089030bfa08447038693111212ba1d0c07105f21a4432183950996104440f879d0fca0bca1cac5d50d86225c1e043579dca0c6e17285ad095e1b54717420b8bba12ba0fbce7703ee1e7c16e41f79cee1f4c3e882770a9103b6349887b01d9076e34980ec8363177427784ba82c3063c0f5407182c21b0c12483c107861754038844106ba21bc8af91c11b7d058612483c3169a0f042ea86c302c21fa444b861282c309241e18b4d02c2226427841618baa09241e187c316aa01c422083bb07821b0c1ae8fdf1692242c8b4839511e503b6039872480e3166412483c30f862d5403889051e8901c603886c304920f0c3e18b5511e6121c3fd40718b3209241e18f4504920f0c3e18b551692242c6168b3d1462235446f88e118d223c475886e305ce1bc4252871b0e5609b430586dd113a190a010c9310df623aa005c3c10492175436183bb106a0d7423d802107861f0c5aa8b53120a002c5a48e5b1fbd002e01085d504920f0c3e18b550d860f0423d8b53120a28c444c84f107760d7416586130fde20d414d84d50b6e237446f877b0de21104038853101da3b2c3219151060a137422f817900163734643896e81db082c8e083a080e31ecc3dd879b060a1372010c6c30baa0f0423d8899106a092420883610a5207dc7f6802101e60c6c72740218b321b0c2ea83c108f607dc31b858700423fb41dd889906ba0b2c1248071109a3b2c10580ed0a0e23d438d87210e06140c80d866280e31b0c2ea83c108f607dc2c3802103b614a41dd889906ba0b2c26584f1106a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5446087cb02650ade3e5801511da0adc5d987cb09ae38046f0939c856f00bc25a83f106ba24bc40b8d0d22fe32e423d8c8d0a223d8469d862d0c4e075a0ecc02f07e20d744978f29096e076428741dd805e0fc423484ad191904ce0998e75178d04ce700864d0d8604cc5a58f0316f904ce3268e7514a20cdc5bd406d842211b41d74015918222f445f82c1178600bc00a806d056e0774160806509ae2edc0028bb917762dd4485916911e6099c24384930b4501b62d58896802b0b045e182c103ba0adc00a82bf0266215c430802f06ba205c4978d0d1972157c116806d099a01941e28bb6899b0fc425a8511101234ec36e406d805e06240368822826700bc1ae8817125e343465c917f11d642ac1a08132857f00bc1ae8817125e343465c884b21f63ca431e82bf0b4900561608bc3056e10cc0ee82c1005e13342af8065002a2edc00283c58b46331200ac02f125e0fc41e28015101219fc33e8d110a06075c3839146899b0adc21981dd0abe21ac404867f27e613322afc085056e0e9e73a8bb6856f0e9c45f82b6874f00bc108847b080e1a4c23c90650eb90ade16082b717850b0609c802e856f157c1d3802f07e2077400b82b7010a135c700805906ba24bc5a1800517722ef45dd866116ea0d8c63c8ec30ab2099c33e82c10e6608cc3db81f118dd1c2e01784690615157e0ee802f002e0adc04284d70e4a018c00588ed000a2ef42d18b5d17762c245ba8a6f1e5a0e7c677855e856f00bc00b81dd06ba0e2c3828725056e2f0a382c02f06ba24bc381c3f10d6f3ca42b0c209096e143a15bc08509ae018c2d98f29005e002c425892f014a08243a5812b0ac229bc068870f116614343298487173e2d745dd8b091dda024c2af41dd917e0adc401802f06ba24bc0ee81771a1a32e450b863d057e1ada0eec2b7100600bc0ee835d0d5601945db8bc3000a2d744858c2d16e91b165f18b6516fa242c6fa46c39cea2f9a15bc8bf005e0d7440180170d56002c43281dd125e0adc5e18b43000a2ee45de85a3173e2d741b08b750f2e1fbc78a8ae301f2099c04f82330f6e1ed447c883503e21c6c90e877f0cfd1ac6257850c830700bc10486fb0dba15840c188568d570fc48ad805919c50ade017870b10e221bc039801b04120adc2b044718d1e11c21e2c02f07e211a4256841d078a27cc86e8d3b110e0bc2341c69b0b7913be7b0835286370c6c2ee84ee8aab3d842aa466b805e12b486e466196120f6c5a14357805e11a41ab45e7901214aa2dfc6e30db9166608084de8a67175c0eb435786ae315c295880909fa1d3a295c1610dba063c00d44cd8cfa19fc6888d2503ad1246688850286af00bc383870510aa020c172835686b30d643d94471883e0cf21d3c02f096a01ca124d3e300f104ae0178931095e482c86e8e2102561aaa016c02d005d07c641a87b1030335e4475412b805e11a425888eb0872060442a402d8e8a00b436e875d03062152017c8bd005d02fe13a914c805f021445f80bf005e23b4095821b197904ae1d388bf0b6607c446080bf005e1f0c433821b09223c0c5ba40bf805e219c09588c103e2009401787c301e622fc5228bbd176e2e2c5ae866b06c202fc1248b74825722fc01788c10f8623b465e8bbd02562d720f8c085005e4294017886703e110a62d988b283e30e9c460802f0f8622fc2148749123a121c5dc8bbb0fc637dc0f88b5c88530e9c70088c1005e23b445f8cbd063e13321d3c86d005d092648d822a83871c7c124414f8e9a0e9c84f922a805f22fc5e188bf029e1984200802f029e19840e185a108e210a42958a0b1e8213e2238c1c309f2053c330867311ea10a60e184f9029e168401786610e3614cc2148dd9141510a644e847113de10a2299c71b0059070e45f8b8b117e2f0c0178683038614ac24780d0838700bc341852b029e198445f8bb716ea207447a872b0e5a1d4c04a89ad03865142295c89d0a561c1444f452b9d4611c421c843d09820b9400d80830bba1c1c4414429805a1b74383808282bb1cac396815c884310f438387052871100679d8bb687372edc5c58d7516b900be45e8085117e00bc5e1423d85ea22ca0f9c797107608f43da410f87361dc2017c02f029e1984478402f829e22fc60788bf1716043c017872d0e56053c45f88c10cc22ef45dc8bbb200e2d0c94e87e3083238ec479849710a60254200875e82bb02540f989b709d1043e45f8b8b117e2ee4210802f0e5a1cac393871b1182053c33088bf148a2ef45a1879711e6401c2438497092a096c1368b5d13060574584881b0ff6043c0a98b270fe2214a210c02f0e4e0bfe45f8bb2805f053c7c0402d8e0a22d2015c02f005600b489f8a30837b1ca4518414f917e01947b281bd029d070e1b1844320b635020dec8bd117e23045a183d51716243440e8bb910ca2eec2d981bd16ea123c1b184431a823d0478182ff11fa10a41c08239018a1b140cd81c2837b22fc5dc88c116860f545c5890d10ca2eec3f185b3148a212c40e892d08321c0c4358a4b20d61d4c4a3826d05a20b2424389af138a482c71088eb088211c40de88b30b320dfa0dec6470bce2ee45c58a4506ce0bd429d8bb300e650543c78b9f037a07b4895829b1aa602ea0a7c8bf178622f445f814f17150cde39888b30d1623e425084a30841053e3d288bf1716) (ReplayFast.packedGroup 6 0x22a0c4cb5d24222e2a0c0c73f0cfd05c63f78b9e82c700542ab412b8e7e40da042c4670d6100be00a8b9317ea084c615402d92720d741f88561142d00860c788752132224a00bc01518162fdc59c89cb1809005645e88c1117e0054593808502c62ee4010802f002e04ac068802d071624c400a935d047e29140b8870f1c420d6c00c85110a1a121c1a0818116ba30cc20a81db025e0e741b18dfb0706112413280e112ea10ac7814181805e38841ad870f1262006428684b71e5105c6017812b01a20d8c11f884b1262060205bc0190a1900860328015164e02dc0b180211771058e00a83d926b900865de80170fe2008406886fb005e24c400a879716864b541b190e4816f02dc0b1817106c22f0c160886d197a10a20b8c017005e2f0c0208b5c82c71f0c5aa40b7802a2c9c05b8bb8826712bc00d811d8412142a05bc11d005e005c49880b7042204cc2348e9f1686058c1ce90e71779058e017821112621a4c44481da826704745de839314de005c01780b70422002c00a8b4316ea23a40998bba828b08fc3cb81f30f6e37ec1c1853508921b043de4133847e43a41ce8693183e0e0c78a8c6b22e902de1c9800b002e2ef40a2935d06c2291458480b70b1600bc234893121d204cc1ce8171043218820a2c39314de005402b80170f2e2c244749045016e2eec5d986491002087208ec015164e2ee400b802f023a24c40a2846916ba0fcc1854145977a047400a8ef9002e1e5c3f8802f042224c45a1823f0f6e1ed45ae8b7507e60d8c23c81f0823b00545938bbd1612005c08e8bb9002a092405b858b0fe200ac5a187f103e61e5c11f87b70f6a2dd441c83631a923cb47df8178816f1fc400a824900562d0c3f881f30f2e00bc26a823f016e1edc5cf8d490a6a051208ecbbd16122d745dc8015049204742c587f10cd600bc20e8171126200ac099918d1cae2d1419d847082671e5c3f8802f08d2106426a88d5047e1ed441a883911d613cc371880b0fed04763f88419002a09240158b43016f1fc40f98797005e135446a823f0f6e2e7c3da92271b3e14d42988325069613cc17a89b280db1f9c3f982f907ba132a00bc8c1117e019445e88bf002a02dc0798017176e0474425802f08d222742108d86802f02dc0798bc3002a005c05b80f3176e002c01784d511aa242c0de87db16862ee4593806d1779047606887db12162f0a05bc017005e04741ce80b703a2219c53786bd1165047616080b7874e2f0a036cb5d0d7a0d8496a861b2185005e46088bd002d00ce08e8b54803f194c32a82ed05be13940e18032802f00bc4978015010a02dc10d813300da11a4256841d0cd63f6400b88bf1a76287c74f850d06b60bc4746925f25ea007c0df8d87106a21bc0b18b5503122d220b1c1631a2e0626485840082c72f8c5968d9717c90516127804d136e40fa099c0b7002a00bc0368469095a19ac73882eb10ca3ca414a925e823b2cf448587da80db22fc05b821b00da021205bc02f125e02dc08e8469095a1074335870b07e61a9469d83b91d3e1434117835b05e1047609980b7010a00bc4978015023a22fc3e1906d10da0e740e08e0123ee2ee45dd81451166484c84b83671ba645a4651814c823b06240b18bf717a6301408e86a683132f8c5f38bc723921a9a0b1c90b0a0d04ce05b8085002a03cc00b88bf01a21f6c8c68363176e242c5fb8c05197a43a205bc085005e005445f886700da11a4256841d1ce221947948dfd02c501b65e18015016e2dec03687da816f0054485933480db242c5db404390de20042bd9263058a35bc3a887550da5005e017892f08d212b420e870b0312063c1f98857042a361c286835b0459005645e8015005e005c021806d118202dc5e98b5f168a0e2c45f886d06c232f499740b780da00bc0218017016e19340998319030504ce01788bf07162f0a05bc043002e0054079876d005a00845aa88bf197a02da036c043002e4294382806d118200545e9864d03b22ffc60281dd023a326a036c8bf056d010e00a88c105fe005c021813300da193401782bf0633074453789f4857f010c00b813300da060e326869917ed04ce00b80f31ec902de60287971e062e1a021c017005e0d7400a83f1016e2f4c00b8015005e0d741f880b703b2010c0368e011182077418c40b7805e24bc33784b91ce641b2036c8bf10ce2f0a021c1d903ba005c00a80f311821db43b78b87117e2d543ca8042802f00bc19b8016804300bc23486050041005e09980b711da01b4460800b002a005c5af8b771e2a22fc7434017802e1cc432682bf016e23b4099806d14de22cc0c18797273d060e5b48d7b1629005e15f88ed026602dc036802f002e24bc00a88c10df622fc0058a6f01a212741ab8871026a006c3a2818280db00bc497806c86af38044598b5d1e2a127c72340b7810a04cc01788bf002a001405b4337917e001215fc8bf10ca2eec09988c1117e219400a82bf005a0cdc095c86902550cde1ce8a6f085100b637d802d1e510afe01788bf118204cc0428015057e0e740028a6f1a0a1b1215fc085002a04cc45f8357016f03445d98bb716ba1c9c05b4133917e076400a802f0266005c0a882b7805e24bc1ae83f10ac2005c00a86fb096a006c32087410c8904ce0ec88bf02662eea0ecd259005d04ce04281d9117e0adc0ec81dd010a)) (q (ReplayFast.packedGroup 6 0x58c16680151cba339c1b08a65081611b48e882f7109e23fc60187b5116608e41cb8c2d13520b2416b85c5105511b600a89390ece0d7440183371cae2f443568091195240f433180db070221c4220801b00e618f433f414581da00740b1846d002a0b3400a81450fde2ebc238c3c504c3395c5e84145802a1d9c5cd8803028a395c5e886ad078a2ebc478871b0cfa045433f8559163203e46ab82610bee17cc2ca43c590061a6c3248cf120ba0f12236c015106a49645b6840b059911a600a8beb24b22db40b1809b163237141ee8bd0881700541ae8803127222ac50b8269185a2e12076c015003a058c0768bf517ee10742058f6e847701a411d83470a720e1c275836703fe4764070440b802a2fd423480b30816393c5f1440b802a102c5fa4469802a13545978bf514aa001c46e8b7d0dc61b9c37586ed17c6237c19b844108b62e9c1278157136e263c1008e57179202442348b11009a1da41bd903e88d324e41088e9f03b5107600a810917e903b600e80ed038a00546058b39282610064328c0486833eac8448c5904a6262c0bc8007047e44ac02682f50006378c1bf839711b626e2076c01d02c603b41a084010fe202cc20e840b085330ac591417d85ee090452191d12126036c0be87b88843167424b8c68883b393c596440b92aa0cda200c7cb11ba1b9c86d85010772219459943b991ba1bb486d86eb211205e44e8824f136e268c0ab8c2b047e003ca2682a686830054076827d8f02068643288fe81db042400a80ed003a29940f08b3726be2e6c06b84190336051413080c303f2083456d419b80d617dc2fc85ed0f6e44fc456879b0f3226e4366898901820b720a2c01510760512061c015149629940b4826108a643046be837f0f6e030c0cd81a111620d9427884e70d92145c24b87350b71098600a8a6502a639242ce4169802a2994106816881db00740b1827d04c2042407642fb90863164420824f136e05e44e889a302ae003c153cce720d60b42076c01500564d7c166801516da332c52b81a706122cdc26a8835064a012c5d788390bee17cc72b8c030eb62f4458c809101d909f600a810903c1098600e816302120982007c23f289a0d2c153827d001e000c3cd8d9f0a6e1eda130c01500564d7c13082cd002a2cdc26a883505f60c945d78c6b033a012c1818e571b3e418a0cec01501be0e1c1c1819d034622c436487690e62418a06fc01501b6037c58c869f20bd0c9649c8801066e19247e091d085f7005441c814590ca300a025c015098e093c0bc8797136e1edc81f852f00960b9c5d7912b009a0bd4279814511650b9e40086490d05098600a935f00560984166cf3b17d5098600a820d0bf21b8c3b38337175e44ac37a816913f20c242fe420d835206ac1c3416982d21bd200ec20d003a2d541738261002a0a6c59d8b4b16a60b343f7832511ba00545a084d516a6058c371833716921bbc37888df10ca28c45a78f85185a209c17d845e859b005426a8b3b169628c45a987cb064a237446f81ab06822d2437782cc868300545a988df11ba0d045a542e7803a132400a820d0536007459d8b5516962d4c0b1832507721fbc5a082e711b90f16652811f142d0b9e00a86e3066e0b9a1dcc01509aa28c45a987cb11ba1bac37688df059b0e9c182915105990e9e0ab845f133a127c5718e5d020e09ea106c01d16aa098400a820d16962c743f88a3116a6135419288dd11be06ac1dc863516921bbc1d3845e877300545a98b4b11be1fc446e834194621d9c1a0420d803a2d54130801516962c743f8801d16762d545188b5309aa0c9446e88df0dd61bb410683a783e60b364328b4e841b30b422f40e38e4237ca019c04d01c5007600a8b4b16a600cc59f886510de2d3c7c28213003a357459e8441104e0b3410642218442209a1c5cf3b16910d061ab88651f0900ce5a59259163a1fc400a84d516aa2d2c5188b53163a0d0431a8b4900661dec256832511ba237c72786f10882117c21c81f3113a2d3a1a0c015163a2d2c5188b5302c61d9c19288dd11be1b8c0d58337168231ac1a0835704622bfc1c587bb1b3e14d41808332846324e41f982110d3e3fac439823100350e2e0d583050f5e167c7b3435783561ed48d9830506650d0600a8b4103561d9c26a8a3116a61bac72b8b45208e2bfc026848b01c50cde34d9323142d0c9600a810916a5038e0ab8179131e25e410080e285e31ad417888b286333f64588430b8816496a10fc93904223fac10f428586ba24e41f8856100e20a14780807320f90b2e165861085ff24e4256861106ba0fc466d85af0ac204d478042f1802a0d8c40c42df895a282a165c35d080e0b2a162c45b11bd0b0663c8ec311e60cb41c242bf8fc622cc843836702990ade62c845d0e7e238444e85be829b01bc0a989eb05a618e4298855d0b29013e3f18905226e28e48448563045a193c3288d0111621dcc2b2826d039205344fe895307b6013a132d087226e24148448523000e1cc462c8c9502a615941cc82d30a3a19da117c64f0ca201bc0a989d505a614dc6c6422d8fc6241489b88b3210e44241b3821d870a340a10dc0150f86061c1b1805316f9085644e86dc84071cfc3478649282a1e2c36e8939284107c6755817883bb50540ecc86b00e5074649c835d0e05070e49c861106ba20d47658f290406) (ReplayFast.packedGroup 6 0x27646e90db18c2422446f809d164503a600a8bd104fa00545cd801d02c61bdc43288ff01d22db43578361054a4dc46da40e9802a4d7c0b180e9002a4d7c0f08baf22562e6c532816311fe300c3db88390a5e03f434f866301b60e0c1b3835081fb00549af84170f46099ca1140e9802a0784074852f03421eda074c8010d36192467882e70cc6015c0ac85bb01d100ae00a80ed003a00ac07e8a5517ea49645b2819117c6042446f845b08ba23747588e5d0dde0d2a0c8d2591006058c37b8939054e00545fa8109127249641ae88df219e11045be8a15053a187207ec02b01da00740c880fd02c60c3c1ee81090632058c1ee925921121dec75b840b06c23ac472e8c9f06970d2c0a9440b9d6e1dec8448a3516b6054c43287ef13ba2da490b879719da0dee79a88248633294418c430fa4b206f4844810911be1174187877b02a60d6424e8b5e86b33ac472e834b99d609b2187c0fd0212237c46e908924b206f432f85eb061d0c662d68468861f319c1874191802a0074076802b01fa058c5f5925916da05f40c883dd175e1fbc72e8eb1185a219413dc01511fe300c3da885319da08e416889a71a6d064600a80ed0056007407e817d24b22db45f58319002a397475883611006299414d84d50f9630b45c28865180620e467684f3012a08cc11c89a3013e09ec143828301720e7c40480f9090e1a142bf819124750c6623f816282fb00549e540fd81fa058c37b880324b224e4084817d054f1cfc048868710ca32a40c081150f123494323864282fb1bdc19b817d0fde2e845ad83611272237c34b8441075e2c1c625829d890e204c50b417d8dee0cdc401876709aa237400390db2112237c28083570cbe22b42fa87bb0466027c133828702fa0a7472e88f10e862da438d852a853b436c8848f8f11e60b4426f93df06b103f600a81630dee200c92c833716da102c41a8e5d19ce03f439f868710ca32a408a867f10c640f415340fd802a2ebc3f78b6d06c2200c532829b0f962f440478267016a027c13d8233133a268c895838305da025439c8fc6811f00545b68783053a0e7a015c01502c603b400e802b165e03f431a808f16f904362bc8bc8811f00545fa810917c6295426a88dd0dde1bc446f845b049e26dc9e283dd174e21945f88293011e339c086834b16ca0dec6cf8318852700545fa88df08b6237437886ef14aa33b447885d118a104367fd8ce70ed20c645b240fd802a2cbc5fa8a550ece1bdc49c8337174e001c5be80fd11ba237c220845b08ba197c2cf85f50eb62c44108865910e63a7c24440fd821a084a015c01501fa18d4076801d08da13340b183dd0166058c1ee810911ba1b8c46f845d08b6135401584c902f201bc0a9833313a2278c14984f10f6a4544457842b05660e0c06e832f0642513406885e7166513c611f886523462ccc2988ced0b92319a149c2931c6d133600a863502c600740f08b3726be133413e44e790d6179a266c015170a299426a8865180620e4279847f175e44ac181c01514ca13541b082f516da26cc7ec8b19009a367c181903e88ff2004351446d81fa1354076801d08da422408488dd11be06ac23f87ef0056132432f824f093a26dc594823f207e5134159804d065d13263bd8fab1659127646f88dd211215e432f447f88fe1fc45948de11659124e11c87ab09170ddc26888b288ff237c46e81ab211200ac23f8b29047e3eac39e8e3688ff237c46e908908f23d742bc8b2c88f306ac2fa865f02f21c9c4e88fb708fd11b600a93cb01fb03b407e801c86031e2432c878d0afe191c1078551054f3354331410d90f62abc3a2852a81fb058c37b8337016603f408488dd211200ac3b3810d11be197c29a8865234504362808865175503f600a802b0dee0cdc63584d5166e4d7c5d7912b01fa0a9c58c87a31b3e298c08680b51eba425416e8535060205e2153c01512721bdc10882310cb221cc5b6871b0e8a295c72f801b08823a7c5c2410d9b3e0c0c086804a81fb005406f8b6d14ae069c66540df802a1bdc11880df163235f4026840481db007407e80ed0289060e3738d18828b219401740ed81da03f45fb801d002a49645b28bf5021221945f8801517ea316446e8e951cba339c375906b18a103f600a80ed01fa302c4328213028a00546058e4f17d9051600a801d10ca30145348c0b02c61d9c0a28bd3078a11e45d8414590ca064c0c140fd828a03b400e82a708da219407e446d8ece058c23683c510ca084c6308a3d171211ee5cb84798fde1402238cb8924222d6a236c1091856395c5c642a7828a007407682a702c611b428383dd0b5a0424727446d854e00ac0848e4f08d31404187c86517cd0a9e844830f0fde31640b192590212237437186eb066e29045ad81571cba0a9a187c76721123164015850102c60d7449c810911ba237c375844102ae0c3c048868711e21c6c39a87370cfe0b4431e832100350c3e72b817d90ca2f320a2c0ed003a058c0a28469002a2e6c72b8bd102fa1fbc5d78da51b0505f600a82cd002a292c4018687012232a4478871b0e6a045433f8b1901f2355c0be846d05a2165c1b3865514c6410405e88b30466110c14188ff061e2e12236c0150642397400d812316d905f6228817c88d30054076816308da1fbc5d78469002a11c2236c01501da49645b6801d028a))) (q (q (ReplayFast.packedGroup 6 0x35cc2918905236228c4025881d0ece058c5a28159167e4f649c98591091e45841994159963a4e0459d8905147244dc3b381591faa14bc0ae8c6b1682158c69387730dee138c1188afe82bb24e458e938116761a6c0ae8057201a1564709902f0dee05a638d910a82b34e0459d8905147244dc6b98767046e05645a085631c321dcc15081c882b324e489b8523120a28c40ac88b302ba2bfc8b680df0aca1ec422788de82bb24e4a1492cb00790566326864f0ca21bdc176910b069e335a06fc8b106e244241c2825f05a2384c4f185cd05d9012e015801d0ece012c06f8905002d04161cb89b28133054c27289a50131037e1098e0123ee430c51685011665012e109801d16aa2d345a78b1d120a4a7447882cf04de09ac8f68a8b11be319c479841b0ab500ae00a801d23ee058c5a98bfd26be302c015890d009604140ac80de82b707748e8870906b6006600c8a471e51056600a8687166e2ff45328d971faa17dc279836118e62db206fc01517a22ff4082890d166e29946cb8fd50bee037a082c015103a041459b4145a85200f43168f60820b00545328d971faa3d3c6fd85f70892131a025c015181600ac48685ef26be00745a98015009604145c28c03166e2ff453291f71b2e20e42798141802a300c5fe8d9710723f545328d0f0a2a0c0c3fb4105802a300c59b8bfd23ee2f4400a8a651b2e20e406fc4f301871e540828dd30fed012e00a8c0317fa2cdc53283630f2a3c0c6cb8fd51a7237ec1c185191072112406281791e7a0b72015c015003a2ff43ca8c0b26be2cdc5a991f70ece058c3c0804b002a20745fe8b3726be3f542fb8795147229245a9876700562e140618b9b01be294c5258bd101fb1bdc39f821481bf097c507884708a20d1c6c88a43047604ec15640c3802a2d4c59b8bfd26be3f542fb881d00562e1453284d509e60d845b684ad194e00544588bfd0f2a28e459b8fd514ca2f4406193cd175e19dc19c40c3802a2f441b08b6d127214bc532858b0d3600f43fb80570a2614548068e130b123b2437b816080570054532802b1e9e131a025c01517fa3f542fb8795181628e45248a651a1e300c47888f31b1e407c69c81d512b2137c1d580c308dd007600a801d00962fd4482886d17ed012e432804a813700545c284d514ca0c0c0cd84f2809721b4025408f8d36037a025c015003a240c0b186370bde012c4828b55002e0d7404787ef17621a6c0ad408f802e064c5b78361180a023c5d8819316de0d844018c050f2e29a445988531d3a45446b1851b046608e404f8267073e02e424380cb1c0e0b740f88b1a811f1e5c1e2833717a6411437b404b802a00742f7863702c6302c47f8c03009649645b6808f0fde2ebc1e2833701362f4437b81031631023e00a801d0bde49646058b530c6e240c0b180fd106a00545a98b6d06c2200c45987b50466050404f8267050e023c05c868700e63fca0a0c015078a0cdc5e8864d0ded03f600a8b6d06c20d7440187671156285c1348b8520a6005445988f91e2a1c6c07c866917a21ab433f404b802a302c5a9801d0bde18dc0b18b3726be078402590c281bf192419b832523a20c7418b8a1704120a32025c015166e20d441c883b064a2ebc635801514ca13543b38169009603f45b6819d01bd03f61b085d3199503b600a80ec803b21b400e40ed91663c0c1b087de813b0ea45e8402b88923d7a014c0730cf9007600a801d0056302c5fb8a69013a2fb40148bb10fde422475b80ed100621940c98c051d3a0b0c5b78797088e45442988b9d06c222cc0a982330472027c1698267019602e2076c865002d00a600a802b013a2fb45348bf7181600740b1858b01da0a6c432819307ba084c6028b6f17a6433c46f879706c2115422d845d1c8622cc64e8b9d0ca21bbc04d802902a608bc58d8f7513760b4c2498fdb09560cb4195822881db0054015809d17da29a45fb8c0b003a2ce40e2823f21123adc7d5817913a2042471b409d802a00ac5348bf7181600743b3809d17621fbc2808400813b00540b180ed0dee00ac605801d066e2e740848e14805700740158145013a00ac076801d02b206440ae88650832058c13d821301fa068446f81bd02fa115422d845d08e22e5c5ac87ef22a21dec8258ced1cba08e40a0815281fb084c07e427b8b160f744329089042605d446f8c6108ba28f45c68b91172e11e43bd87971cce1ee424981528323058c37b80e902b905f646f81bd08aa11ec238415da72613b20acc015013a00ac076801d02c605645f58191175e05f44328015173630e43f780d70832300c429815d1c9209ea0aec0151736299414d883903422db435782a51cba05720d0c289142e063c091875109823c240f54191802a0f749e5415981da00ac06b81630dee03a643a8a1681af00545cd8dd91709027600a802b013a2fd497e841d11bd0276015816301da007406b80e9021203f41ee80b3013a237446f86ef0de2115422d90db1646054c11f944d218610ac1598a63065d03f663088dd147a2e345c886ef093903a6076802b01d2005406b816308fe03f435788f281fb03f4478868d0e363cba074c01501da00ac9e580d782c600743b380e902561cfc0488687016619f42bf815901ae042404e40d7802a035c5cd41598dee03d436e818f10a103a63b3801d01d2042404e87f10851) (ReplayFast.packedGroup 6 0x80407d8050819b21043d6815314c610aa013c00716fe29646b1817914b20d7449c80cd116600661cb8239004e1edc06d852f0cc61c2400c40cd86c201460e88b66807b24e400e816300a200f437b873f00ee442c248403d82c6014400e803b007a24145ff8c0516aa084c700802b0d0e1f8c5348767000e31bc4298b87046608e405a8b1b01fa2ec41428b6f18ce0d842e080cc81fb1f8c63782390bf6214c6b180cd06ce0ddc0a686ed11c502d649c80b4819b326c75583ca80531a1c25a802880a3007401d803d120a2ffc015816300a22f4a05ac3af078247f204cc01502c61a6c3248611059600fc331862b10c6375c2c440518fc6340c2ac856317621a6c05a403d8076084c00e8e010ece00f43f188dd00c631bc8d988df060a197c0d580fd0fc60de439b88f0807b00ec00e8a59169a2fe4028801d17f22d3452c816301321a1c01d8e01127205d43718135110a319c19086bf0079026601d8213003a38043b380990fc623740318c6f2366237c182865f019a03f65aa8501180903363f18a39048e06842808bcc813300ec00e8a59169a2ffc5fc8bcb1cae01461098767211205d446f865f0bd6319a01ec213000e421c459908902ea31641b386eb013100ee00a802b007617bc028801502c6007401e8bfd0f2a1f8c3e885590199035e37b873f092201da066c68703b219f2061c0150f2a1f8c532825f0592283c17a88b323de0e5c11c8ed518dd00f600a801d17fa1f8c01e8d0e80a30054601801d181600ec2f78bfd0fc62d4c01581631a1e156401e807700a21a1c190802880a31f8c02840b58c92184401f8835064d01de343861280a30054332916904ce01dc02885fb0ffa20d43088bae80ef005439b88f9090e129c66d8b6c80a30054429879514ca097c16482d113b601445d7855d05ea22cc1cb8027016a089c41c81a702ad01462c5861109ee364a01ec0150ab200745fe87950fc6058c9e6869b0c921844365803e8077005400e8bfd0f2a1f8c6058b5300560a6c3b38163149200ec01e8015173620745a98a6500ee01445e880c30dee1cfc10a80d6818700545cd87950fc628e45248b5314ca292c164839711660d841b38b6d1a0615240808bae80a31f8c5248a5300a101de00a87950fc629941b28239004e11dc1bf8c6f0f6e069c13c40518fc61e541d58d02807b00543b3829b17fa1f8c3ca8c0b149200ec01e80150d0e019c5d78193002a20745fe87950fc628e4524807718de1edc89585f701860054532825f0592283c17a805080ef005440e8bfd0f2a1f8c53282390186096c164807713160e5c0358535236622cc78180cd0bda1eca061c01519ce07445b64077802a090411c8bfd0f2a299412f82c9141e0e5c42388b305620bd2033c93903ba4824308403d802a1d9c14d8bfd0fc61e546058a49007600545fe87e3007a1bdc02593cd1a1d01468f7884680971a6c9918f28807b0054130403b802a2ff46058a651806343c47888f30ab21c6c0ea838d138a00ec5e886ad0cf900ee51c82c90ade395c13983aa805700740b1802b009600f40288015120a2ce411f8bff0bde240c0038d971ae63f545c388d711b221040cd837f1afa22c41b0836506ce2dbc01d831300ee1c6c58d942918d60e52028c03d009600ac00e91f70ece058c031908900a22ffc59c8795047e3eac0338b9d08aa34d43e0837f041a1a1c34d88b106662f4c5d88c97057d019e5ff8b39047e3f548fb8fab000e2e1c844806309aa24e40cd8c5900ce055c5e989b10d0e056c81f8bb11e52163420f877480cf08fc3ca8fab0c9a030c4594051805600f4025801d211247dc031800702c6014403380fd033a2c8459182b708aa10d41bc419d8d0e4224003823f0f822dc415b819199160de207ec5230f2a28e452490890ece064411f80fd0d3e3b1c1bc804f171a07bc585404f8f2a013c117822c832342245948b2314a635a42b2826d223e182207ec007047e1f045b88b8d0342066a033cb951662019c6b44051a3ee018c49c819100a21e5451c8f290d0e42240e082090e9615943c68c590ded01460c884d523ee018c0038b3116fe08fca26805101f906468fb8063000e1d9c0ce8795147207145908b29034206440278b24838b47dc031819d0a461e5451c84d5000e207411f8d9703c22ddc0e28ba12256066c11f908918b2054c0ab89dd1362172c1a0903e838b08fc7ea85232112001c2c581c518b20de40bc873713a223d430a8d3f039a0e5c36741e1a3ee018c003876703421bdc0e281590f2a07260278b72838b064406841a18f2a1934459836704c9067626a800716622dfc11f944d00a2066e37b815990ea3ca2028c2fb077100f6025802b003a47dc0b191b1169a056401e80511689064e37b873f1ae2140a0aec9050b3a3fc40a941018d0e107c2828f0a80a300745a691b123ee05749f0403d967a2d544828a39226e2c746b98a31007a2cfc5298565032e11644e788e1090e1b8c376889d113e4264041403d967a28e458e8a310ece24e401e8c6b168201442b18b3b0ee60e542718afe807b2cf45188191192a1934459803d16761e1c713836d06d60e1201ec487127213541c9803d09be040457f419192721bdc43a910b0e823c2a0bec599192905665aa801d169a2c740259381167605640aecca702c5056620c802b003a2d3458e91f716aa)) (q (ReplayFast.packedGroup 6 0xe8c28f80cb0cad02363f187951472148c5a491a5011a2d146f9837900de3fec3b9914080bb005400c8b4916aa003c3f1801d0c6e018c008805d01f240943788b3d02ea23842209107027b227421c82e1095e2024088c5dd03ad03e600a8b4916aa1f8c3ca863701df469406ec2b306f102762f3889d1d4501765a487e30f2a46940468b451be644241bc400f802a004400c8637003a2ffc0b1801d00322d3401d8be5013a003c26b868923ee001c5bf805d11e2033c72e8b66819f0fc42568e690ae6197202ec01d00322d348448be50ef63adc159805c801f29643bd90891d6e05e44e8815713622674129800716fe199426a800f16623cec0678e5d16ce0fc42568fd90cba2c4c759851301f2195c0629041027a11040f68a6a819f0acc844877b1d6e01766768da2801f22b411f800f207e430c52b944d0566017446d8f70813b007400c8b4d007602745f240c38b56101c077862300aa044413f816a813b02748fb8a59000e1dec75b908916fe05e406188b31c021ea446e8e4f0dc6139a04eca5909aa001c3bd8eb721122dfc0bc809d16623cec06188b31c02227415988f10e361cac0eb8da30a9a39746188b66818729641b082f516ce144c1f884ad0cb902763bd90891d6e05e44e88157136226740a9823f001e513466582b306c222cc21580dd065d00ee95888f08023005426a80190c6e00740b18b5317fa302c3f187951472292401d809d0cca050445891ef01861064067814716da432412d825f012a3e6c4f189ad05ae066c40e889d002247b428c8657018a032c1c08db50882121c6c2843b017a0bac2eb880903ad004600a87e30f2a28e452488b12192097c507825b1f36270c8f78a65108e01ac2308381018a004428f8d02833700546018d0f0a3e35320a3c01501fa2ff2067c0150599030e00a8b8526d200545fe87e30f2a28e45248beb1d5e02544d6825b028222c48f7866505360e4c0a3881d01863e6c68182d90ab2147c6cc86571632031406780cb208204f4217844103da121c53540c38ca6030a0a3c01517fa28e4164856f04be278c6018f3b044a3b0a0a0c01517fa1e5478188b3170a0d845b680fd87e251648fd409d802a302c31b8beb007b32245e8403b802a302c00e8bfd0fc6006431b8a490f2a28e45f58b5314ca13540b18b3726be1e0431a87611c5217dc27988b106c20d941b38b6d0076050401e809b913a30c4027c6ff113d00f600a8a6509aa17dc279836711621c8466983990a2e026c3fb403b802a302c532863717a20af488483848057121c6da401982c6007400c87c30056219c493803b007a084c1d4801510ce1f0c079804f00a61e543f18c6f013a22cc3268b8d27de2f3204ec36106ee383c5ac404fa726001c46f891316e100f600c8163003a1f0c0158015124e03cc01e864d013900f6433879501da1f0a01dc01902c600743e1803b027200f41118867042600ac3ca87e301e61d9c003806318de47b402788b30c9a2f345d08b7701fa02d4585404f802a08e41208867042603cc1b0836706ee238c64986ed02a60b4c1588b730ce22d6a01ec867042600ac00a879501e6001c6cb8b21027219c45948587163d00ee00c8163003a1f0c01587950fc600ec00a8223175e219c6018a65124e03cc07688b10c9a195432987fd17a23334115826301f22e145b68db5028e0e8a01dc015003200743e1935f002a2cdc4338c0309aa00ac3ca87e31b2e214c41c80151806299407980ed11620dfc279844919060f2a015c01517fa219c109802b172a1c44615402b802a219c7008bfd01e6001c5bf81390ce22f2c2c38b66804f148c844804e8033005401d802b003a058c00c85ef004e1f8c031803d16aa2e7400382c31a6a2e1c37181590fc630ac4208795234a31640bc819b17a61a1c3e08239072e22cc1b08c7316dd066e3f187950c9a064e45982f50ad21f4201ec7e305361d9c01e86f7029a2cfc003850116e22e5c43a889d0dba1c6c3a088f5052e006a0a6c7e31492148c3ca91a501ae3fec24c89cf0fda13a206bc7e30f2a28e45248379012a11644db91a911c100f63f187951472292429191a50ece057459f850118b2066c5cb4027802a00642f7803b003a2ffc00e8b4d172a11540038d5b1ad22dfc5fc86e302b200745a68b95211231844208c5908aa483c21a849720d6368a00cc01d02c600f4013819300321bdc0258bb101ae461c5e9401983262d54013803d005600ec0b18a690f2a1f8c1ae8007170e02d40ce8bd30d0e019c5d88d63029a0e8400c414d96363aac1b081d116dd00663ca876702f2006484388b306ce0bd40a685310aba170c2924019927200620cec79506ba24e432688b306c21c0c5b74193804e1f8c01e802b00761d9c00e81630386018c0c986f701ae067400381590f2a07245bb419d83862d048c38b4483271f8c3ca8905234a28e40c98c590335064e08087e3120a1e5451c81c316822cf469380b5168a2bfc0c9819b991615920c9c6870dda23840d381a303b23fcc09e4101920a03ee02880cd889e3ec2028c905105e1f8c3ca8a390a4615941a686a0804f00f401d801d02c62d34003802703362dfa013c03b003a2ffc5a6803d0056058c01381c309ad009e0038b7f016a2c4c4828c592112296426a876703862ea472b8bcb0d0e009c06688dd0dd6094c0a989910856) (ReplayFast.packedGroup 6 0x13e431b8f3a803b038c44e84af0bbe0442004c015082221fc2944003802a000c5fa800910ce084c00e8b9325fa383a00ec0030012219c00e8e010436007c07990451791007e09c8009802a000c5a58bf517ee241400f802f002a2074001802b1792007c5c980090ece2fd45fb8b4b007b346463085f9000e24149078f8f14a61d4c168826d138a277c4f6898d108a01a46c883070de607fc531853a805700540018bf5003e2fdc4828b4b005e00540018bf5003e2e4c5fb816300121a1c9088c7316c9009e30892090095007e00a800317ea007c0138bc905222fda013c015003e000c5fa8bf7003a009c7008bf1042600aa01dc21318b205d474a88250dd605e42e386bf047900ae48288f111ba1aec4124027801200740018bef02c6009c8fb80672161009e00a801f001224e40018bf517ee241400e8bef169629540b1800718b22df4835815b174e009c39b8ca716ca061c8b782d1059226540fb865511662a3c62886eb1dba237406080c707061f3c8ef8714804f00542068bf4803f0054004893900062fd45fb8905003a2fbc5a581630dee005c013801f2161009e00a86f712722fd45fb8905000e2df400c92d1003f05a44784019913a038c105800c802f1bdc49c868700ee1cfc3c687890cb2442c10786411a2616146eb8662801300540018bf517ee24145a58be300122e4c4cf801500062fd400492fd17c62fdc5a5810d002a2e4c5f18bf517ee2414017801517ea001c68c8b7d0dc60d1404e8b64801300540018be317ea2fdc086801500062f8c5fa8bf7120a3cec00a800317ee2fd4482801d17de2f8c0b180090fc247dc858801f19d62d2c0038b7d16221fac3328a55002e006404d88ad115e1f345b29111084e0e8a00fc68906ba030a00cc01500062f8c5fa89051696058c0038b7d009e227404d91fd16ca061c459828b002a2fd44828eb719d645bc86482d104b631444bb89951f361bbc1228a23199603140708d67026200ac21c4009802a000c5fa8bf7120a3cec00a800317ee2fd4482801d17de33ac5a5800716fa058c3328a55002e013c44e809b23fa36145b28187001245bc864879f0f420b4417680bd02d623c200bc01517ea2fdc4828bf1042623c43968292801300540018bf5120a00745f78b4b16ca061c004845b11be0c1c52b4009802a2fd4459890519d645bc864825b1f360b444ca8593048a332c0628ea10cad000e00a801d0032000c07980090db22ff45f280118dce219c0ba400f86c21e540bc824f072e26b411c80be8013005400187c30012006400e800f0db60d8c303879501e622cc32681390c5d003e00a860701e604e433882b88013005400188670f2a1f8c3e180f300320074031800917d6300c07688531162003c5cd801108a607e4402837f09d608fc11c81050691004600a80f30fc61e5443380ed0c9a300c4298011170a014c5b6817b107205e473b839680231f8c2218d41100a08e400f83970bf620e40bc400f802a006400180f30f861f8c433801d00c600243ca80ed0c9a04e45e840098426393c2808be68007005400c8637003a000c0048be5169a2ffc5ca803b002a2ff422a80071c2231845bf86e30dce0d14109809d16cd002600a8003003218dc00e81630fc6018c0048c0b16aa2fb45ce80071d6e310470882c3170e1b8c373889d001a1b742eb85dd001e202400d82bb03d24f94198400f802a302c0038b8708aa3a8c1758b6f087e121c1e84009802a18dc3f1879500122d4c5a48b3f234a30e4a2083788013005431b800917d62e6c008800f007900463f18a490f2a28e461c826d135e0b444f682c900d201ac22981f9017608fc6cb8fd506fe211c17a851518f1003e3f18a490f2a28e461c82d112ee003c228824123de290c84a8367203a3642007c7e314921e5451c8c3905a2055c8d9936f002a2c643f18c7d002a2db47a38d028013002475b845d172223840a6823f041900263f18795234a0de400483f9172100263f1879501dd000e00a80190c6e00740b18011001e1f8c3ca8063234a0174003802717da2e1c75b8c4102a6005c5e9800315561ed446f82390915000e0a981790fc61e540c9864d045e134444e804f000630c40048b6e802f1f8c6208eb7000e2e1c3ca91a500c6005c037943d1672032c07e8b6e819709dc30c406f802a1e543f188b3234a3adc620806f13c6093c4e489ad02f227440a9800701962aac6028e9d0f6a393c28c853704721ff421140cb8f2a1f8c4598979170e207416d80dd167203e45b78141090e0e7c6da827501963a8416e414189aa322c255839f04ea0e5c07140f9a7e63aca00bc36116de12b43f180630f2a05e40ab82f50a2649ec59c801714661f8c64582d10ace340a06ec8b11bc603e43de402780321f8c00e80630f2a46940138eb701b9038e44e804f1cc1009e3f18795234a14045f3802701c627f40c840f9847e37547ea8a630a320b4a071c7e3000e2dec3ca91a506c22d8c071845d18b2238444e86e31d46179a071c7e30321009e3ca87e3178e009c11688b113f9017600a8011001e1f8c3ca80190c6e469400e806309aa2d545a48a39226e0174458808d0cca03e481286f1167a05d4470844101c6227492d8d8516764324168825b028226547cd829b04861edc28c8657017a0c540b5c5d7028f1c6c0eb4141967622c458e878704e2)))) (q (q (q (ReplayFast.packedGroup 6 0x282c05a80cf0216006201dc9390b62023c3f984ca805b003c001800908220e240b182f90f2a1f943f384cb0b6200b4481809d0c2200ec2b5836101ea282c01380992156012c41491d106221414257404b8c921a6c0748789026a1ae201dc009000610441e18163024e21fa00fcf01003d00b600184f9078600b401d85a10ce6483a01dc0030786104400782f9000e282c004816307121f9426587e70b621e5463d89390096160c01d80988097184441a83c312aa012a016c00902c6000c007838905f21f9426587e70b6210441e1816b1416049c336810d078619b42d084110b621a6c0b58a0b194e04ac05580fd1855005e4328186801f000c00785a109f20f0c00b800309f2003c04e83c30822001c02f802d0986282c00481631cae02da095c17f078503f632480b7106a3ca405284c10e2603f4331853f0a8e1784892818b01b102ae324881700aa02ac31d861f1bd502de37b809080bf000c1e1866d00bd024643a889d0952166a016c0030786104400785a1013a00240b18687005a107c6158f290d21017e34888de805b168427c83c3002f48442b5400f800610440078903002e017c04884c3005a02dc2b5410b898619343988d7b078d02de1b088650d6a4112016c00300be0024208802d0b6221941c480b7078503fe256821107820fcc20740918012000c20883890786058c0bc8a0b019e16c404880b7a826160a048c687012212bc05b887b00e603fa067c163012212bc3439259016a033c07f867f23a2349484c40cf90e201ca02fc00308220e241e1805f0b06033c00184f907120be400b80090822058c08584c30e6219340bc8a0b217e15ac69584cb024f1a6c17f410b800613e402f85830d220e2417c8795001e005c481800908220f0c63d816302f2282c014856b06c2042c37191d105ee17ec7cc882511c6170422e8153134a0ca41cf84a7107d042e0b180090d0e3204257800902c61a1c001835d0b060e241e180ff00e6042c323877c82171a1c05a80ff00e61e4c19d833f086e0d7427d80710466454207fcc810f1a1e2410782090c8e006c8fe85a8805300a4256809f0afa49ea074c0b50d0e505409a8073095e0cec21b8173087d017e001838905f213e4007801707860024208816300be16c407484c30c9a2a6c50590bf0ad612b407f80b7009503fe43e84c281d3240c34380e914163ca4104874b096202dc3c640e98d0e16c41c483c308960efc639856a80bf000c17c84f9001e005c481800907860d7407484c30e6205a407f8ecb041e119c288850d07e2017c45440e98012058c343816910d212bc7948269016e246200bc0170033000c00481630dee10440b580e91415005e00180190d2210441c482f902560064004801102c61bdc00b40998022058c37b810b2216184404c820f0e82151c04184af0621005e00182f909861ad4348800907121ecc3b5852f0132132a008c1630022005a00fc35d07e23d848718071076e14242b0812723d1003e00f8003001e13e400180191cae130a095cd970b6102de49c91d106b6119405b40ff8006130c32680090c2221da00cc0030786002420881630dee006443f400f801e007e001841118f600243b38389078614042c140119272058c34386f70e7e04ac30983010301003e00184f9003e058c004800308220044432838901fe0f0c16282f9194e15ac46e881d078631ec37586ed001d03fe86783c2803f21940b1800900060f0c1c480111082210c208801f01fe329c2b5841905f220741c483c318f63164007ce5d06c21e5400740ff8c4a0f0a00fc38905f21e541e188411086207463d86ed000e329c2b583611cba003e00788b2802324e434386f70e7e00743c686dd21de19fa004c003082200240088867017e03cc09c84c30c9a0bc2008c0031fda0f0c004801101e5002600f800301863fb400183c30b4210441c4800901fe061e3488c2a81ff10442d084f9078631ec0c3871b0e42227407f86dc830f30e467588f705a242243bd8eb702ad007e001801f01c7130c06184f919123fb2067d4130b6101b679d80e2803f000c1c48163003e033c03685b0819f000c0b18389003e033c17c8fed09f2030c20892590ad60f0c63d90890ef63adc0bdc35902a505e600180f582d61042067c0c309f23fb420887e50fce132c2d8868901ea1a440bc84cb078631ec844877b1d6e055c67588f111e61cb406782d1094a15aa07ac0f5082105ae00383c281eb0f0c0038a0b1e76007204fceb3096a506200fc0c300063fb41c48163003e0be40b586910b0605ec001838908220f0c0b18c9d1c9e1b8c8a88233047e16c440183dd013e0a1c14188090dba140c07a818f138d05ee061800302f31a541e1416b8006058c1c4801f10ca0be20b4c0030011056e43f83c2802b005436f4141802a1d92098c0150d8d014e00a8052821b00541544105802a1d1a07ec01510b103e600a8f9c81df00541fb40ed802a2aaa070c015036d037600a86e08197005431740c7802a1b42062c0152565030e00a86368183005482940bf802a181a05ec01526c9027600a85ee80ef0054601406f802a2db2035c015173501a600a8bc080cf0054605405d802a2eba027c01517a100be00a871880570054241401f802a18dc27c8fed0a52007c34885830aa61e5464e86e311e21c6c15a8502803f002400e80151fda) (ReplayFast.packedGroup 6 0x219c079800f17760e745de8c9b06c22d7203bc7dd1c0d00e606580dd00723684587402180021f0c433805302b60004436800101e6003c03e839d10ce014c3e180210cf201dc6b640218082219c029802101e501f609c8000805b15cc3004021800e32bc5bd8b8116ee1c743334001801e2f0c00780010042019407e86d4802f1b545e140158396395c6168b768003000c00b8001002a230c50b808900fa00b420b8073012b031c5e1407d8006005c00080151186285c044874b206e00b402c807d082609340518865012a15fc53881e2812b027408f818b01b2036c07b81b501de25f40f5407d89820ef2016c003002e000400a88c3013a285c04487f90e9640dc5e18b75005a32ec20b809500fa20d489a8068812b15b409183b480fb00b420b82670ec62d74091828f07664cc407b807f00fa153c12e87c8805b2f0c04e856d21fa23ca00ac003118601940018017004200044618bc30006230c5a18003142e1d2c10480a3118624e43fc886f005a12bc41e8015197621942f28095082a04cc220846723fa191c30180bb19f60d0a05dcd8100d102560918e2d10b90226051886f03b5000605c80010042000c4618bc3118603940344073824606e2000c0bb012a000c0b9813b00e6022401080170006021407a809d0ece05a462c906b11860004593812b17162e7c08284550ea6292c27186eb23ca0b442ae83e68277000c09d817391862eea09dc073011202740258021002e000c042876700061e9c0b9800f20d600045848b8b173e04140f7845518561d4c3f486eb04da05744e689e50f7e0c1c31c838702763aea0b9c003097e230c0c440738006230c5a180170006022404e8021118601a432488c30d1e2e2c5228c591a3230ac3a9859d0dc61bac3058153177a364443581ed00e61e2a0b4c12f118602743b3812b97162914593845511c21bac3a98a4b04760572063c09d0f39022604480bb9fce000a044c0950042031c044800f02a10226063804b0042005c05d84b10e9604ac00a8069000620f4104893909aa10643d3890518b200045dd8137103a02241348d7681132e7c5938b090fd2238446e845b0112169a00ac74b041224e4349811925ba1e340f5864703660052095c74b041224e434382350f1a45ac52340bb8096003c5dd8f290175031e00188c300d2000c0258021018e005c043800301cb241446186d4818f230c5dd8f29118602ee26a8419000a04da043c209127219243a5868f0f2100f65bf8b771a4e2dca010c003007a1fe400b804b0042027405d8a170e8a063c063887503ae1b8c37b86fd201201a44708cfb0f92110404340c7831e1d1405280030c9221d437c86fd112633ec0eb80c700ae219407285e2818f1fe412b88651a3a1f2205dc0210ff2230c50b8745031e02ec43a81d70dfa402467d87c9018e021e43280868177081c0c78745014a192435485410f161be443285e303ad008650b84b1004102568138002810b230c034403d801e01940078bc3001e2d0c0078017010a027401e812b177601a43b38a4517162ecc5de8455185634d474a8f8f0ea6294c2fc8095066626dc0d481a5070202ec1b283670fd60b02095c00f1776003c0348017007a0214025800f0006199404e876717164b7c22a812b173e1fa447880930ea610d4237412b8e7e1a3c479849516ba408420f86130302080c10c85731126048412893e6807b005c001804b010a04ac0078069103a1e9c3b38b8b007a2eca054c649015104ae0d8889d0e7e1b740eb88930bae0b9479492a30cb502160078bbb001e012c20c84d50006005c0958085026f01a459385db177904ae4248f2910ea1be418d8892810b06b4407808523fa1bf467d8784821b24e41ae86b680ef4f0403b410b8e7e12a42818d110bae1a140919437024103f64828068805b003c01640f58fd61fa4592408586ba06b449c91fd104233ec1078873010903a61e186e70c49005e00b80b9801e019200bc0e9001e2f0c00780690172003c00b8b4310ca2ef452284091715005e00b80e9801e2eda067c18f0a86008c3694017802e003c0344017801e005c2db8bc2802f02e400b800f019e2f0c2bc8bb2819f21bc8af80a30ea2033a00bc0c3002e1f6c06840178172030c0078bc3000621940028016819f21bc257801b031e075c36e81bf0bfe00ba00bc18d037a005c7f18b3c802f001c5ab8017170102e60078065001e2f0c05c80c3001e000c3d380f5176d02e60078bc3018603a43ed800f09aa2d0c0348a45176e2eec5ba8b270fd63adc2ed8ceb177a033c5ae936122de339c33d80b904da054c23e898d0dde0aac46e8d67026e07f2067cf3b019d03a60078065001e2f0c0078bb70006003c07480c30f4e03d65a18069148a2e2c08287791d6e33ac22a84090ea630e4377826d0b4e25d43df830703f62b2a074c00f000a012a067c4ad113a10fc41880c9828e23c205bc71b00bd02d604f809924f647f42ec857d0a8a14b204cc4ad1fb20c2a02fc89d03ae1774310404b801e00ee5a1802d81a2001c03440179d6e005a00cc0c91c9d005e74a825902f5003e4618002801323cc47884d91d85000e001800f001205e418f8a0a801f003c00184f900120e240b1802d002e240c00c809c802f00b4007800309f20f0c208803b002e168201dc00900060e240b18939003300ec92c856b02f2)) (q (ReplayFast.packedGroup 6 0x25c60c807c80f3168c479404b805201a40148bb900522f0c0148bbb00f2027402580290fc6018c06881010c961e543f18a39234a148c5c58b09088a123c0a68435058d01e60148bb900522eec014933700f1021e043833c80f300a403c8bc28117000449c83e90ac201f6794821280f31f8c031804b0ece148c068810100e601b6000821307d224e4036809703b901ce3f18795234a237432f88de80db000449c83e90426025c085404b805201a4025804f805204b2025c029178600a45dc802916ea018c5dd80c3105e01260428bb6807f20bc0428b2d27022d8a01dc19f1c6500d600f80c317ee2f8c015c6e7102900a64638000804b20bc042401f86ea000200ec4651d51004639f835e8017393c5db400790ea12a400d40038e76128c47a40018002002c00187cb000e04c400884110b4217a41e9886d142e16c42f883c709f23dcc2608ff71415004600080070016045c0014007800e0004001800b24b201e420883d703320f1a003c0010006002c92c81990491000e000800b0006219c3e18053000e04c41ea887e800f001c00180010082002a003c0010016000c43380530f86001c012887f0261001e000800b000624a41dd84248007000400583bb000e0044208801d078e0f5c1e985b10b420d7449c8003021a06b4407888d127233ec070820f1ec20bf42884003800e004400e8003098613e41c4802902c6104400083c707a6168449c83d70b62130c63d83c300160eec01386110d36049c2c186e506c6112c00f81350dc61bdc2d7864d0e62121c174401f80020eec49c800b06ba158400f401d80221f640088411000200742f485b10006130c003800b02c60e2401a802987f6132a00ec01d00221f6200ec0071272004420883c30002002c0b180ff10fd0046003800100160eec0088b551f12241400e8249027e0d7449c803b035a203c01488f3090e143c28480e1041e00ac308893680770004003801d027e24e40018011168a2d540b191b10eb200ec38d87310dee442c218403b881a3e2200ec01116aa3e244828003168a2d340038767000204bc00e80491dea0f7c1b78b410ac61fa43b98f930e721d4c0c240358d3e02a440b863b0e1a02aa00ec011204e001c49c800300222d145aa8163003a1c6c39886f70cb100760088163169a00040038003168a002c7c98b4112720512008c00700020f6c1ec83d500222c4c58d800107b20f54008893906ba002c1dd801d035a0504014c4ad0749007600083db07b20f540088ad7120a002c58887e307b628a456b83bb12720f641ae85610ece140403e401192720d74000800b1c0e0ebc1088f6105fa203c0b1869f1111001e00180e30006001c5a680c316aa40a47c48a310119001e00083d9004a001c46180050075001e00083d907b6000c01280c30016058c00380f116162c3c58d8ad716262c4439387950fc623d41798487028201b410940078186135c0088bf700ce2ffc5f68bb117a61e5400389f705e62e1c04d80ec8023030c26b801d00224b441098e0105e50076062804f0cf23e4c02e4011800e00445bf8bcb1cae026a008c00901363cec2ea8ba480132ddc9d58f9316e5000e000800b0006002420880350fb2104400083bb0016087c1e383d70b620f0c0b18029000e1b92004c0030002002c1dd80091272087c124835d003a2d547c48b4d0022203c08681ad007e0164728815522fe020c41a820f011500465aa8f89120a28c400083bb0016087c124816300222d2c01480fb0dc9007600083bb00060024005821f003a230c330403f8c921a3c3088089050a1f1401f401d8002000c004800b0776087c124816300520502004c6310015000e00480030fb100260018fed0822030c000800b0776058c1c48009078e0f5c1e985b10b42012c04c801d099603a48fd807309763ca42c1401d902e02243448521191e19f431f801c813349ec0b582de8097104400083c707a616841eb85b10786002c0038a0b095a027c04c927b0bbe17648fe86ff0a0500b604486890cfa12d4404400987763cc46cc86290012466438b40099e6236643148809001217a415185b08013046c0618fd9039e282a001c0c3000600241c58b548013000c000804b01860f6c58d8f3b161d000e00083bb001600240258249004a0d7405c880f1186000c02c84331ca2202433e867f02464c3a001c0010016009412480b507760d7405c80890006048c090802d0bb212d400d40b985022042001c00310121a1205ac4ad016902262b985771ec249ea025c001004a030c00583bb02363f64001804b16aa2d2479d80888097000400580251fb2046c001804b077602245db80690186001c79d8b868113046c404868502963c8a004c001004a13540618009011228c45aa8f8916921f5c40a40898002058c025802500160eec1ed8b1116261f8c0a0807323f6099c761807d9e522c5200ec1230e2d00260b18001004a1354061800b072601f45188b5516963e248d8875916922d348d28ceb010a2cf4004801d169d02168128eaf06f101f60b1804b0002009406183db16222b5c58987950fc60bcc0a0801d0425012e000802500160eec1024003804a030c0058d43039e0f6459e400181720004001831f009500864898b8a801f1b9c5db40038006021401080010f8603cc0078b8b03062eda010c00110da01f401080010f86) (ReplayFast.packedGroup 6 0x22c49c88df0882216c2464009805a0064012803b0002030c00188d31dc200c404b80610b6a002403183cd007e2d92012c001003200b4061829b118a009401884d700122ec40318bff170e2fb45b78bd317ee158c81283690f2a1f5445991a51ac609d43bb4009800200c40048700804b000c0558b03079e2d5a004c001003e030c0308ceb09aa000c097803109ae018c004902523423abc1368323137a0cd41f2832f06d2127c80040198002009401680c3118a00bc5ff8a6917da2f4c5fb879505aa0062017c001005a009446280c31e762f945f18b7b14a22f1c3ca87e30c9a1cc445988f50d160dc425184a1043900960428001118a00bc061800323ee018c04080cd00522dd405783e316620094597408180522edc0148b75011e385c794402f805e00a45db402f810a0004462802d0186000c1dd80d100522dd40478081013600ba040c54d0102213405682ee8137175c2ee8001096a02b43ff872e811f030c675808e805f291426a809b003e1b8c01781b3028e0c5204dc0010136459400640d1803e0a6c1c984d5000604bc1f289bd00522dd47578ced234209b2038cb2d079a2d8a016c001005a034400188c500e202ae0618a7b01562d8c1e78b0e8157409475780af079e2d9c51a80ab16c902be7579025162628a458880ab99d61212038c029176e00a45e18001118a00b401884d70186018c01480d11de200d6395924f093623ca016c00101a21354001802d00e223140008035005227c42438bc319a62eda01ad1f70186018c01a80cd015600ac1f18b3880e3000401680d1000601c406688c5015d034e2ef8e52815f000401480af0c1e21a404740cd965a0f8c58740af9ec2022419f943080e300040e9811b1e722024749402d8002034406184d5118a00b426b806300e200d406680af00560212057cbe500a22fb2038c0010006034401684b501120d741dd8809005202bc219867d0cfe15f432e8121075a092c03840af896a2024044811b1d2500b600084b501122314061802d0052003c434817481130004a0c872e805b000404488c5096a00b440486850246006c30788690cca030c0478be517c62fb44789137038e31a2047c213018640940ba88df17861bbc2268a45011d02ae51480c316262c6c587902500a1000e0018078811f0d34479400380022314001401581de0052001c0d3011e000c04e80292619000e014933700522f0c00186d501d901ce000893907fe004c108835506b621cc285801b03ca1d140b2864501d643fa00ac00107d20fbc32287450e820492001c08f09aa005407280b30156084c57d8003005202bc03980ed0dce038458440ed80060054047802901ca135405980ab01da02ba077c0010e7e24e41f788810f1d01ce05780b318d6084c076800b208e01cc5e140ed8426237c57d8bc317722ef43cb8357236633b425e88f281cb000c4018029002a440407280e982e22ee2072c003053600a426a808f042600543e580ab11be113c226801f0426237c57d8bbd16ba2f0c5dc8b9f1cce14d41d340ab84262bec0ba88df03562e045be8797236602aa071c905002d038600f80150dda1bac5cf8bc316ea2ee4593882f0065029e00083e9014e21e42aa40a780020fa443c8f610e5e50c49ee83530d4a0a3c00d804503ce14ca00ac00310da0052051c0a701461ae200ac001118a023c1098015013a00a481840df80022004354840300aa1f1c9438575142e039c0b3408f90ca000a025c00105120fac3744015800621b404c8001118a0004001804b011e00c401488650e4605d43718a1701ba00545e140dd927208243a286b281b7000444082e2811f012c49c8003011e00ec99b800112720fa4432821311be110450b84b70239012e02580d390da000a025c0010052012c0018865118a4e2a025c0c30052000c06980c31786012c5ba40d38076032e00088650332031c2c7880102ea084c371800b2202015c157872f0d4a0aec36e40c7800220041f485bb0af649bc063404390ca010a063c00110de203205dc6e302e902e6493814f03bd000e03c803b0005008610980290041000e014800310ce02e4109802181a2008481640b98006219c01480b90082380407980c7073a22cc05d8b74818f04e400140bb86d22d7205cc0290006219c05ac21301e6002c4888bb68157007c5be80a9a34a117a04fc0a50e82366c089407f800224e41f4807f041e1bf474488731ec1025e07a8ba90fea2cc2039c905009730b45ae402b803e00aa001c00300772314000400380f2021401d809d00064dac47940038076027400193b511e5000e01d809d00961e543f18063234a00a45ba807300060de45c5848f139d01ce6ec8b8c807701e404c8001285602140148bbb005201cc02587950fc6018c8d28a3916ea025c0018565089e238401d8b5c809301245ba4097985a2d7a030d2b100c101ce0398029177101ce0398029177501ce039808580522f0a039c7e300c60344025802900021f8c3ca91a5010a2edc291810100e6084c1f4808b12720fbc1ae835b012e04043f185230f2a46940428073106e20d451c913717662c9c001856505a2065c22789a7010623842a6819f0c1a14bc80f80df2731026e2438f6111ea1c6c0b0404b805201a4025809980524cda03cc02900d1012e0148bc3009600a403c408d800224e410983fd01a6))) (q (q (ReplayFast.packedGroup 6 0x110488e869d1b5e1b8c44f4015813a2e2c5228bc317722edc5d98bbb0e4e053447a852309b6126424b810e802700044628001118e01a400080030042065446383ff08c6007463580b3002a084449c80131d3e142c24384b102be01440468bc2802b135400184190046005452280c3004f00ac5e14023803e030c10981751b5e2bec5dc8b9f03562ef43cb91a51ac6117a00ec001000600840ca83ff118e118c26a8031095a06642a591f70186008c00e8e71140e37f40a44023803e018c0018419042605d470088df177246cc0d580a88043000400188c70009005600080030186118c44e8c2f1786121c05b88f480170004231813c801302fc0054003800223140018015001200a401140098006009c00a80490012219c01040278002009c05c8008804f01e4000800910ce231c01640158006009c0148009005e010400a402f8052009c0018015001212e400183bb12520fd2013c003006a009c0174035800200a4004886700ee2314034802d816a0022013c001001211d403a800880332c9c1f18b08802b4f1c593400980060054004803d18e2027447940098002006400a800300123b840188027118e084449c8c6b11a600b448283bb01c60182013c009002a000c2da8019005201c4469802d120a2d741e692288013006400a800900060eec01a803f14f6009c482803b0212396c06d403f800224e41ae8803008e231c703812908e6191c97f8a1703d2191201ac003002a00bc00a8019001200ec01a80c306ba00a44328bc3142e23cc24390a31b7d00d60618067018200fa00cc001002a000c1dd80191dc2234c0188c6b005a00d4482893904221a4c0444035800223140018015003201c4061802d11a616d40148ef1148a00d2016d00f079a01ba00cc003002a0064017402780de0f3c56b40198012005400183bb005a030c0148bc31826000c1dd8027003201a2013c0a10001006601d810910de457c00c857f13b1006600080e701b2002c3aa40158002000c00a83bb001227fc4638022802b00044628029178600a400480030776016402e9259004e0a6402b8019120a01140718015014e02ea022c001142e029425b872f1d12011429e8575147d009e014800900060eec02c805d004e038c034405d90de13ba02cc0850002231401480690052002402e92590186000c03580cd00b22dd42db8a45204a1dec417815711e60004243834f19a2183c7b886a5057616fa035c00900060eec4378554805700ac5db405d80522f0c004800307760174061806b0032002402e80030052030c1dd806b019a01b421985b700e6121c9238e6911e901ce000835328623344069828f024101b6063800880d700047918e171576046c24388f50e3648ba02ec80324de0d743554019a01e0f8c56b400980120064001802900ba0f245ae405d80522e2a024c06b079201ba01ec6811739006600480190052000c011cb8b07be2c9a00cc009005200640018b0907c22e2a00cc001004600a414d8019001204bc319803b09ae2eec04e8bc317162ee43a9879514722e7c5d9876714a607d2011c009003200a4001829b17160f841d840198006002400c84c5013a008c0148003035e2e2a011c00100060df43ab81d313e2008c74c8e1b20a90066004809d0032019c05e803d007f031447a403d80020064001800900d60f8456b86791982074c55d89f100ba099c26787e914e2156468088fa803300040148019118a04b200cc001001202745dd8bc3042e15c452288430091002603c8003003200240368905007a00ec8fb802900c62c241f18b31165e03ec5904009800200f401f88c700122f0c5dd8bb3173e1cc47c94009800200244638bc3042224e46d38c6c807b000400c803f001224e400183bb007a3b8446980310422241463580618102014600088c706aa0d6c012889300e6444c322403d800600641dd8009004e01b401f803b0052014401e8059965e0f8c58840518002009c03f893906aa0d6c012889301061acc06e84ff0036173c089809f01aa281a01ed1f7120a00a43b3808b11ba014446f402780020fbc49c82111fd600943c786f9112611cc1ad8012804b1d042444019800200fc0048003118a006402c807b14f601f499487e3007a18440138835004900f63f18905007a018c07d402786ba24e432488170d36009c03092ff026a1e24051888480f7000402c8019118a00fc00488c71c0e121c0468bff170e2dbc5e9807b17ed0236482830c80fb2c4c1e78b6680c3000423986d700fa0b8a02cc0010012231403080590006006453d89051272237c22082e3091a01f6104932080b320d43088059011a1d1403e40618002006401f800900060eec01888c71c0e04a423986f90c8e19143a29320807f0004004893900060eec01f80611dc2234c018869304222414635808982da04640af8355010325f42874061807e002400180290c2e01b4030803b23ee009407c808b06aa21a4044406d96720f8c58d4061800200ec036873f00fe0fbc49c80030776241446e88df0dc611043c7806106aa0d6c27a8089010650c42e7809f052901868bc850880a3018c2d98356807f002400183bb003200b4017c02916ba0f3c584402d9c0e00b40f48c7709a500b60008581025100660148bc300320022012c90500c623743768b75177201445dd40198002241401488c506ba) (ReplayFast.packedGroup 5 0x202accc70001014600f84dc809341240004041803e117a01fcc2f000100f61c88000806f11ac000402d88c6000200ec255000100561fe8000800f00ec0034013a3ee084c70088dd0dd61bb44598b2717722d745dd8bbd26c245446f8836d1a0214541c74007800e000c18f8001100e00040038867002603cc463800984260022003c03b00f200a45e18029002602740038014802f2eec525802c802b004c0dd4007802a001c0008013013a00a41f684e1002d006e5c586eb148a2c9c5dc8bbb1ae64d5c0ae4007800600a400a80070026027400e8bc3000600dc470817508822274751801a806f47dc3b380030dc60244109804511bd00d659387f11771007600e8000805700c45ae4015810a004c003809d002a00ac0148013073500b622c8378805700040018029003a004c01640158026001c04e8029002a00bc08488df00562ee45ae8bbd00621fc45934031803e1e5c46e81ab0006106486d91b3234a38ec22f402f813a00b68fb800c802b0004001801523ee007650b84c1053d00560018029002600c46d78441002a285c27e80ce802b00a4009800d80c62e2c5938bb9176e2eec61c93571ae631040168378800f01e400080070026027400a88c7005e2f0c00088c701d20004463829b006a00740008803118e004c5c58b5d092a0a9464a871b001a2eca01ac001118e02c401f8150805f000400a88c7000e004c04e8035005e2f0a01ac00101be231c096402f8002231c06f863305360076009806317162ee45ae8bbb149600dc1e480d6802b00046e38015005203a400a80350052004c14d809d007a2194017400780f2004c04e801d0082000446380e90002000c0038213118e011e3b388df02ea011657d8bb90d7a0d5a006c6930229001e00089d3113a224c00680070a9a19d2020c001003a231c2018055102e037c35486490f8e3db42de8527112612040208ec90a05010639f8502807f00042018f7a803b0a6c0098015006a00a45e1809d003a03a401ec01f0426000c20c88df004605d422c845717722d745de83c9092a041c3cb91512366137200ec09d0006227400e9179087100d600080150806004c04e8029178600047bd802e8063000c44e8ea3003a006a017c4d700c62e2c5dc8b9f176e16cc5dd80370ef6024c61c8a490aca00b62168372802b00044638015178500ae001889d013a00ac21e82e10872250c41881d6802b0054009809d0002004c463829b171629145dc8bb716ba0f240a68bbb02ee28645d940158002004c463858b05363304025801480570004001911d000622742a680c88037000c44e8439090e130447a801b0e36044200ec0010006)) (q (ReplayFast.packedGroup 4 0x8ac1ce40098012084c000800d0052002c26a8913002a2372005c02900120004005400d8052004404e8019001a2f0a00cc009042600a4008809d008d005e3b38044801b000400640118002002401484d50017000c20c8bc3026e2eea004c81d0002001c014800900160e745e1890500222c245dc8bbb164e2ecc26a8523002a05ba008c007000610645848bc3177216cc5dd8bb319462924081817c8017000c44e800b02b20064449400b8016000c44e800700520024000802d10d6017c92d803f0e36009424380c311ea2d7459c8bff16362f4c138805a801300a40008009013a018c008801511ba23841848b8b1786005c5dc401580362f0a008c003113a00540088019806e27ba00ac009001700a45e18029000200ba004c029266e018c0018001005213540058015001221ac46e88e10612021c0008029000e2c24794801917862ee45dd8b27173e0704835804d080a159200aca45004d0026001800b09aa001c371800f0dce1bac3768a45161200645e18bb917762c9c49c81dd173e35cc00f4001805200cc0008003002a03cc18f8008802b219c01940018006001c016801500aa12cc06a8001009200f400e88671c4500ce01080290536001c0318b09013a2e2c5e18bb900662eea002c005000500ce1f0814c803f007c0194001a1b2) (q (ReplayFast.packedGroup 3 0x340058213000200a446f817503562bec0018419177a2f0c5dc80090f2e399c584803103e646cc020815702a625fc4ee800f17663e3c1bd400f96ba19940218b9f176e013461c8142801b002c109802911be05d414d80098356084c5de8bb922a21e5c18291b304420142002c00308321354014800b042605d446f8afb0356001400686eb17722ef40048b26801b00a4005821311be05d400b80290016000410988df09aa000c20c8023177a2f0c5dc80cb0055002e4328000801307cc020400180060024000886700a6240c079822b063e244400380388003002407980010006219c109805311ba00a40078013124e) (ReplayFast.packedGroup 2 0x802900c9000601d8003000200a401a40038076000c4368029000203a401080030052012c04a40038076013c000c03b00f2000c436800080070264002800b042600a446f8afb02ea06ac00186eb1716115c5e1842102a5000e00582130052237c0ba8017000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h44 h58 h59 h61 h119 h120 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u55 := (R u119 Z2806 119)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2679 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z763,Z3755,Z763,Z763⟩,⟨Z1414,Z4159,Z1414,Z1414⟩,(R u70 Z1941 70)⟩,⟨⟨(R u70 Z279 70),(R u119 Z2849 119),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z926,Z3949,Z926,Z926⟩,Z1530,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z481,(R (R Z3260 u123 123) u125 125),Z481,Z481⟩,⟨(R u6 Z1071 6),Z4017,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1628,Z2361⟩,⟨⟨Z609,Z3425,Z609,Z609⟩,⟨(R (R Z1292 u58 58) u154 154),Z4085,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1789,Z2473⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z798 1),Z3899,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1439,(R u119 (R u71 Z1994 71) 119)⟩,⟨⟨(R u71 Z310 71),(R u120 Z2899 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z954,Z3965,Z954,Z954⟩,Z1549,Z2263⟩,⟨⟨Z516,(R u120 Z3295 120),Z516,Z516⟩,⟨Z1110,Z4034,Z1110,Z1110⟩,(R u1 Z1658 1),Z2385⟩,⟨⟨(R u6 Z644 6),Z3503,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4103,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1827,(R u57 Z2503 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2770,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z863,Z3915,Z863,Z863⟩,Z1481,(R u120 Z2045 120)⟩,⟨⟨(R u1 Z373 1),(R u122 (R u121 Z2979 121) 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z998,Z3983,Z998,Z998⟩,Z1572,Z2283⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3319,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u119 (R u71 Z1156 71) 119),Z4051,(R u119 (R u71 Z1156 71) 119),(R u119 (R u71 Z1156 71) 119)⟩,Z1722,Z2410⟩,⟨⟨Z686,Z3585,Z686,Z686⟩,⟨Z1378,(R Z4121 u42 42),Z1378,Z1378⟩,Z1860,(R u122 Z2582 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2794 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z895,Z3933,Z895,Z895⟩,Z1505,(R u122 Z2162 122)⟩,⟨⟨(R Z443 u42 42),(R (R (R Z3181 u58 58) u61 61) u190 190),(R Z443 u42 42),(R Z443 u42 42)⟩,⟨Z1035,Z3999,Z1035,Z1035⟩,Z1607,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z571,Z3375,Z571,Z571⟩,⟨(R u57 Z1220 57),Z4068,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1752,Z2432⟩,⟨⟨(R u71 Z726 71),Z3668,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1394,Z4139,Z1394,Z1394⟩,(R Z1900 u69 69),Z2647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2683,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z775,Z3810,Z775,Z775⟩,⟨Z1419,Z4166,Z1419,Z1419⟩,(R u70 Z1950 70)⟩,⟨⟨(R u7 Z287 7),(R u120 (R u119 Z2887 119) 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z933,Z3953,Z933,Z933⟩,Z1535,Z2251⟩,⟨⟨Z493,Z3268,Z493,Z493⟩,⟨(R u6 Z1077 6),(R Z4021 u42 42),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1635,Z2366⟩,⟨⟨Z616,Z3445,Z616,Z616⟩,⟨(R u122 Z1308 122),Z4090,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1798,Z2482⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z2724 u55 55) u61 61) u181 181),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z814 u145 145),Z3903,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z2002 71)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 Z2904 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z975 u148 148),Z3969,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1555,Z2267⟩,⟨⟨Z524,(R u120 Z3299 120),Z524,Z524⟩,⟨(R u7 Z1122 7),Z4038,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1673 65),Z2389⟩,⟨⟨(R u6 Z651 6),Z3521,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1354,Z4107,Z1354,Z1354⟩,Z1837,Z2542⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2780 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z872,Z3919,Z872,Z872⟩,Z1487,(R u120 Z2054 120)⟩,⟨⟨(R u1 Z382 1),(R u122 Z2998 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1002,Z3987,Z1002,Z1002⟩,Z1578,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z556,Z3323,Z556,Z556⟩,⟨(R Z1186 u56 56),Z4055,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1731,Z2414⟩,⟨⟨(R u7 Z695 7),Z3611,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1382,Z4125,Z1382,Z1382⟩,(R Z1874 u5 5),(R Z2590 u113 113)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 (R u119 Z2835 119) 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z900,Z3937,Z900,Z900⟩,Z1511,Z2183⟩,⟨⟨Z451,(R u122 Z3203 122),Z451,Z451⟩,⟨Z1043,Z4003,Z1043,Z1043⟩,(R Z1612 u160 160),Z2333⟩,⟨⟨Z576,Z3382,Z576,Z576⟩,⟨(R u57 Z1229 57),Z4072,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1760,Z2439⟩,⟨⟨(R u71 Z732 71),Z3694,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1402,Z4144,Z1402,Z1402⟩,(R u6 Z1912 6),Z2655⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z784,Z3823,Z784,Z784⟩,Z1423,(R u7 Z1965 7)⟩,⟨⟨(R u7 Z296 7),(R u120 (R u119 Z2891 119) 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z942,(R Z3957 u42 42),Z942,Z942⟩,Z1539,Z2255⟩,⟨⟨Z501,Z3276,Z501,Z501⟩,⟨(R u70 Z1093 70),Z4025,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1639,Z2371⟩,⟨⟨Z625,Z3472,Z625,Z625⟩,⟨(R Z1316 u89 89),Z4094,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1811,Z2486⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u119 Z2742 119),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z840 u89 89) u113 113),Z3907,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1457,Z2013⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2928 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z979,Z3975,Z979,Z979⟩,Z1563,Z2272⟩,⟨⟨Z528,Z3306,Z528,Z528⟩,⟨(R u71 Z1142 71),Z4042,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1696,Z2394⟩,⟨⟨(R u70 Z667 70),Z3546,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4112,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1844,Z2560⟩⟩,⟨⟨⟨Z163,Z2785,Z163,Z163⟩,⟨Z878,Z3923,Z878,Z878⟩,Z1492,(R u57 Z2080 57)⟩,⟨⟨(R Z391 u137 137),(R u122 Z3094 122),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1013,Z3991,Z1013,Z1013⟩,Z1585,Z2304⟩,⟨⟨Z560,Z3328,Z560,Z560⟩,⟨Z1194,Z4060,Z1194,Z1194⟩,Z1742,Z2419⟩,⟨⟨(R u7 Z703 7),Z3635,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1386,Z4130,Z1386,Z1386⟩,Z1881,(R (R (R Z2615 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 (R u119 Z2839 119) 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z907,Z3941,Z907,Z907⟩,Z1517,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨Z468,(R (R (R (R Z3232 u55 55) u59 59) u61 61) u191 191),Z468,Z468⟩,⟨(R Z1053 u69 69),Z4009,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1619,Z2345⟩,⟨⟨Z580,Z3388,Z580,Z580⟩,⟨(R u57 Z1235 57),Z4077,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1773,(R (R Z2460 u44 44) u176 176)⟩,⟨⟨Z746,Z3703,Z746,Z746⟩,⟨Z1406,Z4148,Z1406,Z1406⟩,(R u6 Z1920 6),Z2662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2693,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z790,Z3895,Z790,Z790⟩,Z1428,(R (R Z1979 u55 55) u167 167)⟩,⟨⟨(R u71 Z302 71),(R u120 (R u119 Z2895 119) 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z950,Z3961,Z950,Z950⟩,Z1544,Z2259⟩,⟨⟨Z507,Z3291,Z507,Z507⟩,⟨(R u70 Z1100 70),Z4030,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1649 1),Z2381⟩,⟨⟨(R u6 Z635 6),Z3495,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1334,Z4099,Z1334,Z1334⟩,(R (R Z1823 u44 44) u164 164),(R u57 Z2496 57)⟩⟩,⟨⟨⟨Z88,Z2759,Z88,Z88⟩,⟨Z854,Z3911,Z854,Z854⟩,(R (R Z1477 u89 89) u125 125),(R Z2035 u56 56)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u122 (R u121 Z2975 121) 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z988,Z3979,Z988,Z988⟩,Z1567,Z2276⟩,⟨⟨Z533,(R u120 Z3310 120),Z533,Z533⟩,⟨(R u71 Z1150 71),Z4047,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1718 u42 42),Z2399⟩,⟨⟨(R u70 Z674 70),Z3555,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4116 u42 42),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1849,(R (R Z2566 u58 58) u178 178)⟩⟩,⟨⟨⟨Z189,(R u120 Z2790 120),Z189,Z189⟩,⟨Z886,Z3927,Z886,Z886⟩,Z1497,(R u122 Z2155 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3173,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1027 u5 5),Z3995,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1590,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z567,Z3355,Z567,Z567⟩,⟨(R u120 Z1202 120),Z4064,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1746,Z2424⟩,⟨⟨(R u71 Z717 71),Z3645,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1390,Z4134,Z1390,Z1390⟩,Z1889,(R (R (R Z2620 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u119 Z2844 119),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z919,Z3945,Z919,Z919⟩,Z1522,Z2203⟩,⟨⟨Z474,(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191),Z474,Z474⟩,⟨(R u6 Z1063 6),Z4013,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1624,Z2357⟩,⟨⟨Z599,Z3415,Z599,Z599⟩,⟨Z1280,Z4081,Z1280,Z1280⟩,Z1778,Z2467⟩,⟨⟨Z755,Z3745,Z755,Z755⟩,⟨Z1410,Z4153,Z1410,Z1410⟩,(R u6 Z1925 6),(R u120 Z2674 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2680 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z768,Z3756,Z768,Z768⟩,⟨Z1415,Z4160,Z1415,Z1415⟩,(R u70 Z1944 70)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u119 Z2850 119),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z928,Z3950,Z928,Z928⟩,Z1532,(R Z2221 u123 123)⟩,⟨⟨Z484,Z3264,Z484,Z484⟩,⟨(R u6 Z1073 6),Z4018,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1629,Z2362⟩,⟨⟨Z610,Z3427,Z610,Z610⟩,⟨(R (R Z1293 u58 58) u154 154),Z4087,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1794,Z2474⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z802 1),Z3900,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1440,(R u71 Z1997 71)⟩,⟨⟨(R u71 Z311 71),(R u120 Z2900 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z958,Z3966,Z958,Z958⟩,Z1550,Z2264⟩,⟨⟨Z519,Z3296,Z519,Z519⟩,⟨(R u7 Z1113 7),Z4035,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1659 1),Z2386⟩,⟨⟨(R u6 Z647 6),Z3505,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4104,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1828,(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2771,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z866,Z3916,Z866,Z866⟩,Z1482,Z2048⟩,⟨⟨(R u1 Z376 1),(R u122 (R u121 Z2980 121) 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z999,Z3984,Z999,Z999⟩,Z1573,Z2287⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3320,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1163,(R Z4052 u42 42),Z1163,Z1163⟩,Z1724,Z2411⟩,⟨⟨(R u7 Z688 7),Z3602,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1379,(R Z4122 u42 42),Z1379,Z1379⟩,Z1863,Z2583⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2804,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z896,Z3934,Z896,Z896⟩,Z1508,(R Z2165 u105 105)⟩,⟨⟨(R Z446 u42 42),(R (R (R Z3183 u58 58) u61 61) u190 190),(R Z446 u42 42),(R Z446 u42 42)⟩,⟨Z1037,Z4000,Z1037,Z1037⟩,(R Z1608 u160 160),Z2329⟩,⟨⟨Z572,Z3376,Z572,Z572⟩,⟨(R u57 Z1223 57),Z4069,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1754,Z2433⟩,⟨⟨(R u71 Z727 71),Z3670,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1395,Z4140,Z1395,Z1395⟩,(R Z1901 u69 69),Z2649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2684 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z777,Z3811,Z777,Z777⟩,⟨Z1420,Z4167,Z1420,Z1420⟩,(R u70 Z1951 70)⟩,⟨⟨(R u7 Z292 7),(R u120 (R u119 Z2888 119) 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z935,Z3954,Z935,Z935⟩,Z1536,Z2252⟩,⟨⟨Z495,Z3270,Z495,Z495⟩,⟨(R u70 Z1086 70),Z4022,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1636,Z2367⟩,⟨⟨Z618,Z3446,Z618,Z618⟩,⟨Z1312,(R Z4091 u42 42),Z1312,Z1312⟩,Z1799,Z2483⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2725 u61 61) u181 181),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z821 65),Z3904,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1451 u61 61) u157 157),(R u119 (R u71 Z2003 71) 119)⟩,⟨⟨Z315,(R u120 Z2911 120),Z315,Z315⟩,⟨(R Z976 u148 148),Z3970,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1558,Z2268⟩,⟨⟨Z525,Z3300,Z525,Z525⟩,⟨(R u7 Z1124 7),Z4039,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1679 65),Z2390⟩,⟨⟨(R u6 Z653 6),Z3522,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1356,Z4108,Z1356,Z1356⟩,Z1839,Z2545⟩⟩,⟨⟨⟨Z141,(R u120 Z2781 120),Z141,Z141⟩,⟨Z873,Z3920,Z873,Z873⟩,Z1488,Z2059⟩,⟨⟨(R u1 Z383 1),Z3052,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1003,Z3988,Z1003,Z1003⟩,Z1579,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z557,Z3324,Z557,Z557⟩,⟨(R Z1187 u56 56),Z4056,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1733,Z2415⟩,⟨⟨(R u7 Z697 7),Z3613,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1383,Z4126,Z1383,Z1383⟩,(R Z1875 u5 5),Z2594⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 (R u119 Z2836 119) 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z902,Z3938,Z902,Z902⟩,Z1512,Z2185⟩,⟨⟨Z459,(R Z3208 u125 125),Z459,Z459⟩,⟨Z1045,Z4004,Z1045,Z1045⟩,(R Z1613 u160 160),Z2337⟩,⟨⟨Z577,Z3384,Z577,Z577⟩,⟨(R u57 Z1231 57),Z4074,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1763,Z2444⟩,⟨⟨Z735,Z3696,Z735,Z735⟩,⟨Z1403,Z4145,Z1403,Z1403⟩,(R u6 Z1914 6),Z2656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2690 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z786,Z3854,Z786,Z786⟩,Z1424,(R u7 Z1967 7)⟩,⟨⟨(R u7 Z297 7),(R u120 (R u119 Z2892 119) 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z945,(R Z3958 u42 42),Z945,Z945⟩,Z1540,Z2256⟩,⟨⟨Z503,Z3277,Z503,Z503⟩,⟨(R u70 Z1095 70),Z4026,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1640,Z2377⟩,⟨⟨(R Z627 u69 69),Z3488,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1322,Z4095,Z1322,Z1322⟩,Z1812,Z2487⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2751 u113 113) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z845,Z3908,Z845,Z845⟩,Z1462,Z2016⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z984,Z3976,Z984,Z984⟩,Z1564,Z2273⟩,⟨⟨Z529,(R u120 Z3307 120),Z529,Z529⟩,⟨(R u71 Z1144 71),Z4043,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1699,Z2395⟩,⟨⟨(R u70 Z668 70),Z3547,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4113 u42 42),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1846,(R (R Z2562 u58 58) u178 178)⟩⟩,⟨⟨⟨Z164,Z2786,Z164,Z164⟩,⟨Z880,Z3924,Z880,Z880⟩,Z1493,(R u57 Z2081 57)⟩,⟨⟨(R u65 Z396 65),(R Z3103 u123 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1019,Z3992,Z1019,Z1019⟩,Z1586,Z2306⟩,⟨⟨Z561,Z3351,Z561,Z561⟩,⟨(R u120 Z1196 120),Z4061,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1743,Z2420⟩,⟨⟨(R u7 Z704 7),Z3637,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1387,Z4131,Z1387,Z1387⟩,Z1883,(R (R (R Z2616 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 (R u119 Z2840 119) 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z911,Z3942,Z911,Z911⟩,Z1518,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z469,(R (R (R (R Z3233 u55 55) u59 59) u61 61) u191 191),Z469,Z469⟩,⟨(R Z1054 u69 69),Z4010,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1620,(R Z2351 u42 42)⟩,⟨⟨Z586,Z3390,Z586,Z586⟩,⟨Z1237,Z4078,Z1237,Z1237⟩,Z1774,(R (R Z2461 u44 44) u176 176)⟩,⟨⟨Z749,Z3706,Z749,Z749⟩,⟨Z1407,Z4150,Z1407,Z1407⟩,(R u6 Z1921 6),Z2663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2697,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z791,Z3896,Z791,Z791⟩,Z1430,(R u71 Z1988 71)⟩,⟨⟨(R u71 Z303 71),(R u120 Z2896 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z951,Z3962,Z951,Z951⟩,Z1545,Z2260⟩,⟨⟨Z510,(R u120 Z3292 120),Z510,Z510⟩,⟨(R u70 Z1102 70),Z4031,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨(R u6 Z638 6),Z3498,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1336,Z4100,Z1336,Z1336⟩,(R (R Z1824 u44 44) u164 164),(R u57 Z2497 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2760,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z856,Z3912,Z856,Z856⟩,(R Z1478 u125 125),Z2038⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u122 (R u121 Z2976 121) 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z992,Z3980,Z992,Z992⟩,Z1569,Z2278⟩,⟨⟨Z538,Z3313,Z538,Z538⟩,⟨(R u119 (R u71 Z1152 71) 119),Z4048,(R u119 (R u71 Z1152 71) 119),(R u119 (R u71 Z1152 71) 119)⟩,(R Z1719 u42 42),Z2401⟩,⟨⟨(R u70 Z676 70),Z3560,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1375,(R Z4117 u42 42),Z1375,Z1375⟩,Z1850,(R (R Z2567 u58 58) u178 178)⟩⟩,⟨⟨⟨Z190,(R u120 Z2791 120),Z190,Z190⟩,⟨Z889,Z3928,Z889,Z889⟩,Z1499,Z2156⟩,⟨⟨Z421,Z3178,Z421,Z421⟩,⟨(R Z1028 u5 5),Z3996,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1593,(R Z2324 u105 105)⟩,⟨⟨Z568,Z3359,Z568,Z568⟩,⟨(R u120 Z1204 120),Z4065,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1748,Z2425⟩,⟨⟨(R u71 Z720 71),Z3651,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1391,Z4135,Z1391,Z1391⟩,Z1890,Z2630⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u119 Z2845 119),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z921,Z3946,Z921,Z921⟩,Z1523,Z2214⟩,⟨⟨Z477,(R u119 Z3245 119),Z477,Z477⟩,⟨(R u6 Z1065 6),Z4014,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1625,Z2358⟩,⟨⟨(R Z601 u5 5),Z3417,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1286,Z4082,Z1286,Z1286⟩,Z1780,Z2468⟩,⟨⟨Z758,Z3746,Z758,Z758⟩,⟨Z1411,Z4155,Z1411,Z1411⟩,(R u70 Z1935 70),Z2676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2681,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,Z3757,Z771,Z771⟩,⟨Z1417,Z4161,Z1417,Z1417⟩,(R u70 Z1946 70)⟩,⟨⟨(R u7 Z285 7),(R u119 Z2858 119),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z929,Z3951,Z929,Z929⟩,Z1533,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z486,Z3265,Z486,Z486⟩,⟨(R u6 Z1074 6),Z4019,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1633,Z2363⟩,⟨⟨Z612,Z3441,Z612,Z612⟩,⟨(R (R Z1294 u58 58) u154 154),Z4088,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1795,Z2476⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z2721 u55 55) u61 61) u181 181),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z804 1),Z3901,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1442,(R u71 Z1999 71)⟩,⟨⟨(R u71 Z312 71),(R u120 Z2902 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z972 u148 148),Z3967,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1552,Z2265⟩,⟨⟨Z521,Z3297,Z521,Z521⟩,⟨(R u7 Z1116 7),Z4036,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1661 u161 161),Z2387⟩,⟨⟨(R u6 Z648 6),Z3517,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4105,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1830,(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2776 u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z868,(R Z3917 u42 42),Z868,Z868⟩,Z1485,(R u120 Z2049 120)⟩,⟨⟨(R u1 Z377 1),(R u122 (R u121 Z2981 121) 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1000,Z3985,Z1000,Z1000⟩,Z1575,Z2289⟩,⟨⟨Z554,Z3321,Z554,Z554⟩,⟨Z1168,Z4053,Z1168,Z1168⟩,Z1725,Z2412⟩,⟨⟨(R u7 Z691 7),Z3606,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1380,Z4123,Z1380,Z1380⟩,Z1866,Z2586⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 (R u119 Z2833 119) 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z897,Z3935,Z897,Z897⟩,Z1509,Z2170⟩,⟨⟨Z448,(R (R Z3184 u58 58) u190 190),Z448,Z448⟩,⟨Z1039,Z4001,Z1039,Z1039⟩,(R Z1609 u160 160),Z2331⟩,⟨⟨Z574,Z3378,Z574,Z574⟩,⟨(R u57 Z1225 57),Z4070,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1757,Z2434⟩,⟨⟨(R u71 Z729 71),Z3689,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1396,Z4141,Z1396,Z1396⟩,(R Z1904 u69 69),Z2650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2685 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,Z3816,Z778,Z778⟩,Z1421,Z1952⟩,⟨⟨(R u7 Z294 7),(R u120 (R u119 Z2889 119) 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z937,Z3955,Z937,Z937⟩,Z1537,Z2253⟩,⟨⟨Z496,Z3271,Z496,Z496⟩,⟨(R u70 Z1089 70),Z4023,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1637,Z2368⟩,⟨⟨Z619,Z3469,Z619,Z619⟩,⟨(R u122 Z1314 122),Z4092,(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1803,Z2484⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z824 65),Z3905,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1453 u61 61) u157 157),(R u119 (R u71 Z2004 71) 119)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z977 u148 148),Z3973,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1561,Z2269⟩,⟨⟨Z526,(R u120 Z3304 120),Z526,Z526⟩,⟨(R u7 Z1127 7),Z4040,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1687 u105 105) u113 113),Z2392⟩,⟨⟨(R u70 Z661 70),Z3524,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1365,Z4110,Z1365,Z1365⟩,Z1841,Z2548⟩⟩,⟨⟨⟨Z161,(R u120 Z2782 120),Z161,Z161⟩,⟨Z875,Z3921,Z875,Z875⟩,Z1490,(R u57 Z2076 57)⟩,⟨⟨(R u1 Z385 1),Z3070,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1004,Z3989,Z1004,Z1004⟩,Z1581,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z558,Z3325,Z558,Z558⟩,⟨Z1191,Z4057,Z1191,Z1191⟩,Z1736,Z2416⟩,⟨⟨(R u7 Z700 7),Z3632,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1384,Z4127,Z1384,Z1384⟩,(R Z1876 u5 5),Z2598⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 (R u119 Z2837 119) 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z903,Z3939,Z903,Z903⟩,Z1513,Z2188⟩,⟨⟨Z460,Z3211,Z460,Z460⟩,⟨Z1048,Z4005,Z1048,Z1048⟩,Z1614,Z2339⟩,⟨⟨Z578,Z3385,Z578,Z578⟩,⟨(R u57 Z1232 57),Z4075,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1768,(R (R Z2456 u44 44) u176 176)⟩,⟨⟨Z739,Z3697,Z739,Z739⟩,⟨Z1404,Z4146,Z1404,Z1404⟩,(R u6 Z1915 6),Z2657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2691 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z3866,Z787,Z787⟩,Z1425,(R u7 Z1973 7)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 (R u119 Z2893 119) 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z947,Z3959,Z947,Z947⟩,Z1541,Z2257⟩,⟨⟨Z504,Z3280,Z504,Z504⟩,⟨(R u70 Z1097 70),Z4027,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1644 1),Z2379⟩,⟨⟨(R Z628 u69 69),Z3489,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1327,Z4096,Z1327,Z1327⟩,(R (R Z1820 u44 44) u164 164),(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2753,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z847,Z3909,Z847,Z847⟩,Z1468,Z2022⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u122 (R u121 Z2973 121) 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z986,Z3977,Z986,Z986⟩,Z1565,Z2274⟩,⟨⟨Z530,(R u120 Z3308 120),Z530,Z530⟩,⟨(R u119 (R u71 Z1146 71) 119),Z4045,(R u119 (R u71 Z1146 71) 119),(R u119 (R u71 Z1146 71) 119)⟩,Z1705,Z2396⟩,⟨⟨(R u70 Z670 70),Z3548,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4114 u42 42),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1847,(R (R Z2563 u58 58) u178 178)⟩⟩,⟨⟨⟨Z187,Z2787,Z187,Z187⟩,⟨Z882,Z3925,Z882,Z882⟩,Z1494,(R u57 Z2083 57)⟩,⟨⟨(R u65 Z399 65),Z3158,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1022,(R Z3993 u42 42),Z1022,Z1022⟩,Z1587,Z2311⟩,⟨⟨Z563,Z3352,Z563,Z563⟩,⟨(R u120 Z1198 120),Z4062,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1744,Z2421⟩,⟨⟨(R u7 Z706 7),Z3641,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1388,Z4132,Z1388,Z1388⟩,Z1884,(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 (R u119 Z2841 119) 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z913,Z3943,Z913,Z913⟩,Z1519,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨Z472,(R (R (R Z3234 u59 59) u61 61) u191 191),Z472,Z472⟩,⟨(R Z1056 u69 69),Z4011,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1621,(R Z2355 u42 42)⟩,⟨⟨Z590,Z3412,Z590,Z590⟩,⟨Z1269,(R Z4079 u42 42),Z1269,Z1269⟩,Z1775,Z2464⟩,⟨⟨Z751,Z3742,Z751,Z751⟩,⟨Z1408,Z4151,Z1408,Z1408⟩,(R u6 Z1923 6),Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2700,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z792,Z3897,Z792,Z792⟩,Z1431,(R u71 Z1991 71)⟩,⟨⟨(R u71 Z308 71),(R u120 Z2897 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z952,Z3963,Z952,Z952⟩,Z1546,Z2261⟩,⟨⟨Z512,Z3293,Z512,Z512⟩,⟨(R u70 Z1103 70),Z4032,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1653 1),Z2383⟩,⟨⟨(R u6 Z641 6),Z3500,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1339,Z4101,Z1339,Z1339⟩,(R (R Z1825 u44 44) u164 164),(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2761,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z858,Z3913,Z858,Z858⟩,(R (R Z1479 u89 89) u125 125),Z2042⟩,⟨⟨Z368,(R u122 (R u121 Z2977 121) 122),Z368,Z368⟩,⟨Z994,Z3981,Z994,Z994⟩,Z1570,Z2280⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3317,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u71 Z1153 71),Z4049,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1720,Z2404⟩,⟨⟨(R u70 Z677 70),Z3581,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1376,(R Z4118 u42 42),Z1376,Z1376⟩,Z1851,(R u122 Z2578 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2792 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z892,Z3929,Z892,Z892⟩,Z1500,(R u122 Z2157 122)⟩,⟨⟨Z424,(R (R (R Z3179 u58 58) u61 61) u190 190),Z424,Z424⟩,⟨Z1032,Z3997,Z1032,Z1032⟩,Z1595,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z569,Z3372,Z569,Z569⟩,⟨(R u120 Z1207 120),(R Z4066 u42 42),(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1749,Z2427⟩,⟨⟨(R u71 Z721 71),Z3661,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1392,Z4137,Z1392,Z1392⟩,Z1892,(R u119 Z2639 119)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u119 Z2846 119),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z924,Z3947,Z924,Z924⟩,Z1528,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z478,Z3247,Z478,Z478⟩,⟨(R u6 Z1067 6),Z4015,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1626,Z2359⟩,⟨⟨(R Z602 u5 5),Z3422,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1290 u154 154),Z4083,(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1783,Z2470⟩,⟨⟨Z760,Z3749,Z760,Z760⟩,⟨Z1412,Z4156,Z1412,Z1412⟩,(R u70 Z1938 70),Z2677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2682,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z772,Z3793,Z772,Z772⟩,⟨Z1418,Z4165,Z1418,Z1418⟩,(R u70 Z1949 70)⟩,⟨⟨(R u7 Z286 7),(R u120 (R u119 Z2886 119) 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z931,Z3952,Z931,Z931⟩,Z1534,Z2250⟩,⟨⟨Z490,Z3267,Z490,Z490⟩,⟨(R u6 Z1076 6),Z4020,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1634,Z2365⟩,⟨⟨Z613,Z3443,Z613,Z613⟩,⟨(R (R Z1295 u58 58) u154 154),Z4089,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1797,Z2479⟩⟩,⟨⟨⟨Z35,(R (R (R Z2722 u55 55) u61 61) u181 181),Z35,Z35⟩,⟨(R u1 Z806 1),Z3902,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1445,(R u119 (R u71 Z2000 71) 119)⟩,⟨⟨(R u71 Z313 71),(R u120 Z2903 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z973 u148 148),Z3968,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1553,Z2266⟩,⟨⟨Z522,(R u120 Z3298 120),Z522,Z522⟩,⟨(R u7 Z1118 7),(R Z4037 u42 42),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1670 65),Z2388⟩,⟨⟨(R u6 Z650 6),Z3519,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1353,Z4106,Z1353,Z1353⟩,Z1833,Z2541⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2777 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z870,(R Z3918 u42 42),Z870,Z870⟩,Z1486,(R u120 Z2051 120)⟩,⟨⟨(R u1 Z379 1),(R u122 (R u121 Z2982 121) 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1001,Z3986,Z1001,Z1001⟩,Z1576,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z555,Z3322,Z555,Z555⟩,⟨Z1174,Z4054,Z1174,Z1174⟩,Z1730,Z2413⟩,⟨⟨(R u7 Z694 7),Z3610,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1381,Z4124,Z1381,Z1381⟩,Z1869,(R u122 Z2587 122)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u120 (R u119 Z2834 119) 120),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z898,Z3936,Z898,Z898⟩,Z1510,Z2181⟩,⟨⟨Z450,(R u122 Z3202 122),Z450,Z450⟩,⟨Z1041,Z4002,Z1041,Z1041⟩,(R Z1610 u160 160),Z2332⟩,⟨⟨Z575,Z3380,Z575,Z575⟩,⟨(R u57 Z1226 57),Z4071,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1758,Z2435⟩,⟨⟨(R u71 Z730 71),Z3690,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1400,Z4142,Z1400,Z1400⟩,Z1905,Z2651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2686 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z781,Z3817,Z781,Z781⟩,Z1422,Z1958⟩,⟨⟨(R u7 Z295 7),(R u120 (R u119 Z2890 119) 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z939,Z3956,Z939,Z939⟩,Z1538,Z2254⟩,⟨⟨Z500,Z3274,Z500,Z500⟩,⟨(R u70 Z1091 70),Z4024,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1638,Z2369⟩,⟨⟨Z622,Z3470,Z622,Z622⟩,⟨(R u122 Z1315 122),Z4093,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1806,Z2485⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2736,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z830 65),Z3906,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1454 u61 61) u157 157),Z2011⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2927 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z978,Z3974,Z978,Z978⟩,Z1562,Z2271⟩,⟨⟨Z527,(R u120 Z3305 120),Z527,Z527⟩,⟨(R u71 Z1139 71),Z4041,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1693,Z2393⟩,⟨⟨(R u70 Z664 70),Z3545,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1369 u89 89),Z4111,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z1842,Z2551⟩⟩,⟨⟨⟨Z162,(R u120 Z2783 120),Z162,Z162⟩,⟨Z876,Z3922,Z876,Z876⟩,Z1491,(R u57 Z2078 57)⟩,⟨⟨(R u1 Z386 1),(R u122 Z3092 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1005,Z3990,Z1005,Z1005⟩,Z1584,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z559,Z3327,Z559,Z559⟩,⟨(R u120 Z1193 120),Z4058,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1741,Z2418⟩,⟨⟨(R u7 Z701 7),Z3633,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1385,Z4129,Z1385,Z1385⟩,Z1880,Z2610⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 (R u119 Z2838 119) 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z905,Z3940,Z905,Z905⟩,Z1516,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨Z463,Z3221,Z463,Z463⟩,⟨(R Z1051 u69 69),Z4006,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1616,Z2343⟩,⟨⟨Z579,Z3386,Z579,Z579⟩,⟨(R u57 Z1234 57),Z4076,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1772,(R (R Z2458 u44 44) u176 176)⟩,⟨⟨Z745,Z3701,Z745,Z745⟩,⟨Z1405,Z4147,Z1405,Z1405⟩,(R u6 Z1918 6),Z2661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2692 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z789,Z3868,Z789,Z789⟩,Z1427,(R u7 Z1976 7)⟩,⟨⟨(R u71 Z301 71),(R u120 (R u119 Z2894 119) 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z949,Z3960,Z949,Z949⟩,Z1543,Z2258⟩,⟨⟨Z506,Z3283,Z506,Z506⟩,⟨(R u70 Z1099 70),Z4029,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1647 1),Z2380⟩,⟨⟨Z633,Z3491,Z633,Z633⟩,⟨Z1333,Z4097,Z1333,Z1333⟩,(R (R Z1821 u44 44) u164 164),(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2758,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z849,Z3910,Z849,Z849⟩,(R (R Z1476 u89 89) u125 125),(R Z2034 u56 56)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u122 (R u121 Z2974 121) 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z987,Z3978,Z987,Z987⟩,Z1566,Z2275⟩,⟨⟨Z532,Z3309,Z532,Z532⟩,⟨(R u71 Z1148 71),Z4046,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1715 u42 42),Z2398⟩,⟨⟨(R u70 Z673 70),Z3550,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1373 u123 123),(R Z4115 u42 42),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1848,(R (R Z2565 u58 58) u178 178)⟩⟩,⟨⟨⟨Z188,Z2788,Z188,Z188⟩,⟨Z884,Z3926,Z884,Z884⟩,Z1496,(R Z2086 u42 42)⟩,⟨⟨(R u65 Z405 65),Z3172,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1025 u5 5),(R Z3994 u42 42),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1589,Z2317⟩,⟨⟨Z564,Z3353,Z564,Z564⟩,⟨Z1200,Z4063,Z1200,Z1200⟩,Z1745,Z2422⟩,⟨⟨(R u71 Z714 71),Z3644,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1389,Z4133,Z1389,Z1389⟩,Z1886,(R (R (R Z2619 u55 55) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u119 Z2843 119),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z916,Z3944,Z916,Z916⟩,Z1520,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨Z473,(R (R (R Z3236 u55 55) u59 59) u191 191),Z473,Z473⟩,⟨Z1057,Z4012,Z1057,Z1057⟩,Z1623,Z2356⟩,⟨⟨Z596,Z3413,Z596,Z596⟩,⟨Z1274,Z4080,Z1274,Z1274⟩,Z1777,Z2465⟩,⟨⟨Z752,Z3743,Z752,Z752⟩,⟨Z1409,Z4152,Z1409,Z1409⟩,(R u6 Z1924 6),(R Z2670 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2706,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z795 1),Z3898,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1434,(R u71 Z1993 71)⟩,⟨⟨(R u71 Z309 71),(R u120 Z2898 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z953,Z3964,Z953,Z953⟩,Z1547,Z2262⟩,⟨⟨Z513,Z3294,Z513,Z513⟩,⟨Z1105,Z4033,Z1105,Z1105⟩,(R u1 Z1655 1),Z2384⟩,⟨⟨(R u6 Z642 6),Z3501,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1344 u59 59) u155 155),(R Z4102 u42 42),(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z1826,(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z860,Z3914,Z860,Z860⟩,(R (R Z1480 u89 89) u125 125),(R u120 Z2043 120)⟩,⟨⟨(R u1 Z370 1),(R u122 (R u121 Z2978 121) 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z995,Z3982,Z995,Z995⟩,Z1571,Z2281⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3318,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u119 (R u71 Z1155 71) 119),Z4050,(R u119 (R u71 Z1155 71) 119),(R u119 (R u71 Z1155 71) 119)⟩,Z1721,Z2409⟩,⟨⟨(R u70 Z679 70),Z3582,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1377,(R Z4120 u42 42),Z1377,Z1377⟩,Z1852,(R u122 Z2581 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2793 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z894,Z3930,Z894,Z894⟩,Z1502,(R u122 Z2160 122)⟩,⟨⟨Z433,(R (R (R Z3180 u58 58) u61 61) u190 190),Z433,Z433⟩,⟨Z1034,Z3998,Z1034,Z1034⟩,Z1601,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z570,Z3373,Z570,Z570⟩,⟨Z1210,Z4067,Z1210,Z1210⟩,Z1751,Z2430⟩,⟨⟨(R u71 Z723 71),Z3663,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1393,Z4138,Z1393,Z1393⟩,Z1895,(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u119 Z2847 119),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z925,Z3948,Z925,Z925⟩,Z1529,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z480,(R u119 Z3257 119),Z480,Z480⟩,⟨(R u6 Z1069 6),Z4016,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1627,Z2360⟩,⟨⟨(R Z604 u5 5),Z3424,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4084,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1786,Z2472⟩,⟨⟨Z761,Z3754,Z761,Z761⟩,⟨Z1413,Z4157,Z1413,Z1413⟩,(R u70 Z1940 70),(R u120 Z2678 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
