import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9076870068535266164902) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 3211559) (lf 2885984291) (lf 2885984291)) (node (lf 31339638497305) (lf 126458467762266) (lf 31339638497305) (lf 31339638497305)) (lf 6241787981)) (node (node (lf 385041) (lf 59930565189677) (lf 385041) (lf 385041)) (node (lf 8486322021408760414342) (lf 12482723845) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 139100906021045) (lf 14698569875)) (node (node (lf 7822230220957683957892) (lf 9372026984762366017742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906218149) (lf 12080021521) (lf 15906218149) (lf 15906218149)) (lf 869299194305118368) (lf 51133398278219)) (node (node (lf 120407060603027) (lf 139104127525053) (lf 120407060603027) (lf 120407060603027)) (node (lf 12282388627) (lf 125356405981236) (lf 12282388627) (lf 12282388627)) (lf 118211393151171) (lf 1859683))) (node (node (node (lf 1089541) (lf 7047258185) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 3277119) (lf 29139809902627) (lf 29139809902627)) (node (lf 864792845495992488) (lf 139653681234026) (lf 864792845495992488) (lf 864792845495992488)) (lf 1695823)) (node (node (lf 139273) (lf 130307900350637) (lf 139273) (lf 139273)) (node (lf 97318121808009) (lf 15704342533) (lf 97318121808009) (lf 97318121808009)) (lf 35738356244511) (lf 121510599237829)) (node (node (lf 100615985504407) (lf 132506789224625) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 15301640209) (lf 12819243183) (lf 12819243183)) (lf 14161600707) (lf 120410617757850)) (node (node (lf 6241361941) (lf 140204243271870) (lf 6241361941) (lf 6241361941)) (node (lf 99517816152213) (lf 138550679928886) (lf 99517816152213) (lf 99517816152213)) (lf 3837319124235667931144) (lf 15504007331))) (node (node (node (lf 1368199) (lf 1080992019110461640) (lf 1368199) (lf 1368199)) (node (lf 99517413531813) (lf 3277149) (lf 99517413531813) (lf 99517413531813)) (lf 103916399648923) (lf 1712209)) (node (node (lf 10134659219) (lf 1957999) (lf 10134659219) (lf 10134659219)) (node (lf 10994736874783114616866) (lf 12080021511) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691405471) (lf 423386749323493398)) (node (node (lf 3246879176145877778452) (lf 2023603) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 91882494582086001678942224) (lf 105563317338136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 97926681079912863791333380) (lf 121510733455565)) (node (node (lf 6375612447) (lf 3285391) (lf 6375612447) (lf 6375612447)) (node (lf 279253966913847318) (lf 119859653066816) (lf 279253966913847318) (lf 279253966913847318)) (lf 8560226109437932765320) (lf 125909316706469))) (node (node (node (lf 630789) (lf 131407546245291) (lf 630789) (lf 630789)) (node (lf 56628540137507) (lf 3219847) (lf 56628540137507) (lf 56628540137507)) (lf 68723570860085) (lf 6107603027)) (node (node (lf 46732801187861) (lf 132507192090855) (lf 46732801187861) (lf 46732801187861)) (node (lf 3020251173) (lf 15301640199) (lf 3020251173) (lf 3020251173)) (lf 9371810785588483047582) (lf 48933972287513)) (node (node (lf 6789122479188201341064) (lf 8389615723) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691421747) (lf 116559507521576) (lf 3691421747) (lf 3691421747)) (lf 1630279) (lf 69825364451407)) (node (node (lf 35736342732825) (lf 3260687) (lf 35736342732825) (lf 35736342732825)) (node (lf 9076653869361651826838) (lf 117661971955796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 120410282221763) (lf 468430992672604198)))) (node (node (node (node (lf 548899) (lf 7047274597) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 3195179) (lf 3422871587) (lf 3422871587)) (node (lf 4362543129) (lf 139652607492186) (lf 4362543129) (lf 4362543129)) (lf 7315628109)) (node (node (lf 9961593105864873607174) (lf 62129722662989) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 31338833174565) (lf 13422362629) (lf 31338833174565) (lf 31338833174565)) (lf 106115557138589) (lf 51132995624981)) (node (node (lf 30238247673875) (lf 9372026984762097385646) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719399) (lf 12482723857) (lf 3288719399) (lf 3288719399)) (lf 1597507) (lf 4501428942933745877066)) (node (node (lf 120409073901723) (lf 139104060407996) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (lf 7896134315035445444742) (lf 6778806307))) (node (node (node (lf 565253) (lf 7584161833) (lf 565253) (lf 565253)) (node (lf 29140078370853) (lf 3227973) (lf 29140078370853) (lf 29140078370853)) (lf 864792845361676440) (lf 5302214727)) (node (node (lf 1187977) (lf 132507057823949) (lf 1187977) (lf 1187977)) (node (lf 6789194545579406164104) (lf 16912449541) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823350956087) (lf 990910679573217476)) (node (node (lf 118208171532435) (lf 1085498367919390896) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452267) (lf 15704342545) (lf 16040452267) (lf 16040452267)) (lf 8338874188302428700867) (lf 51133398294557)) (node (node (lf 12684861595) (lf 8523849793) (lf 12684861595) (lf 12684861595)) (node (lf 103915996881045) (lf 116560715481146) (lf 103915996881045) (lf 103915996881045)) (lf 119310502125765) (lf 1876069))) (node (node (node (lf 79790579942186610048679940) (lf 1080992018976014504) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 3342687) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911211163) (lf 14027448525)) (node (node (lf 10403111059) (lf 62129856897103) (lf 10403111059) (lf 10403111059)) (node (lf 102815948431523) (lf 12482723847) (lf 102815948431523) (lf 102815948431523)) (lf 140200686117047) (lf 1108004270019068054)) (node (node (lf 88520954929301) (lf 135255098540210) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 119856968712216) (lf 106114751783081) (lf 106114751783081)) (lf 117111747289283) (lf 139103053766813)) (node (node (lf 6375596055) (lf 3178761) (lf 6375596055) (lf 6375596055)) (node (lf 105015777091751) (lf 131954281152576) (lf 105015777091751) (lf 105015777091751)) (lf 1663051) (lf 130307497435301))) (node (node (node (lf 9887797121271134814212) (lf 131407411962027) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218610196643) (lf 139269) (lf 96218610196643) (lf 96218610196643)) (lf 35738221977629) (lf 5839151171)) (node (node (lf 86321931657363) (lf 140203907735783) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009381) (lf 15704342535) (lf 4094009381) (lf 4094009381)) (lf 106115691421881) (lf 119311441764553)) (node (node (lf 7969822190145161576584) (lf 8523833435) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959873587) (lf 126455112319016) (lf 3959873587) (lf 3959873587)) (lf 56630151028807) (lf 12913148743045081579550)) (node (node (lf 106113677910173) (lf 3227925) (lf 106113677910173) (lf 106113677910173)) (node (lf 31339772813353) (lf 128657088397396) (lf 31339772813353) (lf 31339772813353)) (lf 129206509461699) (lf 135805726957799)))) (node (node (node (node (lf 1597573) (lf 62129454243913) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 3211569) (lf 12013838499) (lf 12013838499)) (node (lf 101717107974297) (lf 138553766936676) (lf 101717107974297) (lf 101717107974297)) (lf 15906480331)) (node (node (lf 1302663) (lf 110016382146554406048989228) (lf 1302663) (lf 1302663)) (node (lf 3837174991453258285064) (lf 14362001413) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 139100905971885) (lf 414379549934632980)) (node (node (lf 47832447000599) (lf 132507192107241) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243499) (lf 13422362641) (lf 4228243499) (lf 4228243499)) (lf 6644342851) (lf 4501428942383386017818)) (node (node (lf 981886983952621714) (lf 8523735103) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 270246767524986916) (lf 109963377180726) (lf 270246767524986916) (lf 270246767524986916)) (lf 8486466157489704943750) (lf 7181459523))) (node (node (node (lf 1613957) (lf 128108608659625) (lf 1613957) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 3342663) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 32439015923739) (lf 7449862223)) (node (node (lf 1204243) (lf 139104127590605) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123400) (lf 139271) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 69823216705583) (lf 990909030104334484)) (node (node (lf 7895918115861830975622) (lf 1007699) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8781505959783715651750) (lf 16912449553) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 46734412128323) (lf 68725718556701)) (node (node (lf 14832378013) (lf 1024065) (lf 14832378013) (lf 14832378013)) (node (lf 846776247694688404) (lf 126456320278586) (lf 846776247694688404) (lf 846776247694688404)) (lf 128107668906183) (lf 486445941139456068))) (node (node (node (lf 6198790635083801870468) (lf 58830516477995) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526040113757855876) (lf 3342701) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 846779546229620890) (lf 16174948559)) (node (node (lf 7748434236364146507923) (lf 61030076833839) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129204361715875) (lf 13422362631) (lf 129204361715875) (lf 129204361715875)) (lf 105015911309471) (lf 1777753)) (node (node (lf 101715094462601) (lf 16577781975) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030833321) (lf 131951596797976) (lf 132503030833321) (lf 132503030833321)) (lf 125907840344261) (lf 16980353229)) (node (node (lf 10805829783) (lf 3195149) (lf 10805829783) (lf 10805829783)) (node (lf 105015642841255) (lf 117661166649416) (lf 105015642841255) (lf 105015642841255)) (lf 58829979639883) (lf 1062975421309026468))) (node (node (node (lf 1286277) (lf 1071986469458493610) (lf 1286277) (lf 1286277)) (node (lf 127005338443943) (lf 10200743941) (lf 127005338443943) (lf 127005338443943)) (lf 95507501207548606221221916) (lf 14430150867)) (node (node (lf 117108525670547) (lf 140203907735727) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686315) (lf 16912449543) (lf 11879686315) (lf 11879686315)) (lf 106115691389089) (lf 119311441666201)) (node (node (lf 50031738740763) (lf 8255135803) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840787) (lf 139649252048936) (lf 3959840787) (lf 3959840787)) (lf 98530627489893313900199942) (lf 14832771233)) (node (node (lf 12953329823) (lf 3277083) (lf 12953329823) (lf 12953329823)) (node (lf 35737953558553) (lf 119861129461846) (lf 35737953558553) (lf 35737953558553)) (lf 1053955576194228418) (lf 135805324288167)))) (node (node (node (node (lf 1335443) (lf 57731273269289) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 3326257) (lf 15235080355) (lf 15235080355)) (node (lf 106115288703145) (lf 138553901154406) (lf 106115288703145) (lf 106115288703145)) (lf 14832738501)) (node (node (lf 1695903) (lf 132507057873101) (lf 1695903) (lf 1695903)) (node (lf 128104447402149) (lf 15301640197) (lf 128104447402149) (lf 128104447402149)) (lf 9298010295745849426076) (lf 119311307530389)) (node (node (lf 84022336846697872777953286) (lf 132507192074417) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449600047) (lf 14362001425) (lf 7449600047) (lf 7449600047)) (lf 13624713411) (lf 990912328639266970)) (node (node (lf 2214830101) (lf 17114775790) (lf 2214830101) (lf 2214830101)) (node (lf 270246767524872212) (lf 125356540198966) (lf 270246767524872212) (lf 270246767524872212)) (lf 48933703852103) (lf 15369789635))) (node (node (node (lf 319495) (lf 132506789388489) (lf 319495) (lf 319495)) (node (lf 125905424130211) (lf 3342667) (lf 125905424130211) (lf 125905424130211)) (lf 4501275802401721630746) (lf 13893198023)) (node (node (lf 5570207763) (lf 8855504637150434525356) (lf 5570207763) (lf 5570207763)) (node (lf 58827831877675) (lf 10200743943) (lf 58827831877675) (lf 58827831877675)) (lf 96114251527134608856825886) (lf 47834326425623)) (node (node (lf 1253401) (lf 679987) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 92369177608216) (lf 35737416605737) (lf 35737416605737)) (lf 55530505183301) (lf 14832853205)) (node (node (lf 8117414157133615939732) (lf 3195139) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638307581975) (lf 139650460008506) (lf 34638307581975) (lf 34638307581975)) (lf 128107668906181) (lf 486445941139210276))) (node (node (node (lf 368657) (lf 4501501009324950503466) (lf 368657) (lf 368657)) (node (lf 56627600613411) (lf 3309935) (lf 56627600613411) (lf 56627600613411)) (lf 35738222026797) (lf 16174948553)) (node (node (lf 46732801122323) (lf 69826438291503) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053937981860438178) (lf 14362001415) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200551833775) (lf 5973401673)) (node (node (lf 119307817394325) (lf 860249) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855234388183685070992) (lf 100066832859176) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8412634141899923931268) (lf 9298154428528259072156)) (node (node (lf 12819095703) (lf 3326221) (lf 12819095703) (lf 12819095703)) (node (lf 7010591510958326464662) (lf 128656283091016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12175328519692063703115) (lf 61029808136231))) (node (node (node (lf 1679517) (lf 62129722712165) (lf 1679517) (lf 1679517)) (node (lf 127005875298467) (lf 12080021509) (lf 127005875298467) (lf 127005875298467)) (lf 106115557187741) (lf 14698602707)) (node (node (lf 117110136316053) (lf 140203773485263) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686309) (lf 10200743953) (lf 11879686309) (lf 11879686309)) (lf 106115557105825) (lf 14564270233)) (node (node (lf 87421711769747) (lf 8389500989) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148170915) (lf 109963242962996) (lf 12148170915) (lf 12148170915)) (lf 127007083520195) (lf 14765719712)) (node (node (lf 12953329817) (lf 3277089) (lf 12953329817) (lf 12953329817)) (node (lf 3825655833) (lf 131955757547606) (lf 3825655833) (lf 3825655833)) (lf 1679437) (lf 9076870068535266394310))))) (node (node (node (node (node (lf 548869) (lf 9076870067985174806694) (lf 548869) (lf 548869)) (node (lf 3422855203) (lf 3227943) (lf 3422855203) (lf 3422855203)) (node (lf 3825639465) (lf 128657491050586) (lf 3825639465) (lf 3825639465)) (lf 7315529805)) (node (node (lf 647185) (lf 68726792478797) (lf 647185) (lf 647185)) (node (lf 8486322024707362447494) (lf 12483338298) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 139100906021037) (lf 8043744303020015894674)) (node (node (lf 7822230220957885309060) (lf 9372026984762366017710) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906349229) (lf 12080783412) (lf 15906349229) (lf 15906349229)) (lf 869299194305052832) (lf 51133398278171)) (node (node (lf 120409073885339) (lf 16980476124) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824099) (lf 126455917625396) (lf 12550824099) (lf 12550824099)) (lf 127007486173379) (lf 6913040483))) (node (node (node (lf 73733) (lf 7047258153) (lf 73733) (lf 73733)) (node (lf 55528088969251) (lf 3309887) (lf 55528088969251) (lf 55528088969251)) (node (lf 864792845495992472) (lf 138554572243056) (lf 864792845495992472) (lf 864792845495992472)) (lf 5436465223)) (node (node (lf 270353) (lf 139104127639757) (lf 270353) (lf 270353)) (node (lf 128104984289445) (lf 15704563818) (lf 128104984289445) (lf 128104984289445)) (lf 69823350956091) (lf 121510599237781)) (node (node (lf 118208171548823) (lf 1085498367919587536) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 15302008932) (lf 16040468655) (lf 16040468655)) (lf 15235342531) (lf 1810525)) (node (node (lf 6241624093) (lf 140204243271870) (lf 6241624093) (lf 6241624093)) (node (lf 103916265447589) (lf 139650191573046) (lf 103916265447589) (lf 103916265447589)) (lf 3837319128084159971336) (lf 15772442819))) (node (node (node (lf 1630343) (lf 1080992019110461608) (lf 1630343) (lf 1630343)) (node (lf 125905692598437) (lf 3342685) (lf 125905692598437) (lf 125905692598437)) (lf 103916399583387) (lf 12396576851988690042896)) (node (node (lf 10403094675) (lf 62129856929895) (lf 10403094675) (lf 10403094675)) (node (lf 96218878664867) (lf 12080701492) (lf 96218878664867) (lf 96218878664867)) (lf 140200686117051) (lf 119311441748119)) (node (node (lf 3246879172297385738248) (lf 1859795) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 91882494649641645491191824) (lf 109961363914776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 112713432342723) (lf 139103053766869)) (node (node (lf 2080595991) (lf 3293443) (lf 2080595991) (lf 2080595991)) (node (lf 279253416822489110) (lf 125357211287616) (lf 279253416822489110) (lf 279253416822489110)) (lf 8560262138234951729288) (lf 130307766132933))) (node (node (node (lf 368669) (lf 130307900334251) (lf 368669) (lf 368669)) (node (lf 56628540203047) (lf 1105925) (lf 56628540203047) (lf 56628540203047)) (lf 68723570860077) (lf 5704933443)) (node (node (lf 83417800140907063963435012) (lf 140203907735787) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703013) (lf 15301927012) (lf 3288703013) (lf 3288703013)) (lf 9371806279240076607646) (lf 5973385241)) (node (node (lf 7969714099905612644488) (lf 8389615707) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959857203) (lf 117659019165736) (lf 3959857203) (lf 3959857203)) (lf 47833655337027) (lf 69825364451359)) (node (node (lf 10625473221738958618640) (lf 3293455) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 9076653868811560468630) (lf 119860995244116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 129206375243971) (lf 495453140528185382)))) (node (node (node (node (lf 9518817198302440767492) (lf 57731273498697) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3615787041520735256611) (lf 3244331) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 3825541145) (lf 126459138850916) (lf 3825541145) (lf 3825541145)) (lf 14027432139)) (node (node (lf 1302673) (lf 62129722662957) (lf 1302673) (lf 1302673)) (node (lf 22542605918217) (lf 13422862408) (lf 22542605918217) (lf 22542605918217)) (lf 139101174472885) (lf 46734814781461)) (node (node (lf 47830433718291) (lf 9372022478413690945710) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228259887) (lf 12483436602) (lf 4228259887) (lf 4228259887)) (lf 4765294659) (lf 4501428942933745877018)) (node (node (lf 120409073868947) (lf 139104060407996) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661834789) (lf 139650057355316) (lf 33538661834789) (lf 33538661834789)) (lf 8486430125394151096454) (lf 7181492323))) (node (node (node (lf 1122437) (lf 7047028777) (lf 1122437) (lf 1122437)) (node (lf 55528357437477) (lf 3342661) (lf 55528357437477) (lf 55528357437477)) (lf 1531963) (lf 6375989323)) (node (node (lf 1319057) (lf 132507057823917) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123428) (lf 16912523388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 34638576148527) (lf 8117540287063797563540)) (node (node (lf 118209782145171) (lf 1085498367650955440) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226791) (lf 15704662122) (lf 12819226791) (lf 12819226791)) (lf 1613893) (lf 68725718605901)) (node (node (lf 14832345243) (lf 1040497) (lf 14832345243) (lf 14832345243)) (node (lf 846777897163571364) (lf 117660227125306) (lf 846777897163571364) (lf 846777897163571364)) (lf 128106595147973) (lf 59930162520133))) (node (node (node (lf 79791760533807327459983364) (lf 1925227) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412490009117514285188) (lf 3178861) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 855787295844221098) (lf 132505178595533)) (node (node (lf 12013723795) (lf 62129856897071) (lf 12013723795) (lf 12013723795)) (node (lf 129204227498147) (lf 12483354682) (lf 129204227498147) (lf 129204227498147)) (lf 140200686117039) (lf 9076770979996205891734)) (node (node (lf 101715094462613) (lf 17114783975) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849705) (lf 125354526933016) (lf 132503030849705) (lf 132503030849705)) (lf 125907840311491) (lf 14832804045)) (node (node (lf 6375858207) (lf 3211529) (lf 6375858207) (lf 6375858207)) (node (lf 105015777091735) (lf 138551351017536) (lf 105015777091735) (lf 105015777091735)) (lf 50033081294923) (lf 1062977070778040516))) (node (node (node (lf 1286289) (lf 131407411765419) (lf 1286289) (lf 1286289)) (node (lf 100616656707747) (lf 1187845) (lf 100616656707747) (lf 100616656707747)) (lf 68723839311925) (lf 5839151123)) (node (node (lf 99516071190675) (lf 132507192058063) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234853) (lf 15704580202) (lf 7315234853) (lf 7315234853)) (lf 106115691421873) (lf 119311441764505)) (node (node (lf 7969822190145161560200) (lf 8523833403) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3691405347) (lf 128654135607336) (lf 3691405347) (lf 3691405347)) (lf 56630687899719) (lf 12913288357382577569822)) (node (node (lf 10805829789) (lf 3277077) (lf 10805829789) (lf 10805829789)) (node (lf 31339772813337) (lf 131955623329876) (lf 31339772813337) (lf 31339772813337)) (lf 129207314800843) (lf 131407277777095)))) (node (node (node (node (lf 1204359) (lf 62129454243881) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 3244337) (lf 15235063971) (lf 15235063971)) (node (lf 106115288719529) (lf 139653278580836) (lf 106115288719529) (lf 106115288719529)) (lf 14027432133)) (node (node (lf 1433735) (lf 110016824881924623630434348) (lf 1433735) (lf 1433735)) (node (lf 3837174995301750325256) (lf 14362386518) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 139100905971869) (lf 396363501956268052)) (node (node (lf 30238650327059) (lf 132507192107217) (lf 30238650327059) (lf 30238650327059)) (node (lf 7449468971) (lf 13422960712) (lf 7449468971) (lf 7449468971)) (lf 5570650179) (lf 121510733439179)) (node (node (lf 1286173) (lf 8523604031) (lf 1286173) (lf 1286173)) (node (lf 270246767524986900) (lf 116560447045686) (lf 270246767524986900) (lf 270246767524986900)) (lf 1646665) (lf 7181459491))) (node (node (node (lf 1105927) (lf 132506789404873) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 3162443) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4501284810151336230954) (lf 14027448523)) (node (node (lf 1543675923) (lf 139104127590573) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 1187847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823216705567) (lf 990910679573102740)) (node (node (lf 7896026202252887867526) (lf 1007667) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1450033) (lf 16912621692) (lf 1450033) (lf 1450033)) (lf 55530505150531) (lf 12839352759550854397980)) (node (node (lf 12684861589) (lf 925761) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163456660) (lf 128655343566906) (lf 846777897163456660) (lf 846777897163456660)) (lf 119310502125705) (lf 486445941139456036))) (node (node (node (lf 7379382255801213173892) (lf 4501501009324950700106) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368103) (lf 3211631) (lf 1368103) (lf 1368103)) (lf 855786745484361882) (lf 14027432137)) (node (node (lf 1220629) (lf 69826438324303) (lf 1220629) (lf 1220629)) (node (lf 129205167055019) (lf 13422878792) (lf 129205167055019) (lf 129205167055019)) (lf 140200551866551) (lf 48934106603593)) (node (node (lf 119309428007063) (lf 16577781943) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607917) (lf 138548666662936) (lf 132504104607917) (lf 132504104607917)) (lf 125908377215173) (lf 16980353181)) (node (node (lf 12819112095) (lf 3244301) (lf 12819112095) (lf 12819112095)) (node (lf 105015642841239) (lf 119860189937736) (lf 105015642841239) (lf 105015642841239)) (lf 58829979607107) (lf 1062977070777794724))) (node (node (node (lf 1417349) (lf 1062978719843958954) (lf 1417349) (lf 1417349)) (node (lf 127005875314855) (lf 10201636888) (lf 127005875314855) (lf 127005875314855)) (lf 95509714830349899919622172) (lf 14698586323)) (node (node (lf 117110136283283) (lf 140203773485287) (lf 117110136283283) (lf 117110136283283)) (node (lf 11611234469) (lf 16912539772) (lf 11611234469) (lf 11611234469)) (lf 106115691323553) (lf 14564368585)) (node (node (lf 50031738707987) (lf 2072701) (lf 50031738707987) (lf 50031738707987)) (node (lf 92484965266054652776169490) (lf 100067638165556) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 98531217821735768159698950) (lf 14564335777)) (node (node (lf 106113677893785) (lf 3178785) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362543159) (lf 125358687682646) (lf 4362543159) (lf 4362543159)) (lf 1053962173398221003) (lf 128108608413863)))) (node (node (node (node (lf 1597587) (lf 7584161893) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 3195187) (lf 12013887651) (lf 12013887651)) (node (lf 106115288703129) (lf 139653412798566) (lf 106115288703129) (lf 106115288703129)) (lf 15906480325)) (node (node (lf 1695919) (lf 132507057873069) (lf 1695919) (lf 1695919)) (node (lf 128104984289447) (lf 15301910628) (lf 128104984289447) (lf 128104984289447)) (lf 9298023808193998979228) (lf 121510330785989)) (node (node (lf 87421443301523) (lf 132507191877809) (lf 87421443301523) (lf 87421443301523)) (node (lf 4058562945784431853606) (lf 14362484822) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 14161584323) (lf 120960977617050)) (node (node (lf 4093911069) (lf 140204243271870) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447603) (lf 126456051843126) (lf 103916265447603) (lf 103916265447603)) (lf 44535120453641) (lf 15369789603))) (node (node (node (lf 581639) (lf 132506789388457) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 3178833) (lf 99517413499043) (lf 99517413499043)) (lf 4501284809600976371738) (lf 16040714443)) (node (node (lf 1812127763) (lf 9298240007368015970476) (lf 1812127763) (lf 1812127763)) (node (lf 58827831894059) (lf 10201653272) (lf 58827831894059) (lf 58827831894059)) (lf 96114251527134608588390430) (lf 423386749323591750)) (node (node (lf 13745439023113) (lf 67076786634802) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695672361) (lf 98966247473176) (lf 62125695672361) (lf 62125695672361)) (lf 55531042054213) (lf 14832853197)) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (node (lf 279253966913945638) (lf 109964048269376) (lf 279253966913945638) (lf 279253966913945638)) (lf 128107668971721) (lf 128108474425541))) (node (node (node (lf 630801) (lf 4501492001575335968810) (lf 630801) (lf 630801)) (node (lf 30239724216359) (lf 3342703) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311931) (lf 8855378520966094717072)) (node (node (lf 29139004497941) (lf 110620845065368920025317422) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064430763) (lf 14362402902) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200551833759) (lf 48934106505241)) (node (node (lf 119309428007061) (lf 860217) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827497320592) (lf 102265856147496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8412670170696942895236) (lf 52232909938767)) (node (node (lf 855771900802187414) (lf 3162383) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9076653869361651925158) (lf 131954818023496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 113813212455107) (lf 495453140528414790))) (node (node (node (lf 1679533) (lf 68727060930667) (lf 1679533) (lf 1679533)) (node (lf 127005875364007) (lf 12080685108) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472891) (lf 14430134467)) (node (node (lf 117110136348821) (lf 140203773485231) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685025453) (lf 10201735192) (lf 12685025453) (lf 12685025453)) (lf 106115288670369) (lf 977398781112287384)) (node (node (lf 102815008792731) (lf 8389369917) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148170899) (lf 116560312827956) (lf 12148170899) (lf 12148170899)) (lf 118211393167559) (lf 14765654176)) (node (node (lf 7084274890716363292816) (lf 3178789) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35737953542185) (lf 138552827412566) (lf 35737953542185) (lf 35737953542185)) (lf 5167996997) (lf 9076870068535266394278))))) (node (node (node (node (node (lf 286739) (lf 1908841) (lf 286739) (lf 286739)) (node (lf 6644080675) (lf 3309863) (lf 6644080675) (lf 6644080675)) (node (lf 3825639449) (lf 131956025983066) (lf 3825639449) (lf 3825639449)) (lf 6241755205)) (node (node (lf 385055) (lf 68726792478765) (lf 385055) (lf 385055)) (node (lf 8486322024707295297670) (lf 12885426181) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 139100906021021) (lf 1744981)) (node (node (lf 1237015) (lf 8855513644349823500462) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 12214255633) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 869299194036617376) (lf 51133398212635)) (node (node (lf 102815008776339) (lf 16980476092) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550824083) (lf 128654940913716) (lf 12550824083) (lf 12550824083)) (lf 127008023044291) (lf 7181475939))) (node (node (node (lf 172037) (lf 57731139051561) (lf 172037) (lf 172037)) (node (lf 29140078338083) (lf 3350935) (lf 29140078338083) (lf 29140078338083)) (node (lf 833265998702641304) (lf 139654083887216) (lf 833265998702641304) (lf 833265998702641304)) (lf 6376005711)) (node (node (lf 401425) (lf 139104127639725) (lf 401425) (lf 401425)) (node (lf 128105521160357) (lf 16107044869) (lf 128105521160357) (lf 128105521160357)) (lf 35738356211759) (lf 119311307415701)) (node (node (lf 118209782161559) (lf 1085498367919587504) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 15435874321) (lf 11745452199) (lf 11745452199)) (lf 14161633475) (lf 51133398294605)) (node (node (lf 10805813403) (lf 1040509) (lf 10805813403) (lf 10805813403)) (node (lf 103916265447573) (lf 105565599039546) (lf 103916265447573) (lf 103916265447573)) (lf 3837319128084159954952) (lf 15772442787))) (node (node (node (lf 1122313) (lf 1049465172316979368) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 3244383) (lf 125906229469349) (lf 125906229469349)) (lf 105015911276715) (lf 12396716465226540220432)) (node (node (lf 12013707411) (lf 69826572574827) (lf 12013707411) (lf 12013707411)) (node (lf 102816082665643) (lf 12214255623) (lf 102816082665643) (lf 102816082665643)) (lf 106115691372719) (lf 1108004270019068102)) (node (node (lf 3246879176145877778440) (lf 1859763) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 106114751783085) (lf 116558433779736) (lf 106114751783085) (lf 106114751783085)) (lf 117111478853827) (lf 121510733455517)) (node (node (lf 6375596059) (lf 3326211) (lf 6375596059) (lf 6375596059)) (node (lf 105015777091763) (lf 126456722931776) (lf 105015777091763) (lf 105015777091763)) (lf 8560262142083443769480) (lf 130307766132901))) (node (node (node (lf 630813) (lf 130307900137643) (lf 630813) (lf 630813)) (node (lf 88858040197222780681601030) (lf 1089543) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 68723570860061) (lf 5704933395)) (node (node (lf 83418980732527781374738436) (lf 132507192090831) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094042157) (lf 15435874311) (lf 4094042157) (lf 4094042157)) (lf 1581121) (lf 5973286937)) (node (node (lf 7969822190145161576596) (lf 8389615675) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187619) (lf 119858042454056) (lf 3557187619) (lf 3557187619)) (lf 56629748359235) (lf 69825364418639)) (node (node (lf 10625612834976808796176) (lf 3326223) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1515577) (lf 125358553464916) (lf 1515577) (lf 1515577)) (lf 129207314784459) (lf 495452590436827174)))) (node (node (node (node (lf 1204357) (lf 57731273498665) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 3309867) (lf 11208532131) (lf 11208532131)) (node (lf 106115288719541) (lf 128658162139236) (lf 106115288719541) (lf 106115288719541)) (lf 13758980293)) (node (node (lf 1433745) (lf 68726792429645) (lf 1433745) (lf 1433745)) (node (lf 2066251531580122365960) (lf 14227767301) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 139101174472877) (lf 51132995510293)) (node (node (lf 30238650343447) (lf 1974385) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449485359) (lf 12885426193) (lf 7449485359) (lf 7449485359)) (lf 5033730115) (lf 4501428942933745811482)) (node (node (lf 837756402579759250) (lf 2089087) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661834773) (lf 102266795671606) (lf 33538661834773) (lf 33538661834773)) (lf 8486466154191170060422) (lf 6913024067))) (node (node (node (lf 1220741) (lf 132506789404901) (lf 1220741) (lf 1220741)) (node (lf 55528894308389) (lf 3162439) (lf 55528894308389) (lf 55528894308389)) (lf 33539064487963) (lf 6375989319)) (node (node (lf 1450129) (lf 139104396091597) (lf 1450129) (lf 1450129)) (node (lf 8560081976655523119240) (lf 17046683653) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 34638576148511) (lf 990910679573217428)) (node (node (lf 118209782210711) (lf 1085497268139327664) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452263) (lf 16107044881) (lf 16040452263) (lf 16040452263)) (lf 46734143692867) (lf 68725718605853)) (node (node (lf 10805813397) (lf 1040449) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163571348) (lf 119859250413626) (lf 846777897163571348) (lf 846777897163571348)) (lf 128107132035271) (lf 59930162520101))) (node (node (node (lf 79791760605864921497911300) (lf 59930565173291) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526037914533249156) (lf 3244397) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 855787295844221082) (lf 14027448521)) (node (node (lf 14161207443) (lf 69826438324327) (lf 14161207443) (lf 14161207443)) (node (lf 129205167038635) (lf 12885426183) (lf 129205167038635) (lf 129205167038635)) (lf 140200686117023) (lf 1108004270018969750)) (node (node (lf 101715631349911) (lf 17114783959) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607919) (lf 126454038577176) (lf 132504104607919) (lf 132504104607919)) (lf 125908377182403) (lf 16980353237)) (node (node (lf 3468267126628559306774) (lf 3227913) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 135802505339063) (lf 139650862661696) (lf 135802505339063) (lf 135802505339063)) (lf 58829979623499) (lf 1062977070778040484))) (node (node (node (lf 1417361) (lf 1071986469458690250) (lf 1417361) (lf 1417361)) (node (lf 127004935774371) (lf 1089553) (lf 127004935774371) (lf 127004935774371)) (lf 68723570810925) (lf 6107586627)) (node (node (lf 117108257235091) (lf 132507192058031) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315365933) (lf 16107044871) (lf 7315365933) (lf 7315365933)) (lf 106115691421857) (lf 14564384969)) (node (node (lf 1269787) (lf 8255266907) (lf 1269787) (lf 1269787)) (node (lf 3691405331) (lf 131952670539816) (lf 3691405331) (lf 3691405331)) (lf 56630687883331) (lf 14832836817)) (node (node (lf 106113677910169) (lf 3277079) (lf 106113677910169) (lf 106113677910169)) (node (lf 3825655861) (lf 138552693194836) (lf 3825655861) (lf 3825655861)) (lf 129207314768067) (lf 131407277777063)))) (node (node (node (node (lf 1335431) (lf 7047274569) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 3260721) (lf 11476983971) (lf 11476983971)) (node (lf 106115288719513) (lf 128658296356966) (lf 106115288719513) (lf 106115288719513)) (lf 14832771277)) (node (node (lf 1695879) (lf 132507057873125) (lf 1695879) (lf 1695879)) (node (lf 3837174995301750308872) (lf 14630469637) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 7084401006900703232156) (lf 414379549934518292)) (node (node (lf 47832446984211) (lf 132507192107185) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243495) (lf 14227767313) (lf 4228243495) (lf 4228243495)) (lf 3615931174303144902723) (lf 121510733373595)) (node (node (lf 1946378261) (lf 572024230268092478) (lf 1946378261) (lf 1946378261)) (node (lf 252230719546621972) (lf 117659958689846) (lf 252230719546621972) (lf 252230719546621972)) (lf 44535120453701) (lf 15504023779))) (node (node (node (lf 73735) (lf 132506789404841) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 3195211) (lf 95119098552483) (lf 95119098552483)) (lf 4501284810151336230938) (lf 14027448519)) (node (node (lf 1812111379) (lf 9298240007368016167116) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 1105937) (lf 1400875) (lf 1400875)) (lf 69823216672815) (lf 1761367)) (node (node (lf 7896026205551489900678) (lf 811091) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 26941189365801) (lf 17046683665) (lf 26941189365801) (lf 26941189365801)) (lf 55531042021443) (lf 12839492372788972978204)) (node (node (lf 14832345237) (lf 3162371) (lf 14832345237) (lf 14832345237)) (node (lf 1499191) (lf 131953878499386) (lf 1499191) (lf 1499191)) (lf 119311039013061) (lf 468429893160960036))) (node (node (node (lf 7379454313395251101828) (lf 4501501009324950700074) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 25841275035683) (lf 3244399) (lf 25841275035683) (lf 25841275035683)) (lf 1548349) (lf 132505178579145)) (node (node (lf 29138736029715) (lf 69826438324271) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167022243) (lf 14227767303) (lf 129205167022243) (lf 129205167022243)) (lf 140200551866543) (lf 5973401685)) (node (node (lf 88520954912905) (lf 16577650871) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607913) (lf 139648178307096) (lf 132504104607913) (lf 132504104607913)) (lf 125908377247941) (lf 139103053717709)) (node (node (lf 10671579287) (lf 3260685) (lf 10671579287) (lf 10671579287)) (node (lf 105015642742935) (lf 125357748158536) (lf 105015642742935) (lf 105015642742935)) (lf 12175256455500821782594) (lf 1892455))) (node (node (node (lf 1679493) (lf 1071985919098699946) (lf 1679493) (lf 1679493)) (node (lf 100617059360931) (lf 11274616837) (lf 100617059360931) (lf 100617059360931)) (lf 106115557187765) (lf 14295916739)) (node (node (lf 99516339658901) (lf 131407411994831) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992683) (lf 17046683655) (lf 12684992683) (lf 12684992683)) (lf 106115557171377) (lf 14564368537)) (node (node (lf 10404224882845128286226) (lf 8389615725) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12282405043) (lf 102266661453876) (lf 12282405043) (lf 12282405043)) (lf 113812943986883) (lf 14765719760)) (node (node (lf 10805813401) (lf 3211553) (lf 10805813401) (lf 10805813401)) (node (lf 31339772715033) (lf 126458199326806) (lf 31339772715033) (lf 31339772715033)) (lf 1053962173263995074) (lf 131407143526599)))) (node (node (node (node (lf 1597603) (lf 62129454227529) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 3178813) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 101716973658265) (lf 131957099724906) (lf 101716973658265) (lf 101716973658265)) (lf 15906611405)) (node (node (lf 927837191354318982) (lf 139104127639781) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160359) (lf 15435874309) (lf 128105521160359) (lf 128105521160359)) (lf 1564735) (lf 121510330785941)) (node (node (lf 100615582834835) (lf 132507057856721) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 14630469649) (lf 11879702699) (lf 11879702699)) (lf 15235326147) (lf 120960977551514)) (node (node (lf 6241394717) (lf 17114775742) (lf 6241394717) (lf 6241394717)) (node (lf 103915996995749) (lf 128655075131446) (lf 103915996995749) (lf 103915996995749)) (lf 3837319128084159971396) (lf 15772475619))) (node (node (node (lf 1122439) (lf 128108474212521) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 3211601) (lf 125905692565667) (lf 125905692565667)) (lf 105016045559979) (lf 16040714439)) (node (node (lf 5570224147) (lf 9298226494919463764140) (lf 5570224147) (lf 5570224147)) (node (lf 58827831861283) (lf 11274616839) (lf 58827831861283) (lf 58827831861283)) (lf 106115691405495) (lf 423386749323591702)) (node (node (lf 31338296188951) (lf 2023651) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446953) (lf 100065759117336) (lf 62126769446953) (lf 62126769446953)) (lf 55531042086981) (lf 16980353243)) (node (node (lf 2214846487) (lf 3227907) (lf 2214846487) (lf 2214846487)) (node (lf 279253966913945622) (lf 116561118134336) (lf 279253966913945622) (lf 279253966913945622)) (lf 8560262142083443769540) (lf 128108474425509))) (node (node (node (lf 237573) (lf 4501501008774590709802) (lf 237573) (lf 237573)) (node (lf 56628003282983) (lf 3252619) (lf 56628003282983) (lf 56628003282983)) (lf 33539064504365) (lf 1728595)) (node (node (lf 46731190542357) (lf 110621361578709332567638062) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944579064422562) (lf 14630469639) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7084410014100092207262) (lf 5973401625)) (node (node (lf 101715631349897) (lf 729145) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827497287824) (lf 105564391079976) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8412670172895966150788) (lf 69825364451415)) (node (node (lf 1318945) (lf 3211535) (lf 1318945) (lf 1318945)) (node (lf 9076653869361651925142) (lf 138551887888456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 120410416455883) (lf 495453140528414758))) (node (node (node (lf 918828892453732484) (lf 68726792478821) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6715398561535624495238) (lf 12214255621) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 103916399665325) (lf 14430134419)) (node (node (lf 6641530511650192507012) (lf 140203773452495) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906250925) (lf 11274616849) (lf 15906250925) (lf 15906250925)) (lf 7121298999747529801888) (lf 1794139)) (node (node (lf 120407194837147) (lf 68726792364093) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550856883) (lf 117659824472116) (lf 12550856883) (lf 12550856883)) (lf 127007486189767) (lf 14497218720)) (node (node (lf 1335331) (lf 3227941) (lf 1335331) (lf 1335331)) (node (lf 35737953542169) (lf 139652339056726) (lf 35737953542169) (lf 35737953542169)) (lf 7315497035) (lf 8781695141208057757862))))) (node (node (node (node (node (lf 548883) (lf 62129454243941) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 3162411) (lf 2886000675) (lf 2886000675)) (node (lf 4362543145) (lf 138553095848026) (lf 4362543145) (lf 4362543145)) (lf 7315497029)) (node (node (lf 647199) (lf 68727060930661) (lf 647199) (lf 647199)) (node (lf 1384489) (lf 12885991488) (lf 1384489) (lf 1384489)) (lf 106115557138605) (lf 51132995625029)) (node (node (lf 17044108140563) (lf 9372026984762365821102) (lf 17044108140563) (lf 17044108140563)) (node (lf 1433647) (lf 12215001142) (lf 1433647) (lf 1433647)) (lf 869298094524989600) (lf 52232909905995)) (node (node (lf 120407194820755) (lf 16980345020) (lf 120407194820755) (lf 120407194820755)) (node (lf 6863008549520194945170) (lf 131953475846196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 127008023109831) (lf 6778806339))) (node (node (node (lf 303109) (lf 7584161865) (lf 303109) (lf 303109)) (node (lf 55528894275619) (lf 3178821) (lf 55528894275619) (lf 55528894275619)) (node (lf 864792845495894168) (lf 139654889193596) (lf 864792845495894168) (lf 864792845495894168)) (lf 7449747535)) (node (node (lf 663569) (lf 139104396091621) (lf 663569) (lf 663569)) (node (lf 128104984289417) (lf 16107217008) (lf 128104984289417) (lf 128104984289417)) (lf 35738356211743) (lf 121510330671253)) (node (node (lf 100615985488019) (lf 8892402629997261095088) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 15436226662) (lf 12819226795) (lf 12819226795)) (lf 15235375299) (lf 68725718605909)) (node (node (lf 10537361557) (lf 8523849841) (lf 10537361557) (lf 10537361557)) (node (lf 101716973625493) (lf 109963645616186) (lf 101716973625493) (lf 101716973625493)) (lf 114912455614661) (lf 8634112179769926238370))) (node (node (node (lf 40134926082057) (lf 1080992019110232232) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229502117) (lf 3318163) (lf 125906229502117) (lf 125906229502117)) (lf 105015911276699) (lf 114912858317001)) (node (node (lf 14161191059) (lf 69826572574823) (lf 14161191059) (lf 14161191059)) (node (lf 129204361732267) (lf 12214919222) (lf 129204361732267) (lf 129204361732267)) (lf 106115691372703) (lf 972895731106496662)) (node (node (lf 3246879176145877762056) (lf 1728691) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 132503030849709) (lf 117657945423896) (lf 132503030849709) (lf 132503030849709)) (lf 125907571876035) (lf 139103053766861)) (node (node (lf 4228112407) (lf 3350935) (lf 4228112407) (lf 4228112407)) (node (lf 101717107957927) (lf 128655746220096) (lf 101717107957927) (lf 101717107957927)) (lf 8560262142083443753096) (lf 128108474179749))) (node (node (node (lf 630829) (lf 131407411962059) (lf 630829) (lf 630829)) (node (lf 88859811084653856798556166) (lf 1106053) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738221977645) (lf 6107619411)) (node (node (lf 83418980840616371454885892) (lf 132507192090799) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7315267629) (lf 15436144742) (lf 7315267629) (lf 7315267629)) (lf 2398355985748246003744) (lf 14564384981)) (node (node (lf 7969822186296669536392) (lf 8523833451) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187603) (lf 125355600674856) (lf 3557187603) (lf 3557187603)) (lf 47834058006599) (lf 69825364418591)) (node (node (lf 88521357631641) (lf 3178773) (lf 88521357631641) (lf 88521357631641)) (node (lf 35737953558581) (lf 126458065109076) (lf 35737953558581) (lf 35737953558581)) (lf 120410416439491) (lf 131407277777123)))) (node (node (node (node (lf 1335429) (lf 7584161895) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 3178801) (lf 11476967587) (lf 11476967587)) (node (lf 101717107974313) (lf 131956697071716) (lf 101717107974313) (lf 101717107974313)) (lf 14832738507)) (node (node (lf 1695889) (lf 68726792429613) (lf 1695889) (lf 1695889)) (node (lf 3837174995301750325284) (lf 14228168788) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 139101174472861) (lf 414379549934633028)) (node (node (lf 47830836387863) (lf 4169459615997977296944) (lf 47830836387863) (lf 47830836387863)) (node (lf 3154468903) (lf 12886089792) (lf 3154468903) (lf 3154468903)) (lf 5570601027) (lf 4501419935184131276826)) (node (node (lf 981871590655615122) (lf 8523735135) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 29140480991253) (lf 105565330604086) (lf 29140480991253) (lf 29140480991253)) (lf 8486466157489772093574) (lf 6913024035))) (node (node (node (lf 1351813) (lf 128108608659657) (lf 1351813) (lf 1351813)) (node (lf 55528894341157) (lf 3227975) (lf 55528894341157) (lf 55528894341157)) (lf 34638576115755) (lf 7449731143)) (node (node (lf 1712273) (lf 139104396091565) (lf 1712273) (lf 1712273)) (node (lf 8560118005452542083208) (lf 17046741118) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823216705591) (lf 972894631594852500)) (node (node (lf 6715326495144419672198) (lf 1007715) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040583343) (lf 16107315312) (lf 16040583343) (lf 16040583343)) (lf 55530236715075) (lf 68725718556749)) (node (node (lf 12684894365) (lf 1024113) (lf 12684894365) (lf 12684894365)) (node (lf 828761849185206420) (lf 125356808634426) (lf 828761849185206420) (lf 828761849185206420)) (lf 114912455614601) (lf 59930162274341))) (node (node (node (lf 110512261243017) (lf 59930564976683) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412526040113556504708) (lf 3309933) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 855787295844155546) (lf 132505178595529)) (node (node (lf 12013756563) (lf 61030076833871) (lf 12013756563) (lf 12013756563)) (node (lf 102816082649251) (lf 12886007872) (lf 102816082649251) (lf 102816082649251)) (lf 105015911309487) (lf 1108003719927611542)) (node (node (lf 119307817394327) (lf 17114783927) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751766697) (lf 128653061865496) (lf 106114751766697) (lf 106114751766697)) (lf 117111747322053) (lf 14832803997)) (node (node (lf 10805829787) (lf 3178765) (lf 10805829787) (lf 10805829787)) (node (lf 101717107859607) (lf 116561655005256) (lf 101717107859607) (lf 101717107859607)) (lf 50033081278531) (lf 1044961022799544484))) (node (node (node (lf 1679505) (lf 1071986469458690218) (lf 1679505) (lf 1679505)) (node (lf 100617059377319) (lf 1187973) (lf 100617059377319) (lf 100617059377319)) (lf 68723570810909) (lf 6107586579)) (node (node (lf 99516339626131) (lf 140203907735759) (lf 99516339626131) (lf 99516339626131)) (node (lf 3984766962290204688420) (lf 16107233392) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 106115691389105) (lf 14564384921)) (node (node (lf 50031738724379) (lf 8255266875) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840803) (lf 138549740404776) (lf 3959840803) (lf 3959840803)) (lf 56630687948871) (lf 14832836769)) (node (node (lf 10805829785) (lf 3244315) (lf 10805829785) (lf 10805829785)) (node (lf 35737953558569) (lf 139652204838996) (lf 35737953558569) (lf 35737953558569)) (lf 981897982156300482) (lf 135805324288199)))) (node (node (node (node (lf 1597575) (lf 7047274537) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 3309873) (lf 12013854883) (lf 12013854883)) (node (lf 101717107875993) (lf 131956831289446) (lf 101717107875993) (lf 101717107875993)) (lf 15906513101)) (node (node (lf 1433759) (lf 139104396091627) (lf 1433759) (lf 1433759)) (node (lf 97318121824421) (lf 14630821978) (lf 97318121824421) (lf 97318121824421)) (lf 9298023808194401632412) (lf 119311307530437)) (node (node (lf 47832447049751) (lf 132507192074449) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468967) (lf 14228267092) (lf 7449468967) (lf 7449468967)) (lf 13356277955) (lf 120960977617098)) (node (node (lf 4093878299) (lf 140204310388927) (lf 4093878299) (lf 4093878299)) (node (lf 270245118056103956) (lf 119858981978166) (lf 270245118056103956) (lf 270245118056103956)) (lf 40136939708425) (lf 15772459235))) (node (node (node (lf 188423) (lf 128108608430249) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 3244363) (lf 99517145063587) (lf 99517145063587)) (lf 4501284810151336165402) (lf 16040730831)) (node (node (lf 3422724115) (lf 9298240007368016167084) (lf 3422724115) (lf 3422724115)) (node (lf 58827026571307) (lf 1187975) (lf 58827026571307) (lf 58827026571307)) (lf 69823216672799) (lf 52232641470487)) (node (node (lf 7896026205551422750854) (lf 811059) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737416622121) (lf 17046839422) (lf 35737416622121) (lf 35737416622121)) (lf 46734412161093) (lf 12839492372788570325020)) (node (node (lf 14832607389) (lf 3187075) (lf 14832607389) (lf 14832607389)) (node (lf 30239992635415) (lf 138550948364346) (lf 30239992635415) (lf 30239992635415)) (lf 128107132035269) (lf 486444291670442020))) (node (node (node (lf 237585) (lf 4058770143806306730026) (lf 237585) (lf 237585)) (node (lf 30239321546787) (lf 3285391) (lf 30239321546787) (lf 30239321546787)) (lf 35738222026805) (lf 16174948557)) (node (node (lf 46730922074131) (lf 69826438291535) (lf 46730922074131) (lf 46730922074131)) (node (lf 837765199746654370) (lf 14228185172) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551866527) (lf 48934106603545)) (node (node (lf 101715631349909) (lf 1144050110474928310) (lf 101715631349909) (lf 101715631349909)) (node (lf 7084346957107568115856) (lf 98967321215016) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7822338331541218279556) (lf 139103053717661)) (node (node (lf 12819095707) (lf 3293453) (lf 12819095707) (lf 12819095707)) (node (lf 135802505322663) (lf 126457259802696) (lf 135802505322663) (lf 135802505322663)) (lf 12175328513094859710530) (lf 56631493189671))) (node (node (node (lf 1417373) (lf 1941613) (lf 1417373) (lf 1417373)) (node (lf 127005338427555) (lf 11275378728) (lf 127005338427555) (lf 127005338427555)) (lf 106115557187757) (lf 14295916691)) (node (node (lf 117108525703317) (lf 131407411994799) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218155) (lf 17046757502) (lf 15906218155) (lf 15906218155)) (lf 106115557171361) (lf 119311307448473)) (node (node (lf 10404368998033204142098) (lf 8389501021) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550840499) (lf 105565196386356) (lf 12550840499) (lf 12550840499)) (lf 118210990497987) (lf 120960776274080)) (node (node (lf 12953329821) (lf 3244321) (lf 12953329821) (lf 12953329821)) (node (lf 3825655849) (lf 128657222615126) (lf 3825655849) (lf 3825655849)) (lf 1053962173398212802) (lf 131407143297191)))) (node (node (node (node (lf 873787397950718084) (lf 62129454227497) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 3277117) (lf 1351717) (lf 1351717)) (node (lf 106115288604825) (lf 138554169589866) (lf 106115288604825) (lf 106115288604825)) (lf 8707854109071898132676)) (node (node (lf 1187857) (lf 130307900350669) (lf 1187857) (lf 1187857)) (node (lf 101716705222821) (lf 15436128358) (lf 101716705222821) (lf 101716705222821)) (lf 35738356244535) (lf 117112149942421)) (node (node (lf 118207768879251) (lf 132507057660081) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 14630920282) (lf 11879702695) (lf 11879702695)) (lf 13624729795) (lf 990912328639266970)) (node (node (lf 4093878293) (lf 17114710206) (lf 4093878293) (lf 4093878293)) (node (lf 103915996995733) (lf 131953610063926) (lf 103915996995733) (lf 103915996995733)) (lf 3837283095438648967176) (lf 15504007363))) (node (node (node (lf 1237127) (lf 132506789159081) (lf 1237127) (lf 1237127)) (node (lf 125906229436579) (lf 3342673) (lf 125906229436579) (lf 125906229436579)) (lf 105016045559963) (lf 1071971074416656582)) (node (node (lf 3025491222364862709779) (lf 9298240007367613317292) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 10994520702001000833058) (lf 11275395112) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691405487) (lf 396364601467912214)) (node (node (lf 48932092846103) (lf 2023635) (lf 48932092846103) (lf 48932092846103)) (node (lf 91880723694654925561987088) (lf 102264782405656) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 97926090784102505085681668) (lf 14832853149)) (node (node (lf 4228128799) (lf 3260675) (lf 4228128799) (lf 4228128799)) (node (lf 252231819058266134) (lf 117660629778496) (lf 252231819058266134) (lf 252231819058266134)) (lf 7969930299079227113608) (lf 130307497681093))) (node (node (node (lf 368645) (lf 131407546245323) (lf 368645) (lf 368645)) (node (lf 56628540153895) (lf 3187075) (lf 56628540153895) (lf 56628540153895)) (lf 33539064504349) (lf 5839167571)) (node (node (lf 46732801155093) (lf 110621361578709332299202606) (lf 46732801155093) (lf 46732801155093)) (node (lf 1417261) (lf 14630838362) (lf 1417261) (lf 1417261)) (lf 9371810785588751483038) (lf 5973385289)) (node (node (lf 119309428072601) (lf 8523849851) (lf 119309428072601) (lf 119309428072601)) (node (lf 1466419) (lf 109962437656616) (lf 1466419) (lf 1466419)) (lf 8412670172896167501956) (lf 52232909938719)) (node (node (lf 35736342749209) (lf 3244303) (lf 35736342749209) (lf 35736342749209)) (node (lf 9076626847213796245654) (lf 139651399532616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 129206509478091) (lf 4058752127208773959718))) (node (node (node (lf 253969) (lf 59930565189709) (lf 253969) (lf 253969)) (node (lf 8486285992611741450374) (lf 12214902838) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 103916399665309) (lf 14698569923)) (node (node (lf 7822122132367603810436) (lf 140203773452463) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992677) (lf 11275477032) (lf 12684992677) (lf 12684992677)) (lf 869299194305118384) (lf 67626341212251)) (node (node (lf 102814874558611) (lf 563017030879117372) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388643) (lf 119858847760436) (lf 12282388643) (lf 12282388643)) (lf 127008023060679) (lf 120960776274080)) (node (node (lf 2617548835) (lf 3309861) (lf 2617548835) (lf 2617548835)) (node (lf 4362543157) (lf 125358956118106) (lf 4362543157) (lf 4362543157)) (lf 5436448837) (lf 9076843046387410583718))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aa45528d191a862a3268ccc4314f2009c012874d130e11541cc4c4394d6008462187510ea601f4683c8af1a0312444c24c4394d600844c38983142b124c2488d8293831e2c4078c6085331e5c4a4405d820a04fc548805d053229f44aa8405004e00946c3839485331014693405d80ba29f44e08a85020a29e454889551a3e13245568a6b14c6131c262809d06ea10341ef8021142a102c53a826b188626ac4d28aa5155219441aa848b07561b3c14c8cb3125532ee122883b0f2e22543e64a1580ba29f44e08a85020a29e454889551a3e1324556813f004a008c4d28aa9028e077465d49c188122a4402e8a7d12aa04fc0828d18827b1974367405d820a04fc53c8d01150a0fe45488a6b004a008c010805d128225444a68a9d155a34ac53a8147083207744d28aa9091626144c38507075a18741a781b500f90176082813f00ba2ab41fc8a91004a008c683405f8832352202ec105027e29e40868d01150a0fe4548813914d6298c02f805d14d200940118021028e07744d589a5154a2aa40f2848b13f2270450a8d1314ea01446958a9d1b1a346c12d834302793636402882b15121bb432c857f0b89344e20c8d129b0722b403e4d01952234041fc8a911a33009401189ad155a341e0a389991182341c54e88e91a322a9432e8d830d9d341e68c865d126a1b3c2b08d070fb5362e62189489b0700a401185610afe360c5444d8986ee11d41d54d8792723462695c25f1a5533de67b8a989b0b10641aa84fc9b07209c2d049e59492271e04489c713c9360623084349aff25144374d7d8cf21b224d4c5170b1504fe36e8a91135204fc5424d7b8e9a35e623d89869a2f22a403e413f820a345c55686e3151a04fc3688d7912aa29f46938a79134a353c5544d798ce21b224d4c105135135de2a987ca9aeb22a44964d73915a356a6b8c94f0992347a6b7c7830fb535b62b58d6b8f061f826a2c4bd1a8935a613987fa9acf0df4269844c9acb18f44954d638afe1fe26b0c32b0139357e2b087da8ec31d8446989949abb196441f83551255356e457807c935326a454847e5919a1f926acc74b1aaf153c3544d5586d20eea4d4cd551552345c4d48aac9aab1b4453580210dc61b945468a890ce21d3435486ad0a9e261c4c181b3060601f26a9c3770899345e4a686e31a2d35461be847b0899353e3a68d4d8916261a65dca6b14c61314263809d0042122c1ba840d0a0e0eac1ef82f9041a0a5c125835904fe229c328882d1976248a6a5c48b081a14026a4c3550a09351e240844c9a8b0df41ee4d438052009469b4d4191de34fe32889289a7b203c69dc78b0fb934e62aa807c9a6f197c3494d358bd61c82699c5490d5134c6459807c9a5f253468a4d2d91d2266a695c8171a3534a63aa898299c300a40128ce09a4f009c0128d2586c20e52691c4c318b534861ba89489a3f0dd420683dc9a3b205c1484d1b804e008c1484d19805200943498d17951a345633886e70d91344e1aa85069a1b19cc6864d1188aa141a687c5ed0e41343639c871a9a1723a44cc4d07901e20545528d0715113426246807c9a0f077467ec6ed19f9341601380250729340e1ba840f07bd34064a689ad155933fe453898499fb19643be4cfb8cba24ea67cc419048a0aaa67bc7830052009c3da4cf58ad21f6a679c38106fe007a501ca5d140533c61af893a99bf15fc66f4cef913a2612675c56f0d7618c43ed413d953a094c09e8111152233ac4028951104620ac54c8a890f2a33b62bf87fe99d7009c0118294945f29745174ce98f1624ea673c56b0b413396333875b0ade1aea671c40d19b13386330869299bf19c437486ca99bb23a44954cdb8dda1df266cc48b0a0d335e245898499ab0d8c230839099a71e34334893a99a314ec3da4ccf8f061eca666c5550d4a0ec42448ccb890e01f2664c96d198f198449d4cab8c1e32aa513c50d0bf617542a08a3314be289a662c7cf0f9a186c455807c99871f3c3e6861b0aad32ce31e8cb2998323fc31e809c997f0b5443a4cbd8f0a21e442a4cbb865e32e6475809c996f238443a4cb58f0a21f44294cb3865e0272658c78510b932be38b8cad927e2672655c611130532a647e8998994f1e6c4a44ca591de2662651c117022a314a650c0d30d21327e10f8390993b0e4464dc21f0fa132664a684d71345325e0698394992b062c38d4c938a6a1ec2648c1110779323e12f83ba991b18744364c8b929632263ce8948990f03643484c85801608bc6334c838e8e01f2640c48518bd31fe43788750606184403e4c7d8dee1aba63dc32b043931e61298c77843e087263ac9dd18e701a44dd89d098e3230c3ee4c6f936a002a636c7a30bda21ca635c0e118d3002c633c069136a297c4e74c6590361eca631c9db14be28ea630c56b0fb5317e45288a300f931762f5871698b70ddc23a844c98b325144a08c3c98af15fc3624c558bce14a2629c26104c631460058c4f811226e453089dc989b27740444c4b86d224ea624c9711275311e28e851910d9311620b8168988719ec33e801e988309b43ff4c3f824a1b2a61ec2730ffd30ee07c83ae987309143e74c379706203c5c34c35971e101c5ac4c3397ce203c5f54c3197221b645ca4c2f985a2e3c1ff8b72985b0fb41f98b76985730ac605880f181d30ae404881b182d30a60c6800d00f9) (ReplayFast.packedGroup 6 0xf4457f822d1606087c59587850da22c5c32f8e1913a20ebc0698e470d21274659583d115fe08ac111822d1606387c4118b170f0a197c70c821f0da20f944e88b331c5e2bec7238e359c7238d434885351c65391e3918e45815e02ac3bd49d18da22c5c71c865f0f0a2acc535809f10fa1ec4704853516261be457d8e330d221cc403489cf13a226dc4dd89b513ea002c08586bd028207044d881e49c5f056c20883b11c5e2c1a70fcb1b0dde387a71bc7231315387e1e88aff0456088c58d8e1f162e2bec57f882316561b4405780ab0dda2c4c29d8e371c69390e3918e418a561ac271fc25f0fc138f6331866518d138ee24f83bc9c731e1443f853d0f6138de391877a9c6b1e143d886950d1e21fc3318e33956629ac04f80d701ba31a2717c481161638864b78c4a9c330d7c1bb893b12de2c2a1e8c3d1164e087c5958785015a02a47108e2f055a09cc5838e3105662cbc66e8b3712ce26b458784191c662c0c3d88361104224ec58986ed0de63862719c0af015a21dc4964e318f0a21e440d87b09c5f1e1440288350f6221e45974e2187a22c9c10f852b0f5e3882716ca61137131d663a80889c57158435f4e2982221afa713c9e701cd38865958785015e02b40548e21165e20d449582ad0566337412982730fee0f9459b8b070b8226b45898b0f1c12106420f8b1716062bec37383611636388e08883be9c432cac3c287a900de01b44868e2087a32cac3c287a900de01b41e88b2f1c4322e44d789b316662c3c4c28983091611ec3a6873d16062c2c58b8b1f06c6332270ec36107791f7e42e88550bfa17521e8c7d5043e2cac3c280af015a02a4047808d10120f4443b887d110221fc3d78929125a2ccc460890b107e26144c187df1c360aa270ccb170cbe2c6a61dc0ad01560ffc1f68e01161d1f7e22a8b1310120a1c3c283e50fba1f6c0ff856b0aca2c6c3ef87430dd62c7c57d896d187624ec70c8b03081e12045838369161538664a6836106c62c1c5858d3789a6267261dcab314d6027c49c866f001626d44db89cf13f601a41188a0181b60e4a3efc7230da2386458b46a381be34da1e8c21f16561e143d480ad01521ec429587df162614ec58b86a307ca0aa412987dd07ca2cac05780ad015601bc03688c1119a24a459b88bd07a22c1c1f983ed161e336458143d187ca253c4cd84c907a22c3c1ff8409160630ec57d46a396561e1410f852b0fbe2c4c29d8b17015a02a435182a904a62802351cb2b0f0a087c29587df162614ec58b852f0f5202bc056806f00da388c4608929117a1a8c500ce210fc11a8e4668b37119e2344460821f03fe28045838e27093a1a8c20c841f16062bec1b08e1d0779389e4668b371c4b23044cf46a3811a022c24e84dd1c4a2c0c2408377130e1a8c1d84e25960e2acc535809f07120d8421183bd0dd6328c58d4a01850e2acc53583b5129e103c209826513362c0c5878a01093a134c4dd8b0b137225bc1b18457086a002c05a83929c471f6c710c56b1c3f1b9c58d4e1d956629ac04f8109021a314a3efc0af015a02a441f892b055a170446082530ac21f7a70dc2530fb9386639e868f0cc22c7a70bc3ff06c6115c1c84e1590ee333a709c9ad161d337605780ad19b9384643c8e089c1f273c0344e0d8cbe37fa705c87d1c1320846f94c6f936e31ba703c9a5166d38165938e038ad61aea700cdfd160d37fe06f86909bfb13242824dfb86c637e606f83929bef1e146fac87d1be714ec3d84df18d9e1b24376858a9bdf0ae415e870b0e1205bc0b985d30b9a31a2519ca5f146537b628c860d0ab937ae339871a9a5337a468488ad1a5137a64c389850eae35ca688c395072e0f946884d758cae35d26f3c0cb025d37962098de384e60ac2684c48f1a11378630b86130f95377e33c86710eb1377647682770ff5376e20983da9baf375c6ecc7511162260a6ebcd311ba537560fb87530ef1374e4c189850ea634226e8ccab0bdd373e4cc899d099a32ca6a1c5871a85373630e807d0ea622f26e5c6190aad37264a8867b0b0a371c3fc86cf11da23ac096809c9b8f00742c287f90ffe23b413e4dc58c3215726e1c8ed125537064748b269b7f01b403780af117a24b26dccdb5116222cc6dc4dbd8f2a1f3a6ddcdb5115e22b46dccc8300fa36de24789869b6b260c4c2848d190536ce2008db1808e051a6d7cdaf17ae20945b44daf901620345af4dad8cf21c8438b86cf01921d240c64dab83a207642814c838e92320a6d4c63b0c6624aa6d3c8ef0c9e24aa6d2c4c91339368e20f81f902d1368637c877c9b3f122c1d64d9d8afa1fe26cdc8ed1971366641987fa9ab706c430e8d5a9b2f0d5427f4d958a8e1f3a6c9c7710d6534ae6958a8c9b230d3c1594d8f84d20aba6c6c26b07bd361e4a383dc9b0715ec3664d4391d61fe2695c6d51a85346612983ba99ef2a8443e8a9898870bfc03e413f99ee2a7202ec10500ba044453e813f080a102453c8a851ae234ac5564a75936626c4621413f80ba044453e813f14ea253c68c8aac9443278452b8a209a5726ac4d28c43954a310c5544d27927a346e122883b0f9929d602e811114fa04fc0828d1b150a346455684c91a3e29e4013802500460e541cc814706be11540ee83dd07c6104c1298a75051a0ccc2814d199356269468c4d1b80ba04fc4d889b31a33)) (q (ReplayFast.packedGroup 6 0x394c59789b3161e38044a588f3133a3694595849d09862c1c58583691cfa0ef41dd810501660584005841f137a2bfc52e825b13bf277c0444e01962602ac054808d011e2c9c482856b113a1e5c35f87cb0fa2041442382a502c1273e4608b170cce1ad43688ab3015e02a404f8a6b15f61bec4e78b0f13662cbc733886311d23aa45958b271caa1a3c66487db0fba035c295850b0ac2082400585c1137a20fc52e8aff13be097404449cf9c6a02b40558dff1606122c4e785029b832c7c627875d166e02bc05686f30dea1d345898afb166638044d789b1165e2c3c76488051b813b264e7899f1ca723044748ea91ca5273e24e84c909862c1c4e78b0a9d8f15ac35f4ec5918223a47548b271cef20546304c4f963e199c6278b370d6a022c55b8723135626b44d28b2f161e2ccc3a68b171d8a1be457d8dff1cee2c0c67181349d8b2c5c368872316261a3c35d852b0a7615ac5918b270f2a229c761c82d0f9538d620483f9080a2c3c5838ce3160538163c9893a989f02bc056806b00de381462788051c6a2ccc3ac89af0de62cbc5898dc1925620546e04e35900a1b4405680a90e9a33744318b1716262cbc37c89b3101e20a457d8b0f164e2bfc6f28b07022239aa702cb1f0cce1b441f28c3b1606380466c8b07129e3a844cc8b0f081226cc57d8b2f0df238145894e0180d601bc599875913621bd45878e0115f5313e58f86670da201ac03786bb189e2ccc3ac89af13621bcc37a8b2f161e2c4c57d856b1cd22c9c5838def929623a44d0c4c91341313e33386d10d7a041435d8561156602bc054809f14d61c8c3a68b171caa1a3c06980b30a56142c6278b130b821be457d8e691cee2c1c587894f136626644ce8b2f1182238c75484d310722cac6648b0b164625b46f7836f1c6a220442a4c4f820a199c35a86d1156602ac054809f14d6164c2b585670df62c9c0b0894b1332267470288f3093a2cbc59589b312da2c3c385841b083e369426181c316062bfc5838b0b06c239f41dd800b04b6313a73cc94b133138164748e0490c702bc05688051cf101b64a2808d011601b427084e308f611444c2886305b10cde19b87b29d83022c55b83d31bcd33764028815104e2c9c66e8b2e9d7f19c462b4ebd8036062c70f4ebb875a0ec412284269d7304141de4eb7910e1ec275ac94d0d913ace32e89489d63127426189bb16153abe230897e9d5b097c1df4eab9656238c4944ea991d2238c593878b16553a9e4198839164e1e0c5914ea590ee25fa751c0f902d53a8605680ab1bf93a7e4618e9d8f161f6a74dc49d077532fe3d28cbe9d330d841c84e9786fa112a72fc5611cbd3a460698e909d2b09144234e93884203e42134e918a561aba747c22d199d3a3611687b490d321a42294e8b90ee1ec2744c0df07293a1e12f87dc9d0b08b41c84e8393562cba740c125082a05a26ffc6e31bfd39fe3ce886c99b302b405583e507e633645874ce3815a02ac6714d479a8e2c2a73ec7931c4139ee32f8e029cf324ac49688e9114e2c9c4048b229cef1b5432f80ad015639a472a8b0701be2c0c2068d710a0e2cdc2458e75934a2cca700c0ad01560f941fc8e009ce708b41cc4e71867a0a4a737c5610b7d39b636a8e6b8cbe1af2708c7851c21383636b8e0c9cd3044435e4e67815e02b447188971251399629d868e9cc7197c3474e618426252272fc8c10fb539763a187169cb71e1443c87b29cb320846684e578a561a4a72ac65f0d21394e6308b269ca30da4727c65f1275392e13c88029c8709e43ff4e418e7a261a713c6610d21387e2f8872098cf253436749d1919a1f6a4e7c11113770da41de49b98ad61f824dbc8cd0fb90f462068506866f2cac3c283d115fe08b4581882313a20cdc4db8455074a26e4587840d091611d45838b331616258443e8e210f6225fc32e8e429373274405780ab13622ccc3a6877a936f1b4470f83d115fe208c19b83e513a208b4581821f16561e144db8afb01f2104420d86f707622c1c5878b1306be251c1bb8e191616199c24f89b1163e0ef41dd8b330d720a2c3a18e410b4126de3688e1f07a22bfc19b83e513a21a141168b030446087c5958785156629ac4dc83b106be0dd470c8b070cd219ac08883bf001626ec14589b5028a26dc0cc8e2693731b4470f83d115fe208c19b83e513a208b4581822304562cac3c28ab314d6027c06989bb0222042c583840d161e26e40a381e10de62c4c633800b136a26dc4e7806910fe392629c87b098cf14bc2b185a093730f4457f89b913a127763348c6e93770f9436881431373011c3798b12866f274470f86b507a22bfc1168b03043e1b447258afb08160cdc1d583b306be0dd40698b0702220efc1458142866f274470f83d115fe2cac22a8e47066e2ccc4b0887d12fd0cde3688823043e08b458186b51c962bec20582230f0a2acc535809f01162adc2458481161e2c2c4b78e490de62c4c0238e4f075e034c0798147028604c40de8111160e319c2b585630ace2c9c005895313720f7c4dd825313ba0a4c19b808898cf011c41186d10b42168c2ff8c669c9f0d7c1ba8b071c9b044471d4e4b815602a40458ab701f20ebc0b0837b06ea04da724c66b1c5f0dc449d4c67881608b4581822304561b445598a6b013e122c58786f31626011c29781470016078463349d19c3e) (ReplayFast.packedGroup 6 0x35cc7a6c1f70a053d2e3c18be49e430a1c2728f111726164c78583e5083e2d1420c8b7b097226ac5f744b986c210ac58a8a8d15aa26347128f210dba04441df83bd062a26744a58be71e5e3c4c2b7856d1e9606fc25c4f4b828a050402680d5139638b6716800a9aff35fc2254a2994ba28a27a4c30b06120eea7a3c9af17d93c6e22a8f1981a60e4a785cf1117263c2c58b8a8f1e322d1408886dd07f23c6c1aa834f17d63d164d78bed08f63cde77589869e373c445c984ff0a0a115423a81dd16f63cdc1b083911e3a0efa78cca8f009e3c6478d4f4388f6261278ec21f1e393c6637c81f902d63c642804f41841e093a79fc217042a112a79ec9450f2e1e6c16c844a9e770d8464f82b29e7304445a24f37808a013c5a2811107f2051278cc0c11e313cd6179844a9e6723cc4d14f3184a60efa797c2610f1e1f72796c6530eed288646488cb0973022451084b898c7318c0444f2b85aa112a363c93f0d8d3ca62a387ca9e4f09146c44f0b9e423c2a792c65912593c8e2bb86c49e432f8478fc94d13393c7612982a89e23104c788894f1e173c2c5f74f098cb207dc7844f1b809e07e437c81689e273c4c3ed4f1988ea11e40804f178bd214a2788cf11133a2fba78ac66717c53c4e49a86be9e23104c7854f0f8cb224aa786c89910d93c2e4d589a517d62fb41aa847b09fd3c2645b892c9e0f15443e54d1788a6112c0d48c7e916f22ac68b48b5916a01ec45b4f05962e2a3c77589889e0706d44c34a2d94be28b2780c783118e1f7277fc27307b53bf613c83e29df701e403b88b89df31c5c18181a9195601f21f0c7950afa1ffa1ecc3e112820f626b4c9531ad13bde08886c09c871e844a98e429deb044436d86be9de713446594ef186520b62777c93307213bb63ab875500f93bae3a8875300f93ba603c807b09293b9e40487e09dcb0ebc1d581b301fd3b8e263812107b9330e6618ee180621f3a76fc7831be53b761b48edb893e0eea76cc2390f9935860208d609daf23c426a899a9dab0d2c478892a9da700b401886ae9da319e438d4ecf85f61252766c36306c22e32765c4db13393b260ec86ce9d83006c00e8cdc9d7f1c6c38e85250be13ac63c18785182931de63b8cce93b7297c4ed4e8d8a3217c273ac02d036635ca50aca9b142a2e02733c02d00621ac271ac0890232278452b89ec9be30d8c1c84dad89a60f8a679c361192130ee40387b096370df44a44ab38f062034746406f9636380403748638dd237c2037c06f1cea2cda0a9c78b119a3a1a047c3b11605022e1b083ed077901be71a8b2f00d619e4045808f00de1c8c4a68cf30e86399c4318ce3162e26746278b27093a23047548c3b161e1f6c3ee85610d8a1b3c750815309a60f4c6d689490a4e17c20a9c10504a602b4054808b156e2c1c09783f304be0ef4378815315fe24e458982b1156620ec5914c3b989e23044a6899d09922c1c3ed8c3b1bef158408286ce99e72ccc4a6806b1c6a2cbc33c80af0156022c55b808f00de1ce458b877d133a313c37686ef118223a475488e316262c9c59588151bee2c8c3ed85610d9e3a84760812f12921e645378ab7003e33cc6534ea18036032470f4e95819e0632741c0df0d2939f629d859c99e729bc55b8cf29ca7254400d8585025e1b3a71ace01135e2cca70cc53b0d29384e20f84fc9c031cf40354c3b933a30ec7584df192a23afa6c5c22d0729338e4748e7899bb0e1c4a4406b815e01ac055877c99a709b43fd4b0b808e0a424c0c0470b410f2e023839d8a56168219ec75d0d750cee36f868e813f2534362408d86f62522036c6710d8901ae58f80af015a0234045806b156e023c03787230da2027c58d86e70dda1bbc58b875916262bec3308ab3164601b4669894d133a0cec73388e91d52229c4968985165637fc581848b0902137434786911c3214ac069839d12861e643de8df107960eba19dc7230da21b9c58b86ed16261bbc57d86611c6a2acc5918cd3129a267466e808d011e2cbc6c58981113a2cac482896d0f2a37fc581868f0d2214ac29b852d01a6370457f833b008e0a5410f87cf07621fac4a38ec10d9d0cee19e833b161e38cc67184c30f262c1c6258b0a9b831e5412288310f9d362e3778afb0dce2c5c6c58dff1605362e4c28b2f091626cc5874cd38cc202340478b3719a6241c484889d0f2e25446ff8b03073a351e295868e99a7229c4c28dff1606122c709406d80da313e4a6899880db2bec33087230d1e14ac6ff8b03166e01b449e8951189e02bc05689290f963a543e8406d966e25a45378ab7011e334c3c08943128a1e543cc879b127637c400f80c902562c1c03683691a8d334e1ce8c4f914e3a0a1ceca6f156e26143e8839d047e362a559c6d11cc91a0e00c801d0d0529ae1b18392813f2c7c035806f0e46313c3ae875b0ebe2cdc6e0809f0eb1273e41c892c87731e143d9433787721f8a04fc9cf133e26644a7894b160e2c9c04f8863101e2cba04fcc3b093a2acc04f8a6b066e2cbc4d98b0f09862c2c4b8836919a633661de8ca3077530ee1f28c3b19b10cde05780ad1cce24a45958877114e1e2c19b8b2299b3336458149cf962e199c36889cf0df22c4c66e8e0107ca30ec5818cd9160e3a8458789b31ca62cba700cb1319ba2acc05580a9013e29ac72a868f01a614ac296853b1646))) (q (q (ReplayFast.packedGroup 6 0x297e5398a5e94bb2a7c52e4a579536295a523ca77148d28d65418a34944b2a5c5124ad392a63bf2567c4bd1aa10276537809c943729bc50d4a1994da286201ec02b007900ce5328032941300845044a67805e3d0202ac02b00a90146015805080a700ac029404b8142012a024c0a100910136050804c809700d40254049806a0122026c03500990276533809c802f005c04e4015802a0272009c0130139007e577801e95972b6c00f4ac795ae007a561cacf003d2afe563801e95772bcc00f4ab795ee007a55acaeb003d298e569801e94c32b0c00f4a5f9576007a52ecae7003d295e571801e948f2afc00f4a359596007a512cadf003d286e55b801e94332ad400f40938126007a048c091003d010e021801e8083010400f403d807a007a019c033003d2826531801e812b025400f403f807e007a034ca2500d1002e512800a940f289450c4089948e02224e1ca471385275652b89d4938b295c4e249bf94ae26fa4deca5d137927f652e89fc93d329744f449cd94ba27321b9ca6106e5278e5308a3493c3298450449d994be281a1b9ca1b06e502264f1808893ab2784044406993b201a24e9c9d300d127164ea80688017271400549c39386002a4dfc9bf001526f64de800a9f03203c5978aa7100a205c5b68245102a2f6c2a987cf12861e64577879b003e03cc3588945076206dc3e983030c3a01f2664c785199133360188ccc9443231c5104edf90163b7a6e4c0171b91371e00b8dc6994700dc6514c538072314a6adc0ab1ab53a863408ea09ca7005c7294ebd8d023af26e7c0431b9d26d601389b49dcf1e0c7734f0b8f2e3c2a50ac8a7142936fe0568dbe9383230c4e047e58f161f92780c8071e0134b64a58d2c9de7010c77943e1905e0f8277ec37f1df93de64a98f789dff254c77f4ee3882a3b8a747c80d1d1d37763d08ddc9983010c6604343814a0d0a65bc79d196d0d06052834083cb028c0f241e38146078a072c02501c9039e01280e6867f029419f4231804e08c2119c0270465046601b811884cf00e41334265807209922b8c03b0ae115ce01d85728a8300a42a04a278052289a29fc0290a7d190e05386428097008c025404980460122322c0a70c890136011804c81c700940714cb592c232d27a0c2f31e813c9e20c8f269353010c4d44dcb8062372a7bfc94f1b4937160188dc49bcf00fc6f34cdf92a2337a2c8c0430b21162602185888b1b010c2c6458f8086163a2c5c0430b15156e018855a80ab00f402a465b815e196a07ec02d01f903fe01680fe820300b40804359815a0d621abc0ad06ad0d76056835c83f702ac0fd4051807a0142029c03d00a532ce0218cb2825f00fc0974131807e04c209ac03f026904ce01f813285070104141427d808209f209bc03f026d155e0188556820700b4081435b815a0d6a128c02f04a10a060208280850b0104142427f808209fa2aec0310ab9156601885588abf00c42af424f805e093a125c02f04950936017824c849300bc1244e8d8c1a3a326f6c0311bd926d63c1878d0f1e002c11989b514be27ea7bec6dd1cd13de61be8efe9ebb01ec24d4f21809e05a26cdc5eb10e512e632385be854b12e456b8b17097e130404e82a51e420d546cd88350ca224aa782c58710051c1e3bd877503f21bea152c4b9097a2e4c2618bef15ae2c5c25f84c1013a12745f38f2106aa3de4278841909d22dec32889a517da2c5c54782a51ae61d4c3bd42a5934a2fb47be836115ae2c5c782892d1252262441d82a51eba1cf45f2830517d22f8c15a896719621c1c4ca4f7d91822334494889717d13de679083550972130c5f78b17151e3de44d28bed08f635cc4c24f7b8ad63d4a7bcc4791eef07dc2834f75912e26127b7c1f30a0d3d16492863712593c8625c84c317de26ac5f54f098bd61e7447a886c9973013c2e24c33808a0ac225cc4b906aa0d3c5f58b17151e3d1225ccb17151e30cc25c894b17de26ac4d28f2117d512e661984b9162e2a3c65c8bcf104e2fac6968bef134a3c8265cc4b9100a30cc56b8b17133a2fbc4d589a519722faa619c4b9100a2c5c5478be71ede2f3c7ba8c330cb23c24496850308f222da7bacbe7097220245f24f738afe1bb42de4f71809e05aa6a1c9511a853dbe40a84b89ac725446b14f6d92a225227b5c1a50a013da64a5899a86630b141984f678aa21f4a785c89f10da18343e544b9962e2a3c25c89ab134a2fac5f683551e153d963338be09ebf195c3bd47078e0e33a27aec8e711ca02726adc9851ab6261a79dc899113601f279bc2cd0895276e4ed80889e23177c43644b99e222e4c25c8bcf17de3c7c5f086d91e6e107c5a281111c4a3d7279bc4b9179e2fbc78f8be10db23c445c98ad7162e2a3c79b8bed135e2fac1aa84ff0a0a115423a81f916f62d1402983ed02223cec7128f5e9e6f11ec27f834f1e6d3d8e17b82d89ebb26744a58f5c9ec3252c4ce4f5f906a3d765f38f138ad63c4a74ec56b1d393d6e18c831707753d6606d846f07253d5e0d083929eab083c22549d780d2291c4eb4f538eba3d4633386ba9e9f249430b892a9e4b0d8408883eb077d32e65f6847b0a06196478781f11b8632e2790cbed1e1711ec7a7898489730a1c2728f111726164c78583e5083e2d1420c8b7b09722fbc58b8a8f1e422fac1aa883f134a2fb47928f4f88f6) (ReplayFast.packedGroup 6 0x7e43778e8093a31e2c4e851059fae40ac2468eeaa20719841b180d902e602fa880c0ab015e1df287fc74d130d43f601d80370d7d43ee4e4804aa1f30a541488309068543de39e8778a1eb1c44384817302de1c9463450f399de123c6eb50f19a12261a858c795216143be0f88502a1531c94347508f8db2423a05dca0d017642a2876c6ed0e9a19c484250eb81be362a874c0df0d25439e37987390ce6421262bc6ed18ad43963ed89350d750c3618683170525438e149829105c60d0a870c78f04b21f7286fc5190c1a156284ec82f213943762b5859ca09b413449d50db8cc21a3a86cc79112751a2634489d312761e444de50d78ac6432a86ac0d30d61434e33886e90d5143463ca884686170c2c1494a29945214fa867c4011bf143362a986aea19719a435d50c98cbe1aea83ec401140241f2863c5610a51431622a8392a18718e42f850c1912a1f2a85fc2f510dd42f64168795114e1f3285dc5630a2942e61bf87a5129142de0d380c301f942d612f8d549eaf0d8c7ab50b392a21b22858c82f1ac5361e4aa81251b0e402a857c45f072542b644e898a9eaf117c7ab50ab8ac2168a854c2c10875429e1108394a14b22743e84a0186c6117c50050a3896612c462650a1911e2b7a7f8c3691fe1427e29b85a496072c0c0098017002a298284ec7951aed426e2a98dbca133105484bc12512aa0f7284ac5d7147201a4558800a9d5b041475641bf838e06fc0a250938f0620343da47338e6627145205091802a291a847c6c10d7602f408c508d816619ac35e508b86a624b2011c025004601740a150898aa61f4a806c9552019421e0928166a10b154c35450839be23fe4840c22118d141fe2a686a8a0fb3fe4639507b8c5e1aea836c9db20da313283cc7430ce63be283bc785170941d606e8146a0e7261c4c288b3190541c629d85a0a0df20cc6b1506d9c1e14c4716506b8f121e1c71650698cc6199471650678f2e1f32832c21505ad351e3918d46a0c7197c5fe5061979a127c5d1505f86fe0e0455a505d92a6049482dc6f10afe1b2a82cc2790b0e40ea82bc53b0d25415605080a50529414e29d88250d1e24d4668428f861a0c5c14750518a2224ea827c9890e3611548274c878cca321a298c6630a621a3a827c16d0869402e4aa900aa09b1a3c3c0904b8a561f42824c53b0f71411e3c28bf6a08b094c4db50438e9236da820c7a5059621ba81fc36308be40f60708392a077005c0098040a073011c14950318f2a225481850378f2e22843e85035808e1692819c795206320b43e6502f845a37c2816c22d0f713be64c389831df21c6a815cc5f130940a629d8b78a04f1e3c628502591c21fe2811c4031ff30d8c7fc468b872a24d434587b4a043198c3328c6ea03f2094668501d824a059280dd0071276406633789bca02f224c0348a50a02b0af41054c3f92aa30fa809cb2515ca31d2808c22d1d21403e4158bd49d231ed47488394a01b19c4375900b824a1b22804c95500d9401e3c890058cda24ea801c25d04b23142800c21f1c2d3ffe3e787cb060209227fec8a712453fee09283dc9ff3117411483909feb22747fa8eed13053fde337866d02e231427fac8b30f2e261417f82f50fa221bc439854d0c7637427f9c4af191d3fc625783bc9fdf18f42c44fed8cea15342944feb86c63fa6333893a9fcf11541c849eb8f0a24ea22cc9bf13d50bbe115845906720ae41774fe582e631a27f1c6091c1d3f865578b3718422f346e9cfd70eae1d5462f8dd29fbf18844ed4b1f963e005c009801514493f762a0800b14553f6e3c18785180223cc6014fd986c624ea177c88105dd3f5e4c18987091e317a7eac78312753f4e7e9840707fe2d5a7e9cb5d08062dda7e8cfd107ee100c5b94fd196ae0fb45ac43fb88ae0fea7e7c96b12d22eb27e6c2c710e13f2e16a8d169f931af45a7811117393f1e07d848907593f167e28b5908162cf27e2c3f907ee2ce27e1cb9d10fa2e627e0c40b008e0a527dfcc1310462dc27dec8b700fa3eee2aa87d09f730ca4196821c9f6f09dc4014fb585aa3cec4374fb39e7621b27d8c87515d60b5a7d7c8330ff13eb64b2896117653eae021803f0d953ea64b18961180526de3c589b68947128c2578b8e9f473e8c7d3cc2110fa304a7d2c8c310a53e8e6108f9d18253e86758887d0f613e7e54b8a571f3b1e143d8487b90f6307443e8c0e9dc300bc7704e3f98262dc460d8ba30f0638fa7cdc02f005a0eba7ccc7a51f2f0de44a44f9592ca257c5dc4f938cea1e8c4a44f918a9e16fa7c7c79f0ff102a61d683b306f2092a02ac0a900a921ee43d888718193e36006800f070d2bde5cc8af716e53e2e00e821b0bde21d27c4c6af036a1aa27c3c37b0cee25227c2c12b07b93e0e4b1896517593d06178886e9dfb14642a48d509ca701e40c64dc9805e00b41d94dc78086010440146b992761f8435c83be9aa321b457588be95cf083c5734af7845a3352579c3af075a0bfc12543fb86c60fec7424aef8bda14a2575c86d05ee21d2573c2f304910fbe1b4849f07de323a571cc470f2e15542f7886c95bf08ac6674adb8f3e372256bc79f1b8d2b2e33d8e52958f1b4c73d401f954e007a561ca9315952afe5478ac695772a1c5614ab794fe2afa555caab15752ad65578ab6952f2a8c55a4a639516298a530ca7b14c1)) (q (ReplayFast.packedGroup 6 0x341cd801f1356476455752138022003c006839b003e26ac8e98aaea4230c8c1ac520f880a37e2906c011001e0034391873d1c4e2892905c41f14ed4826016802b03f21be40b152078daa3952902c5ff0c02398a901c1a3033e39528f4c941128e47a2900c6f10d9147fe0708690a3fb0044007800d0f0a1e0c54b88f3153d47ee3308dfea3f347dc8d88984a3ef0044007800d073647d68f6801ea3e7250474251f184de13141ec51ef8022003c006839b003e251c018802d0d621d348f6c9af155547a637786c8a3af08bc2338390a3671abc55f501b85a621ba1dcc7430d610e6e1dc8941073626645574f9f8f0a475a1cdc39b239d3b8625483ba87730e6c54391e111820ee41f28011001e00344a0835f128e25145368a650062008401788e911e223bc4718a5d013a2a8c3c581bb1dc21f4454d88090fba1f6c2b0899d093a0f140ec8a7f0d9e3cbc13183bd152604548ce4ee191e223bc04e81bb11c62a8c008800d001e23a452e878b11822514015802f10ee244448a8ee1153620247cf8ccf0fba094c1568a47203608b44b791b2a03725147708a9b10121e2c3ee8ccf03fe1f6c1af8a6d14ca0084678885510a6143c18786290bf631344ef89e3203617521cdc94107362abc8e988f111de02748eec4cd1339474e4a0899887370044007800d23a20e6c008800f001a0ee46a68983130e298443b88a7112e46c454d8aa30826453c523439ba3a60044007800d07720d7c39189a515561d3439e8a8f144a19848ee8aa30736229c4f58a9a87370044007800d073547761dc8011001e003444b839b930a0e6c8d88a61082a37fc52f51d38022003c006896712be25ac54b8aab146a225c7a14dc991c241ba3d5c93b0f561a3a1dcc011001e00346e48aaf23a2003c008800d07722afc018802d128e1d343584dc99b92474a8ebc6671f1b25b449d43b99b9225048ee83b9155e267426184c91f193a16261899c877347748eb8011001e00346e48a6106be2514018802f134a2aac8f48a4708060ee43e889851536115474243b990ee225c55183b923d7229c54d43b9845a0ee28f4c011001e00344d28aab23ba475c4a28073005600bc1aa91e5107e20d4154883b151629741298a9b0a761e0c3d889b70fba21dc54b88c110de3d0c19282d6a3cf07e428251e5805600bc8ea51d7928a00ac01788051dc22a6c41191d6a3c719642e351e1935a2aba8efc823045a1eca8eecdc9150e26b455791d3a3a647628edc1d902c147664a0899ca3a725044cc8ca511e2027426b84db1f19472e8e689989b93472c55791cf23962abc008800f001a474c6e451d794ee47561aa82b2a3a7122c8e8c9a51555473e4d68a86a397472c008800f001a25044a38945133a266446088e911e223bc4718a5d013a2a8c0ec878b0d921b3c2b0858b0b623b8454d88090fb5472e8e58011001e00341ba8a7f12820d7c016802b152626744cc88f111de027426681d303b22a1c0b083f31922297a8e6c8f111de02728e5c37514fe0ddc5418941093a12bc4ce8aaea3931fe43ff88ed04f9471e3c3878918dd47164a0894722fd421e016802b210d470e2b58e9ea383197c36b8e68a37f097c52351bd8fc2043c80151bb990e08bc11391b981c246de29e853518d146d647a8fb0a36729ec1bb8a34a363003c006848b08f60e1a8d7c1fb03a62672885c6e7221546b611783b8a357228444f807ca353097c3c683bf022a26f28d3c07900ee22f28d2c56b234720643f051a18ad63bd28cfc5210c6a16428cec56d0ade31428cdc491092601f2621c98513061f340db8c42a333120c2428eed00fa186c4c15197912a248a8cac65f0dae43a28c9c5170b2146460d58450a31f113417a8452857f0c3c10382bea31b354c22883271ec5462e12287cca3131ecc8c3c93707214616269844aa3070914450889f07560ebc0d9807c990b089c64250258f3a40928c0c78906ca24ea8bfcdcf0d8945f62308392a2f7106c6c4517983aa04ba18ac3bd062a0efa8bbc6690ac61afa8bac0d506ce0e4a69cc6ad0d5e06dc69c4ccb9f8e332a8b9c83d009e170a638c78b18e145c63e287c70c3d3ec64a28fb0a2df153c869516d802a005c01f516b83f205aa8b4c363219d459e47087faa2cb087c66a5163880640ba8b0c02d00621aca8afc6510ee945763cb890aa2b713d46ba51598a561aa28abc5551d85455605380a10b4a2c428a9c8a7130545463a687510e7a01ac5478d091779453e11688230771453632b877ea29707e420a816aa2930d4c28151478cc21c2a8a2c0c101f9450e3729034a2830d4c494513f83f2140289ecbfb220e2d4a89dc74d0e72301a89cc81b16cd44de06f8140a26b0814119513381be050a898c501063e0bec1ac501d83f24072897c6d52191407620a901ca25b07e43bc512b87fa37e2894c65f16c1449e1818494a24b16ac28b8558a24719cc39c86ac93cb06740f2476993ca1da2890c4551be1447e3a989869cb708b472d511d93ea0792882c45d07253f5e7eb87532209446e06986929bab255437386711baa4434364812b01f9446601a803915c208b4148511781a61bd4356406f815602bc037877a9a6322c46985115a0aa08b459051138a6e1672879d0f322231e5c44e802f00621f42887c02d00622a3c3a686b2a21b1d34885c6710d5944262aa865aa20f) (q (ReplayFast.packedGroup 6 0x267287bc455130d399e008800f001a399c54790f723f6289287bc00d001e004403a8a8714fe0f9c1b08e67151e3f8c555873d0dc6037c09c80711bf2321c348845508ce11a422b89310cba24d432f8663146a2b0c34a83950e361c5c0c485c903f648ac53186ed21ed48ae5368a650042386429b8a9b13a642b44de898b1546080443b885aa39f01d48e74e6780ea2a1c8f08011001e003409c838900ea2a1c733922593622aaa733c07300e21d347338987127e46cc24a91af133a1dec26a84d723a318dc04e4fe388d637e270cc6e11c312a4e31c86ce80eb01d45578011001e00345498a7b24364742549ca9314fe01d45578011001e00347f1922523a148a61148c7291a7234c4ed4ed3806200bc40288171da548961b08011001e00345239225245211ec008800f001a39048df8a2514e625a4663910ea4532a6c0188011001e003401787810fa2229c90f522587da0d8421584e50022003c0068823045a2694555847b244a28744d58aa7072a0e440cf847305da46b47ba8a96a44f18e4401522587da0d84006800f00222aac4119225045a2994010902d0f660e54288878918de035406c910f14e54896006800f00222aac43b8984a44702d40ba4fe380ea2abc4d28fe2a44312dc08683bca43b00c4017883b0fa53f8e5498011001e0034555847b1fc646fc52f5209806200b43a191f98ce61ac28f5c0df0dc629b40108dff0d26068c3028a1f88e6271450f51bf8022003c0068e41130e2894391874d23f62a3a7f1c41f152611ec016802b001a07e48b5850102c21bbc2608136952729fc03a8a83243a3f8c5398aaf0022003c0068aab221e07e4007800d0022486c53083ed12d612bc1b48a6d14ca00b40158021077a0eec08281612412058c20f8a8b0da21bbc5238a9304ae096c32f8117022a24ec4d58aa7237e265435d862f0ac631428dfca6d14ca00440078021001a1d743b28a25189a1cf483591eb1305443e0068011001e2afc37a910e9fc70044007800d15562abc257836907f23f8c55f91f9221d3f8e557800d001e004455583f9243629842578369006200bc37180df077648847f18a9b114e40cc3e98a5d107646fa910c011001e0034557921f9356007a7f1c39504a629b4532802b0022003c010800d005e07fc117822d14ee0d541568805107e20d45458a5d0a761e0c34986950f6240fc8108fe2a43b01d490bc9a5155d45ae016802b22d548561d784e90761482e28685d49853199c7be407580ea29fc016802b0022003c006802f185229841b0899f093a132c2668999189e252c5498137242a297414283bb077a097c0888a7714e6107c15484f302c147e637391f799222a4a8d9c93f133130a61cd802d005e0ebc1d884e9133d01d653f839b005a0044007800d005e01d42668c2914f63c7c549899d129648541d783b114ba106420d8475148e297c541825f022246c61b483be88e3271450f847098530044007800d00ea13346148f1f15853b4e6de8a9e985329fc03a8c290022003c00684cd1182267449e893f129629748d891b323ee2afc76986f50de6297c8d08a8aa3ef29fc1f68f2f03e21ad41b081bb14da2994008800f004200348fb91f914be04cc08880df03b60c5435f816d017e46728fcc02d00561be4545856b0d7e1f8c082825f241605828fbc3ed06c229b4532802d005600843bc87231bfe321c5398163020a0c548ce86bea36700c40168011001e003436886d5236546c6018802f100a20243e78a9a9cb721dc22a8988903f207c72d4f4381be45f2614c07523ba1974018802d0022003c006894d1526197c3338abf144a1ce4358407594fe01d44788329099623fc47d8aa318523d0c8fb92169e870e6c008800f001a25844b78aab243a28d2614c011001a003c8d8801e80eb29fc039800f013a23bc31e863b11fa23e414282d918523d0c008800f001a297455188c1073601cc03a91f723f222ec90e8a8312de485e008800d001e485a909c25f24260eea90ec4c308f6112a90dc39b005a00bc90cc48b076148561cd83e507da3e6a909c39b07ca0fa47cdcf9b14f547e63c5803100560044007800d005e1f4c402917f15561f444c2893d133a13ac27482a91d0e291a8fbc011001e00341b491f7098628d28bfc96119d13d0e1cd807300e200c403a800d005e3d0c0c684c3133a112c49e847b11761f427a1c65d0022003c006917f0e4225345128667152530a604e88f915460044007800d11de007c47e8a5d00ea01cc45c82d9185246c453f8011001e00348fb8ce912c225bc5558f43146947de1cd8011001e00341b48361146a29ec8f6c475089546c632e8031005a0044007800d133a2534549865f0cce2afc51286b10e8647b2614c09d11f201d403988fd0022003c551800d14ba18ec31e8a7f14de01c42618997150630a41b4896f19d245fe32e8a6f0022003c0068721144a199c3308ac3157e45fc36786eb025d0e6e0398011001e01d4006839b003e26cc4d58abb155e46c48fb91f92426485445c84cb099a23e404e51f78022003c006839b003e47be4d58aaf13663dfc55d51b18022003c006839b003e26ac55789b3157647dc53790f315463dfc008800f001a0e6c00f91ef151e26ac55789b3157647dc1af91b1130e1cf4512866112da484c90a84cb099a027447e921799d2297290ac00f0022) (ReplayFast.packedGroup 6 0x45ae03886dd14e610548b551618da21d348b052658f3a23dc80d5263947a498602390352476168292fc1d502614976489877aa4b720949254e6b8b161b3a250c10f1cd507360b884a1039939ae3af8e6aa4af2684018802b24ad496629d8980a4af16fc2e18659108549060239240a14b01c44aa839b001e025c09690a4a4ab04b41f1525388de036c1cc5251907e47924e6c9cd04fd493e7bf8070939b0cb44e6524d8e4e1a3a8b5c6f522d549163339244a49708b46c5893719a1492629787870f69491e532802106ce0d946375229a45201c2922c75d0d79490e3288922a48315942d0523f820a12741ee523991ca21b2918c65f0d7d48b64d7801ea2a30c841ad5111955e3e6e2648f1e9da710540928d4494ff04943778d7c94f7134c4d149a18022003c00689a1155626bc55389b1157601c44d28aaf0992253c018802f23961f443e7891113352686008800f001a01c41cd8a6d14ca00c4010802f22222a8c8f78aa714f6229c52387d10fa640cc7698a7f0f0224f441c8a5d130626145458455245a2aec7cd89a108f645445308a8306c625bc49d839301721f743ed82530aca15a41ed9003093a132421a8aaf038a2652916c93d23de2a9c03889ad155e32948e5922989b2136c04e515188aa0044006800f148e01c42728f9b08f610545308a8314be0d8c8679150a3df01c4008800f001a47ba912c1fb0ef94876195827ea42710548fec1f909f947de12983e2a39724f44ce50a584fe0f8a4d0c8c100e224f43cb8aa3119a26845574f9b80e20e6c016802f081a0eba53fc39b07ca100c7cd4a7b914e4872537c0df14bd285610481ff072101d63cb90a480e30e6c537802d0022003c006802f00ea2a1c0388a7b24722a9c8e58a9b076229fc53b921d142a489253fc011001e00340388a7b23962a6c91c8aa7245a01d45438a7f005e26c45559231114e2a0c8198369242629728e5d239154e48b453f8011001e0034914807114f601d4543839b005a00bc4d889ad075e2aac55792311506472c539841d148e338c85a8a5ca39729fc0388a7b001a003c0088075150e26c4555923115060da44d68aaf24722a9c916922923960ef40828111158625346718c4f194a238c8fe858b15461b3c4b78cfaa39701c453d807514fe00340078011150e26c4555923115060da491691cb24521bb48fb523d86da199449d523b8c46191291cc07513662a1a91bc52d18d148d629d8e09126a1a4a916c011001e003491651e383ba1dea8e5c07114f601d45438a7f0022003c00691cb06d2478c51a5231873600b4017922f89020ec28e5c011001e00348e5922d94fe01d4543849f146a01c453d91e3873600b401783b1090248928e5d22900ea2a1c006800f002226cc55389ad155e0e6c016802f00e229ec1d78a7f077a0eec0828ce314ba097c53b841d23c6297c0888ac3129a32942c586cc953f0044007800d0dc61b545398ac3153e25348e5522980ea2a1c1f98a7ea3a325344a451cf8cc21c9c348509f81b202fa840c8350ff538ee1b083e71c753f7e16984529ccf27f41194a9f8dde00b401581ef0246058a038c071239e2aba4e6c32510dd08961b083e71d71053619784e080e3399c539800d0022003c0388ac30dde25344cc899d044a0cbc4e68a9f029a048c8e8877c953f1bbc537802d0056058c36681ef1965273653f8e6714e60034008800f00e22b0c377836100ea2a1c1f3802d00563ae40b34225893a26720f1c2d309aa114a039c7230ef101c69188a8f14fe399c539836100ea2a1c1f380710df22a2c8e78aaf1fbe11a42108225094a3d241dd8263153e252c84081e313ea27dc4e68072a1030044007800d09ce26cc22b8aa7245a28d2210c36107ce129c08b83bc844b01d45438a7f07ce0d849188a8f0022003c00686d51cce29cc03886f9239e2abc7ef84691516197c1c48a6d14ca00b40158225139631342b386bb0d7e189408281150b3a168c29b852d00920a1c21081610ede42041c8845508d6261c555508194da2994010822984524202112c075150e29fc1f3836124622a3c36a8e6714e601c437c91cf155e3f7c2348a8b0cbe29b4532802100e627244e689db0ace1aec35f8625022a167429b852d13a638b42338225072111a6234903c80e71b545368011001e0084006807308aa11ac2338aab18e614dc7318723130d3f7e5458815104e2a7c6718aa680e71b541c9839101b229b453280211fbe38b41108225009201ca7efca6d004214b42b18e630b3a1684300922900910d063b285670d7501ce6399205213d01c61c480751cce29cc35a922f08420a1c9188a8f0022003c0068a7f06c22a1c1f389b3135a26c45538aaf1556478c545923503ba07bc8e6899f093a338c52e83bd0776045c1318071130a21dc4538edf153501c624e8389150e29b4532807300e2115424a839109ce13541718341013a3f7c5075235805a00ac007800d005e058c09b809703b2338c3be899f050a245c48d82aca46715ac2ce86410ee9478e018802b107e478a918ce6714e601d45438011001e0034342910f244948be016802b001a059c0b581d1026d43de3c18a5c9ccf01d45438a7f07ce399c391836107122a1c0398071006200b4008800f001a26cc4d689b1154e2abc55590f7130e1254916893f0d6237e4547522d994a3b5c04e922b89ae))))) (q (q (q (ReplayFast.packedGroup 6 0x340388a570e9a32144a38a1b0d5214ac8788d7318be007c7188a96a1e31d344a386ad0366261a038c74d190a22c44538071003d3de60068941128a0104021852b0b721ec43ff90f694ef00343d4890d0e9a32144a38041012600f450d898708aa0c0c8528a771ba6317c6408a61049e2aec7eb81b3146a3de435891630b720ab452350a58606251c45c8efb0a9e1aa435886f7210f0e7c07e504f8c1a17ba7ebc2fb06b53de64a386ad08aa0d7c069839f14c20ffc1c94f03835206326d2c5550d6132163a68982955f221c6674aa385e60b5a512c00d155e122c0498a25154610641ac82fd13092a8e0068a25155e122c0498a1b1a9a261453b82fd0c3a0d6403e88b9036a09141d94a258916261c006848b144a141c50d8da520562abc4c28d310c3a22e418083b303f21d3407f4a25801a122c50d8da520562a5c642840d156e26146988aa314ae2ad43c284c3146a0da44b78e410e9a28946638abe9b4b003450d80771dd63532642c48b0a0632140d88986990b0034557848b0126025450d902b243e2ad44cf899d12962412557c48b155e22bc4c24aaf89162abc4c34acf835a140a557c00d155e106450d8dbb144a122c7768abf0cc2261453b8d73114e2a5c0da8a57049625b43c28cf107612abe50d848b155e0d541a98985001a35cc4538f0301512abe006848b1ab6141a553c3ed1d312a8e0068a1b0ea635cc90f4a9f93562ad254dc79d1296200a53bc897003e29dc0068a1b114a3baa547c95110052a2e0068fd6950f14f429a8c8495071e7447087fc8bb333ac2b685d90a2929de4d789b31556353455d4a738cb220cc2e0462d8d7e18b435e439b999e2b7c1cd4a6f84ba0a3c3ee4a6d821e1af40e0814094cb478c0a049a184560e6e1118c68813b197c349822d005614d41ca8399126e0d9c90187b3137a0bb44e94071801a286c4d789b3155643c455d4031882612f47bc402d801a010401f835f06c20d8c55b8a35129e36b2015c22706ca0e52010c4c90023104c1ec400f82220502006c00d001e0044038802d14ca2abc8f789ad154e2aec010841324a10086007800d00222a7c5328aaf005a47bc553865913422a6c0158a5d10121e0c53b8a73148e008492b85610fb61dd44c7874d0e7a1aec547866114490086007800d00222a7c5328aaf135a2aec90d8a6113422a6c0158a5d14e6100c747822d2126181c0168a7714da008437986f9151e297c06f8535072a0e64923920305da383a015c07112a629dc5328aaf005a2a7c4d08a9b073600c40158011001e00348f789ad154e2aec32c8833243617042e38a610afa1bcc547865f14de23b447087f7013a2a8c263878512ce0f8c49d81d506c62b3c51a4a6f801e00340088a9f14ca2abc4d68abb2436298401691ef154e19644d08a9b1e1e248c1aa8877112e291c8a78aa294cb01c44a78011001e00345328da5157500b60168a8714cb01c44d68a8314c900b60168a9f221e29ba541c94f155d29be008800d001e297c4d08a9b153e486c5308a77005a2afc9048a250cce47bc553924f155e1d348df8969130611ec44b8a83154600be1b189ea805b2a2c54f8a770d6a29cc4d08a9b00e20044007800d0d0a197c29d8821005e253c4a98aaf14ba26b455d921b14c229bc0168a5f0df637fc391923294df003c0068011153e01c4017894f155e26b455d921b14c2268454d83e5082a104c52f8dd5148d00be4d08a9b0022003c0068a770a76197c54f8a7300e200bc3498a651576486c20a8a6f14c129968f78a65154d00be8f78aa7005e2a1c532c9ad155e3294914899c805f0044007800d13422a6c53b853b0cbe2a7c539921b249e2984557802d21d2297a016c00f001a004454f921b14c247bc553802d005607e40b08105005e2994523402f80e200ac017835505520f542824a6593422a6c4108a770a76197c54f897314e62994010822d080640b49248cd124b624bc49b878901b203844df87ab148218249228734953f0044007800d15562a7c4d88a869bab037c92d4a9f801a003c0088aab249e485a53bc00d0022003c5618011001e003453b91ef003d29de53989a1153601c40158011001e003454f8abb220e297c8438a77082647949288835151629743c190a5093a12f42648a83155e25ac4d28aab243637545308a8f06c6037c49d865d0cc238249068a2510ee413a852c00f0022003454f8abb00e2421c53b8413214a444455589a522c22aba888c00f0022003454f8abb00e2421c53b841306aa14140ee839b12aa0f74082802b220e297c539921b1baa29845478405226d429603889550736131c09683dca10f0044006800f005601c454f8abb220e297c4d08a9b050e208c2059087155e26948888aab0dce1bb490d8a8f1516298406f924aa10f003c008800d153e2aec03884c9210e42948b0d1cd133d4446008800d001e00ac0388abb220e297c20589a11536208c01689a51556486c8868a61151e08b406f8395073224dc49c83630f660bb48f55087801e00440068a9f157637bc0384a9fa3c201c44aa8f1f194a48a2539c0710022003c00686d1222229cc8b08ac3210e105454389b1136626b45558aa7155e2a7c88751618022003c006911114e61b5455f910f155626c48b58abaa22344443718a8ea2230034007801122c22aac03886dd1362269456191111575) (ReplayFast.packedGroup 6 0x103426483daa5cf12bc6aa52e5803208fc6f44e9987ce3a62971c38312914b864a692df8ce2252296ec0d507294b6e7468716a5b32b9c22552d7929e0df426983daa5ab0dd44aa812508220f7a953c01901f944061ba8de9257e00649444efd86c633a2762c0f91d5710741d74ea992962522753c20f0495391e240898a9c8b04946b84e3385aa21ba633c67918cd381e13583da9c03006408049bb893e26ea6dfc41d0dee03e47b84b3780322cda6ccc019042e2cde1068de896670d841df438d8f120e32597c94b11d23662595c52b0f612c9e3c187b09647006c07e4b1b8f061f7258bc679015d2c4e106824a961f222c7074b078f0620347434aff85660ac4106824e95f7147c2c5438d83fe1eca057c955163501be2a68efc80d739140378b170e7201aa037ce01166601bc70340ad8e5e14dc34740ab87e60f02047c0d3020a058a037ce0116664a9c723806f0156440437c8b130da22bec0478b27105a2c8c29d8e62811f2bec72380ab22021be4589806f0da238045998aff015a02bc49488770cbe3b7c59188950f8a2cac4b0917f0d2225fc1af80d3071a11540474aff8156440437c8b1300de15ac57d880511823aa43ed4afb80de02ac88086f9162602bc0568ec5125502ae3428e01166602b403786b522021bec4d789a5165e2cdc0558b27144f20cc4748f0e81572bec7008b33134a2cdc4d78b2f00de1a1488086b50df61b5c055880510723a9c41f8b2315fe3aac66787b115be088c29a853d1c66391c72a40ab95f6380459989a5166e26c458789af165e1a14880806f0d6a1bec2c9865f0dae02bc05680ab1e1e24b446088e31d5221dc5958dbf12c21ea43bd872300d61bf47bf8b071cd21a3c429862b144d4b4e4e38a490ed54b4608787670d794b3e2098efea0f718c483d4c958d023252966c23f07614b2e29587caa593251c33e92c781fe0ec2962c21f199d4b0e2548c90a58317b438b4e019c02391261ec83118794afe1d780c11bd14af6291858aa577148c2c852b987c60a741ee52b7912e260a95ac18b08a14ace06991cea2fb0d8c8be52b190fa1eca957c6d91c054ab628e855ca557062c38f4eab815e02b443b887d1d554aa628e90f6a54f26bc59752a58e4e37fa235c46b07254a8e36a9230a14f0d9485352a182d605a40608136900324f4400529f8816011c0a14d8b8806362a94ec95312914a6e07c86aca5331ed449b8394a32717148c985c6a52f227c2a5886d0c7a14a294ac4bd2526069c62d5293881a0eb222dc45b17194a461aa8924a3c320c48f0528f891e317a946c48106ee112a799c94b1e654a2e43c8852a5130f7c90e83dca50f06d46e59285803603fa941c2d510e549ee1d783ab036649ea940c377075649fe23e847f00f949f61bc879b075e0eac3e687cf0366186c93dc30300f931ee3d2885f060231ec68b527987060e1455b5277934649d649e886ea4e725042268453036e0bd403e51bda1ca1aec36088d7126a19a433591bca4df1e6c3e8526d8d0219fc55b526b8c3a06dc03e50198cda4062934c1a5031d3dce32c883312a215fc3768f7324d649b493488630aba37b430d926f24e248343bb81d10d9949c6475863ea4df23b4400831f124d49b693588330afe1bb432c8f7324d2218c6e2526b960e20cc2bf86ed0cb249a42e289510f2a42c46a187ff11da4834366812302520144136803ca4d3254433d86c4a4cf0dbc49d5257a49e1d4c7758d7324a3120c4c2524f930e260c2428d72a497317c2498986a48f1ac43e483b0a46b19643798774a4671b9c0365229906a487e13887faa4372234724521791fe132c4cd520d960e00540098017156d48261aa892ca3df1ce488551eba3ca2f2c4d68c26a3cb26948f1c9b117993b6e5e58bb71db62e827d8c37b0f3a25041bc8dc706ea0ddc7d886110a32147c3fc880304fa37048f0c835117d473636f9234a37f03e41d651bb8cb21dfa8d5c029004e1ee28cfd23d06d626f28cdc06914a222428ccc7ad230d460e07980fb031d45b657d8015002e004c52f516b8b8e467c2e1516191862e1289bd11107760ef412f8111169944465fa90b51755443e2dc8dcaa1e30ebc0638de8a197142c865400d801a4662665c00d19954296006919aa10f00348b64d31801a34c283cc00d235540ae006902a9ba700346e95073801a460a621c00d188534e60068d389df3003477c5059801a41ca6dac00d1b6940ee00690589feb003481d4fcb801a41e27dec00d1f793ed60068ff49f6700347da4fab801a3f2a049c00d01253de60068fb281230034048403f801a00fa04ac00d0129010600680409e7700347d54043801a010a6e3c00d1b8d356e0068d5a9ddb003477648b7801a22da775c00d1dd5345e0068d169b7300346dc4ee5801a3cea6f4c00d1dc9375e0068de89b9b00346e64d73801a35ca694c00d1a5136ee0068dd69a1300346844cc5801a36ea641c00d190532060068cc480fb003403e4c7f801a31fa62fc00d18bd29de0068c80943746ec72a4071801a25044a389450082010c50d8c8510ee1d340388a5721e242943ff8a5d210e202453b801f1ef21ac473a898694ef01c452b8a77210d429600690f100e21d3464289471436261c84385b90d6239d40d98c5f2149421e3a6898721e201c464289470dea43dc35881b3210d43de30d8558a1e3)) (q (ReplayFast.packedGroup 6 0x26bc5df8d7b17f54fa633893df17fa24fc9fd93e917f54fee4d88e85177d4fe622881d7031d4fde4a380fb07614fd623c847700f94fce4178d9ca7e3262c9f7c485090601f29f6c9871306121469853eb8b9a31d27ddc94300fa34c47dd53e9a49e375c9f3c4831dd931e663c83ba9d270eac74983b0a7cb460c1d853e3897a0f6a9f0cb63080e2efa9efc671134a26ac4d68bfb17f234a45df53dd9fb22df2957c75d255d4f6e3a686b30d5a1dfc33a86590ab14f6647288e700254f5e4a1893d18ad4f569ea8b67102e302a9eac80910462da2947cc1110462dba035c06b251d49ae035926aa4e701ac939527b80d649ea940c06b2501492e035924aa4af01ac92b524f80d6493a93ec06b24f92a2e0358a8a801b01ac0064ccb80d6332a852c06b2149421e03590869a6301ac698507980d641e2815c06b2055374e0358dd2a1e701ac87951c580d64712839c06b20e5310e0358c429a7301ac69c4ef980d63be282cc06b20b136d60358db4a07701ac81d4fcb80d63f2a7dec06b1f793ed60358fb49f6701ac7d94fab80d63eaa7bcc06b1ef100560358014802701ac009401780d6005a776c06b1dd922de03588b69de701ac7794eeb80d63baa68bc06b1a2d36e60358db89dcb01ac7724e7580d639d256dc06b15b5375e0358dd69b9b01ac6e64d7380d635ca694c06b1a5136ee0358dba9b9f01ac6e74d0980d63422662c06b1989320e0358c82999b01ac6664cc180d63302640c06b19010146035805080a701ac0294cb380d632ca03ec06b00f931fe0358c7e98bf01ac62f4a7780d629da9e9c809045e333c1768390a7a320cc47593cf8afa1ff29e6c06b1fea004c00b801500861ff29e5c78310121ec29e4c89710e14f1e03587450e8201f29e2c6710dd61aba9e1c9470cea19dc1d78237007d4f0636c8ec6a5631e1495853bf85fe093a9dec4530352063a9ddc30107614ee60358eed11754ede30d861d0d614ed6035824523161f3c30d927aa767468c9d8c937077d4ebe49e893f26d54eb63bc877d0c2a196a9d5c06b1e3e313c26b8cb3013e1b349d4c67d025d49fe035927ea74f0bfc9d2c1b7092d4e8e181830107654e8607a841b01514e7e0358c5f10dd4e7636286cf0de204ba848c06b002e42429cdc06b214a229c783530180d6254c1ef87ff26021fea9ccc63b272f19e43908c670e2e4e560d59318a72726bc4d88bc8a7234e3c36486710cfa03fa9c7c0c1025d4e364a089450ffe3e3c9c5c32d04f94e2635686b10de615629c3c06b0e961d3c03e519f9266467a9c2d385184e258c604538592be25a460353839846257c612538190e621b419482d6a6ff01ac00a8013002e28d29bcc86d26f221c29bec93d132e21b29bdc3f319b14de63d29377864e0b5a9bac06b2496260a9b9c9ad178d4dc64d68ba4a6df01ac4d28a8b17114db603588a71e0e310a9b5c06b0aa642143e587cf1f121874180807ca347097c8d153698f961f4c2e3879b009e09229b3c6390a3e17ba9b2c01d0bd20b629b1c06b0bca01f439f817d0e3533b641b8ceca6c304ac1f1535f84723ee29aec01b02614d6e47f89a2a6b31de43bd86ed0cb54c660ea9318a4e3161c3289270a6af3b7c5bc5355835a07ea9a9c9a517114d4641687fa9cfb1b7c4108e7ca69f20bc3fd534d834a1dea9a5c57b0d894d261fc8b72a68f0da44b88cc6a68b097c1308230a68707e43be52238e1e1c240e29222a68320fc496533f899a132c581533d86a6141a99dc7851c114ce67ce8b84a66f01ac492892306a6195c7758d09131104a60948090a66b21dc3208922a66712bc1b483c2a663046c048532f85e20d5a996c26f1bb54cae13682aea65309ec3fd532785fe112a63dc06b0bda17940c1818b00fa31ec04953258f6225dc34753238ad6202c6b7532196ea0da45b9531f8c1e17c257bcaf716b14c760ec84dca6371c8438b81ab03194c66064818ca62f01ac4ce930113314c560358013210d30ee3c18c3aa2c32e1c8b08b8298d7198c1138c6aa62709bc1ed53118366126a987c4d926154c3647c8998a61723ec4cd5309865e2412983c06b002a005c0098aaaa60b1644981c5c30b8a184c2ae530183b232ca97fc04f05654bf61968ff4a59304b43644ff580d63fd287ac97121e943ae20090eaa5171e8c94552c38ce24b228d6c3f125853e864258fa099e70fac6794aaf900e2aba7c2c8812359240e1c08f84900301ac0d3807c8ffb20043fe49019202026c48150f58cc243d28cfc937233d268601389a0950f009c5435297902e3a1a8cec03b2339400e01c9002a517176c94b4f4386c63d0a037c51d00dd3e2e4a28f8aa0272a748094fe38f0a4a2a36bc3fd1fc5128636b84a0a2af22a48ab4adf901a2b7a803c96d200d3f064158fc095af254456b50a1901a428297dc94d195148a64769228a0b7254482d4fb78f423eda7c2c9551f094a0e3d29282953723cc54d4a7f92aa29fa8f8c41323e14436373910ca30b0df48c24fed8f323fb2832c32520c92bee31c8afaa5531efc9544aa3841e2a8a8bcc0c922f14be62e186350b8d4bde03580150026005c52e52f580d600540098017157536766ce92f0a5e701ac47e8cc11ac21ffa92fc0c924bd4bc60358013002e00546e34d6180d635827fac0151fe94bbe10f852b0fa54bb62a986b0a5d713244a783daa5d3) (ReplayFast.packedGroup 6 0x54f43cd87c72a8637ac33985530aaa112421f81831292087403e87f127d253fc182834f108d550ea9e95152a821f1c3cd9517070600742ab95190c1a4a0c38e890108921fb410e55418f8e1e6c1c1809b003a19e405789490e2e1c6c4a885dd0892155c10e883d050554f600e953d2a7f177431995130ab154f6a9c953b8ce61c5aa9cc01d0ab615742dc95378c261dd2a9ac3ab0762107407f55338f0a1ed2a98cbe517d238c45f5552f903e2d82a96cbf317f238c45fb5517aa2e4fc6a9585dd27e154ae38e9529887e262aa8bc3832a2e1e6c3e395291bd619cc2a98555089210fc0c18ea9108e087403e829b060954a6a8b87c70f36134c1c1809b2a2254a441e8283043a112438e871b0c7646caa94c4c3003a155c30692830e2e19e49c9952798462fec5ee8c191382307aa92cbbf17922eec5e289c1178d548e5c18b7d170e54865c289c116f1547e1b083baaa3b2e244d78b86aa370d8464755198f8e1e6c1c1801d0aae1834309871d0c7e11242c687f30439545ea8888412a2b16dca89c5b90ee954464a58ca8aa1f1c5c339855d0ab6184c2d5863eaa1b074c3bb45b58b6a542e3098556aa130f941f683df2419541e4a886caaa0b314c1dd550380fa17947bc550183b2075422954ff86561382a7ec1d5019204daa7dcc190e4e3002a7cc07900f61262a7bc809163553d641c8d76a58319fc96054f3895612b462654f1848a10641d9511f901e1f6a6ddd11f1b7553be4a186c8a9db097446887dca9d707e4377841b29d2141c68983530ef21df46d0865700aa01f40da816aa9d31bbc0fc942b0cae1df283ac01520e9539e30986190efd53961a494e3898a1412a70c355106a0ac2635c53b1c723344643869518d61a3aa33c98328ce261a917c377245d537e3a19059130634c4a6ec1a91bd5519e6a690a5179a22b4a3354db9252248c18e82f110760d5aa6cc07d28563feaa6bc2372655535630c942a9b4319646d054d390764ed2a68c6f3295d533e4a4837906f6010aa66c945075d523e3ca826d291d532e3ca87f9100620c413e54c98f3a23cc6b154c78f2a20c4a62c2391985530e6bd86eb2535530612083b29447027c364858702464c5225dc089144612ea9e2c0f9278952fe3ca88310ff53f960b78fe4a97b05249c753f38f2a4fcaa57c795105e4daaa4fd2fb1efe267462794af09b2136c474945b0026527aa5dc37f012152e609286ef0d8e3c7c62784db196552de09294b5882a0f62a59c6e9269552c602982a8a95f136426d8016a95b09bc1ec54ab906e15e462c54a9882e526aa53c837279d51dea3b86b0a94b0d2415454a39e862d32a50c0170b0250ca9e7c8fd279d527e97a949d9366007aa4dc4db293304841ec508191d24202a4bc585008552560969434a9271b8c36f8b42a4ab136c92a5491a5fa1ffa61ec7951879523e41887fea8e3161c26384c528e152362c28802a917104c3665489897a1132862d0c51311521e1398413106a5202a42cd091311520e66f812b2881520698092cea8ff115c21a547d935e3092a3dc321125141d60098017156907860f09074a8f304ac33e86cea8ef14ac7185475898e35841ba840d098a4c541ef54738b0e51c600a945ca8df14ec992546d91ee23d498a546b91d623b498a5469979a519e4d98c24a8cb034c0a154639256248c17e8356a8c31b9c5f749fd93fa274aa2fc375081e3bfaa2ec5850b0e004c021545b84f21e8400a88fd1e0951660d781faa8af005c0098015158551561ba840f0d99514e4d88c18a8a309ec81d86cea89f20a45b4544d93920132a25c1b50602187403e5449836a03fa843c8f111de421a91dc5a124761692a23c0510b890d6e15882af05f20d6a989c375081e4c4aa22c07d0aaa1aa2a21c079035a196c3bb54418f421e7c01f4de99bd203fc03b824a9617102c585543f8ff609ec6ce543d85f20d62a1dc6350b1150e637a93870d5950de11f83aea86b23f447f9314a86719ec36754318af61b1a902c41f03f2059246ac37b06f22ad2469c8d511a5444e9029112a85f20d49044ffb81ea0eb2366c27312a60f7a363c6c70d99360e37c837512aa4b540928ffb1dc6360c6b0542d8e4e1c3aa15c489090e01f2a13d4270e3550a63398deb284f1c5c0c185e500f950964a1887515d64192a11c67f0d022972a10c4831e6d507e207837524f55076a0d8b4107e62cf2a0dc40907f22e3aa0bc96f12da2eb2a01cdd72806505aa0cc45508ae359c5d85417930a260ca0ac7552149504e17a82daa6b7254c26c935aa82307bc26d812103b510de21d843706de0dc4232846318d1503e4a186750cee154c561940d84721f3aa05c74f1dc9502611b83aaa80f261c4c19403915a42927f7c7fb1fde1ffa9efc23f0fa135ee3388d7b27be2ff26bdc6711af62fec33b86751586500c4d78bf9280b24fc8d988f111de477400a54038ce235eca00cbfb27ff26c45df53fd80a216fa168c2d1002935ee3388d7b1ba62efc4d98bf927bb225c6424d7b8ce219cc5f88d7b175625c432e8bf727fa2fe46eb874d1306229c4568bf3214a1e149ee53fd8ce24f7c5fe893f13662efc3a68983130e342430b899d27f713b43bd53f7842a0b6c04d8fb910061fec4178588a7d309e413588469f774fa424884931f754fa64a383b127ee1a74698898a9af719c49f48bf91366))) (q (q (ReplayFast.packedGroup 6 0x339c52f55c597da2fec60c8ac717b956fe3c591a4aa2720b4a904a5f97be306c86e8bfc819f033c49f951289d3515c36a8abe819f5604ae095890f8e0a6c06789470cfe1a042748a35157e2aac020803f14c211841b183df241e105452f4d818db21b545e74ce7ab7e2fba3f8c60d0a32155a274d553081a1834adb82db0e390a76ac095c12b121f1c14d849d0a56201426484cb05ba1fc433985530aaa37ac0b682db0d5a1b4406789411296265c4a695c3050a1c5c74686332b72060403e9141108e0d3c18284e9055236040228ecd19ce0a72067d5890f760a6c06747f1ab821fc4a89c7171d1a183428c9512a2232e548888b62ab8750ac1d847f18cfe1a04adc87f0ab03260cac055bf97be1b4c5fe5581ab0247aa538c56b1301008e0118a70ab0356243dd829b2b0219ccadf894f019d570604c8e8d2ad151fe1b1947eab2b115c907558185365654adf867f0d02560404884dcab7f1c6c38b81d71d1a56f604d84dcab2b56243e387bb0536136c4a780cf128e19fc3408041007a00fcadc83df0e3a0b6c0c68079035206942ab83b10b7220f40b18428819f252438d8717019e56e2ac4c29b2b1219ccaca8deb031656eeadc8716a34b097c8d255b99d1a146404a55b786ea0ebaadac6e72b4d56ce1f68392ab632e845c48bfb19e62d4aad7cba307da2e2aad6c56b1add56ae2068af2ab530b6c6f555a792aa1b2403693150256160402155a58a2e1622ad1c0c90261453e43e914eab43307c4668c18ab3f2ecc5d78e311769567620e83acab2b5624a95cdeb03ae0b6c33987170c1a1464a9555899306562414d9594ab2f004c00f55959bda14acaca9596ab3741d44d29306ab332aac4d28ab4ab2f325438b867f152e295c718801eab2b37b42958805192a1c5c33f855b15562a5c52b88331f4156465de83f31725562614d95892b21564e1ba8d9eab2337b4ab48ded2b1e394c38e558f8e2e563633f86810129394e00b80131ca61572ac5d58b12d6259c5d9558b977225bc61055899bda561e14d95810e2d0b6e06182da9f5b3eb45db896f183d56161b495838cbe33a2ac0c67f0d02024aab5cbd90dbe2fa2ab2c5b70c26157a9f8c07900f6125a96dc5ab0a2e156a14dd2db27e237ac21f898b053655fcab552db85364fc4abf8015064e0cbc33995650f3621bc96d5521aa4251f64d2947caa4339846134d81aa4e3eb4a908bb51b022e1aabfc1d71bd555ee43d957b1821559604b93f10ce6007400c8deb031a0b6c03c952baaca15629f8c29b003a4fc4a95879b0f8e55f4abf801503121c7474685e505aa155c437882f10722422abfc38306560b3c10e557d89aa135c00a552ba7e20a6c6f6952aaaf7307c43c8c22aae7304c6108e31184955b672391eaaa5754ac38e81892ad7005425f84d523d55436a7f9572a7e34fc44a187bb1bda1c5a9f8c29b2ad616dc2dc956d0f8e4fc474695752a1a0052abccf9512d62edaabac32f064e21ba9f8d57527e155de5b88b8b08062dc460d8c8f174555d638e817d002a3584193821d128e1c5aab6c01d0aba37b4ab480792ad955ceaa28c26aae33044ab7c9a5182555b600c818d0e3955ae00e855b0aae1e6c3e380790c1a4fc69f8956983ae1c729f8c019002a35840c683270e3e251c10e43d789b6136400a429b87ae4fc414d85b90b6e026400c8deb031a559e0d28776aa930dfcaa980fb047601f216dc1a703190a6e1eb829b27e2559c3e3867318ba19cc04c809b09c61e6cab4837f003237ac4a4818d12aa01dc16d9548aad30dfc94e556781320f5c9f8801d0032156403c818d1bd526e65fe8c1b13722f7a14dd3f10ce60f5c04d80990032317438b8deb0bba18e431d818d00ee069c0d481a505b60a6cab2c5b90d59558e1b18d80853719cc00e85590f361f1cab19565108e474c14d55219f5a339c6c08ba717562ec44e08bb299cf2e0ca908b7c853b305c5ed8ce717f10a6e4a4821d129e0a7414d850709b955964a58803042e2522ab1c79b107620b48e98283929208744a78282a7e300749f885dd2a2718cca898556aac319e44aa86c4aabf258477e555d92de3bf2aadcbeb0cbe2fe2aaccbe90f162f9aaabc8c30f164a5aaaac679013d4fc61eb93f0aaa750acaa8c40d0755553e5d5865f17514fc604c801d00321fc63f8871c9cc326ac6114719803a006433c89550e32063403c85570b7216ac36247f1831a01e40d285570b7216dc3bb43d781360e0c3f893f11bd619cc2248e610f361f1c41d882d043a25241eb8282aa8f3ac4aa3554d8ad62742aa3c7b51f422e141168b6aaa8b257c4b38c1eaa8313bc494550f883646fa730c7f127e237ac21f950f03061124339801d0e2e177431c85eb0ab216e4419883f1cc154e643e91de9cc301f400e8559131614aca9c898b070647ac25e835312ae3984182553f9f46309aa9cceb101320064a5986c70d5a255409780f92a89546660688cd1815543e00e953f2a1d4fc63f895392a32007441c85570c1a20b441d87c70f360e0c04d93f10e3a112410e8283097a47aaa8cc83911de5504a8c550f91de543aaa2d545134a551aaa5c357125155264a4821d07ae255aaa3cb7118263e9c8ef8b8aaa8b304460c8b6f15662e22aa1cc252a7b305c4db8c1caa2f305c2b58bda9d633ac4606878b181553fe4af896118411fc6a8b83830132) (ReplayFast.packedGroup 6 0x231624f8bc2854f0a9c46388c518290a9e60b88cd1839033e1bb910e8197032c06795310e262424a98854d0a8e1f1c065867f2aaa572c28e85170a32033c30c852b2bc61cfc03e82a72a410d76193832106090a9e39f867f00361c8c26a84d30986005c3908449087e111c182894906ba0a9c4cb894d2a6a18fc09b81010eda1dc40b1939317da2feca498e62abc754c43e380cb121219fcaaa95cb0a2e146406786190e7e01f433f8721089210fc18289212c0554c606589092aaa033c39c9530aaab147428c867f10e611243905531819e032caaa9251190554b6a9889a72a59555606589090cfe572c06786190abe16e4ab295e30a2e1464391852b2aaa5482b07c9510d89555640284d52aaa005c31f88fd1d6255ec3d88be5134e2fcab06cb9907da2e02af1c0cf0e72578ab05c37d253958264d88bc2abff0b3443955e3abc61cf406755e3819e18642af88330196242428c85172aca578c2dc851d0cfe57fc3905605ac0e26945f6960517f5581e5f78bfd2c0b57347315603860a51ec48c863f002d57fe223894923d612f49a1937d12ad578e26a84d7002e23bc31f4909819e1ce448455cf92a225241c283831e75411e8238bf2aaef2e8c5c583612aed4df68bc86c6a21f0e0c1265059aaaa32cc6274eb791c621ba729c3771d6d24260678dc51b9620e448495e29b37076498a4ac3884a141a484c0cf1b8a372c41c80cb0b561c8c295873d09864e4c55d47139906040e24190588197033c081829b019513a612f8f248197033c39c80cf0196394c6e588392bc50e1e350910e8197040c72987c70f76033c30c87230a56032c14d873f0e7201f46e5910f0b6e0e1c32e86810e2621cc1658abf12122b0a1c3c07d2aea580c27496012aea127426e8d9b26860e1c4a4937d0bd64cfc906945719e645b2274d57509b6253caff8d9b1292573c1c084e8ac0757e4b0084dd268650acaf083ab07660dec07f560183a61df21c3c3871d2a34d4009429b8cfe0a6aaffc4db129e2524ae7837f0702515c7318abeabfb0fdc64755fb92923e641bd8090abf3253c69040cb8206394c3dd9575019e19e44a68949053616ac35093c70d9207640658d9b007d0a6e00d85ed053516ae6e5910f0b565552867cb711716433c5aa55f78e7e01f2afacbed0cbe2feaaf9c94106f20dec79d4ccb87620eac20880fe8207040c33f85191996033aaf8c9a517722d545c58bef2bdf0d8c90755edaaa647aaaf5c1b5036e0ec2ae8c0992ba157a620795b6abcf2eac0888b3eabcb50aca784103819e1ce472987c70f76033c6e5910f0b5616dc41788390206578e39e9520abc313c43be555386ea554aae6c6e30daa2d1a081c73d0e7e5734af081030d0203fc9a195dc8207572c16d87211d1a18ec04d84dd0efa26640fc84f109da25041d58102abc31324aee55cdaaaa1c8cae6849d0efa577427881f909da0eccad895df935e2fac5a8955b1bfe2e1aaeed393179626cc61155db86d233a2ae6c73f09b6132426c894f2b9a19743be81fb2bb23eb49c98bb7183e306477e8b88abb31044adb55cdab9a573c4a44d9b859600543d28d9aab570dd4ad555d783b2075c048838101a157565db8ba1183242d45b755d3a8560eb2a3dc32f28f5394e06787391ca5574604d84e2ab9f0dfc1c08094ab9b572c74680130535572e04c81d71d1a1c82ac0c9ab135a2f22856ce6317c9394e0678dc50cfe37b4665c01b05370a6c3904abb97da2fec4d3c65f12131b54347429b8356075c0c640cf8536033c66589a70f761f1c7298abb0a9a42b43399575192a50a46f58095059a10fc223886f060a0a6448c87e9121142b633994291bd60b34223886f132e0a62729d0ad0906121421e807d0c1a21ca55dcabb019e332c14d92c1192a566255dcccb09ae130c26980cf134e1eecaba87c70536127429592c1192a394c55f8095008200fc0218abb156e17943f88a9b18ce20f497b8ac3148e197c36a83f3191e1a4c1af802d01a62c0c75bd27f0761269eac0957f0ce6332c067829b258232546f587170126295c04a843f21be262c9838eb7156a269c91a801e9d6f0a6c0678ccb192a4b0404980952afe37ac21f898b260e50a416686730e2e201475b893d10ce266275bd2c1012655fc04a804100862a6c97b87830a5621bc4718eb7003d560666580cf1bda394e38b871d128611244394ccb9ca656042a6829b0aa655fc06787bb0f8e15543399575093a37ac38b95bb02da06342f58a3500ee06a40d29377131621bc55589652b96137c2718ccb2ac62c0aae5c7170bd6238cae0c65b0ef556060678e530f7655d414d92c12a56154441c95812b76007c8fa948513662aeaaddc68118ba004aac0c1d701221a0438d552b8fe256042ab4e538536033ca958e529f9b2e641fc8b4a9ca737b4ab48fcd2b1e37b472980170e3e15744a1958180f64e027e6c32f1f9a4de2067c9830536033cac08c952b1219fcacc5589992a56eaac0c4c32b014aae34092aaab031354ae08c952b72563c97a829d93624c1a067c983053a033ca904ccb86ea103466583aa819f0a6cac09589019e155433987171bd63a3431d86332b720604ae4d14100f9571e4d28c1f17f63064aa68bdc94e32f7c5b88c1b17fa29c45aa5587983e2e8460c815316dd033e14e95c1019e138c04d8e8d2b0d57164d295c494bf)) (q (ReplayFast.packedGroup 6 0xb1c0659691153e1e744a087e91316508443684850c1a01f254fca9f070a2522b42c5b5058e5a14a135691a5565484b1bc0cb1e654aae2da8441255616d40659537129658dab01c277002911062da82c70f7620b4b018deb0aaa060c03e84412a425a16241898aac2b0b2410e444183163aa42208383131647d2b01c82f0b6a1fc438b553793065482657d60316dd16d6a9b85b90ce616d43f886791306032c6579684aa6f585433995369e6b59845ca4e4785aa114a2adc2c701960ddc2ad8e470c321a9c9e3927f1e6a394aadcc37708ea543a723c55b0ce6391c2dc82c70d4a56e4887568d978621f45e355b98f8e55b62aa8e52a55720cc8874e4781960b1c723855a953f2a7c00f4e478ce61ab4955910f0ce61ab407d83770a9e391a955c0fb0ce60ddc2aa8e47a4fe01f422582cd059256222adc2c70196156c30c8dc51b9649fc41788391aa6062cb46455b81960b1cadc92ab1c8e16e42ad855700f21f1c9638caf2ad95a3e79995209c8f391cab287749c8f1f1c16380cb1c8e5a3c8198f612a415a3eb48968ead272f5c36c8bf4ad2320e4a9b52c786ee11d48bd92c6aa07238ca81568f858e032cadc92ab2d1a54dea9b8556ad1b1f1c1bb883d0aa249fc729844b1aa6060c4008ccb059a0b245238a9714ba007caab8ab6ab730ddc3068ded24fe1f1c2258d531ca6062c40082cd059256e2b3ac27b07b557b6b269288aaab231c3f145ab978e2e7460a83ef16d50b1e163873d0b5554ee5b083ef172516ae16395550b56548439c88391b954d362b089d0a3df251caf9471998322fec5ee8e9d183d16ae16383872aaa1f1c06587391b9616ac2db88390e3129c609093148e33186439f807d0e721c8c295877d133a267c49f89412bba4d0c0f8962b0e3250ac1d883ab05b613ec390830510d658c238cd5df2c7d0b1e4c1934d2aaa2014163953b2cea20e4416883b0e3257b4295867323de56fc53889a52d12585ab43c1111fe156fe6108c1b16e22f7c5d195bf17f957b6aaa967510725a1c3f8966e8e335554b3a882d107620e4a9d80cb2bda47bc38c4e959796101c5b747198aae01e43f889550cf21c6438e93191d2a1b3c1f1858b013609faaf6d34d2aaa59d416396870aaa19cc416883b10721f1c29588052bda29c6ae38a70ad171bd4896511787b6052c1f14a719772309c5b88bdf17fa2e2c230836308061b641c9911714e1586eb0d86e50dba2f42b44c6f52535597638e965d03195a1eaaa96751072155c309934d2d0b1c1c8f5555f977230846138c1b20c6557c5c555a9a0c61a4a8f7d5a923dd59be33c871689eb0ebc27a83b0acbb1a0438b553b858e555404c8e8d2cea20e4a9d965ca0c341845dc565d81323a342ab86132d01566e33c86ceaa5759bc5d95035a06a2d52831d06317dd0b1eaaa87bb2a564d34b3a87c72d0a19cc62e959b10de589c1638deaab37239cacd42c7acba3ef416395caad0b5554a9585552cea5a0e6f59621039e245c3bd552baaaa59d441c87bb0fe2155ca95886d10e6184c47282d12d031c740e7877aacff03dca1c4345858e0d141824ff386d20fdc7f9567d85a20872b3dc03f00820042b3ccb8b07fe2f32b3bc375081e0eaab3ad34d2a4159ce17d8498ace30e4c5c5566f974e2ec45d589c1176959b60298423055159ae5fa8e691699597e5ed8b51173e545c77a534d819632b49a6562bab9a2f8436e8b44858310e421a831105814fde4b2962aa69b032c9a695552cbe4fdc799809701321f1c3dd87170e3618340e781872c420244435966b12820a0c41e95c0acd7032c4ce53f7812e02643e387bb1d1a1c5c49f89470ce619e434089a30122241441787ed0aae087403d93f6acbf0264065899d127e1c5c38d860d1d1a238cb10534daaaa1eec065965f0ce615542a98deb0e2e599cb358c5d0cb658f49a6818cac7b004c0c0963d00f959aeb2c8716acd32e445cf8b9b173a27045ca5667ac4659627b5c1a91ed5599621a8439093e12ac25682bd150a2b34628566397562e545df849f222159865c88e031735597e0658cad0e2e54543f84acf83662b3ab2ec0770302024c16b565b93622ef2b2cd631133d595e4fe8230acab2f2424f8b9eac97592c5c956538d26068434756519d624c8449d564fa5e23edc6e3564d818200fab25c49f1779592606f809cac8f10641d7564590da0ca4439564387da101459e55b3973e56cc5c3564180264c1c97b801514ae007c44393caac7f2fec5f68b890d462d4ab1ec8fb2c770b1c4375639830e0242a5dc381297558de4d196310e2d58d612083aaac6723fc7b456318c763a32b17cba509522e32b16c1f1237558ae2308438ac531b2c0608f3aac4f1e94168886eac4b1e941658872ac4305f40c3962100f939fe86f884511c239fab11c8e3133d58868208090ac3f2fec60c8e0317b94c867669320aaab555433986811b8a15742ad95651bda16e403c961e84eb0f741ed803f04ea4c52b0fc71d031a073c3bb561d895e2e4ab0dcb470db22d0aaeac8ed2ba958665db84af1741585e5db8ba117f62d4c1b484af1f8a3242b0ac5b70ee9584e5cc8b9d1f863e72b08c6e71af9580e1168b88aaab443c2dc85b72aa9578e47895d5869a24a2ae5c013031955563ba87391b8954c65db8b6f17422f2c1fb849f2ba9443e86f85590c321c5a484c22d2a65) (q (ReplayFast.packedGroup 6 0x179c04a4a938bce005a38cc7210c1e49fc389cd5308a20c9c16c45b9907220ec06588050e3232548f585b90e0e195c3288a931d7e060c03e8e7f0e2516e68f58719192a20e441d80cb100a19e4b37912d0e362bec0c192ad0d9e16e458b9178a15b26945f68b6f17ba42b45a952ad927a25543e8821f255a091c11f807d0bc25662956cfd125b22fbc5d18b8b255a2d5296cc9a52b0d39fe12392c695274fd449f8a931cfe1c6a956c3611d1144b6377912ca15b037c94f4a6185fe126a38cc8391076032c402873b0e7e01f48f593f514c22a4c3898247258e42b40c58c5a8e2747ac38984bd2b7e57144c78718a4273a745fd50adad3e1f4422489430f321c842f8863b0ca24502561c6512bc11c4e1a993f52d66140c1be921303e2463c22595a305920bcc38983e2952724f44a089570fa212f412392d894c31cec39f807d1076032c33c8a6115860ddc12395c3258e062c75e80c115261c82561c6790e761cfc03e883910762b0c3628d7d15f61c840c585b9162e252422396b295871cec39f807d06a64fd4163876f0dde12f45614a618cf21cec9fa873f00fa24f44a089550fa208f41238ae72d66114424e84bf03161c5453090ad0a5129865308ab714ba291c1fb951aa15b160452f4cdd85fe113a2dcc7990f3600fa065c0cb02063d842dc4b07a45a4c1a52fc67f002e062439045b988821cf4b4a85b908821864081855f106654822dcd5130207110439e96950206110430c855d0cfe006c2af85b92aca37b4390873f160e032c22086192d2a040c2ae867f14be3c7c39f807d1bda1c8495687230a560624aff952d2d4e005c665c8f1133d297e22086192d2a040c2ae867f0e7e37b4390801b0abe16e4ab28a5f160f063455dc1cf0ef9297ea908a5f08821864b4a8103255a37b439f807d2bfe157c2dc95650e46032c2958805107e47ac9fa934306a658ac49484ff1182332c2068abb2c2633745b18bf5160e2fca66ed0ad1f425ac2665cabb2a8e42b45f94a5f88821864b4a8103255a37b42ae855f0b7255948928b170d8e19fc3909179268647aa389d58904fd16de17a89848947025c04c87128207110439e81028663128c83042c78e7e1dbc8a4807c8207040c16385190cfe006c220861901961c840d5818d00fa026404b81cf066216dc3898c6d05ea0bc428195dc8e2724144cf45b782060b1c28c851706624e5c33f8721003611040d5818d039e5a542a38723019614ac402883b2d5626744cf894f1182245c3be86d10b6a398c5f48be71d3a2f3a2dacb6317ea2fdc5ca855b84be34ea198d52102060b1c28c867f0e42006c22081ab031a073cb4a861900fa151c28b801d0f8e1eec06588050662311c636891905ea140c8f543318e4206ac0c681cf012e026430c807d0a560b74485833123d60d4c4948505060a1904a158a5f19ba1054b1589a52c7d0cc630c81ab00fa4c64363876d228247aa081c1030e261102081c3310206110430c80cb0b6a16e42db8547107a156caee93f50e7e01f48f98f7f2686112c21282f109fd16d619881030f8e1eecb4a84410c321c8c06587f10aae211c00d867f0e4206ac03e95ff1e3e16d493f83772a6916d6aee93f5069e140c0fc95df2a4d0d1eb588bf68663110438981032a410a063b8850282075a542208619019620ec41c81030aae267400e894f24e65a9c14081ab0312005c03e88f1068e0cc2081d6950882186441c87f10aae006c33f85170e4206ac03e85b5020658122dac7c724fe394c1bb8ccb250203fc0ad85b502961b1c4ab5605ad2a110430c88390fe2155c33f872103561eec03e883b0e46032c29591eb06a64fd4b598b1724265812b5acb6104be2e4ab59c35327ea140c27f81f908495ac64d38be8ad5f34ec3f1856b17b15ab6328863eaa6f394c1bb82f32a6d5aae4718c46ad5304445a756a791de267ab52c78b0fc15a8e021803f0d8d5a86126969f86a64fd4182569d85ea21cab4dd3f5089d5a665fb8bf917e62d8c5fa8b7d10f23a3ab4bcba716be2f5c5c883ef17755626192958899bb255c66e56958e721102b48c37712915a160fc8b54a6734ce47ce902d16d559a6225831d09fd3c261a685028883110428c8f08ab030fdc5c94e239726388c5a248c5918a2ebaa34d58128d158de5bd822d16c1562618f8304aa6f49fc2254c35986a0fcc1fb8b5ca4ef1b645df4f098cfe1c5a2dac7bb129111062da82c7019611047849277284e5a1423b95dca4ef2624a90899d133e1c5c4a0886b08953c2622085b5058e032c93b871b284e5a1422184771e1247aa93bcf2b13123254a138aab059a26947848ab49e570e0c7954e478706391a784c8e324ed1c664d28718888311042da9515221d2a7e0888b3288832a7c22082c70b6a032c78452ab86c2483a784c3830e2e3c247469631059218cc22582fb1251110622095369e131c5c38d860d1cff060c03e4441858e16d454f84410ab6032c38b871b03061eec1c18949129a253c0fe87c70f5214ac402860d1d1a01f404d862105be0b24b0a82830896094c143883d08aa11dc3f89669185e548c5998361154e0e4c01b83bb0466034c0e389fb0d5a1b448aa89db094a0c645e28d3b178d2a7e2da9589058d110616380cb25563c2493284411cfe2a7c1c182d5002a50860c484529cff20cc41a8e7e953f4aacb1b879d0b6a) (ReplayFast.packedGroup 6 0x1b44aa387790eea07dca0fc65700f94fc6a0f93f12ced5a562038409167136e607991f8811b02346dc942328d157c604c8ebeab372dac5ce8e87182951e62038bc6a847229cb59408d811a5482839c2450f2e41cc3e8526d823a00fa64fc7c5113e49ea52ec0f5076523563c687da8ed31b3c2d886c88b7306ac39043378db215ac19b8f1288832de41f68b9081772dec1f68b92811b16e4841883b107211043cb8895011a306c5dc8b7117be02ec3e88247047e4e042f285ed00fa235455a94790d0206040778bef01a2041452e87692b462ff252ec10518362e8c1b4825f07ee0efa05dcc271076225484180ba948f4d0c5aa40bb96e22e2c5dc846106c61e5c3e88403193d023684180bb088222543cb87d1048e16e411f88391076023411f8797048e22549c085e50bda01f41ba91eb134a1034a158aab01de0eb23b4c67912aa3482046d3810bca01f42f6821f100a1da4acd895724da29747f98a470d02023252ed423011a2972a3cc67328f149b6936808d156d566e9c085e500fa17b4524547981f65a52524c679134a551c55581810e351da65d38bb116b628d45c690ad0d020dec0c080ef04be25240688957023e0a440238b3e860f271c51f96c0817716e4abc8441112a1e5c91c884b107220ec486880523d64dbc4d689a515522bc45988c19176e2dbc5ee8363080656fc7fc95f1060e2fec2b580bb118226444c788d710de587c36090d7056a24d4335843b0fc2070c80140bb8ad643948708c611e261f8c4c987670eca1e3412e80890176400a183c4031ff22f7460c8b3115e22aa433c895514fe2d4c50083071182235c46c886d2d8617b457d81bb0d9e51e45244307808e1ad42018b3115e22aa437e96c5132a0c1c84787690ad2189631285a2a11f0724847430792aa0c1c12e93070fc604b42b0959aad8b100c8708a01008e3fe425884b32d8615a42d085a30fb617fc3c6907d13a626f44fa80d503ca051ab61c0470806271c04489db147e285c4f996c3068607942b282931b66035480155f19742586464755bf8dca1b6436f8b5317f62fb439c912caac311841b18432aabf277c8d4c78f23512926b13803e8f7b100c2058b3a861709741854441907220ec48685b9100a11048f5955f18362ee46108b7117be56fc1da840d0f7a2ff42b586d92be2233c4688a492d8a2d54a3090632ac24f02b62c6d90816011c08786c1211f07040a24a4997be2ff436c8c1b0ad62bd459a86fd138e275451f8a4913da1dac84796c3808e5b062d085a30bfe1912af8ce9d17f956fe60d8c210f162f7c5b88af5166a139448695bf174653ac1fb825f16aa011c148829329da468c69d8d5505c618bc2568a0eaabf20e441d8805134a306460f8bdd119a4b64206955eabdb1d9c4ca55618392380aaafc7bd2425518633987392d111ef61ba867912aa34843cc879b0f7a57b4a6650ad96b60fdc5c650838f86040a220c839107616e44029083215a1f0c22050ad900a16e441d8839210642b4af88b8b16e2100c6138bb908c20d8c6108c1b22fe0e4c32e80d328c21ac4aaf5461acde29fc57d90cf28c25582af8cc2717162ee4230880523d6420cadf86792cde44b438d8afb22f21b1c37395f0a15b3eb496c89a5176e307c5c4836318321e2c4668bdd127619744e88e9d0ac22fec4aa8a7f0d9e1b1408286d10dce42b2841c72321061ce4b608bb9184e2e2caaf846114fe57c2b60cfad134a2aa45788b3118322edc60f8b6f17ba2e245f68363119a1e2c36f893b190e198c32f89d129da43847168bfb0ad2428c6268a7f132a072485650838e463eb4990873925b22cd45568af518362ee46138c2116e22e2c5d195af17de1e2c230917f247a25fc81f86631106420a2dcc5b92a415afe9fa9488ad7b11dc17b844a8b7316e441c88ab116e2474b5e91eaa9130df4a4456bd83065aecaa3871b0cf21c1ab5dd3c71bd5563e4b09582962f2c5cac756b997ba15ac5fd56b791de24a2325c64b125116e62dc96b38e7a260ab58c4d1099e005295ac385256916e62dc9520ad2b4f1c358471986ee062c38c8c94abbf19fcae3c71b0e2e060c2f0807cab8b307c74f8c22aaef062c64a918f2a8d3376aa385bb8ef616ec3bc45b9819620ec2dc95c50f2e48e480d9075031233741bb87d1048e08fcaef86790e360a6439085e50bda01f493995c7156933763cb9239203641d40c495771c8e33743e85577893a1344abb4cdd95ce3374124560588365362ae3c1d92b8d57162dc8797019657143e88247047e2694aa38c952bef4b0455555dfabbe19fc3408090abbf062414c94270e42255c2f284d124e5571e0da80d0ab8b16e43cb901b247220e441d91eb134a4dbc60c8bdd260e062426081f11a1a076c5f681050dbe42b40918bfb2b47197c9e05599802a005c00994570db2298aac4d547284d49e61be9278a037239c80d55478e7657daa96c6ef26854c9e9938248aa372bec3674e6b802e4c5473552398bd648e2a89d0b708a552d625e94b4a72f12fc78452ad8e721aa273fc6d31c05318e5b7840b16a5283e4ed8a0f068516e62dc8673107220ec48680cb100a1ce435486b10da21bd437380d31cfe2cd457a8c1b18422dc45ef8bfd16aa1e2c2b5840b008e168c2d087db29da050c31385ff021e318c3224e7f90722014ae3420b84420d9412c820a962f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106427f8ebf208b1844b374ebf8cae032c30f892928f617744854a4986aa5c445a98bb716622bc455485071a260f942098b89264238f406f9104868b061c4d28373011a304460c8bed23d631ac40296f325823afc03e884517ba5acc0fb8ed10a761de4320891d122e29240d4871b0cf20d12524d1eb06aa07dcb8885030df64de433c8a4926c65c7a0c3c9a506e62edcabc808d182230645f68b3115e22aa48f58c6b100a0b7c03d8187183e39bc41f8bdd2b7e14ec822942b171238f45a9912d17f64f66383864121b9411660f835305be2edcabc8bed18322cc45788aa92e22014c5a990451c7b1e0c1b180df080a24ec71c903f005638f2737c9a506e62edcabc808d182230643c18bed16622aa48f58c6b100a21145b785bb1cde07e436886ed16a62fec32f893b06de0dc4b7689d125a246720c3c07b176e02346088c1917da201444d92c11d7e21145ee97172b7e14ec5c48363030e0bd49ec81f10ef6245c437962112861c6a9eccbdd2582226c03b8c192e3e2aac34093d918ba1c6c43791410b164c6449e86410d9e0d1686e8bfa830f226c1a987832e224dbc5a98681080a1c6c0c3868b2b76087c1a24ebf8b765ba40f888e511ce4c1a1b9c9a517da47ac6358c9506e620fc1aa95f7284e3afc32b87070ef619e4b3781f12b8e18442ee8aab12524c1c1c182cf065e4bf4225912d08aa11d427b805316a62e2415480df080a087c1cc4ebf80fa060c7688ebf0c661c72a13cc952de64b04a13807d27ea2aac4a3818305aa1142afbd1eb134a0dcc41f8bdd2b7e0d546358c95011a304460c880508ee5c449b7950d2b4257dc43b9708abef32541aa847726de307c03d8bed0a761e0cb918cd12c7e087cb37969f0b920ad442e536f80ee3b94b8c95f686e710ac4d2808d182230643c18bed16622bc48f58c6b100a1bf44228b6f0cb216ec3ba81f903ee07c436886ed16a62fec205865f2dda5bf49688c4d06e65bcc9b796e486e730643c196fd0cbe2cc45788aa92a1a307cad0893b136e054c71c90e12c920dca9b7c07b16de30443c18ee5059a5c7cb7796a0a5b34fd425f850298d71cf404692d9108a5bdc39189a5100a47ac5548af1166230646088bdd17da1cecaa383552b7e1e0c29d82df26de307cb0b942b18d62e22b0bd71100a62d4c741904597124114b8a536f97ba56fc1aa95470e7e1c8c772936f17123a0c5a9841f2e2207e428282f5053629fc7318bfa94ff19e43778a7f2686574448b858b10de24f4362536f8e7e3b941aa95470e765cb4a158d1305365c64b898aaaa5b31cf496c468b8d1624ea96cc83f2dee1c8c04689a5100a47ac60c8c1117da1cecaa383530f064dbc60f92d91cde1bb437c876f17f62d4c32f8dff171250ac1e8536f8e76196441f8723134a5ba447288e7260e07c46d0877d16a61bb4b0b8bfb098e197c1638dff28564dbab7bc9a52dee1cf404688450e4647ac6088bdd17da1cfc39d954706aa56fc9fa853b2e22014c5a98e8317125cb420c82412e2a12f425f83b3050a5cf600c80feae2b106412082a8adef1cf441f808d134a5bdc758880523d6304460f873b27ea39bc16384bd25b139be32c8c19107e20149a18051020639bc4e856f7811a5bdc422873d23d65bcc39f954706aa4fd477282cd2e325c0c95a8aaaadef1cf441f91eb0cb25bcc39f95472dee3b9416688e511ce5a7c98380cf031213040f8950103b559ee4e59714920725542098e07120659eab9dcbab06c62df2449c7b50c0e224a703c37f1c0d5ce639c966f21be1ce433996c4ae6f029c0508b190ad6168ab9ad3f52de939f631786271cf95cce90d893501595cc61c78692ae5f5bccb96572b86a25caab96c355083250ac27f56f38cae5bcab95c419090e13fab80c6950d1e038471e56df91365c02b41c7392dbe47e416d80fb1dca5a0ab94c47d04820ddc1d55727970a11845d95725a8565c42b91cc9500ee0ddc23e82412a695c8604a85f09da3551c3ba877b03ea069476886faae3f1e9491c971d802a239cb13571b8ce601ec39c8d0d25825a0c16d9388ae3308d41658304ae2f09041a8807700f61064a15970b2e220d141d995bb01fd5c5602485a4ae2707c43b893d912515c4620f970f83f2141ab86c7a30bda2baab85c1f11a255c2660c8bdd1dbe2fb2b83c1af0ef55c162f29282ae071e8c2f692392036297ab6fc6572dbd5c0623e8351059a090418256ffa14a261a7d5c7a507063eaaabbc3852aed5bf646b856f0fb550a69e39428adf72554769509180264242b7cc22305295bde77295c8adeb113422581832dc55bce44c80cb2dbd5bc6206837512aa15ec2bb9475120609d2577c7a315dd5bbe402942b2dd2230448c88e511ce3a1c9838ba103e20f42b76c25d11b22c6ab75c6090f615ba632c96e52dcf226c8a056e580fa07dc66e56e3859a01f2b70c8770f655b7e44c85e50e76187ab6ec03b00721f82b6dcb0108064452b6cc5e50c3d4ab633986f32559040e402852b1d16040a753c2f31d4d5b5e29e888d0f615b5639e940693c7060c38d437393c627841b956d383f23682b68c47b13115b3e0e781a503f55b3632c86ed0ee95b2e1b0893a86e70dcc00385d510a6217444082be8a7f28ac29f56c98e7248d2b63cb671d0e2e62b62c6e70d515b0e0828144a927524c5a286e5179d5b06a3a83dcad67) (ReplayFast.packedGroup 6 0x3834015853d0a6a38bc6108f850e6a068c0ce9175028e31bca26542788aa11ec1c98363177138be4b988050dfa38bc43b8c5f0f66064c11787349bf70364543430f813a023418785d59356303a187cdb9011a02744208805135651a4741873d16a2509c6fd88771f9630744b382a7182e1e0c5768b2d0dfa2fac37193cb1c722154429953d13a214d418785c90c521754b378a3917f2556c96889c69bf71cf46a68b87080a032c4c492ad08aa11ec5f58dfb1769509e71788a3114a5b92717c73d019638bca4253d98e7a19e477c52b58f064ad29bcca77130d4ad66678a870f6141165ba8405167d3c8e192821505093c760c580949d071cf40fc85ba94d7115c5354e3d978a0ffc5c14e2f8ca65b626dcc09d2a4131ae5759428956b1bc49e28ab50a8a57ca55ad3c5019e5354a874a4381ae02fa134c26929491cd60348a430e6929fe16a821c949306b40d783ac948f250479195f28d0f375c2ecce75130511c605c80e487371e0c49d90a12dae4f2c1b884710a6a25fc232839a846b262428381f31ae5027604e8cc52b7d033e37b929a813b08d404e80cf1772309c7ca95bf011a304c39c96c9108a2f7c2ec8b8b0d0e26e6b458b548d0f0d8c23087390ce6306c3c18af5155a2cd440284051276040c90d93d322ea280466a83931c1e089c0698c6f0d5619a43738bfc8bb30d54b648c2718262014a30841900a617648228fa72e72306c3c187b31e3a26e22ecd70b1a2607dc39c8c1318361e0c0818db9031a343211ac235013a2fbc0678bb9184e3e54adf808d1826306c40286fd0bb220fc5ef86df0a761a1c523912d27b22ff2523cbb917160d8c2308bef241e2d52343c09d011a304c37e95bf184e033c7ca8bb9046a176460d878317de304c41f8bdf0a762014704953f10ee5bccb8b942b00fa07dc68945d997de304c60d878315ea2ab459a8805108a2dc42dd865903f21dd45238b550dda2ff4831893b2dae42841b784712c0e481c29a80dd0516383a238c78312760dbc1b896d70e62383c519868718de3e842ec4235813a2fbc0678bb9184e56fc0468c130e4608d45c5846106c629245b8883f17be1b7c29d8e8316aa11c41aa883f100a551c0fc971105ea0c0c53f953e88e32fbc7318bfc851740847178c6e846b02745f780cf2b7e023460988050e76551ca158353046a20fcb888bdf00a614ec635953e846b56fcaa383530e7650ac391809d17de033c5dc8c271f2a02346098c1b0f0620144228659046a07e40f8876f00a2040c2df85611c7e1f6c20696f111822ff4494920701a64e8a11ac77d07a21bb45d190631895033e04e95bf011a306c40280cf046a308414586731bd65b2438b884517be5ce486f835517fa11c49fa86570c2224a44608e9c88e311c4b888e3c88e3062423a841909fe47e4b9484bf1002177483a428b813a309c04695bf019e08d47d38c1318361e0c5f7828b1716509c95a428b813a2fbc613808d2b7e033c11a8fa729fe32542158c13100a11d455a809d17de56fc0468c1318361e0c402884516e216ec32c81dd03f207dc3ba8a4716aa03fc376840b17fa418c99287b32142087c14583b30d1a10340078ba2819f027461395bf011a304c391873b2a8e1ce49fa8353019e2fbc7d3847117164ad441f971117be2d54a49853b1d054ad66098c1b1d1e2dc2238c09d184e0234adf873b2a8e033c7d394ff0e722fbc1a982df27ea1c8c2158c13100a11c455ac83f17be14eca9f4471ab7e023404e8c13108a2dc432c8a4705160f9420596850a0d0a2e32c8b710712139460d8783155a2cd440281032dae1ecc4bf84710336067c9018bfd29d61bb45aa8051028e16fc14585611ad508d664a937925824fd455a88992e09033e23b889b059a5c0c95a969f29f22ad411a80cf08a1291e36886e3148d56fe8f595bf0e7a484c4c146878a6a1a1c49d837106de31baae3c8ad130556fe72091eaab77034caec557987065852a7cc7150316589455a54dd8ada1452a13c83f1c122f7a9bccc9525822ad416a83831e5611440eb81831dca5c7a9b7c38308a1484e48e97071ae54416193844c94ff31b41aa841f14fe1412635d54706aa1cfc77297192e5e344cb8a829b2e26010204ec09d18d639be3a18dd7130653746b94c6b98d647ac4d2809d011a5b245ee8c19100a411460f95a11cdd4116b798d0d27ea50ac0d484991dca5c6a635c9a523d6023404e8c112d9221145ee8c190f06201463595a118c25ce45fd4e6fae72484a635c9a506aa5c44b6487390ce64b04686910f18d65a0c71ed0b723f131ae1aa8c9526de509a524c22d08060e420c3c96b1fb102760c38cc501390dce32f8b92813b061cb6a8c6b011a26b45e18bbd06e64adc9b9809d130624747688d72813b2ddc5428b0d159a201441f86591fa62d743ba86d10dda1be45df8b4101be38e404e4373915e260a1a2c6f903f5061e635808d134a47ac60c8c1117da1e0c1b99579176e061c1a28c1f1cde20fc5ee96b3149238f4a7c86570e0e1dec89681f100a6411420c8657107e2f741aa88050196187c49485dd25fa0aa475fc21f19a138f629d8b3115e22aa4402807d285607dc5c4877b1c7a190486e8b53225a2fea524c83f06aa307c5db8bed011a304460c8b3115e22aa4402971116a629240fb807d0cae1c1c75f8b891c7b3e1471e4ebf86aa)) (q (ReplayFast.packedGroup 6 0x2e545f98369127648f47d092b10a1e16d488882231c5a233ca79439b9d620e6c5408b0916b62ea4aa790ad171a2e9412f86d52da62cfc088893b247a39b435f836b29da0f040e5919c87373ac4a9e8fc317262e6453e8b05158a2d6432f86d507350b76402808d09461da4a7f8cd905ba24467d694ea85bb023425194ff19b2211484187691f5a26c416e8bb117ce2fd45cd8bc50cbe0da4b818e1f1232245c47789110e0e4bdc49d9547099a07c43c0850305fe1f4216ec9b1011a128ca7f8cd9108a1da440282dd17ee2e745b58bc704be387c46096ae85bb023425194ff19b21da43c582dd17562d6c5d391a517190b764d8808d094653fc66c87691f5a201416e8bbf2be62e3a16ec08d094653fc66c884521061da47d688052e065ddc70f88c11232245c48887072a8e0b7499085b52be6560c5c942dda856091c16e4e1fae0646cc66e8e1eabe71e2ca9ec3691c9e1ae45b054ffa9fe26c4af94cd999b2128c41d883f011a37d633987390e2e437c6fa95bf28de23c448b96e8a8df5d0c4cf4df58e7219ccb819649122e23bcb744cd9894620ec758883f011a37d466c953d176d37d641d8eb1107e1da44028be9183e2fdcab58bd9181a197ca374cd9894620ec758808d0ed23eb466c94ff2e113366251883b1d6220fc0468805136257cc66c8c0b17ce37d45eb55f3929e3dfcb7b899d194a136c97a4cd99362128c41d8eb1107e201466c8bc3177637d45de4cd9894620ec758883f19b23f0c5c98b991c1738245c84cd9811a1da441f883b06d233645e88be11c162fca66cc08d0ed220fcbbb83552e0620ec402958f17ca45fc33497252be62304546899f19ba1274a8a862119b15c961fc80bb2e4a2d12bbbc6570e761c1abb8c7072e8b195ca1544a39f5a0234aee84a32e8a3dfcbb997712eeb2ed44d78bb6aee730744d78c1eaee35d2c3c59719135e5c22bb7d74719b95d2e60b89af18315d16ba58c4e89470234355884121065d0c2519744a72b1c5c9ca8720aedb0444bb5c3f5077d5da63cb8aeb2a8d37ee0708dfaaecf04541de4d51991a3542bb2c8b3047a1f42bb1c2470fa15d8660b955b183a55745c3575f8c7617c2baecbb513662e928e1cbb1176a2e9c5d991c3175557a612295e89e071cf4ba997471df224fc3408e41133a3c0cbae93089df31cf477c575d8c761c72badcbc707e62e7266ccbe715aa2c545f08cd9172556f604c95bcaa37253ca8d5759835201f2babc73d0b765d4c47c88fb2b961c74baac85f13055d4e39e91b31df15d463c18bc4add71814b75574f97021e0c5c1574d882204c2ba5d39926123c7aba4c63d0c7614a404a57478132025c48257458e725132ba1c7391bd5559e47c85eb15d6551cab35741aa8e4d8c38b4ed1aa8e24fc38b85e50cb63b4403e573f82fa1c72b9cc1f50eed5aee84190e72d76211a9ccc63d27313a860648ea12e5f1c84307871aad7719ccb1e93c72d7647e438b85e5100158f61219036ac4f589cb1e8092a0e710648394fa58f163e92575c5eb15d50b7681b87d105ba0c12a8ad37f25ee005c00a9457002648344b28abf14ae0da432f8fd48d571ce468695150b76073c35554f9929e267419794f8ae4731fc17a8496ae3f4c848bf571b883208dc1d955d38832574ab8cd55b18962e7a646c5e519195c5e26584cd260d5c4e1a784fcaacf193404c863f0e3a59742d89566ae132edc5f68bfb1ca22e82b83c94d29651aae33987391a1a1bcc16d86aaae0b2fb45fd8e0d17115c0e47884cb133d5bde4a784d913395bbe26b957701215ba638d877b2b97073c0d295caa9d730645db8c1f16de53ac5fd56e58e7234348fc877b039e0b6aa75c78b0d722e8270fce1f0e0e1c5c32b865129d5387eaa3873f0e7622ac1a98d411c3d5b662ee807cad6b183c39056b397525ad46aa8b92a22344445b183f717295a86581846126fd5a7e4718895247155864b295609bd737ac8fc81d705b50b763cd82dca4731e5caba886f15461f422dcc5eb247216e462e4c6b8bd631aa2dbc8e3112e16dc4cc52399dca48e2b42c94d13455a0e4b78fd88d730fdc12f83690d71592666e944cac432fb436a8bfaac2f2c94b9b8b109cd7005400b8a568ed31da47354adf91022b7ab0ad1f915e60ebc11d93c6ac0f1f841db893a94f7253c53d553f8e7a54faafbcca5129e56fa3b4c679129a313c3b48ca5133a23c46cd4e7b98162f9473d8bf2abe72f9c5f095ad179d56fe04c809b11de13744cf4e1fab96005c70f553faa7e24fc77c553f933224444c154eb952617c2735c679129a313c652899d11e253ac73554ff929e3294a7f553d975e2ecc5d38e0b1751546e26c899aa9ff253c4cc899d11e253e626d9306a9d707640eb8721129a1da4a8d54d58e7e52960fb877aa8cf107c282546189aa3eac049530f929e4c3a8b1c46122c55136339871b05b61ac22dbc5b71906260a9ecc86f128a114a2dbc07711c624f42db939e9d07238c32c8999125224f47a04e2f92820eb26dcc94101ea567266ec4cd133d2bbe33f8aee8d4724fc4a7809d0e35112608f803e861f092caf54103923a3b9444d873f1da233740d2871a813b588422484dc811b201437e808d013a210c42082870b2636e44b9830f166a2ab457a8c1b18261e0ca34873d1d06519c5aa93d9171610145fe86dd02064ab45f780df0d46) (ReplayFast.packedGroup 6 0x563438f57b386da26f2646cc8d00f93c1e4548f06af6301e403b88baaf5f01dc1238c80af5b19542e057ab86ee49fc94083ad048e03d403e52798fa2032c3e64dad9fea005c98a920d24f236b2b77d18f05b123562b688d4a8c3135cb7741e3a8c20e140c581e2addf062472380972dde17b452f546191f60b4ca3087a30bda21d2bd4cdfb07215e9e4b2896b184d5e96122927d2f470acc157831f050943063cb90c0af432d2c7348b98af3f279c071579d869a22544738924af3714b428a5799979a44ac5aa5797978644ac5a55795954621ba985c4cb26155e4600980172f215e4e0098017002a298abc8c015157d5e3e3cb88952ae95e3664392b4af1718dc8d9578996661f5c35f5043869e090c97f4db5a08636d2bc3c6f903de1de265cc6f90cb232e291cc89511c6267c491886d247219643f857858cb21be43ba5665911608bc66755ad92de599250dc6d514350cde40a8336a93f2544a4f5509a62a542294fc6e5253d2c2e4158b0aa6db20e49b6539b90724e6a9d0c4892741503e41e940ea85b1984a16509f86ce427a972c90d25c9392e4a98e4aa9bf2534986536187024d8294ac47f25293ed6a6f8fb49bb3341c77594069b7736ec6ec8d08aa0b0ef408b81152a09207640e95acaccb0da4b324a1b8052286ab20c0172c8110de4b284368d73205c35c568188365a02889c6d3222554267fa9508a42749ac9094a0f814a283ab34c4bf2cd11c4e1bb8712858f1cec1635783933a5482ad3c6712b4d56d633895b4a8a32554a284a2392a2288aa21c1b5288531ee4328c7aa75725349d553b384be4eca9d0c0772741490640c9240a31b0ddc8c6455f8abe5772b76c80d2dd954de03d9536a98f0074a6354ed8f1653b2a2dc94f28b5503e338940e9b0710446c1542d92c650b29c6c01d27194bce4a592f2a13f199484f4a47928e291a55ac6711569518647d9460ae2b0d3cb8a52e58faa4b92b3ac9532ce9082e3c7820aaf0322bc8a053f786c64fda14dc29b2581558e4b29562a8672534a1954a1929a5282840c94b2101315e4a88c56a9df24f4a774e4b8f42392aa59c67129654d3e3ca934ea4ab253492a54e588265392a61c6b529854076377901ca77318749dc535f8f364d7a9b0c95526c133b64a88ceca14f100c853529586ea4a5281dc27b20753ece3d28fb2866310ac19843f189ca0fc2bb2c79b2ec9564e2069592987b254c61e543786f250da9b2c09b26c9482e2fd920aa50f1a9c94352179296485a8abc79522ad49a60e79268a09f1464827526b860649aa97fc41f25fd419e44e9066aeff253c703826b09b20d6abbec8d104c634eabbdc4db26fd5de605a82c0a1bb43743e657779d6224eab35d66b17355da630888b89e733ce45f05757a4fa091415982af06920a12ba1c2452ced277633589dca4fb08fc93e57258c321f2a1f8d6f307e22ceab82c23f198543763f89645154621ca726c6d321b937561b483f11c9910062008dd4ade70f9c1f58b40a66b0bfc03e50dd8f0614ec40595ad21ba1ec44609334adcb24b4191890aad77030c0d380fead0338bc0ac82db03ae1402b2ec80d256159265dd8b412c3b037c70c55f38c3a18544965597891206d4717558390322d9a9abcb8316f64d5c5c05567970221e45c250439c821cf48218d091956185cb40965caa9f0c049d183ab018a03faa9fc32b050954f6b828b52aa33187445f551597de2ff47068b54a9ff0cbc27154eb8f363e5a972c2a711863082894c0152b2d42d61bc92e4a15b14ec5ef508385f20bec1d8504180f201ec2f2873b2e825972735c0131cd53afe10f80d32b6d33c66788ebf07553b4610680409d0744a45b14df587ea42d2488ca3b0c891da600d812e8d5758745d4439baa32304a16ecbb716de2f2c1f78ba0813b023416e809d0b6e1cf4bab8841113a260a04ec2dd013a0e6cb5d86ab10810e6e04e82dd011a20143b49083122220f41cd95dd1efe5d2cbba855f133a267c78f893f118223ec74194571bea4c1a741d74103e240dc70fc2f905fe140a6fac965135e2a945768b2d16da2e7c12f83f706d21ae43c6878f0fc635541df856f29e6045471649118ed2420c04e95dd05ba023442389111bea157c4ce4df5ac7a3b42488c2dd011a23e42f5976923661c5a3b4c08d05ba0274420839b108657747bf974b2eea157c4ce899f127e23ec78f876917f226bc5fd47698ed2244266cc6d517d524469838bed2e8207c41a785bb0a0a1c8c20f8419240e2d4c06f8b888ed325944d786a3aab62e7c60785b586d23f522afc4cb099a5c5c251c0150026005c916439b91f2559c081c93d1331027616e808d11c626644cf894f013a1aac6fa90832e85027604682dd11c646cc4cf809d02060e6c065923910890e6e47191b3133224f42dc899f0206196474195752a8e5ba204ec08d0ed20b7447191b3133224f42dc883f0b1e20ec4a78941133e5bcc081855f10de55d4577839b09ba4c7404e86a32e821c8c820809101a2034c25192072801128eb2d8bec8737238c66e95152e2d0b7616e808d1e060234a9f82dd85ba1aac16e808d094653fc66c8845210651bc48b96e485bb023425194ff19b21da47d688050dfa0b7441c8eb107362ec45f38bf51ca22e6a1cdc91113623eb4758839b17662fdca9e8b9c87373ac41cd8bab16c62a4458c8ad917c2))) (q (q (ReplayFast.packedGroup 6 0x36b44a7920c82b710441ee40fd819203f44a687390dce5ee207ec0c9162e03f433987390e2e3434b818a93013a056a549d7030e725a2c33987171a1a130c8f98189133e599c54988ef2ebe00548fc807b05b247b485b40fd8e722c5cb458f7f1a1a05b433987171f960324bb780fd05b63c4cba597730f165dd49909527135e2fe45968aa517b62d445cf8b872a2e20541fc846122fe45d4ab186690fb61f842568e1c962f19cc39c87170b923f2c06495dd2a52577c32b8651013a17c4746852728de230448987cb1d6251349788b17196a39daa26d4531789056eb0888ef2c62572cb74944d0cae246c0be84cd00fa140c243815aac2319cc39c871728de267cac18e8c9e27513430696592c623a34a1589990c6638bc278877a8647203c40a8bda81fb19cc39c87171a1a130c0c591f3133e596431d89050d521ac4bf583230dea112c23a80fc9cef302c5ea8e7717e5129e2b581111dea45dc7898935127219ac46487e11922129c62955df9a1a062433987390e2e54a432b86510be22a4c26a8ccaaa53343439c87750ef61bd4b674e1d919e314a2cdc5610b3638729cac35104820aca978cbf717b24c8c6064b1798322fec5ee8c1f224e3a720adce6f0ce61c6c4cf88ef2b9651348fc86a902fa42dc0ad8b16a44f386c1f1423d8f3608f43e65127901220545ea4fb781f20eca72ec35105660c044934deba8565a02635c41d276931565c1846118312c5e28096730a09215e77d9126819700344c340c984ee032c4a586732c22343491980c903aa161c2c28cc100864e54abe96848f8724bc42b40cb819609de4798e788197252c33980cb04ee338c39c8fcb0e2e1e54c018e8d0f965ec4bf1427784ee252c33987390e2e437c3e14b07904e2f523f3cc2310363042065c7390fce032c4a582770f8737ac4ce40cb8f86032a3f3c94b1a161ce433987170e361d0c7e58849129654444cc899d0fce075c0098b168e87252c47f899884ef252c13b879d11e6078c6358f3309ae4bc213bc94b1a1609da223c79f18aa005a13bc94b0ce660c413b879525c625241c284470e86266447e95df23e9111e4a5867312921c6c223899c84ef09dc3398b070196437c72e88b4962f2a4c2e4894b162e3edc13688fd244d2c5e4a58b17152e371c460984a960f60c44a58673305e54a43a1899911fa3af498f81891f6e2c1aa94d83104ee252c33987170e3632542e481892a52266446088fd1f6e612c54b55299296613475487a10fce5c844d186112a5161361c18070b05f60c44a586730f3e3154aefd22b002d297e4d7930684ef252c339827714be4f363ca854d25c661344a44a5fb062443c86f93b914bd09de4a58d0b04ed4ee64a5879f305d09de4a593b93062252c33987391a1a1c5c64a81890b922a4caef8277279a17c454b88c11956612e7358cb5260d577e4a5984aa77319cc3ca92e30f965f844a493b92bbe61361c2980cb097600c3d08b169c2707b470958499042208c5af4af795ee2e329cad3950be24c7c03c9318b08f09c43fe584586ee394c23e82f308a1610e92f83e2994f0dfc65358418f2e4daac1fc3692ed7044412f976ab07b437c43892a9a1be4aa443a583b969a2fd45d88dd5173503f656780fcb07346942b589351de9487e47b921eb06f1624c025835b006147cc024de99bd22bcac19c53b1f393ede00e80150b1223fc7db42778f420e0c00a957d11fe09dac18c4d52c6560be47e85830ff160b604b8091070a5bba6eecddd002960ae17882d8b0532f2c2548ba0addf5bbc229582786460c7c3fd5825864a0ca43fd5823970260865f98b9919e62d2ac0fcbfd17162e8c6798b5482bb0574028581d8a7608b45af4e239c462f82c0dc2cd113621bac04d2b130113af60c58ebd192960663fb89269ebb01e47ae58178bd623d465f58158c7618e472556b58592114275ed6b51d79604e33f868130196046c028d6119661feac07c32f120d603602080430ffd31562c18c54b017005c00a97d6b01341245ec58078136026433f8a930e2d593e5c08361173152465f78bdf17162dc45aa840118255086a48964ea71b15e49c642778ff609dc10a9421279960163ff92fd0ff1600e31d86390ff160063fd863d0ffd5ffe31a877caffb4fd428057fb8f162152bfcc64d0aea2a4c31f55838ca224ac1a984f32a8e1dea6d7cdaf2b062f52bfbcbf317aa302c5cc91a516cd5fd67a688b6ab07560c60557f38602093abf8d5472bbd5fbe49f92730e355fb600e8ffeafd7325416782c52bbe024abf4c1f703715f9e3cb82cd20f221cabf2c05305655f8ebf087cb0c2201f21b9c37317295f863e783010f955f7e612888718255f7603c8077117d5f6e5508ae9165231d2becca9915c22c8463a57d7808600fc36757d597122e841b08b8917422d4c1f5c3eb1d115f4e1a597d184de0ac2405cc1918221e0c40557cf8a8e3ffa971c79b25c544168828450af9b24b4491832306ad43ae1b090eaaf972fb45a98b8918225f265b7840117b95f1e43e8b84af8b04b498a480b90163342b24d64917855f0e129821f05595b0e45b87ca87cf2ef41f38b7aa63f1c8498f871a9c3b5b0c367451d8b86147498143e787ce3872be0cb99173a21e45cf57bf84861f4abdec2430f995eee8bc8720af7319e43628afb0e2d5ede181849a9b1b04946c657b58bd6) (ReplayFast.packedGroup 6 0x32497b94572f22005c009801525ea197c26191f32dde060cb378b03005a45fab37c475258e61742254f039362057a6dac883110a274a69bc94f1a6d31d64b98f02952f005c0098015152d1dae56395a303921daa210cbe90daa2fda0afcea102be19e44a68f1f189e602cbd48cb30c7641649cc8c670e421bbc269917882bf36d460f8ea11e0630640af809d1f5a108404c8c75194a23bc4a7899f2b06137263ac78b019257747bf9708884336d40af8fad1d4203247818c1f18321e2c983987d2e110bcebb795dc82bf36d460f8ea101923c0c60c878b2c422fec5788aa916622fb498f93070c420bcc3288ca511de253c4cf8ba1093a130c5e5815f0e461cecaa3843f1822108490385610ada034c31f937b0e2a0d84c228b88887f22acc4282f91251108632f8809134e14d43f08ca30d7d057e652894f174223bc4cf84c317960fcc49f86510c424c7c5788aa9166203245f687170e361dd43bd85dd030610fc0fd815900fa5e140af8e2f05be2f745c488150ad60d8423491132efa108463a42f39d424c7c98380c92bba130c8f9899d133e55dc49f863b0c6e1c5ca6a87230e76551c9fa844b05e60bc4963850303f254f2af8d5470e2e5b6438d531f89ae062491597ef127e5cba781c94b2a2226644ce8e4191d2157a6dacea12ea61cf477c899d2be232cc6da8c672cde18ec98a4db5abe23be475080c91b6a3c0c39e97531c82493c4824db5abe254446718013002e005400f89b325ea617c6da4f039e063294a1196d5263d390677c899d0e7a5d4c31d871d087e3902af8cef9133a1cf40eb9569195657c275ed7531df20cbc4ce4ea1adee1d0cc4380c91d7a5f544b989af13625fc47509703178e2e945c78bbd177e563e1b4958e9d431d0cbea89af1d7a621c75057f1982e5c0ca2657d58e863af4b7b988701925f54bf8983111e25d4cc1d58319e06308abf8cc19182e23c4ba957d59d7a5bdc3a198870192243478197732e963eb4c184ebdadee1d0cc43809b019213544ce899f127a24fc4a08ef911e20ca475e844b2bba5d2cbb993f508ea11dc3c5873b2fe21c5c049860b1f721dd4383821f0df25f544d78961173e556cb658b86afab5f545f658879e3e0cbc627574d8cbe1e2c8bf8369174e20542b5974d2b453be649f8ef8a99f1e54a675885927a49e2c41cbb3310327ac5d7587f83da519ac3ec94f1d956136478951aa63f6134bc8531b8a3e16220c6c013263e4c6c009818d0be161ee4558926b0f31e5441687f887cf0f9c5c9587784da4202900c1232401602e33c81d903ae51bc63357a98026602aa94d7a90d1d2bae2f5893d127e2bac43a952900320b5ac3ac1052b4552a646594a8b0e7085413e587184be0a4a69ecc1f1a7a308ac37d2ff041a0a12c36c355083233e493e8284b0d72e541f68b7cb0d32e7c1f68b86b0a7274c70789bd30a6045418a586798de26f470789ef057211740bb8438b0cb03acaf458638f165d7ac30c7a115e55b660c196d8b0bf130c23d899d130a2504b5e8c831af1617617982d8b0b7091420e83aab0b30d8472754a984c62c6a0adc37502b533064a58c3d04e6615ca548cc0b0af09cca5f415b8242056a918c03b006e48c456c585584e6529ac29c9db18de0454316568586d25a12c28c3692fd5613e01d803725462b62c26d4570026005c00a937f1cd62c0c32f9681152d577e413882916bd44e689c95df181d44e64149138960f2c1c607882117b5611e00d9846a6a31e549a84b0790362c1ac25cba71c222ebac23c577273960ee7d68c1f30631e2cb84582f94b22372c10cc81048601f2bb0c6bf2e9b0edc3f04ea1976a30744b78c170f16025c04d80c92e325d844a7951b09b20dd497e974d07c61a04750574d86ea0f6cba683e2afd725bc4f557e38b12200abdccb031a064242bcac3632d0938d601b8e3494ab26f452a54ad87ca52b47e9578389fe14149fa942b060606bc24c575f974a5a0c5bb5721a24e2f5cb64c82118155a163c28e4ead031e14b41566788aa3a62686c837308d215e4c3885713050c8e1918bd7104e305a064c0c92d923432b2cc353124958c64048e1b0559055e281815709fd4f3e13993cea8df51bc3905627809e0ab2b08c417009e5f4a746cb01222a2bf2686c0c90ce63a3439c86f31a1a3f2c38b85e52bba1de40f8961105b6448ab08c4c323e65cd2aefc82316d92bde99083bf15ee2e8281bd0371701572ec1d8bc4a77749ac9dd557f982235bc60c4f2597f62d4c5c48f25174154a604c85eb2635503621182aaa69320f4a0652adac864d2459d4e8d819219cc39c86f30e2e1dd43268e8d2559549e12182aaaa2f20bc3ca97e0a8df18e428f931ea8a75d1c0eb89a29e43107c790418d80f21784048818ca4df08fc9374c558f2a3aa242ccc5517611f0e3e188589abf357c29454298f421fea978cc1f0f0a30428fcc5790a51443e3c08ea91d6140de5cc88c530413c4e5c3881b170139de4218c5d80a217022dcc837055503f626588fb133d032607e80c90ce63174471899f133224f42dc8f13013a4104a37829b0e723434887957f1ced31767e580fd0ce6577439c8d0d18ba1c5c2af85e52f06267c32d894111f61decb9a95ca9cef2254b138e769e27606ca144d6d97ba2fec6b68c109cef5e543e64e1d848e40da6d6c9dd12752c5e43b88709527)) (q (ReplayFast.packedGroup 6 0x1f41a78ef882371be420f804f106e535c78e811b262a15f475085c50b8603e4075964d0c6e151c28e8d691ac604da08dc837083e013ca6b86f9023607640f680911ee215e407a85c50b86184c7a0d42b2e2601f278ec27106920ac2781c57d0c8e170277ccebd056213f41ea82849d7b026c04b83490562358427e4ea1883e013c7b885c50b8607cc3098e4da856530403e4e41807e04dc11b826b055d388e00d81369bf3132c2824deb880a0d9c96e4db58f2a20bc3e54d7d9306185c3bf4cdd8c6e1df263bd1eb18db3764a344c67816e067c6344aeb8cc23022531c7512149297e36481232f512046a079840894f2044253496186ee0eb494080fb0d470c0403e421b843625147c5886f0c2221d2315d0ff130606cc69845b78f2a3db227ac49d03f2519a21fc7852d950a6e901839285072ee40f1c36913d5057e5df86d5177903265f790ad182502760af809d013623e421f8aeb133102760af8277019218ac0f1828301fa0a6c4719623133246cc66e84c3127a005c009801525ee515cbc8809d2472295c42c8e4d2a8e298c32c96e8853716dc52f80fd12c209dc31580c9182e0d1c2af946123ba07c45da893f12ca5d0427a8e1f310a1a8a141c15f04ee18ac06485b7289a577447189992366267c49e89410506027414d923910b25d04aa395030e3606940c08c670ef626c432c8bbf177a2f0c7268bba98cf35846088809260e0c9caba887718ee2aaa141c8e30505297e61197172c4525864a7930f30fa2664471834690b3226c7a089248507606cac441e382be09dc31580c90b6e24340f189b310b226bcaee855f2e965dd45f68b3115522bc45fd9621174203f44ce899f101e197c1b49307127a24fc4a088c1037607c4ba0904105be0a0c5c483ed207e2354797985309ea387cc428c11111214f49e544f585fa0c0c2814283ae8207c407e8277019250ac2818501069e0be417882fd09ea106c1418c6d2c9a5aec0ed4859a61e2582315c679129a3c7cc4397a903b2075c6be8c670e421bb457d41e38b6e078c98f8a5e8b6f16dc77c8ebd133a18ac1a389b315164bd2315c73d2ea65d54ab4443f8bd623e465f958d2b121c84b868f1c868f005c89442f3a62a3fd4bdc418d9062462a0afc347031a057c9cc8c4e82bf0d1c0c69511013a057c21f82f30c561dae4b99772887f0d1c0c69511013a0bcc21f862b91de560c4cf443f85e63dfc1a3818d2a22057c4b98fad019226bcba597750f165c62179c347031a057c179894f194a4e4a179d5bf27250636750818d0cf2253478f980b2f5106360af83471d4206345fb8a9730fa2e7416391dd099a07c466e894b120a0bcc1f283f70a0a0d545b542f3952e2eccc3e82c723ba252c60a8cdd120a23045ce836905e62dac12f88172d5e0efcb6996a885e72a5c8ee894b19ba24140f884cd176661f45ce836901922fa41aa805f30fe5c9c5c28df9169d0b1e4d88bc6831b3a8478189610ed60634a2b8bf5172a2efc3c5976f19ba2304163929716c50b1ea2b81f1099a03245f0835500be61fc2818b7d168e1154955418d868e1dac7508f0312c2057c4b980c9087e24fc0c682f3233e18ac42c86d50cbe337446081f1099a06ec1638b0514fa2e343c5917f26420dc402f8b59102e34ec67588d520050b1e0f884cd0cbe5d348bf865926425ba43be873b28560b1a42ccea1068e03240af8f0312c21dac21f893f031a25cc179919f03e213345cd9059068e1dac5d88ea11e0625845cd83690c56197c064815f013a10fc49f818d12e60bcc8cf81f1099a06ec49e8fad12765ddc3c887931c822da442c97af2a8e1c6cb7487790cb2195c6f586fa90b32ec41b48ae5164a2a7436a865f12e62e0c42c92ab204640fc5a698532da602b45eb462b9d420d1c064815f1e0625843b5843f127e06344b982f3233e337446081f1099a3eb45d48b932ab22f9c31583e507ee14141aa8b608c572e4c1b48ad5162a2a340dd86b922fe2d84334866b06aa61fc282962b168a3ce47118419062a09846298b7b233a26f47ac8ef71b6a18ac429519f819225844b9944d174a2ef4ac78b8ea0b30f941fb850506aa2da2720cb9b06aa61b4c3f8b8310b24aac5a6418d802e00540c6443f92e63eb421f8e4123ba4dfc97b9585241939065d28a45978a56145c749e3902a2eea4b0cf7f30fa4bd23b5c94b133a057c4b98e41133110febc891dd17790d1e750931f1a6e0d1c33c894d1e3e313cbd48cb320b218ec63386ef2f750d1e98f8ea1019210fc54b8f03178e130c8f9899d133e55dc49e893f0c7657c438b84770e46112c1a382c90a565d2238cc52b134d10fe750815f01923c0cb6a862118ea258469b931f12e64b1c3288ca511de24fc4cf849d098651345de8bbf171e1e2c32f893b06c22ddc3b58a45178610fc4f18719012929165c780c9177a197c4b0878b12760d845bb8a85159a2c3421586fd101221f46678e09148a087c5dd83e5283a4a0439d978493c724fc11f843f310a551c4f188b6948b197c4b0878b1276202443e93cb199e5df429a919f141628dc4ef920b022e216c1e082e1057d1dae5428acd01922ef4310898d0dfa1424bfc919f177629143b552c79d42057c0648f032daa26bc63a8d3712e64e4cba5955b173e130c8f9917f133e55dc1b08637170e535423a92c71eaa59bab6acc75263e) (q (ReplayFast.packedGroup 6 0x11ac22a96a125ea130c2265641a1fe1d3418189828d3700540098017003e010c7fa852b0aa61a6c52b8e31152e2a6cb208c5f13053e463298f909e77005400980170d3e007c36889ab135e26cc83a8aab25ea3ceca2b86d50dba2afc8b690ff0e9a07e468494e70d513cee4a68f3a95671d34356469f8da2005400b80130d3e2afc36a8ab28d3f1b4400a80170026010c98a869f2dee19c4a83469fae1202343688015002e004c021803d0d3e5c64b519598ae3319642df469f8da2005400b80130d3e45b436e8ab3ad46515a34fc52b25ee1b4400b8015002600f498a9719156619c434f959902c6059c41c883f0a9e07e40fa926914ae424497a807d002e00540099093045a2c0c2089845241a0fbc51a57198da2005400b8013007a4c543a686a7260e058c0fc929b93624bd2559c52b0da2005c00a801325362c0cb8c9599107220fc52b8ab321215c663688015002e004cb515709ae12005c00a80132b321b44b5157098da2005400b8013008600f432c85c4adef005400b8013008600f4acc865910661712b74c9b122a62aaab6cc6f30e9a4212b6acdd110d93f3e0098017002a26ac4d689a5068e4bd455596d524ae37645458cc51b762afc51a8fcf16062a5c58f8a57005f198401756d5802e005400989ab134a0d1c6948aaaa1b319a486c56b598b611d40c7926900f2069c6c285ef1ca63a9c44a886cad5f041436450278dda15fc3634ca3822a328c3f187e11196409ab54c1b70eb15a7630986190ef53cb63a58f2cacdf0dd49da50dba73a436c6034edb9db62edc1b48ba0823f048c08f8ddd007d58be1bc94970d894e2e9c587fea6c301442e3506fa0b641bc091946a879324e42028392878b0f241e2849d1c2e115c1b1821f08660e4c15a80d32bae1e8410e535f987a1614139883112a21e54c00985726c260341bf8ad326be5f12af8cba5136626c45da8dd9176d56a64a0893d08324ed2923c941127e03ec923558f891633faac6c7750efa56260d881faab0b35ec35655838ba2233c4295569a4d606dc3d19568aaef49ac0db87a30fa255a630c85192d3a01f2ab2c6750a9a1ac493587d0aa6b208c958550388325ca2a6bcb1d013a2cd2a6ac96328cf2e8c04e8b96a7330aec2194de9a7a24c52060caf3018237a28e4c79f0a2e4722831c785178d4186831809d1d41116e5c7845b17413c562c4943b01364e62750cf151d422f82198d061066258ba7e1cfc3174151866aa95e707813e9e7d38c26a81f2ffc603887d18054f0e8e78693273b2f7429d8c10a73323aca314f159d423c5298fcbcb0e4e2ef2988d8271b854c168c793110899032e3a680caa5bb259c4b48c02a5b70e0cb5a52c7ac6a01f291ccaef1cbe5c32587c889161d1b6e4c388a51dd5129e36d84a6a4072e8c60d91f384be2cca8f7c24700f9467e1068feea25309cc67650ad914e53d22b4c5650ad2314282cc50b0ae141061b08cc6890726144c184831dd53afe8e3879111211a9675f86928b5316a42ab85890d4a442a7a0d8030be1363ead48bee9ac70ac4157834f049d19563ca8d69187a131c659451d8af2151c2e044b9809e107c78e835529c24bfc7fa81ed09720bfc28344b9809e046c1aa841f29c24bfc13684b903da01f4c3f850703b206cc0b044b980f201ec32a824f0aa222dcc0c85c086bb25144a3852884d30a8c2834149899a140208dc6f9023504de20f804f30de0ac208dc11b009e368a08dc41f009e1be408d851d107a023409b8ab5023e049409190ad06ba122c6c7803f0aee19ec523939d1b3e0eac49e814904820a8c03e84fd0a8609a482c85be86bb04dc091811f156a147441f883d0df2107c0278d6304d222d41ae90412aca4d0a134c1370246047c08d851d011a1be4856818f024a107c027912904d212e41a4832b05525c5411b807d007e150c2f185771e8214a225cd31509c615ec23a837708a20b3416a807d007e150c25c42698246049408f841f0cf600fc11b826922f6138a894c4cb29be4c521aec6f9215a04dc0928ab502361474046883d009e00742bb867b1e8241642df8543285601f4120971506ba0a12856c41f01ea07cc7b85059aaca14a430586330be53d0609b867b0246049449e98469ac704dc091811f0df2107c0278d63208215dc2df86530df2107c7a08f7103e639327a0c41f01ea05247a05041a3de00fc11b8269262a15ec2df864728560eaa6b1c1f91ac53906b8a807c9ac704dc55a851d107a4b6c37c841f009e3dc407a8f410a86390209bc41f026e04846b180f502923be43268653262a13147a04ef98df24d0a6dfc5750b7d358e37c841f1ac504de37c841f1df236fc07c93c303da1abc06781370c320decae94ef98df2107c0278ef903f24a82046c09d01193be628e86f9083e013c0f68f7101ea3be42d693429f5b122c2804ef983b23d0477c964d0a86194c2df4f8b8916262a77cc1d91e8220f400e8e409d43198432f8bf09c83194c2df8dc50eed363e11b8379091654d228ec11b0df2107c027851d0132048c09081ed2eae36fc6c7801d2609363e37c841f0a3a07b47b8811b0242013c0ec97a30752140228ec6f9083e14746b1c1f91ee1147608d86f9083e013c07c80eb01ea05246b1964d0a3a170c2ba8577262a04dc1a497d09ac7007411b927d1b1e0054720857b26051476b2685432856) (ReplayFast.packedGroup 6 0x2aae00b8015002628965128dd08d3f260c5318984868f25b4674430b87ee097c6aa84ab095a0da4672955f0d710a7612f83f7102e1f7449b83bf0776071c3c687e321c20cdc0888115233a31bc87d830a807b00848488817262a005c00a8ff500260a7497a83d9007a3dfc906825f068e2aac6948dd3003e31c454b43478042424440b829d25ea004c7fa8015002e4c541ec803d1efe483412f809d1a5e515c34f8b03068e24dc79d8e870fc206440c79183118215ac261899b0e9e5e4c49f92ec868f1a7c581809d163e4c540098ff5002a005c0109091053a4bd41ec803d1a5e515c33389af068e45b48bf8a97112a238c571469f88d6027458f802121220a7497a80131fea005400b931507b200f4697945719ca199c4d7834712c63dfc906825f14322824019802d16660eec8bf893b038e2a5c3c091a913be22547ad94f5066e5e4a1ecc3e507ee0f6455b403d802a005c0098abf0d3e4c1c4d78347013a2c7c39386610042424440b829d25ea11ac98a868f0a5600f45818d71241a45b449b8f3b1d0e064446091ad8986267a8b6c02121224c546b8920d04be027458f8963002e004c8bf893b07762a5c3c0849d112a238c3e8886f2d6a2a8a01ec015002e004c55f809d163e11ac8e780d30e4e258c330803d262a00b46ff917f127645b454b878103f22254471816310da1be437785ef0c16183c383469f853a36ec97a429d813a2c7c2358017002a004c27289b113662aac1a396e9114e495c6e887231dd61d344c28a3516062afc17f8971005a19848264021802a005c009802125ea0a7455f869f1cd626c44d98aab0e9a5ba41a34a9390621e543ff469f8d3e5664983469f802a005c009802125ea527400a801700260a7455f874d002e0054009829d157e500c58180211bae493c95b8983146a3ba454b8e750f0a1ea400b93890cba5a0a14ec02125ea005c00a8013053a1c8c4d98dd1068e2c0cb748a57152646b483a8017002a004c04e8b1f053a1c9c5558723130600848d69075002a005c009809d163e0a743938aab1ba22c0c97a89b3068e225c54b896d05e71e14820429d80424bd400b8013002a46b483a829d156e0a1c4a782f313662a4c1a3429da35a41d404e8b1f0cc2008497a846b002a005c0098a1900660ed41f9829d146a13741b489b113662aac78f834728ae376458184571caa1a7ca948a568d3f26c455588a710761a7a14ec021235a41d400b801500260a740168b031ba34bd400b8015002626c44d98aab1bb20d1a14ec02125ea46b483a809d163e005400b8013053a258c4b68dd115550a7601092f5053a46b483a809d163e1984a8491ad20ea008497a809d163e005c00a80132cce374654b949d11c6027444b96a1133637444c2843d27915a8649e96d4accf19846744a93a35a41d400b8015002600b401092f507fe00f47fa8ab71526253c51a899908ae44ac1c8916d043e105c157891905511b6e36d8482aa134bdca84893aab33008494d54219922044449c836d06d6467435f51ad804226b497a4f3b802e0054009802d06d22c0c6918a3489470914b234021a62a005c00a8ff50026128ca2b8f3b068e508497b8fcf20ea02744a68021235a34bc7428b1f2fae483455f8a350cc246cc1b488e319d22a5aa10cf3b068e128ca2b8015002e004c021883512a250844a197a89e7726ac25194571e764bdc4a89315002e00547fa801320ea00848d695092fae4834742865d189628d279dc4a328ae243400b801500261f544d59075129a5f5c8d98f1f120a2a2c2af4a838cb220fc2e244a388d6005c00a8013143200f45048033262a3fd47e79075013a008458f920d0cce2a0c00f84a3160600b41f691ad1276542497b878d0f1e3cec651821f2f2656648b681111efa37ac35f83150ebe4672accc6f91b4554264a595089e773f3c83a91ad002e00540098a8309462c0c016809d163e199c49d8f3b0f06295aa84c781002a005c00980431fea2a6c3ff8a9710621e1452b51ad813a2c7c00b80150026258c4b68aab15162a5a79dcfcf20ea2a0c2518b03262a3fd4010920d002a004c00b801f005a027458f86671e7624ec4b18f919b762aaa79dc3ed08d6199c00b80150026286401e8a0900663fd43c68ca32f2620f4157841f22da0444bc44ca399ca203c3338e030ad64f043af8ca2894700540098017144a128c9834a839f9e41d404e8b1f0cce4c547fa8021241a005c00a8013007a0d54541883f106a5e4c97b856b1e762c0c20c82a91f223bd48b64f91883207e4b8883a902c13cee541883525ee005c00a80131076295c3c1883f2f2615ac1aa8fcf20ea027458f8667262a3fd4010920d005a24ec4b889631dea28d4555916d08f65c42541c3551f9e41d404e8b1f0cce4c547fa8021241a005400b8013008600f415882ad0832107c8b6811115065e4c9e092f711d21ff2541c6590b8224b43e497f294ef20d454146db94ee1b6a1ecc4c907b1364e1b091ac8d3f1a3c29587d3043e599c4c2446b8da2005c00a80132d46005400980170d3e007c368803d262a515c36a86dd157e45b434d846b135641d234dc0f703ea058a235c6d1002a004c00b869f1e76515c36a8abf0dba45b401e80432b323e443398947127e4c540c7807d0d3616fcb20930708d6364c0b1446b802e005400980d301f22c0ca84802d0726))))) (q (q (q (ReplayFast.packedGroup 6 0x4b1a020c419128a25041bc837b008260340f4806b00de153430d91a71c9a03e41d087f680df01ac02081e912820dec1bc8945301a251c20c8dc1116a0d5403786110c3a47e435880f907425f92037c06b008207a46e088b506aa469c4a0837b06f22514c068947083250ac726807d01f24e5402991f912c260d2035c04103d225041bd8379128a60344a384191a5201ac6e08efb00e222e4726830101f201ba038c61d1a9901be45c834f05660aac02982710af247e43fc9803120e02742f9406b8832153430d8efb1172393418080f90fed010620c8835106e20c4020861b00de01ac77d8e4d01f24a1c6a6406b944a01aa037c8371062186c2ac8835116a4784037806b0fda03e40299714808320c441b883506f60de44a08947128a010403d86110c3a1ac407c83a100a6353445a807106ba57ec049c0950126004a038c831106a22d420c87f30fd60aa41a48fb0808320c441b883506f60dd41bb8379083250ac02088b51df622e40388e4d069e03e402997150fe61fb41ae91d31b223f2c2f94d91aba213fa020d42b106e0dec1bc841900d603ec07c8c5f00fa014c1a7971504e21fcc020835d0bd2004c4b0c50703a65e0a0f4c06b07420de44a0894701f6317c07c80f30f3a1064c0687f703d201f41a782b300a615e48fc885f0ff11fde30d854500fa014c6c841e992821e7490f894700f618447d8852923f21fdc02982ae80d71e746e389612552250490f806b276e07a2954c419075a574c935861b0d61258649f89470cee19d4b238237301907a620c93a32bca574c45f88e11f6101ae6e3841927461e7444e8c5f00d6228c7768d9f076638bcb8d8961128e0dec0388aa30d62151428b92a90ffe23d414b92fd03d206e40eb84fc9b8f374c9b38831106a10649d1879d2a3222fc6e3861b11ea1fa435880131f0e251c33a9647046e02429b3c831106e20d420c93a30f3a026c47b827126ce546445f861b0d6224fc33a86712fc54d9e9d1879d00d6228c7768d9f1c5e251c40191250d61371e418883508324e8c3ce9519117e3ec430d96470d6208dc49f86770cea371a6dcc079214a36e29b1c8990cae248a53bc79d297654848f588e1106a0d546ae92911e9e24ac44a8ee5113619440fb936314ee1fec4a88589003a147c65b936700260c9c6a4805f00a6299c1565367812e542416b5363a97654848f588e11aba20d494888951dca07dc1aa892b0ca2226c7a79457184e1e741298271002654245dc90652abe49ac0d99367127e2544954887517fa1ac49b18bef01924fe44d35367a8ae238441a92911dca1224ad78b8b036649ac136889b06aa3d3c0fb892b0ca209c400995091772094c6ae8ba30f3a1fe49b39425297a35245aa8f4317de442cad286b0aabf2e8c1aa970b0a0656bca5ec49d1aa94d9e3ce9367302652f2a84d3f50982140aa5ed36326cd52ee3ce94bb11c220d442c8eeb256d52ee5459468a93b07e437c8f20a8af254c139883522cd50362458a56a7f326945f7872718114f9647688eb00254f3e3bd87790cb21bea9e4d0a32bda31329e3c6e70d894d7e6848500a61b15f47d751678f3a459a983c5010a0a3dacb3952f7ac4e5032178c2f106b14bd65d5836917294bb62089096a44b1dd4697874f025a489294dc6f32109493e7ea8bc2a45b1b9c697877903a252f2906c361068d418e8318bc295071be40278a82a3eb2efc3338346a2db1cac4bf512bab121dd287dc20d04f942461df9075820a34ba7fac0f90dea2aca067d3c7019d3f3e7f48bbe9f5b25ac4b88bcd013a2f027c8c4d909b64f3c0094c6b883a013c41e824518d649f4bd28dbd12820dec2a3980c9e772544c2b935f04e630f465981d907be1614a5d489f813a227c437886d26ee01ec9b3489f813a227c450936726ee21d273fc03700722ccc5624e6b88363eb26a4c41f1a9127864f08e2d1ba305cc1604b1f907a35da581d30d00252b8e330875d1cfd12162418d310ea612144c34abf8f2e22744c187cb156f18646214aafa2564aac5c74aab89b6004a52bc9870ea640aa293c87118fe24a429386510bdd2956ade899c946b186c3544a2581f6317a00fc37709024fe494640159fde14843ff40138026005400b8a1f003e00844d992f4804300847358015002e004c7c88043802e004c00a8a1f2459008600a8013002e287c8fa80212122005400b8013008611ac97b8ff51f9e41d454d8a97143e007c40f8a251605287e7e7907508d6338c97b4a19872a0e440cf82ed143d2826023830688d700b47e7907487b324dc1b28367137a400c4ef88d90fb900b698a8017002a004c04e8b1f005a199c33094571a5e2afa019c02121224c5400b80151fea004c20383d925e900b600b8015002600f452b8783013a2c7c555930712c624ec0168b03131a00848488a0900664c54235965d21262abc50c8ab71ae2374250cc783102e0fdc12f8e8706da0dac5378d6b0c5e142c52a88dc88d7005c00a8013007a295c3c1809d163e2aac9838963127600b458180212122428440b846b14322824019821f04462b8c55f90fb1ba2005c009801506d228d40168b0306be027479d847527c943ee98a8017002a004c55b8d7125352b8e4b18727239e5b5c34785350f5e319c4bf4aab802e0054009803d14ae00848488aab1606100c016822d1d1e0e4443b84551309) (ReplayFast.packedGroup 6 0x141a741c4eb1d055a860fc8da116be1414b11899f1a5a2dac460891b16d21e2c9a18c610dde2d8a6fcc34d1bf13a0e0fc85010a0e132c266835300261944477877b1332313c39193871c5e3a0c6508b60ad1f563c9d08d72ace72dac43e8b66a91f1874935948ea67b4cf477555c796ae101459c8fd303f23f441f28f7f16e226944d58b6f16da538cae380130ca2575e99e8eeb0ef54cf6246933cab8f07e4263935f0ea2571aa71c34d29c554ee0fc841b0916344c28393a106a635cc7758f8aaa1707e437c877ea99f1e3c49d82090fc14a763ce929ca7174e2c3fc54bd8f9a1f4c3cc8dcb1315297620e8a5ca8d7085ca9f545582de10d2a20c49329793b2ea6f930f1d96004a8f1c585299d417e00e879b2e093bce34194ea9d871e547614d6586f20dec0484cfb8b7212442498d3114d73bac4c145b9930a261c4598eea81df03bc04844df8b4e542a1e2d6bb07590ee6280850706420d621c2d53b17790d2e1c28090853f1624a1d8d64849f20d44a9945704e60ee482f9455023a105c2098b55049e0f8c082829f288204ac0938bfd28d61b743fe856123d61afc83086671cde302214fd05f12a60f8c08287ff0ff615849f2812d03aa2ff436e86bf0cba199ca378c08849f0ee482f9455023a104c5e68c131716515c610878504e6254c41a824f0ffe1fecc0098111de62ee4ac5836307ca33ec1e2424f8772417ca2a811d08262f341f28b8b04e620d44a187a1049e4f4414f8013069619646e1429fabae13440698a6b1771093e4a183b920be515408e8413179a0f945c59457049e13445dc958b0789093ea2a83b920be047420b841323c6309c02987a104e620d49f2824f055a0d2c92b84de849f20d4bf9829f1249047613988351dfe1b340ec930128d651043d087fd025604742dc943b00a6397412782ae8b7309cc41a87fd27a2004c1a597d30b7216bcbf98926a8ab0ee482f8273106a103ca2a945f03b24c04a3594410ffa047463b94e1144a15f402943b984e620d43cf83b9081e0dd4980945e877320d44a982730f3e1ffc2c285790ff64f9428b852124520074a2b8c13171659cc1dc8bcca933105ca4c567384e620d41aa84131ac6131c6e38053277e384a1dccbfd18421e1427283ff23c6309cb398bb906c65a0c22b90610cce0e4c60480d3077159ce1be8ef307c60754b774fef803a1e847f75667b0021ffc7f795a52fd9239e47288e70025591eac485b6ac5f1bcc37690608a6738b42998c72ac4f0ddc22855fb9e862fbaaf6c36906c22edc23f8b88aba721bc31d88729e0b23d4782559990de21d430885eeab1319f433d8090aabf42dc2264fdf899e3f7aa8cc0f7036e1ab262ccc590d995326228844b03ae1382a5ecefb130952ee26b84d50025523e22696bd035601f2078c0f101210fae1b083ea992b4b0464a8090a46f198437091cf0d1e02b406e80d7246d343e33f8d0ea6df0b549b750058f1a4012235c4cd099611aaa2cc93f194951262769458a88b19dc33a809112864d262a99348a84b15142de537796a21b745fc509b8b0a583a6dcc0ff0da236e4417961b0ce2426a9b3d38728894c0e0e887769b7303fc3688db9295e426cb0d51e18f9a1f2c123855500f9476e07d874f0d59426e4a887950b6e3e1cb174db98cee19d433880912c3608fc84d40ff8da258ac6dc89512926476c4a189470cf619f40489303105e08fc85a948f2162390c6de87cd084e01442a891e12b86171407f89132f625324a905303a3b61b44b158db9292625444a1867b0cfa0244981883326ce251c9bb53f99b8a1dd29dbcb510dc62faa9bbcc7723c254829b3d4930da236e4b15895123b6250c33d867d01224c0c8139367151e50d40ec8f1ea6cf09e43f6812f03b2268a981d3030ffe09b402852c79dd61dd49ba89832553185c45c51e1891635344c2944927763baa8edd62b1b721b44b0751d59dd61dfa8d5c3010495024e4188092a1e3251c8784db9ac5615fca4948a5a92e161c0098475098206146a948a3a3562a62193c4c108950a8647b8012846b4ddc19381f38982004a0f4c07900ee122407a94f1117d01c620c848b00e208d48ea88a318be22940f98db901ea58141d9971b06ee0dec04885070a020d2415182a123b607a211ac48b08320d546b98d13036208d28eac0710916353430e91b5036a53c477d51b580fa0d3cb884071891610640388419236a4e8c7758d4ca36b0104a248d4c80e30dec6cf83ab01de0c04038807c9e3b2d541fc8ba28d031a0433f80909b232e7c1fc8b5083d31e7400998352369024e3ca93b480831064020806b0c36184430b861d1b2207a424583ab237e08dc048879f0cea47e429480530b06024c78e80131f6307c43bd496197462ee46108bfd0fef199c0f141e9808201ac30d861d1b22370420c89610fee09b411b87a11d8a08746e388b510c207a449f87fb106e014c15484eb2d1d371e41a83550555364607986770d611fde4b0804100d6186c6e08611083202443cf867523f24aa407c83a900a61fdc41a91d4944b254ca3a945e92c30104035861b0c2210641d683ab01e608dc048879f0cea14a44b080938fde2522048c09101252586020867500d6186c6e08419237e18443cf91f90a52014c78e858300265c2c3fbc8b503d3322ca9040958cce1afa037c9f303c901ae20c8fc72856)) (q (ReplayFast.packedGroup 6 0x205c0a9512b8f16560a84dd4ad185d36361bf8d8ca10f0614c16507f900e59927efd5892c513f6e1bc98189dfb19ec84d40cf8ce6033a315c74d0c553b4640394a8888f19fc22346c38ce25c1a33ec37d1fbd19de1ba92ec8ceb19d483f4381a95603ca185c09d1fb5040633a830a81e70dfc080409181e602420bfc17f012105e60bc8090830b0614048412b82560242074c0e9012103b6076809081d703ac048418b83160242062c0c50121031e0638090861719dc04840c381860242080c381012103360668090816302c4048401b803604020c7c01b031d04ce00d8132803300640c7412f803204ba098c019026109d698f8bc083230dd40c8895525da049496a84db09b25284a2894eb04fe61940484191928e25540c883dd0cfa0f7cac483d70cf63b4433889432896330cbc493e8842b26cc5e24191ab1219f44a3809d025a064426992d7042a4ef479f4191ab1219c409290b50cba1ea40c88b3f16ea2ea46ff8671175202745d68125025a1b0cac489550e4e2edc6dd90e907ae3c7a0c8c12d0cfa02740c881250d860414ac481fd0ce219ec4a3865d12aa44ac4d183db1c0e09d44609435210e23e4129830b170630dc69d8b8486170274b5e8efd23e60c2aa0cc34718390c2e7bf830aa3e70d8c6748ae918062fa45b58aa1200a440c06f8dff0abe4a7c3928fdc9dfb2cec5a68efd169d44aeac4895509920f5c874d12b133128864d98bea91972fac4d98bbc8abf1b8c874430b97062f9c5a68bc5283257bc5d8403d807a227444a952129be157c78f403d913a22546118c19301a301c5988af1155241e443b8bfb0cce0c2c5a986dd2bba5484c0581f717420fe408891f317da4f042508bdd119603f414e8b6f144220f4aee8c23101e1904326890f0abe00f4199899d2dd256a422a92ab171147ce44a889d301a301c33390790e9e0444aee81f70ef21bccc2348cb9182232c4cf849d284128863bd872324d606d4a78953c861722745fd980d180e306444a90792bba61348f9830b0dea1be4510980b174128865f68c2317f630645ee856b0cce203c5988af11552328cb0f878d0a5a581c37f868e8617041427281f518462cc45788aa930be52745b7986d02ca0f9420a841b17422e2408b825f06c20a741dd8a2112e20c2ac36c1f5036a1de2c2fc1f530be48140da9830b0bf2f742b58b3115e22aa45b7805502d210549d98ba0b09b2fec36896210db2615c5ee51f3913a2fec8f986f50df22fb4ad18bdca3e741e40fa889d112a6034603984d23e65482c2bc0f70e9e154c35951f3a3e64d0c3bc864d24d6157c28051f387ca105420d841f17422e248f98b6eb09b2fec3339847a7822f72622c04f188961063af81171cd960ee5f6896317c560d60d781a526dd60c60fb8778b05360a46135827978259863308bbca61f59acb3086bd1c0604445a14b03a61e136c58141ad835e06b41d85819847e08727c3cf871f260242a7dd4fb17cd5f9628397e50a01604e90f98008303060404857a7a4fa03bc1d64f95af4e3e545db580d813a227444a952086970e0c1a55801802623d46ce544b8dda50c26cfd44b1b3e2e1aa25c36306c22ed45cf9269897a11ec6bc97f91309367e9348d9f173e0d7cac9848b2895367e1af836906c22ed45c3847b1b3e512e6a6898528960eaa934d521013a6004c058b9f06d20d84bba8b8718b611d42809269133a030c717580b9efe5482c00c4c909862e7c1b48bb4aff3187428084ff03620bf403e57f3891601c44c257f19a9a18744c257ef872a1a4c8658228843324f44a283df04324a22bf6c0f52b255f96190943ca7670fdc14e93b32346045c49a8937235241ec7ad89deafc701040c653839846258c9c1809d18095f5e07c95d8afab261c3ab902aafa3041492257bb898614021fed3e50ff90fc61f88b3d16e60ff45c7437b86f20deabdcc5851f1d5ea60d982ff07521252bc2cfa92f0a307a9f6c451220a0b62928d3ed1dda22cc92852dda5ba30844b68c08af4702640f893aca257337431b912aaf27074c9d657918b1618d404c958caf1323bc627578592da301abb7c8f911f6004abaac3d70b0e392aba9ce1117a553163cd94c4ade7034caf443f187e25bcc5bb574d83b21b1aa4bc26d19d90dee1ba837b292e4e2a9f5c5d127d50e6e1cd96c6ae931dbc99e57418ea23422b97cd5b0a0d405612c9014ae5330043308be6ae4f2ffc3308be4a24b449431f571b926a199c5e98b65172e4694600570b972a199c5cb4dd797fa199c60446ab8d562fba559ceb12d7a24ea293c2f505f6149a2eccdd70e9a176455957098132025c4855705994a5bde4ce984d15555bbe5ad836316ad03460688090a0ef41dc5c056e9899a140ab6acbb1174e3b7c5d4412797720d8c5c5403f824e00fab5ed417176625c46014aeb95d62fba55bcab7130548be3ae8e68834f0cb418f8924803f0ddc240922f08a2030c0d3801ead6b2674b4ac4cd00253c1e41c8f069d0718741808ee5116e22f24add5c712b62dc44d289ab1d05256e4ad969516ba5a8e7bf8fc492b7571c4ad8b5d136226cc741cb6f1bb22db24add5c707ca07e44ad8b71134a26ac5b78b6d267a54ec4538f8a92b7571c0fc895b12ba0f947418b6d135e2dbc2458d4d130a141cb50c2fd1dd53a0e0fc8df92d421334009865111de1dec741892924d6) (ReplayFast.packedGroup 6 0x213c386425790fa2c8454c8ae1110a0da48038d5504b6095c3258fe508ca10d2c54c973313e132cb56589f92e6627cb5658a78ace045c9cc58a5976621f45d758a192e66284b5658a3911a220c60658a1b13e1324b46589f9a5a21ea1eace4b12a604ac1ea879f100562761908012b13720d413987fcb10b23acc42568d93625a32686c27327a20e044198eff0d9a076400993e506425f4c68685af124d5b2689396c8b13324947a2890ab12f3dfc7e1588f86a64e1a921d3e52486623ac4acf692d59624e4a98d1eb1231334696588fa7ca010cb60c34d124938161b58e0498c7105c631547592a21b14620c95112863104ac4411f8b0a161c4a8811e9d2b4f944934c63824a3164366858501e5192e442887d2fb10a26a1584eb0c9500ce63182892ce60fdc7e18e9528ea0dd41f296c11dc655ecc4784c903f2538cb538032b11f5ab414456c1929e5ab64d28fa6ac2b1be48dd547997ee21f45f95475851259cc20197c6a5d72fa443e8be4a2372f6443e8bd485132dbc144840317110a265b7828907ee3f0a6b6c4c5098e004a589c3752d810cf64aa94750ced0a26abd828918c65b4c74a428998c63a54abd83e500aa0a24883837512a63b8c9f292f110ee0cf4b3a8d1f07b6004c13c926d0b063a541f2957b3116176cb56433d97ba2fec36c837512a63b8c9f2928f07ca3044a3a8651125213ac8df8bed2bea4e7466883e5043e446c1d9428980aa318c74a910718320f946318e9518222f74947837516de2fec36c856b05122fb4beb91bf01f2087c2438b13212614acb0a940f0cce0cf49758c26851330645ee8d6d0512202a74ace952ce651e42038bc2a8f359cc43e9478af8f5f1c5c04c6398c659cc205988d969e21f45a5588ba856140427f81f731130d4c03e58859066193c4914f6991d2130c7b45881929623a4416903326a2069c87d586f8dce161c362586d83e25ba21a8c3512681612e30c855896072c0c4cd567ba6020f6aa9ec0670c121804a9e902d2cf55e9629d88210dbe24d43da8e09045a08bc11390211392383c30486030d2a169406f8048987f1bbc61f48d791ae33d2bbdc4152e1d5d7641a9290adab1bd4359563183f235228dcd2070d1e321c8dc560193622e92acfd44526d554ae0ec8130aa233e640485417841a0922a0ac57f0cf2583a9bfd66f2bd249f4874c79901213b36bea941526e939ae49b87d7077d384641e97a49503089cac19180900f07e420a85048c5b3b346dd8baf1502485cc438bab013a2eb43339417176a132c5d987851efe2e347088b3f2bce1b7431688069c235af40fc8e6b2d962dd2540cecd1b76505c5da8f7f171a43a49bf8e1117563c7c5408c4e9c232ecc5d89417176a230c3108dbb175e21e404e8807167e384437c9323174d38460fc8dbb175e4d0c3bc864d0e9a5b52540cbaf0c4202645c6809d176632cc31b89971c222eac5409343100e2cfa540cbaf176621e44038b3f0df21bd4b6a4807975a199c5d78bb1100e2ecc4618a8116122acc1b68c7111aa30a43af8c529c23544437686e7174e38445d45511a6861b149d486c6a6ff43a45d8846b133e505c48250e9929654448ee937e988734c46214ecd97663b345d590e92eb9470e41f8ed4a1d337644459321013a2eb43338ce3068e2ec2766d0e91e3e621c3768ecd11161964b0084dc9d9b43a4af88ecd0e9a43b442b4ecda1d23c7cc43894d1332470c59f95f116ea1bb404e8bad1752198476686e301be1a443918983130e1de469881eb2891470ea5c95bd09ba5c1c4824ecd976657c45ba809d175a2ea433096bd175e215c3c28723127637fc76694b9167d43a65d391c31e3e621ca958dd919f62ebc874931d1a5e567a874cbaf129a266478f977b2972136c98490e90dce567eacf853b175154ae5d28bb32c62621c78f809d175a5af44458ce326424c745d88d2f0f16331c5d451c3813a2eb45d996bd1756199c8e1874d21fe59044c195f11dd212540d7952b1116229c9909880aa5754ac4a5977b14aa57028e1cbb31752470c6ec8cfb30962ed28e1cba516ea470c4d98ce317695dee4a5935b2a225dec4ce51c397522e9c04e8bad17665af45d8878b102a331c766888b23855af6c37986d2b17562cb5e586f976e3e5404e8f82b0db61bc5dc8a8b30d961be5459370940b253c502586daeba149e04e889711c64adc3a98eeb0ea2149c52b429b9266038414d433b8cc20ceac33d58928696196264841309fd617e1aa8659107e24b4c26c897114e22bc6b98dcd294960b6c1694bcb08f35d44538d09206660b64c482431dd560664108f9c9f773eec11f8100aecf1e1463257078246409aa0bcdd911164c8404e8bad1a5236ec5d48baf2e0e505cb82570795162ecab82c66113d5599633389ea9117253cb8244679116119c117918718c958c64d98bb4ac5320c432a92ceab170274ac555ef86ce03641ca5583926224d449c868a940b2c0c4ce4267940a099aa9ed06b0f661ec41138532a9d71e7c3d0964ca98b1ba49b554ad82e64e62a55c04123154e661b489bd1c5a277ca799398a9531bd4356867501d9381e703812aa943196c31a806ca86b1bbc805542192de619a651c6d919453afe3c196308007000c75f51a9926e46a2987c6b5261d319e0128c66a77b562436751c9803a4722976c3612ecd47ce00e94c482a7))) (q (q (ReplayFast.packedGroup 6 0x1f3481988052c2d224643b896506c624ec3d48ab10106020403f805b14d2015c02c8461136226944d78b0d166a2cb44ae8cd5043e08148199013200a0d1c4488a4b13b23744637495d88060fb42028afd160a2be41aa84c9100d1eae4b2846106c663d44bf89a5135e535c330893b0f562c848288b210cc224ec5968ab10106020403f805b14d2015c02c8839105a2c4480986df200a0d1c3c78c87112226f452647ab8f5625748cc505192ca0d8cc7a89a529ae198449d878108c225fc43b87cd0f96087c2958df112ba41423d6c7ad226963d639398f3934a535a828c68f134a1984a6b4ea58aa61bcc35786b312861c8c75287d09ff3143c8284a118c0e18144bf425588161b945008ff9008e2cd45568af520fa274c7078a11147a63cc60d8255043e63d212ac40b1ff2011c6f58fc10522385c6378255068563d63ca8c25105a1f3c295923ab1e70d8c1a3901904170af4105521d80f601dc3ac509786ea4b5490e9096b1e3151459186aeb1df3e4c048509d902e20ac5ef909d183563b63718b54b1d7205c5b858e9b01a49e2c73c40316e163965d183f716e1480e0829202b1c720b404658e1906a0232bf0c3752aa122ee3e597e11175637e3c49266a7cf27fc1195379a6f24f9cbea5379a6f2260a286c9c513a627c44de850d244529c64a9967514e20f72c6ec19b033e051ac6dc0ed0d5d375617f81b300f92f265a88bc9173e37545fc58d998061c9c5f458d78f2e0e9c07790790f99635632985510b8d634e1a58948a71b0dd49c68d648b4303e42d058d197462ff4c688935234963465fe91a11745633e4de98b0b19b07c4a8458cb83ae0062c64c86f10e618ec2f758c7889613442678012b18b01ec30e97cc9e630d847984c518ac238a2087c10f02163142c61c09b2b49517e7c8945eb18303ac06858bf81220eb2bb6cbfd2eda2e8ab01c9432b121fe43fd85872c0562f63cf87a1012162ee6a2925f291162e62b08f528d4b1a943da41cd821e0732972d2e518351eee3dd86aeb16f306461188c3183d62d6470886eb1671ea47df88092ef329dc60d5565a40e2ff2a8dc9470d5145de41b8de286b3132420a81f9100e140417d83592422546a69cd5211f3657722d0c563048e34e435783ad0a9a35922b1c3af2aca0eca288c0e5000a5de209dc5630a2245dc09d85a0b1631d6c3af89deb15715ac5dd5565928a55946b244919dda1244c5550e98f3643a2c55c7571dda34c412398ab076262be4a28d65315b15343e858ab9dda091c3ab8d310d4e1f44bb290e8b15326c45c458a59296266447e88ff314748ac009589f96ee627cc50c9b3170d627e6718b8b135a2ddac4bc7cf0fa61e6c3cc88b7115611e40bf93ecb12b090c156588d96464a9c7ef58679b1a619abffc09f2ffe4eb2c37c07d270e1dd430986a8af270264bc957c7831e0d2ab93c74d10ad5ab65e58ba118320fbc5b74d9b865e366ab46c8f111de245c009877d2ce7074c78f565faa36004aa51c1f1002551e6b2f8bf8a8ab2e0ca12d4a317cd503e1b48cc8a46f1c9c91b53419692037c5f15317810e3b7a975c79f02554b2684a8d2ea403199c3af810f0d791b0e4a686c32402004a926c577284946fe4aa92c8a23718f44854087810e5a3218bc7e1062e1f6a84ad3170d8933de20891be82cf03b40b3497586aa21ea43ed387246921ee32c9340909f45049c34087810e3ac443d897312ea26947d3809d281e213cbe3887d06a633dcc46909125d6331c1b09896a1234e1cb454cf7a122446c4b989a51f4e21f4199808719ee4f540199673109e5f1c0238fc1052608b4605825f312d42464b989a51f4e21ec43e8353109e5f1c04e940f12ee1964b69988d21221dd49c391fb25d54246b1786f3212921f64b9808719ee213cbe389a51f4e25dc43d88771a82424402181f110fa1df449688452c5e3684379988d212b37fc975487d92e621dc43d8087134a3e9c67b90911a82010c266899f109e5f1c04e940f12ea3ac427198a506c621f2848d5e311e21964422892499ef25cc4d28fa710f65c0c43b887b12e626947d383551a82213cbe3809d281e25d40438eb1008607c4266850508263f0c1b0887d9276199c78f9478909f25cc4d28fa710f621dc427967306aa21f426584cd1a82010a43ec35500be5cb40f886572bc65adc021484f92e626947d3989712e6021c14393d5134a3e9c4ba8eb1109e21f41b498a50986302c7128e8690fb021c605828712e600cc04e940f1d6221f47f4947890fb097c49d809d21225c9a427c973010e0a1c01989a51f4e0274a0789751d6221f460a825f109e24ec330866725d64244a3c484f92e626947d38369314a130c78f9479010e21f460a8b2915d233dc4cf88c105391c364a8986e8a2720842d24087810e5a32271c1f11236195ca844087810e25cc43d98912d59021e43b887b2486021cc4f42578cc214ec926408790f625ccc4a849d10f620d4b398973006662a4c508fc32b1662941b48257010e355412d96ad181a223c24e98a312e60274266940f00861884bed846528a9021e606888f15426294ac5849d12e63f0cc5181bb09c60274a078171010e0da421a843b1aaa0ef44be8465040e044c0e4870d0e16144c84a425792e63f0cc5283692b161274c5189a51f4e0274266940f0086188412b8171077a10d421d81c912fa) (ReplayFast.packedGroup 6 0x37c41cb80d31a0a1f0a344c0250e5e1a2275bc16102ca1be402a4dd783f23354b874d05a3ca0f941c48403080a2694ae395af16aa0d5480e89e103f25c3c6b68cd531c220ec41a8dd718263f5460d4cd58ca23d14495926b24b927f61c484032b8e0fb45c796312c8527861aa88068f870084a3e476b804225cc48695208e071e5c93c402192e6008421c95dc80874c2c02145cb81fa449221cc021013a15644b2846106c61c0c3e18d0519aa0e4c0698eb70ed63dfc13b9125008624f449f89af15da30145cf8c1717f24014333893b040a1e0c607843911f2267c24e89fd2ac2558c43b82e122da3f9221ccc050cce2bb410f8965002607c4884897f10ee0bac3e889e1209e21cc15a8433087253cc7f2875b0b961c22884c7230e4e1dec3bc8beb0de6442435840439332477447c8042a24b2534a6f96b48ed70084381876a9d6f0084381897301fa5dca3e1c3ed135e3dfc5cf4703804225cc1c4842b135e1c0c1f2840307da10145b68b9f16a213240fc8807260e1404a72834f28221264021899f0f7706dc31b877a8e0702740108461135e3014552855912ca0d8c66a83930f7625fc395872d0e06274c1708433087212743828e250f851c0e010809d180a1c9c5f58723154a2bb41b1900712ca1c0c49d8793137a0354b458b508f77008423089af154a2bb404e8c0506c615644b2888304ea24ec32e86670cc22fe45f5894d0dce0e1e6e7809e84eb25943c988850f7507ae4a686e72591008604e896508c2008443b897f0e4607ac13a83871ba226c475b4dd1989e1b9c4898774870f09d40f5865d08c22594010887712fe1c8c1b1842b2e060e1c35ed7031ba109d62308965004221dc4bf8723013a25cc4d882752e061af46e8c8ef24ba07c402146bd931a07ac627906083d725941b18021127610ac230887712fe07ac04e89730d7a374473c94fa9ba31e2c3c198d9112a2f943938bfe8d7b25941b18021127626c4215846110ee25fc0f587230d7a374448b9703070f267c26684c9070d41463c18bf29ba32f143c58783058e22545e14917a80a040235ec42b06c60084230896510ee25fc0f58e78870f004c32887750dea1dec91a84dd2c8652942798393116e24ac06986b121be186c89241eb8e46027447188e911de23c448980130ef607ac45b8ab280430e1c47788f1002623a4010809d06c626c435e8d9b099a2f146e8917f1a5e3ada35ec9171e3e1af248bc38711de23c400988e90042212c04e846112e60d8c1c4842b22fe2acca2681f10d42087c6f883e5080614141aa95c68d4323c48e588ef00261f3435087d08d7b26c41c388e90042027475b86bd11de23c400981f1239606ec04e898d0ab2259423083631efe5c2c1f6916520c21974460884b07da0e4c06980b9122e58bc828866717a644d640a8e9ca0a32b6454889352c5e2f4440a87db1e5e5df42b449178efa1ab448b87230f9a021c4bf4eb79a92199c5df4dd1978a609c8bf4d4993622f0235ecbf50cce30021c3c021131a0d8c62783871332252c35e8bf522fe2ca483046bd9332252c4a0893f189e02744c686bd0cce41846008b29933e11ac6a0865106a613cc9c3877a8d7b25941b18c4f152e4364425809d0ab211848bf893b0f021e4c8878b9b153a2b941f68cd50726087c3e688392d262f5c35e899f093a558c600875f0eb652b235ec6bb211a629c35e4387813a26c45e08bbf0cce45fc73c8bc4804311841b18021070e0b1a54bc94f13310e1e4718c4f12ca02744d88bc1177e199c49d878110de0ad4219849d133d008604e855912ca11841b1842b00422a5c0438c0315d22a84606838722c625fc66a8b6b0e561cb411789d30e062acc41a989124852a5e471962313fb1274ab082b524ea2662010c4610712008410f8df113fa0e1e1c3840503f22d3a525c7971d6d0e1e1c4840307da1014ae38b9d169e13246a440219496133426580211a821944477835309e6248c3bd877d270e20e41c381030fa10e1e1c387f1149b145c31f4a4b92e65c0cb11899f11de2a5c52586a123961f32350c1f12d3a027448c891730da1dec3be86a12d51292e8e587d093fb1e5c471886f15ce224641d9290909b20ec1aa841305651eee803884d0f751c0e381901904024fda3ddcfe508711eb617589fd0f591eae4a187ba8ab311841b1855901a60e4c1ff8b0d134a26bc59a895d1659156602d80570102020c02c807f11225f643d58b1512ca11841b1855910ee25fc4d28723166a535c8858b190cce24ec3c18785164a09dc594455988c2292c58e805b00ae0204041805900fe2244bec916315fa1eac58a896506c6293449d865d0cce2c64373910b0d5e1c8c30c897f136226bc04389a5161a2cb459a89752d561562526c7830f0a2c9459489a5136226bc59a8b0d165a23ccbae4a4b8dfa63ca448d8f3112226bc5964891912226c458648919122199c58c87ab162a1b9c32e846106c6292c52680d322161abc9c3855306a6269459a8d2f129a3504b81806d262a62444d44a4d87260f241f68af9201a2c12525c6e7115622dc9c3983091231eac58a8083010201fc02d805700b22594230836312761e04448897f134a26c44d78723166a2c34596895d19aa0e4c10f80d31d4a442c5258895116e5f6c0fb878b164a252c41688e90ff236f428b943b0ef5292e5888b190db2)) (q (ReplayFast.packedGroup 6 0x2c442bf97070542200a4dac7ed0f3a35ec4a447ed8dba1b544da47e9843620143ce893f1282252c4a987e912a22cd45828b190fda2c4441989b993562cb24dacb1501f22be23f6c3f700b2016c03f80810106015cbec82870142029c36c8e8d20aa169410f852b0a762c543f683b10d6249acaf5886d10de183c17a807c8fdb028c06980f9001e2be210dc805105a20bc588821b0fda254c4a88b0516320fdc36c89b48fdb086c4178b11105a20143f68b01080626e44da4a0d935e2cc24dcc9b916211fb610d882f162220b440287ed136a26e636886d9109a1b1458c47ed88161fb457c49b5814a0284053829320aa1694129821f0a562a6c03a95208fdb086c1f2840707ee2c345828375193e3b8c3f987ed04f209ec3f78013075e0eb4123847528560b5c2ef88708fe71e74401946d07bd1fbe3ce87ed04f209ec07580130bd221b210dc82f162220143f787eb0fe615843ce89650dca1b644268af9163225242c28f05136a086c10898e8936b11248f449658142029c2d1484d8dbe1b646bd8b148f5b309cad0957e8e671e5c12387cc8e570dd49494571a1c209646b5862f0ae11c0e3ce8dc88d1307c43b8851191ce24a227bc41b2e1d13d65dc800317150e5e166845086231e8c2f692c12bfe551a160c4191b1109d61a7807c84ab1bcc49f8d58827701f49c38d5680e7196441c8553125a0d4c9b44021916e22acb3f400392ca11841b180210ed60e5c10f89a5184a01cc5b898e722c60e4c60980d30622000c0c98a01207e22dc5aa8bef03f21bd47528055206613d2001c31108c20d8c01089a500e6639c1c980d316e2458c60983970442408c3b58c2515ea009c10f855912ca000c27b89d713a628344f49019127609d44bf87230e4e2fbc7528bdf221620ac5fe86d904aa0b04288813b1fc909561b1900704aa26e213ac275233513de37e98e70726034c1c48a110e5625fc43b860309ee2fbc57590cf0d1e1b7cb698bde89ef639c5b88ea5213a2f7c02a903322862d540fc86f509eb058c8a59202800711841b18021134a01ccc73839301a62dc48b18c130ed630941cb821f12ca30240018a1109ea25fc397860117de3a948918bdf0da21bd4415903489eb220c3818c20800700844d2807316e2458c609876b184a3024c71846106c6639c1c980d3072e08848118af5004e087c2ac89651c1e13d44bf887700062fbc89186e70f9a2ff43c08dac8007009c4eb8a4f1c1e088481080d91276000c11444f5872e009c01089a500e62dc48118559138a27c44eb8a0d1c1e458c609876b184a3024c71831108c20d8cc73839304422bd44b287332042036449d82290d121e3461082c1183660340bb81bb24850c4601091e480e700848f280210ed62694612835509ea0e5c2ac896506c60e2403983e5080a56bc5aa89e11ada12746eb95612ac6638410082e1181205cc4da407380421dac4d28c2506aa0e5c10f896508c20d8c1c980d309ee2f7c0398c1310760c445aa805301be0ab44268bef17461eb48918c09153e561435681110cce04049e0826d18352a7e41d8355270e1d3c4558c812522069c7a2903322b91eb601089a500e6304c230836307260c445aa80df17de1dac6128397043e259427b8053109a2e8c41d8355055a094c54f431180421dac4d28c2500e6304c41d846112ca0e5c10f8363072613dc5ef80d306aa13d414380270ab207e420f96311bae0aac24e8d612ac2076410082e102ca08cc36886f50dde27fc5f79061015a275a039c021134a11844b28397043e1dac612836307260c4405a835509ea15641178227136a01cc5aa841f2c62375c155849d1ada094c1dd8ba280e70d8c4b2855900420e5c4d2876b184a13d4113846107260c4405a822f136a087c27b8bdf06aa0a1c57a80270272037c0298bef05660ab4209825317462ccc1dd8d05021a12ac5fe8d7b0f5a1b9c75f897f03e201ca27bc0d306aa25d441f8d5d10ee4bfc4bf8b550e46037c5f78ea50de6304c359962d0a564f949e58c1a862311841b1839301a613d4010876b134a30941cb821f0ab2259421a93f7093a0ad4100831105c258c45aa917501be2fbc63481f1136a13dc4ba8d5d1d4a1bcc43b93e5182625fc60d87232796407629586b289ef07dc0f8849d2c620d54013821f17be014c15982ad082613dc5d184ad1a0a2ff46bd86e71d7e304c9b388b706093afe1298af510422ccc0828ebf183609b4138945d2a0d3afe2b48d6a936b0a1c57a8027100a638441d883f106a302460989b517bd31a61c9963116aa037c5f7917501a60d541438af5004e1414281841317464074604910917be3afc402883b106a304c4dacc1b136a401490d8c689d7f44241aa821f1d7e34145fe510992ea49ac7984ebf8dce3afc4ba926b23753afe1aa8cd500a60ab488587230e9e49ac4bf929111824bf475f8c13190240cc3cb97089d7f1ea475f9779010d40761aa98e10e723cc46828bfd0dce1de2798c6f3237534165aa8111043e014c79882ac953f1b9c54f8bfc89eb00843b589a5184a2594230836323ca0d546828393140206545aa84f508693416010876b134a30948f2835507120f9420295af16aa278424e8d6d2ac6375c0b798e118111eb644687ac8f872064aa64703912a1c0a3d6c027138a274c3d689f1137a24ec3368176872f00844b2846106c6) (q (ReplayFast.packedGroup 6 0x2c041468d591b7a2cc42a3834b0ab22c22424c459165a20b40738b0118ca0a344a08947128a0a1c42488a71662000c82a8b09043e582c1a591c91b79212622c8b2d18ca352c819445981ce2c0463288291b924452073ca4f01ce0a344a0814b050e3414598848b130a106c2458d4d2d1e18745968dc911720bf4b8740e781ce2cb450680e715f20a346b28947050e116437288491b3911661468375160a35946328941128e1162424caf90da236e475280ff1092192e2a286a888b302840518145020a044458c837b8b0a1b3a073caf902960a341bb958b18ca0d7c02c808300b6020402b807f2fb60a1c0738b312806341ca038b1519062c7433089eb06f620b459040e79d660a346b2850902960ddcac5838918ca0d7c02c808300b6020402b807f2fb60a1c55880a5014229a482a829303fe0dec41688332fb22c443c286e512761fcc05c864b1c121164073437b86ea2c144a089450142028c9c6837b16222c6437287ea9d670a341438805105636769c68b1098cb0a341d7c40307ee2c041ba8b04851b0164041805b0102015c03f814b2fb60ebc10f828d2fb21e146ce8b2d10f231926cec05900b601fc040808300ae0a34bec88231b3a5b6a752c6e30e9a2c526cecd9d16620a341d7821f00b2016c03f80810106015cbec882320aa101c2058b0d2a762be26cec05900b601fc040808300ae0a34bec8823075e087c0a592b12fb50a366e4828d1659352e10f90548e33372459689ad134a2c3459885f18e9a229ca42428d905a0a34588882b075e1e5410f905508060fdc203840b16022c145868af9048e08fc4a98d212b1e5814340958902022cc44548b1d16322c543e587270e310a363ca8e370be20a3414383af1c6e1e5441787ff1f5e4f94476820d11d22cd487d89ad1b3a2c3459881f1098e352c124ce1f04910a361468e37965a37264d789b31aaf355c598428d8f2a0a342f8c94b0b4b2cd44d2936d16610a364178795051a42b46ce8b30851b052c2bc857d0f2a0ebc78385f1105e0a1c58a828d1662229c3e5852b09be16946e4807d05f224b26e4c57f163215f42b08077049237741068b2f166a44bc4d3875d0e465cfc58e45a5914e4e6c4c2428d8f2a0ebc7838579043e029405085a51602091c11f807d01de38dc14682531b9138de1f28407075a12245864dc98f2a38da2d2c795075e087c05280a108060a341298e36875f0164041805b0102015c03f814b2fb60ebc5808dc91662453c5908dc9166226bc5968795105a40cc6de85a510562c446cec659134a26c459a8b0d129623a4c4893111b3916962958795075e2c042018dc9166226bc59680a501420a4c12985a5162238de5978c688b4b028405391430b4a2be436f884d00422c526e4c3af160235666ac8b2d1b5b100c02c808300b6020402b807f217a5f64116882320a935662018829222a26cc6abcdbb16190ebe1d78d5716611fce05080a30816051a1d7cd5901a60ebc05080a31b121fb4586848b0756106c3f94d8987ca101c1d5848b161935663f68b0d1aae48645984d578fda2c344d289af166a2cb4c48894b27ca2662527cb0d0fdb26c46ab8b30875f0ebc3f68b190da2293c59889a5135e26c459a8b2d161a624447491b32e0651cc04f4a4f8fda2c646ab8b0d09160eac20d8af9149e03fa1d7c3af1a0a2cc41d8848b161a355e4d98dd9165934164d289af166a32266858b2c875f252c4a883af16321b7457c841b18ed052e0a58c888fe7051c57c47ef8a9e1aca3f5c11102891fa63ce889531690b464d98b0c8297052c59689ab05a1086e20583f708062be45828b012fda122c815414b82960a1c3ce88e1112e21bc43689251246216418e860b06ae34247ba414b9912052c1f287e904361e74143840708160fdc2018b0d15f22c14580848b2b264e841ba83ab18be3b8c75387ef0fe61fac9cf4c8999122cc264fc53b0b49322613b8c69934a2cd2575c2f51dd5139e05280a3093e139a54fcb35136b269459842d184ee2cd20a5c21b0fd2201414380a501423a34149905504a6087c0a582d1136a2cb44248a9f074a0ec254fcd650af22a6c4d58b34936b20143ce80a1014e2384419880321562c421d2c9b3161a122c50642d185a20ebc644884d162220cc59689b3161a106c57c80ff0dba35ea168c6d1128e35941688b190db21b545888b1505431514357414b900a415410d82871d1a1fa402c805b00fe020404180572fb2052c4a38d6505421b443f68b1905a3161436242a181a60284051814715f203e458a82d10f5e1a5434987230cc24b0458e414b81a6201482a821f014a0284149825304360a1c746805900b601fc040808300ae5f643f4879d0146052c1d282a1028e2be407c8b1505a21ebc759869285a347345888833165a26bc4d98b3115162c32150c79d0fda2c647828c892b1221346bd90f1043a2c44b8382d08297201482a821f014a0284149825304360a1c74687e900b2016c03f80810106015cbec879d07560a844da87ed16323c140a580f915f2293e37288631621052e3f68b190f3a2c5407f86df02962c4482d97072cfa56224dac0d30142028c0a38af901f2106c58a8b0d239a2c4441989b316590a8606988050142028c43b87af054245540a3883315f22cb407c8887162a2cc471b869485431e743f68b191e0a26d458a80ff0dbe) (ReplayFast.packedGroup 6 0x2be43e1c7c3163125964d889b312c91b4e61e86d3190530f6368894101ce2c140398afd0106020403f805b00ae016459a94d7129a252c58c90130dba1b5436c866715f22c5458883af04aa2c041b08a4f2fb21e0c61e8b3112c624ea61ed3ef21fd293e41e93ae936b26944d589659662495c596484982fe01f23f5c7271cc51f0e0738b050dc2028405187ea8da70b444da4655927e1bd4a1c80f726cd0f4e20f913e85a3250423d8483291e261a073c0e7161a26b44d98b3511162cb2073c6d301ce0b4458086e100e62bf405080a30caa2be41e9814701a6037c58a94450aa61bcc35743d38da60f4c58c80e700e62bf42098b1100a626e45928273187a53842b08b2d1092259232ac6d307a62c64073807315fa1f0c58889b9164a30f441885610caa25944f08849165926e640a856b12c91f0e0fc84130df220f4a4e804f1ee2410c09098d500fa06cc0da8ebd00261934a8546d387a62c64073807315fa1b4436e86d50db22be458a8b1130ae511441e904326cd0f4e1e98b311f3631a21e9cdbb01cf0b445808083010201fc02d805700b25f643e1894712820df40798b0901ce000c5988a8b2fb61e14b418a0d16323e6c4dc8b350da60f4c3674a0d8cce197c58e8fcb162926e6041808100fe016c02b80590ac216142bb9013162220244b240e785a2251c0798a0d00e62bf407383d3293a2c4436c86df1632403458a40e785a2251c0798a0d0da201cc57e80e713722c62506c6d115f21b8c3728b15162215147c498f09373104c6c340e78da201cc57e841305a22c0436e86d50db22be458a8b1103f2278410d8b2d270e1d2c07397128f8726e450687c30da201cc57e841313c22be437186e50dba2c545888b19107e19644aa924d1c0e0f72506c9b905a22c0425e84c91ada2c2459a89ab165a19440018b310da24d0c3ba8ea515f126e602c805b00fe020404180572fb23dfc59a82d116021b840398afd0142028c36984bd1ada2c240018b3113722c94a458105028a2be409281f91632491458e873d300e1dec93686370c6a392a4dcc2d1160212f45848003166201cc57e84130faa20243c18187135619745968355137222b46b98d091eed26e66b6865100e62bf41aa84c712ea24a4588961719660e944aa86c50dce2c52369c9b505a22c0437089b900e62bf405080a313c22be40a380df1a522c52168c6d305a1144e2bd92bf0d8a08dcac443a58142029c29d851285a32be4168837500e62bf420786e10142028c0a380d3075a0e945968a0d149d3416207883d26fd0b460398afd0da20b4457c86e30dca1b7458a8b11163235ec8df89552966004c98984d91ada2cd4641c9ad16190b461ba807315fa0b4458c86d5162a0ebe2ac83ae85a301cc57e840f05a12a7e2458d5b1a251b861f2807315fa1b8458283ed07f20fcc5808af9161a07e454f83552c6213dca15848b166231a4632c6571bf21334009877b0c3a5ada54fc07315fa2cb44d78dc91662122ca0697f1288246d2370c6e115f210142048b01161a1f0c506c07315fa3dfc5068a9e956323ac5124a69907635d2506c355051a122c12083d11dd607dc6b98f8a92bb13244cf484980e62bf4413881b101e2c445908b250fe70e04b1446e187ca1b4c58083ff161a07e40398afd0dc22cb4b18895d1ada2cd432889a52bae2cc2369c7ed161a07e436987c3965a1b864d58f7f16691b4e3f68b0d00e62bf46898f7f09162a7a2accec5046e04021d7c0f91d8a0904a1c42d192aa619a10dc0f30a8a546a073cd0927ea2cc43b58b0880e70ebc58c807308162be42038b0d07ca0b4403f808100b2020c02b805b01ce404c0fc821b2fb61f0c58886f9135626945968b31267a46ea10dc073080e2c3416889a504362cc21d7c07308162be41fb8b0508062c041d783e505a2039c14392d5212e08346c489b480e70b442ac8073136916961be93e28ab326e4168407380e63764580428d86ea122caa8407380fe020402c808300ae016c0739013102e0a1c05280a107120a4c82a8e8d051a087c582838905a201fc04080590106015c02d80e72026508c92b8b1d161201cc2ac8b190b4a2be43f980d301be443458a45a5914e0b444c6807f01020164041805700b6039c80988170dde04942d2915529de412a2acc6671ea61f5c0c34073914e0b44368855915f21b4c58c89ad0daa1b645868b1500e62c42369c55915f21b44168898d01ce04942d28b11109a402a2d2c8a70cb220e4a188ffd20ce5b922acc6e50dba1b8c5888b1921da2c52168c55916022cd41688b2d00fe020402c808300ae016c0739013102e0a344458b048ab3293c59a807f01020164041805700b6039c8098817014a02847bf8b0507ee61c222cc94f06ea4ba2168ca0d05a2016402d807f0102020c02b8b3508b20274a6b80e7202635342458a8b1dd61d443a689852fb60c0417b9553162a25b400f8b050cc2576c584445980fe020402c808300ae016c0739013102e0a1c58084031b923a321f4c0df0dc236ca146c07f01020164041805700b6039c80980a501420fa4c38424d96321b4cb9b414b93622cc2073c0e716020a3402c808300b6020402b807f02965f6c1438459165a1564bec914f166236b4108824c8ab3116459680e7051a2514143882d109220ac588855904223ffc3e4854701e662042d2455981ce))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c543308b35135e2cc404e89b3161a09340398afd01422c04bf9940d1565028ea858753236902862738b150dc2028405183868e330cac59689ab29ae25c40738b0506d21b4c2738b150cc226bc598805900b601fc040808300ae0934bec80790ea2262462f89648da7139c58a83a516220cac59689b3161a26bc59880e7160a1154684848b0ca61d44580950b25562be2273c3a516220cac59689ab166a26bc59889b3161a016402d807f0102020c02b824d2fb2029487f8d0904aa26641968d94874b0cac59689b3161a26bc59889ab29ae016402d807f0102020c02b824d2fb2039c1d28b151ba643fc3a697db08f6342424589830f0a25b499086171fd22c6437387748657016402d807f0102020c02b824d2fb2039c58286e106562c344d689b1166a2cc43698b11074a2c5487f925708aa139c58446d399c6361c92b89b886571c6459a86d3014a1f0c19584cd0026338c47789b913311f0e0398afd0e322cd46ad8b1100b2016c03f80810106015c69696311e3e404cb0d97368e331b4c58480a504a6039c58286e125cd1b4e02c805b00fe02040418057049a5f643698b35134a352c5988b111a520e9458a46d3898601cc57e8d5b1e3e3564b1892572c3630f2126c24d1c6d17c676e8b08849b1b4c1268b1500e62bf441d80a501ce0d546ba85f10e322cd43e18d412522069c97e88e9099a0a1410686a08f8701cc57e8719166a356c588824d162a245c45580210fda4e1c57c8dd10f851c661268b1500e62bf441d83551aea1c623f6c24d162a1b94426802115f109360398afd10761a1436983551aea09344d28d4b1662229c684982c849b01cc57e86d306aa20ec0528b35049a2c9413888e9312236b4495424d80e62bf43698b351ab62c4436f8dbb1662535c330883b06aa35d40738083010201fc02d805700b220548e7824d01a625342e595e51ab25c7cbed46d380e62bf441d80a501ce2c344d689b1166a2cc445381a714d6338c11e8284870f037c3718146814f1ba42a994451f1102960538b15070e2cd40528b11074a2c846e48b2d19661b4c0738b050dc2356458487ed00e62bf41aa8dbb19f22cc45808f4315f207e420f96312e2237e466a9694870f029458880a7162a0e9459089ad134a355a053ccb300e62bf458e8dc9165a029c59a89ad0e322c341aa8d74814f2c746e48b2d014a2c44369807315fa029c40a8b2511d252fa053cb1d014a2c4436980a1014e0e1c36c8d9d0b450e1e58e8dc9165a039c58c8d7b0dce0e1c6d9874d16612c760738083010201fc02d805700b25f6458e8b2d135626bc4d98b3529ae2cc458690ff0e9a374c4c18d4d08f63424bed958b2642185c3c293fb1fd23c7c58c4b1d80b2016c03f80810106015cbec86d301ce2c1458e8b31134a2cd4a6b8d5912c62c241b48db51fd22c6437383869b6b01cc57e87810f06420459243878da6269459a89b1161a245c1c34db3a45a1ab258ec05900b601fc040808300ae5f640738b051cde1d3492b8b1d27ba2c24bed958b06d21e147f48b19221a48b46da4d898cae50ba659c0a51622016402d807f0102020c02b807315fa36cc41d97d9074a2c546c490130f06023458e86d301ce2c146598b31136226944b18b0d166a0d546ac8b0906d23fa458c85cb0dce5a34594899f234e374448e8e832bc24d0ca584cb3814a2c4402c805b00fe0204041805700e62bf46d9883b2fb20e9458a8cb31b6b2cd44d68d2916190e9636f83a4996701fc04080590106015c02d8d89202636cc36980e7160a1b844ce8dd9194a35642358b01161232cc5864db39b1202945968dc910813626369807315fa20d459689ab166a32a46c44dad8ca2004a6d3c74b229900564a180149b3b01cc57e85610ad62a4c5924c89956e36d2052c07315fa029459286d31a962cd4a538c891b1326cc58692172d69029636980a50106020403f805b00ae029c02c8d4b166a361c59689b31b92203c58697d9133223046ca930b1b11365659a8999118247740528083010201fc02d8057014e016400988f91b135f6c43c890e9b0f352c59a80e7160a1b840398afd1ab22c243f68d5b907e196476a8d5d12ea0d54477801303e261b4935877a9ab3266476b88ef31453316a229084941b43a435849b5907a09141d589451b2a3592369c6d3136a26e603f808100b2020c02b805b20262c240738b05141a2c446ac8b0d13722c644a68b3512d626944d58b31165a2a2c6dd8cc51a5237647588b1d162a410458049b980fe020402c808300ae016c4dc90129ab326b459a894d163226e636c89b8941b352c59a894d141a2c626a5c07315fa26b44d289ab161a2cc4c2f8b2c9a0f22b46844a0d961224f40738b050dc21ad44ab8a0d0fdb2c343f68b011967115c2734a0d96122634a6b89710cce027403f808100b2020c02b805b2026039c582836900e62bf46598b2d06aa20fc5068da7166211acb81899f002625d4c3681f10d7a187488496a89967039c5828b0906d226bc6e48b3115162aca506c083010201fc02d805700b24db47ea97d8936b039c58286d316120da4041808100fe016c02b80591296254459a8b1912d626b44d28b0d166236ec5068a8b2fb225964f597da8da71b4c4b28b0d098626d459a4c83a91e1af2369c6d312ca2c341688c3d966201cc57e89af134a2cb459a9631129a) (ReplayFast.packedGroup 6 0x161438c8ad1109a2ae42028810909b252c37786c91446112447f82712851204636f8035006e44ca3f2c31f15ca1c6456886df006a00dc620809f0dde2ae43a1c40522650f0e2738ad9063e2b941e187198afe20dc6208c568cef20dc2bf86f128e90f0e56a84e715b2167c04e8add0cc22b4436f83c30d1d167e04e8add063e2b94391872715e23c7c4c1874325f65bfc009861703a61dea273c96515a90f0e18f8ae50a5614ec6e08ae0870f2084838431f863e2bd41e1859f157219dc2738f7f158a0e1c56c8039006e0efc1b4839d1591139e1c38ad909ce2af41fb8403158a391456044e7870e2b642738ae90f161f547bf8ac507da2b0408d8b15224e5b7233bcacd0b3e2ae41e1838715b20c7c57a894d007200dca5c8d59158a2b2424f80aa8b3f0e1c56c831f15ea3c7c18f8af507860e1c56c894d093a167c56284db09b23294009459f863e2bd42cf8039006e0f02273c94d11c6139a2cfc3f908122b147bf8acc87870c7c57a8aed101e0e1c56c894d007200dc01d8e9f0fc21f8c574893711823b2c4cd8ac5093a0f0a273d4df08d6266a1cec94d1d090c7e586831f158a139c55c83f9073a2af440b8afc873b0fe45848ae1007200ec57e881515a221341c38ad90dda20ec44a87971022346c56a8ac10dc60e72273c31f158a1f5401c803709ce167c40a881710122b4455e8ae1009e19dc1e0849d095258c45664677958a0f941f68e111581167e01c803500761f946b587e315d22b8446088951252248c199883b157a0fdc14944e7870e2b64377831f158a00e401a803b0c821964568881509ce168c2cf87e51ad61f8436f852b15d22b843c08ad5112a4f149c387d1158258f410f83ed05222af2273c815070e00d401d85a30b3e1b7c2958ad51af61aa218fc38715b21c6433b831f164256244098abd00aa139c203910715992c861c38ad9286a1c6218fc677070e2b6438c81250de20c7c2738abd293a2c664d68acc9027255420b8d8c8cef1c6433b86d1070e2b64092944b1632004c0f78c451b42204c55e4b198e320e1c56c8677024a512c4d589ad15da2b346b6834d100d1b8632c8839232d19de1c38ad915a21b7c8068ad4863f0f941c38ad9024a512c18f81ef02d21df42d786c6863f0e1c56c812500261b8433b909b296e0c7c40346e19ada358456692d50dc11c661c38ad9007200ec55c8b19157a102c27386e50dc62b4456a871921da2c764d28af089cf205c01c803500760a4c27387e51ad61f8c1998aed15d22b844608895124a24a441c8ad10c82168a58ccab9070e00e401d8b1915823b9c1ce8ae10da21b943718ad115aa20f4408884c873b101401c8035006e00ec7738ae109ce1f940a18aed15d2037c41d8797112a2b54a7a8ad1218220541ce4b1996321f5401c803b09ce2bb458e8409159a2c5438c4b1d807200d401b803b1dce050cb798ae0963300e401d86e50dc62b4456a8d050e311f0e20583f70f852c56122841906aa20ec93e82b305562c44a789677136a54fc02981551b092c4620c883b048a0d54159927d285612244548c810fa61e64a66855101d6014a409c81315d92c362738aec961300e401d8ee6960b2bd4580c4a901552bf601c803727625b7257cc3ff1cfd2ace2a680f2918f31fc16a9722902700e401d88c710261f8a3e1cab90cee2b121d2ce7f15810e1e1c387c315ba199c407881510122bb45688ae1074a22ac87e86d510fa2b521d2c38710122b8440b8abd102a2b443e18add074a259456a90890aa65114121866721fa1b447c4936692cb1ad44b249b9a112090c77649658daa48c2426c7e515d11fb645388ad1ae639d40d793da8da71b7487e43878d6a613c56a86d30db22b4436883a5007200ec6b587e115c21e042a9838726d51b4e36987c3806e00ec3f68ad10f864a8c56a47ed807200dc01d88150fc224d49e047c3807200ec87387199dce2b82370c3ff1581139e01c803b101e55521d2c805007200ec38c86e10dba2ae436a8ad50db22b443688839107a154c1d284e68e3335ac57046e18faa0234369cadd0cce43f2273c7d5011a2b74333803709ce20f49e08ad089cf2bb43ea808d15ba199c40288470aa643f436886dd1572615c27387d10be3250c3cd879931b5139e01d90791d3e2ba21d2c805043e0e94560823f01f2040435743a5957a00e401a840305210e1e4a18ae10f9e0e1c08086d515a90e1e10f8ae1047e08e45608abd007200d42018d1c86570dacbd9424d9066370c1908d2c82972e4c36a8b94814b5af47c18971180d02866c08bd10dbe2f82041cbf3169638a45cc408185aa0b340c2817b0bc601f203fc0970132631ca64407385620acc13693be80b71f3c28b8cc280b304441df83c11272072c734405780b2016c03f80810106015c12697d90142206c5968821162201cc57e80a51662052c5868d5b18d1052e052814a81cf252c6ac40a580b2016c03f80810106015c12697d90142206c596925700b2016c03f80810106015c12697d90142206c596807315fa2084588985f161a029412980e7160a1b842f840a186562cb44d589af13662cd45988b0d0142052626182d11339028636983a516220cac59689b3161a26bc59889ab166a02940398afd16121c640508af9083e07e40518501029219346b040a181ce2c14584836906562cb44d594d709ce)) (q (ReplayFast.packedGroup 6 0xe1e01c8ad90dba2ae43688035102202ac566833d01f2046c55e83f7158a0dd4beb8cf705fe50ac9c387ee807300d440880ab159a0cf44768ac1156a2ae420583f9157a0e1c562403590220cf418f8ae5007200d401b803b0de6288c55e8a270f2a154c41784a9295e1f3c32e821f0d7e25641484a2794462af401c803515c2208c149833310220e94578831f15ca26944d78af5144e2bb2564d38f1bce0ec2511c3a515e2288c4d78aec9447204419e86f301562b3418f8ae5137719646ae8965a7ca07c43be4811874a2bc44d7881091db0cf41f68405158a403455c481195da2b441d28af1006e00ec4d28af5013a204456e8ad90cce1b6435f4811867a19c40558acd063e2b94c48870d0fff5c0c00947c39aca5e9a254c33d1af62b6418f8ae50f2a20bca6243a5874a02ac6dd8acc874b0cf40558acd15c23f2c6e9874d15ba2ba46bc8ac909522b041b18811074a2bb443c87c2874b02ac566833d0e9a20443ff89891a120e9455e831f1b122b92408c3a5157a02ac5668ae110362084576985f15a11ffe43b80ab159a0cf43a68d79159212a456083631f962b746e98ae915c21f0e3c2896d067a24ec7ce865d0cce14acb628ad889530e9455e833d0e9a02ac566831f15ca01047c543a581562b3419e874d09522ae41d28d4d15810e9620583a4895312a45608403074912a619e874d0dea02ac56681f90efe374c7c580f92a76106c9d192a8874b2b84411911881570e9457687c3158a0fcc18f8ae5007200dc05589bb09522b240738af4874b0e943e18ac507e600e401a88ec8da7120487f43a58f862b1401c8037074a2b7404e8b04874b1f0c56283f3157a1ffc55c86d3074a204419e87c3158a0fcc18f8ae5007200dc05583bf137612a41af8ac915ea322c62a8ea901ce2ba4570879f0f422bb4048947690230cf437e87c3158a0fcc18f8ae5007200dc3a59387048202ac1df89bb093a12a41af8ac915ea49fc7298ea91aa61e7c3d0818523051ffe3e18ac507e60cf401c80370ffe2b041d7835f077d1ffe57c87c3867a1f0c4a387ff080e0ffc2048abd1582156455c47ff863e2b9419e87c3020209e46bd8943135a2bd42728039006a1ffc36c86dd15a22ae45978aed10222af4476c8291ce1204641b804f082e5dfa3ffc33d0f8635ec32e90fc8da7197419e86d31af51f0e19e881115721f0c20383ff157a2b041ba83ae8f87204455c87ff15b226b457a809d15ba199c18f8ae512a60cf401b803b0dea1afc36c8ad1295e1f0c55e8273082e20dc7c8838107b5003637a96410e9a43fc7fa86a92a32003424a4811935a2bd404e8add0ffe2b6433386d28fff26b457a831f15ca0cf4697870d292a04b4b2f47c3867a00e401a8ae1104644641488ac1043e5f5a1e1c7a126010e1e18f8ae5106e09cc19e8cdf0afe23b4676433d863e2b9401a803715aa0cf455e881115721b8c3ff8acd0812613c0a187c301a62b041e18ac52bd22b841c3871915a10f0e1e18af50ffe2b3401c803716011ffe4b287ff15c1259656a881115721b8c19e8abd07862bd418f8ae5007200d401b984f070e2b4447f8ac507f24ccc73f83bf02862b24560835f01a611d420c83ac91ff15fc41b841322523164476ce4325d51ffe19e8abd15aa0c7c57287ff309e104c79d484d86aa20d4c234811867a2af41e18af515aa0c7c5728039006e613c33b8ad1070e2b84418881118c62b345808ac490232b5418f8ae5067a2af4c27867715a20e1c570841f1e761ffa1c3c6df006a00ec1c347ff806e0f0c57a8039158a4ccc564833d157a1ffc79383a48fff0cf455e83c315ea00e401b933307da2b247938ac0867b0f0c57a833d1631167e2bf86ed0b890cf619e880510562b444118ae110522bb42cf828715aa204455c831f15ca1e5478386e3006a00dcc2781430f8625442bf90b101a62b043ff88ed271a50acae183ad081a43ea408c31f15ca0a1c19e880510562b444118ae110522bb42738ac10b3e1e5473f87e506fe5f3c07947e592a63b8c9f2943e89cf1e549c684e68b3f0c7c572879507ee102c2018407158a2ae45608acd06ea139e78397af2c090cf656a984f063e2b944a884e707ee102c2018407158a2ae45608acd024a0cf496a858704f24ef2273c3c315ea2b5401c80350522087c2738ac50b3e2b0488c87c315722c6418f8ae512a20f0c57a8ed31592000c4d58af1217a2bb23e1c035006e1b8c899459f89ce2b1401a80390522087c1e18af50b3e2b341468b1c8b3f0f0c4d68af489cf00d401c829105260ccc1e18af5063e2b9401b933316660efc1e08ac915820d7c24e84a9159a11d427380ff083647f2273c21f15922b3423a8035006e0ec48bd80d302862ae21e1c3c3157a167c56284e715b20fdc01c80370782127478f459f89ce2b6418f8ae50b3e2044568459f89ce2b641e18abd0fca2b042cf87c3080e1324566481198ae409c9ad9589025a516a2cfc7e515822b542738ad90b3e0f0c55e809d15ba198418f8ae5007200d436f882b0522087c347852b0a762b846de8cfb105a34e23f2c3c3157a139c56c831f15ca100ca4f8e7e8787139c56c8ad5063e2b9401a803b0e322b4436f83c3100a20c48388ae087872b5418f8ae509ce2b6438c8ad10dbe0f0c560803500761f944a19589298e61dc5708b0720e11f9618f8ae50fca) (ReplayFast.packedGroup 6 0xd402b88d2964b00d480c4b2180ae00d48de49a1806a015c4d04a87806a015c5434a1b80ae00d450d4b1d806a46a258cc03500ae43d2586c05723392c2601a9068960b00d48104b0380ae41f2580c03520d52bf601a805721452be601a805720d9270e01a89c2801700d400549bf806a26fa57ac0351c592bc601a80571fed26f601a89bc95db00d46374ae9806a015c62649df806a015c4ef49db80ae00d44ed49c7806a015c4e349d5806a015c4ea4089806a015c04449c580ae27124ebc05713ad01a602b806893a7015c4e94ae580ae31ca570c0571c1d2b7602b9002959b015c6294abb91ce3de240cc81918c10f5ec24900f16cd07f69588c1117da4bc49ce87b48107084c11d820d047e083c11b8379003a020c55d91eb2bba2b340fe8dcd15ba0f5c57088e911e22b94be6968d0dda2112572c94d1ab21db432c858b0d8e4c7478f4ae181062aec62791ea95bb026c47786512a952b3604e88e329be56620fec083157647acaee823b041a08fc11b821f06f22b3456e865107ae57748f5894d1ab22b84a2681fd05b90f5e92a83d71996004a570d1eb19c6577256ec7752f9a1bb442288e9133e24a4a3d8356959b2aecaee91eb0106253411d823f117a469c32b87750ef61bbc8d74abb810608ec11f8eeb26ea3764a34894d13064b1c45c8efb0dde0f1630b8ae082bb1ecc6094083810605746ec91ea83fb26c4566415d82ba07f404e868304263e5a0aec1fd013a263483080831bb208fc11b894b129e0f14052815d11c657c4b5689b1058e2f0c1a2c1e3171d05760418dd9078a05744a7894b042608ec11f820f046e00741a24a758df231721a2c09d2b7e267cacc8345012e074c1ab8a75125237343bd434580260c841a28a758cb2195c42288bd12490d16190947b1256469c6e68845068a1dea1e2c15d129e252c04181fd047608fc107823706f229d426a957d132e0d5c3288929125621142d886f90c7e109c308927f078a114253ac20f129e252c0fe809d0d06020c6ec823b047e08dc10f837908a6112c4cf81a924fe230447888e30032195c1ab910f039e1decaf98805289a5b1c3ee87b3010e3f0c12f8b6e82bb020c0ae8a75013a08ec11f820f046e0de456e957d08a6112c0d4927f0032195c55d4add813623bc32883570eea37344944a75813a084c107801d11c63ecc65f9599306a18cc3be415d847e253c4a580831bb208dc10f815d15ba26c4a98415d846e252c11f894f010637640fe823b06f2007432c95bf0efa16443ba8dc5274a16fc028815d02aa0eb2041c1fd042608ec11f8237043e0de4aee94691dd64dd44c6809d1306418434188771172185c30d95f91292443c4a58c2b14ea4b1c37c808294eb1ecc5cc8bf31532302c5b38ad717a9020e3688c2b0df639dc2b087b3010507f611d938703fa29d4a3490ff190a120485284932f52185c30d86b315ca24fc3584ae58dea2b868d7877a94eb37640fe480387be54ac1ed41fd8476577443e95dd23d608ec9c38213041a08fc11b8379003a07f44a588e910061624a1d8099013651641ab877b19165a2449491a703f507f6aee823f23d608dc10f8add15c207f4a268a7513622f745d08ad717f507f68f595dd046e087c11f8add15c251344d88bdd17f61b640fe4ae193622dba0fec057006a027456c9785047e3ac44a78d59046e36bc10f81fd080e29d44d88c0718222edc3338fe906e2492453798cf2c3d2b765428bc516ba2f2c5df8bbb15ae2e3c5668ad9929e238c5814ad780ae00d436c856b27652b569c3910a95a3199c9174acd978a2f0c5ae965d178d2b1641f85bc948f20dc3ce9812920f4a14b2646f18156218c4a8857f0dda1c64a0a8c57204e4f5c5239589025e47740e886f1100608343bc877d2bd6194ca1592c28de302ac09781d1012e02643bc877d0ca61964a1589071b56503490e921080731bc401c4ac1902e305a55ec3690cc225c47ea4ab983da048c0b24ab5af121ffa511cffb00f90e96378906f0afe2b5ca8387a108910a8610980eb0f32092a067c48b0772033c68040ab854202aa18ec09d083611d41bb8d23098623b47b581ed031e006407583ac85e30c7417840ab874a02ac08d841b03f21be4b698a232856289e3299342944702741dc921d0ef123b623a97ba902333645fc40ab8dee03e4055942b0a9e1d2c35947f38dee02aa3f7d56517dd12a600e9380874b0a841d243c397da26945f743a5ada654821c3cbfb240e2fb2055c0ab2a1d0cf64af94d48543122c08d841b03f20a8218fc9af174100ee0fc8d651282106c18f899902ca33741cf803a8543376415040959aca251c37b8094863f25048e291dd1c450a864c280cf8a0e0bf41dc40ab9aca251c04ac0f9054100ee4a091dd0a0e627428040398cb24d0a01bc1f92c2900d60558acd102200d41c38037158a0fdc1fc8abd02362ae201bc33d070e00d41f28811074a2bc40558acd063e2b9401b8ab908162af40208a251a1a6154a3e4037870e0dd419e8039102202ac566803700762ad4beb8cf715b20bfc067809515b90e1e01a83e5102202ac566831f15ca2b0420183ed080a2af45628ab9106e013c1c087f304e64b3c1e18d62807300d41f2881101562b3418f8ae50da200e456c86dd157207e41c38ac108060fb455e8ac5106e52747b88953070209cca759301222d))) (q (q (ReplayFast.packedGroup 6 0x2e6c1b484cb099a004c32888ef013a30044b8877b0efa22f43e293870e9e1b9c8a088b71dca465a45ec4cb099a004c275926b2d6d1f1626584cd002623bc328877b226630642618bb109921f145b48d1306aa5c445c1964328a91f1604e84cb099a004c328877b11de44cc90e8c1923a613245cd84c31762468c001861d17061d648d495eb036a172c1d688bd09de1f1449551a987ee2ec41b4849d18321d6400181b517060eb420d9136a3472f9c26584cd002619443be86d10ef623bc2618bb1013a3004494954109d65d2460c80031706473c0698e2f1331467e0018b82a33b130c4cf88ef002607c4271877b270e1d2c8cdc3532a11465e75891839fd22fd28bdc361062945d632c86f32bc621f43be835303e23504009516d9072154c3798659198a171c12180509e9734c407b8f4a998b20e42a986f30cb24e1c6629360a2d7059cb088012a2cb03d47038c80a2c7173439287089edf107c7b7515d902656228aac40d0cae19446b6988aa27f19648dd9133af023baa897c9352ab21a3c3488ff90a6e41a43c9878f182944a61aa9710a24b5ca449d512390760d54bfa9290a113090c8444f179e2e21c288cc66f159944565c280df169d443e4de8a36a213600c98d50fd8f421e7c0759860a1eb02cc1de50ed836a1dfa873c86f265e24a2869c1ef024205a2401c0130ca254b22a0c8030a814346965868ea19f2de406f8b42a16302d40ca8174936b26d46e08551285542b659190f6a15724ec429885506de174c2e682b91b01282e4de8a0aa1470614226509d8a7a1c947314f178bd6004a4eec9dd1e2d426e0348a3ea12f1d8c4ca5085abd24a22840c09d0f3a23cc3fd87f90afa15e4acc8325864a61ca83ec20d04fd41ce2698faaa0e315846b7506f803a160c4a594ca8cf71e6433d894d2d210de61bc92cca0db22a4b92506b95da27ea834c0d901c23602133c9c304cd419ebbe8b0ca0b71334c3f5055a00a31ba7dbc41b1f6d3c5e29c8ae09317160478b4071891601c44c5505188260e041399480a0971d340d9830300fa410e30b8774a03b034c80e453f926e0d941b387b5001614fa323c5530be253d22a2c7832d950be62be864f0b89059e02784170c8e01f497c8545055e09ac9368166855f0abc17c82b08c8f153c32385c6a06b1e5cb48502b978226b44458c08a04320cc474824d28c540664d78c069f074e147c1899e918f1e9446350179252194432b98cd002508663cd87950431404e57393269f0725cc9c28f8312c6130c6a4435d86ba0d2a807c37723d936ae04e8dab2d36112ca2997c694c74dd4531902aa017277c5018264a00724e4bb04ffb83de4cc40b14ff78f2a467c3e64ff5a0e615540354fef87ea323a0ccc14300df05144ed819900dd39be45689889457026404b858b003a0a12401c06914550dfe1bf8802937303cc09592888b87154c2e185c70c6a4aec8b5936a814f20f473780a71a6226e27f2c1010d6108663cc926d04313f761bc87a112913f2e9c386b099ef0dd467b4f9b883a53026b3c4d33086359a7cbc0910d593dde3ce8f768b4303e42d0943702013dde47a88749eeb026c04b98369e971acc3578eed2eca04022acc9470ab13cee4a981010ce209e400a4ee781f2107412285629d9724fc76581009bf715546fd4ed58d92510c8a24ed385fa6252765c26d1fdd0f3e07983cf01a13b1603b987b05f2320275fc9e913a53af64a987fa881f103c9bf4eb3a3de554a555c4d915553aa637392249d4b1f4486887d29d1b03ecae14e7f84a6116273bc0fb21d25d8c03e4e7592864f7c0804e7193521f2a737c55321a539a64aa80f312913916bd487d09c6f350c9f29329002538d641c90889c5b260c4c287551a1138a607b81b89c471de40e893909c231e944394e0f8dce2fea314c6291f49381e3cc879b01d537ee45487d29bf308dc1604de7969a1b745fa4dc9a4fe44121cdc39b1815370e5c283ed173936d6340818b0e3d220e442888315c136ce22486c89b5f08fc8bd4dab89860b426cecf2f161a35ba58ec93707ee0a7458e8f5b13bd3656b0386be835b25046938245116e57ac0d6877a85970b2c03e4d8d937a277a6c4c9bf13e1361e7a58be69b0b41445fa429185220a4c1718a0e9b032bb45704ca58a7633443d882eb1949207640e8bfe8a1b5c6c2b5850d3072468c3c58b4e8a1b15ac77a8b38865703544de4035806a0caa02bc03500ae14326b1c03500ae5e926abc03500ae62c26a5c03500ae54f2087c03500ae043a69cc057006a46e268ec03500ae4e62686c057006a4faa682c03500ae5fba587c057161d340601a80572f1914ce02b80350a6533e602b8035279108a602b8035045115a601a80570ad133b601a8057246d0a7601a80570539328e02b80351945319e01a805718cd0f6602b803507b1336601a8057236d286602b8a18941300d402b8a089967015c01a9420994b015cb2b4c8b806a015cc294c7f806a015c9694c7380ae00d4a9444a780ae129a637c0572a0931a602b8e3493bb00d44ee4c63806a3f7262ec057202d0a2e01a828a98a7015c01a8dfa8e6b015c39a4c4d80ae00d495a4c41806a015c9bd4a0f806a283a183c057006a0c1a25dc057006a12ea61ec057006a5c0259ac0572b5910de02b8035086d2cc602b803529e52cbe01a80571fc92cb601a91c691a7) (ReplayFast.packedGroup 6 0x2eb41b4846b0c4212747c18e57152a0ef408291fd17e234bc6f98be2a3fb31bc36c856b0cd236528f7c01f23db26944cf8c08a3cb12742618d5517591ffe32887fea37b131cc4551bb86aa106427f42e585ca3f028c1c88d15c945ae4029117180a24ac7a78f0f28562f4c27b882b00a639045b25117935e007a85bd6bb29114206600907b9296485c8ee89b513313fee4a591d3242e47744dac8fd00251bc620c89b4803f301ca06848b180636ec5ff8ffb051a41ec4868d4d21fe335ca208eeb17c60bdc00f8bad2b165d4c5cb80ab2a9e10645b281e31d42555c3788c00a0f7301c6ec8c049ff7301c6dd8f4ba81a335c6a683011b993cb64d28c089de703e41d789472872121c7cd4ea386ea01ac3a591550ee934ce0808d3311bd39e611b83a902021ab23f9c1f90dea369c751942b1a261fcc02a4e5795260f944d789a51a9230146048f7f172e0fe41fb8b4916ca07e4b1883551a263196632942a9aef395c3e84c978e46187a549ca9316fd31ae37b883f22d52a4e1ff8bc107da2a4c5cb4c4380062eb2549c9a51efe302253fc3552e1d291e41e8245224a59bc63549f99dae302245dc1151619227e41e87972b3d1a764df89f88b6736ec60345af98360274600449797fe027460943f1839639b21adc38314fd058e07b882f0f2a02744a5869d1cf223a497981d9099a135c44f8163187209148c58ef30aa2151c6b28949018e0ec485283032f62125a0b1c0f70f2a252c4178e7925e6076444f84d7099a074c19788e9093a058c21183f104a62a4c1ad85b30b5e1df21f8c3f128c24c845c98b73167a2e3caca8b8c913f525c2bf93bc82c720bc3ca8e7925e6074c0ec809d009e03dc41787952f0e1be4c6a8163036a310c3ac469d929620bc3ca88f3148e52fc3fc84d704da227a07bc0f729a10f869f293f282ab4f949a840f781ee154ca8b86f3270e1aca07bc93f288a154ca8b882f1b7a3feca0b934f07c2251c3ca8d770d3222ec0aa869d01ee445c83c8aab301d1a7641787951aee511449f85532a2e36f47fd9417269e1a6445d869d02024a9c0d98987230522ee2a988b7122603dc9b041558d3224fca228553105e36f47fd8ae7128e087c3ca8d7702aa3d2c85b8fd120f6114c6dd9321192e627a0aad445127e20bc7fd86990202548441785530f2a35dc84097b111764a9c6f085c702aa3cb283dc6990d3a51142a99517105e36f47fd941707c21e54c0881d30ef13fee2a98101047e36f2038c41900e13f0e3cd93489f2f08e4418932a94b3040435486ad0a9e03c403e48df82023e5a382c0ed1ff510de3ca94ab1dce5072189c35509fe344c94881d327c903f6379809d172e03f45ce896d131a1b4453e8b910dea1b9c59e8b952e1646f448691e5240246ec5d091ed127608244688319062647bc5cd8fc301ce216c5c685d30b9a10dc382842d12fd082683d808914b2237c40a856b04121f828f7c8c111a2267c5cd91b31296039c3ca9157105a61e499097af270e01f407d86b10a9a5694a1d94a52b7947b6460878b1cf22e6a8ddc09d172e25b43a691bb22a624ec3c28b98841324ec1048a09201547968de80fd173a2e443738b95226a338c5cd51c792da24ec1b890aaa37b2e7c18f809d0dce2e545cb80fd173a25b43a689b3171e36ec6a68d7917324c84b3251bba80646e692b932081fb1bd407e51b79aca3e1a07ec0fd04ee2e6a8d7c74d249503f63738b95013a2e5c07e8ba1190a1b6c44e8ecd171a4c845cc897107971e0c7f440fd8dce1bcc36883cb01fa3cd64d88b8e81fb2e4413b8b9b013a5c2c5ca8b3d172e480467280fd1ba62e84021894104ee2e6c2b58815067a2d64a678f351fea2e648cec7831ad60c5c8054f3596e6000c5c6919d135e2e7a1e5c6d1050e3cd45cc87970796238c44a886f29ea0c945c8882b108e2e6c8d7894d172a15ac37a8b3d008e168c3208b2929b546be1e588e31331211e4a5935087973cd45cc8b9f0796227418f43cb9e6a2e645cf86f3172220a43cb82870da21bd43738b3d172a09dc5cd88470ad60f2c3e54f359e6a2e7c8d78dd313662e3a8d7cf35063e2e7a79ac6e70de63cd437a8b3c9e6b2e445ca890d104602745cb86d124023cd43ad827717361e0c2b5831714113cd604e970b04ee3cd28d4c52f0f61407680e8398a347034c3594fa986ea4a72323c6f70c8d3b5e4a697891dae628a2a0c661068d001e5b2809d16e1000600380010a81129613184a507753e0e4b993851f52238c7c14e679cce274a8cfc40501be3a246f5839906ca2bb42368ae09c83194432b972d2856344c0e981f71ac239028cbc355169210149a08be30cb22f4c32886571a1240e4a4287230ee2140c6b68b9706c22f4c5f18e191d122ffc10f883b297940e643b8897114e300c99d8bfe8b633b944738923228216c403e85df0c7d1b2e37686ca9c87102c81c46cb92aa15fc4198e431dfa562409586ca80e30914ad4918b2cde4ed43e7861b1aca57942a3854d250a145c02992872eae0acc0388f8f06aa460ebd888f32a41449670394cc8f8b24544cf44f1813a300426184cb099a13243e28bb100262e6c0fb84f312e219441b496b7116e3b9475884f1224a02746008dd1230513c63e281f709961334009865109e65adc6b98c1911de474c27884ed09862ec474183ab233d1f162618bb10992)) (q (ReplayFast.packedGroup 6 0x10341ba83da803f007c5e089b30145070e0e383f08147007c60280a320562e5a0bbd15d2869052632c86ed2b19028e60280a316fe007c21c40a3803e2f041f98c0501462a544d889ad180e30246718c0124ae2eb42938c032b161e2c24f845706c211a471d8edd0726285421a80d9038605dc49d89ef0cc626f2051c01f067e007c5e0814917c6028c60490ff2c8232143a68a590c522f4c00f888b19c6454c9ee8d731ba2484c3f68b97180206bc5f886f50ef6014c211850d123e2bfa52ccbe3003e2f044d889b3180e500c6024a33990a43fc8d784812b15281e93f85550fa208fc1d48fe48b431bd420885a093371b946d8490fa3ee53da325c1010c96296235ec83d211118a600f862917c5190e32c90208c532f043148659029118a6379862922761dd2314c01f1a9117ee080864b11bd165632e800d1d4110e66ec833f9a92301a185c659107224aa0a4c9b31809028e00f89ad1781007e4cd86bd181210e460280a3135e301c4f0976f0292028c35e8c090872266c60289af180e2784bb78c031b762ffc185801f16fe3dfc5cb8c011182139443c880f1da235bc743862910f2203c83f8e311f4a482c2fd8a391466281c51d833f121e165432141498292562a4f0ca8b2e8d266e72b86bd8872445a2d9c41506fa29c2246d6e3319110e6051843909da123460344ed92266132246c0a3087224544d28c0911e223bc00986bd24d661b221cc4ed0e461234603843917a625d400f8b7f133616cc8ba8f2c933710e4b698bd28b672f8c5b284030cb22d2402893411bfe1b8c34a89391d4214ac74486ed0b8e08b441c8bfe89db16cc60084ed08722f4c32c950b091a301c4ba8b65003e2dfc0018bad133648d45a4801f16fe4d044f0499b891a266c60349e197c61b8c00f8b7f0806028c4608a9517e223549038a650e5e1cc40858229233d16ce2468c071526028a276c43917a61234603897516ca028c40b8d06891b007c5bf843917a625d45b28659091a2624a85845508f62d246948bad22d22f8a246c43917a625d45b286590e461d347758be3091a0d4c4968805107220cc5ff8c010f06007c5bf822d0806028c46095831bfe3a1c5a4977b172d10e600f8b7f08722ffc41085b3180e2784600878309da2d941168c430e9a33445f14c43803e2dfc21c8bff09da2d9411685b3180e3a744c4845508f637c45d644ed887216cc6038e9d17fe278460087831042028c460801f16fe310c4c4845508f62eb427683632c620e4c63080d3268244345f844ed887216cc6038bff188613b44fc4c43803e2dfc391874d1f062f8cb0e8b4889db028c19784390b66301c74e8bff003e2dfc0f884ed11ce004c4c48c0311de4b746214e9d803e2dfc201840516ca2d240fc8f8313f12786051801f16fe4f9474e83ed080610145cb8b651692131c4f04e9d8146238460188e925ba10e42d98c0717fe007c5bf8c431312521422a847b0cae2eb4a17902f16c9310e4108a950e461d347758be305be1b7c29d8a811c7230f24fccf5f290916ce5ff88211e5a028c47488e3180227e460144398146007c5bf8439100a20ac40a8b6518020d5442693e5125a301c2718c42887310e42d94a6986aa29a2710cff12442042456644398872300c05189f91a0f3004549c8e91e5927e605188c1003e2dfc0018bad1d3a2fc44cdc9a513f110e605190f311c610e240ec6591072248a051c81d180e028c8f6481d8146207460284f9933634243a88657115a1dec27c8928933721244cd8d73123e3d324cdc657266e52144908280909344cc80c8988903b028c4d78c0710920b444cc881c9093212460189af180e028c5d689ab18122a5c6dd8f1f1ec2266c6008eb117e22e5c4e08e2117a63a8487f82551a1121264d78a8b180d020616982cd0102004c2ef9365109109d6684935f09fe07dc13a40a3803e2dfc0518a9307da100c2028c07172e2d945a484c91ada302468391169f071d4c7758751091a46d2683c3550ca224a43b5cd07225110e68408c088147028c60490810ed610e47c18c05125244cc80cd4a51ae53e0e051881d9356302221cc0a31812127421c8d6d172e20746848657222d20764d58c051a522f8c00f8b7f06c219645e99039266e2624391881d1802323c5b29129232d207636f882d106a2ffc5b2822d20a507ce25f81f28873194488b40a38ed6132426184cd09962e5c5d68013087236ec5458c4f20f6300c5f88c011f063014aab88c316ca028c326881d17a5028e83d8c01189e2fc46dd8bff09922e5c24e801f16fe40647758751264633cc2468bd301462d2280cc77b09da261a7c1c6511a8224ac8999213130d10e600f8b7f0872301a3b5c01f16fe0c842758f832032130c2668bad00261944602916b0ed6301a80ccc091f060c8400f8b7f222e1944490891f00264cdc2608c43180d3e0e2758f83180a40648b5c9872d42261288bc9ab180942064d28c069f0713cc277801f16fe1df43bd9749180e3cb42618c429caf41ec604401f803e26946049081222e301400f89a518123dfc5cb8e57118223c447188ef180611ac009878b03e2017c94b8b649caf007c4d28c091efe2e5c72b91ef23ca445c602801f134a30248f784cd0ffe3dfc5cb825f16ca0d548b5892910ee445c60287d5003e26946048f7f172e097c5b28b1517fe1e0c6ad8bd30986) (q (ReplayFast.packedGroup 6 0x1e5c43680a510de0b4c9c2838309ae004c2ef85e9091a18e43108445093a007c4b18bfb14f62e8419e8bcb011a02042e48aa9126624c449787d10f96126c14c94cb02023064c1d95fd16de20f46208bdd2d725e6a24dc0a5088a127400f896317962e841f99385126624fc4a58c192bfa2dbc12283bd2b620414223c0e901a10e0e00b801f12c60cf45e59385014a29ec5d083f306421e5c437808d10da020449989a31e6624fc4a08c190fa2113410f8455154e2e2493f82450752178c5b78ead01a10cf600b801f12c64e1405283210f2e21b4437808d010229ec5d08d231712130c4d18941089a11549fa8aa70c1a326a190c017270a007c4b18321007a41ec19088952bb90c8600b8321270a267c00b80a5270a130caee4321802e007c4b18c1110ee2aa405293851266226c76b8bfb14f62e844cc894b183246b45e583f3133e127426a84d7002618841908bdd10fa60ec9e5853518dd0c8649993cb0a5e31ba188c8dd138e296a046c017003e258c0529385126641cc65f8b491f562e84308849d09862f2c1f9831126de115493f8b89011a2a9a188c017014a3eac65f801d05aa1e94acc8633002e0294c6581ab306a1dea046c3bb043e094c1ad4017813a3e540468189002e0d2c0c582d50f4a0c4443a8d17169231ec2f581f32d621382188c09d1f2a02340c488e72a41005e04e8f95011a06240c186fd125e17b433f8d350642005c61398b30e2e0e0c46088e727060c44443833d0f6216bc29588f7088d0e0e3d1970d19190cf643b867f0bda1e8c4978abb00fa1f6c30d90c6802f02747ca808d003a257c00b8c94864330444af8496811b343c04e8f9506960234228936f059a1a04aa3871a811b0e0c04e8f9514c20c8404e8f950706298422a834b011a391c46388bf093a1872046c09d1f2a3254340809d011a257c5c58f95070629844338455069624cc24d926b15de0b348c780d310e2127406885eb020a5404009867d01160cf2433c09d011a257c1c18f9510ce56bcb3c88bf08ee551c6304867813a0e0c7ca8475064102361c1809d1f2a0d2c6218bcb10ce10241ff83f316a62e245d088bf011a1a04c604867813a310c1c18f9510ce0c8623e927f08fe1794463832098870e0c04e8f9514c311dc9fa85e5197e0c82433c383013a3e541a588670cfa22fc340808d01a206cc98297b7087a134478b408d813a3e541c188bf0cfa49b401f812b16a6004c5fd97b50dba023245fccbf1c8e17acb58486797962e2422a8383013a3e541a598291742219c45f88c70c3b06dc04e8f950f4a0b5430e871a917f02747ca834b0d0208940684867971211544998f18870702747ca834b12660e0c2f285eb10ce21ac42f845308a255d424e81f31b36115493f801309a230bc30e871b036e126c53088bf01a2034c577895f07262e22577c09d2ce122fe04e8f952af222fc1298c2f1266309c5e58ee117411876617809d12661a0445f8b890c3a2e8245fcc2f1266257c19e8b8b0c3b31e47774383813a3e54390871d0d020b54708926b26dd0c86aa38db4802f02747ca81830e2a0c840c587a31a6a005c7bc8d50802f02747ca8321031634d460887a30e2a062447387e70706005c47b9645183221dc30e88bf157724bc3d8852b24710e0e04e8f950642062c69a818911ce1f9c60887a30e2a060c497863d15dd0c8638a809d1f2a06240c18c2707060b543d28cbf1c22239c30e926b301a308c03e96f518220c04abc82531ac2605c7808c18811b0274a90809d1f2a2aec1a58d6f1f663b940c58c4300260b4c93293d9011a0c844924d6f9f2a06dc0d5910526de310c0094abb813a3e543d185ed1a1e060c0c48abb013a3e546878d350cfe17b43d18723126224bc3f395470e722fb4347852b273a48e48fc8c189a6b06240c1867f0bda1e8cc0697e72c8a01f4945801295df2bbc29586190f6201f443b95fe98c31a04bda871f03e617942f6834b2e69310e9c28681184e34d4aa2471192d21c42016c94f013a007c4c683b5121a2d4c6ac80a518122b6460c8c1f18861964c3e8c61238623bc0164d499742352426d8f1e9a932e8468c9789155534664cf96a711e323c40094d0788260d542648dfd2e065a9ca514c6b809e20fc20b809d0cb21be4869877d0eea171c0d8861918d61d62630ca971741310e5fd86670dba1e2c5ee96b9102a44d418b9201041130264748a96980f1b8c347869101ba33622e1c6f70b8530164a1893d1b361b3c29187f50b1512462488986980712b45664c01813a007a1d0c3a131dd2ffe4a290fc841f083cc2e426984d25f925f8cb87183a2fe46078667087d2f8e0f990ee90d30d2c43498d2946b187451a4bd3826a03420a6d76f02992f0630686b0893706dc24d435b8f4a0d6a5d6c37d25392e5e788807c96ff174c2e68d8096cb0ffc8eb4b3786ea0f7c59b928896931e947194ab592a60df4057929d0f421e7c843812b28a20f8a54ac0b721e92a4e32e91d11d41296687487c12ad9283637490cc8fdb250c248855514191d5e3cd8795127a381c93684112109192e3d098768c531e64c56450d9cd61afa21cc367137904f61b0808b1276041409e442392a21e7424e81f31a323c121f8cd2908f6374c2618d79130a3bb43aa875705ee36aa1edc6f70c950cfe23a837707620eb420c824a838f25348ee8ab48147) (ReplayFast.packedGroup 6 0x1584b5c966d024650ca21ec0d5002e007c4b19385011a23cc052976f09ae040c05f8c11007a30644719383101e23e44608931125e14ac82785470a9a152cab495ff307601f432d855f035e2d4c3ed96b90dde1dda19ec45501aa005c00f8963014a02349c2976f09ae040c05f8c1111e630644719383101e2304497894d067a151c1aed6b90fb50cf600b801f12c64e145c4808d11e60294bb784d7020602fc608803d12663272112c0d5002e007c4b180a5011a4e14bb784d7020602fc60888f31832238c9c1880f118224bc93f854b02db178c6af40d5802e4e1404680a52ede135c06a899c82a324bc3ee87db1e5e098c58640d5802e02949c2808d2ede135c06a8e4701620d2c226801f12c623cc60c88e32706203c0dd88c1155224cc497894d129e2fec5d0838302a204143ed8f2f062a2c320a8c017014a007c4b1834b270a0234bb784d701aa11344a78ba10706253449f84551c8e23cc08180bf182200f4499893101a2034c1c98b8901220ea4c1d96211aed035600b80a5003e258c9c2808d11e65dbc26b8103017e304401e88f9030a3cac9418455209e03544a787d11742087c11f83831dde2e22081c93d12861e943d1818510d102fe00b801f12c64e1404688f318320294bb784d7017e2184081844b2a02114c22a822517420e0c0a884450309054600b80a5270a0234bb784d7017e2184081844b2a02238c3d497dd060601f442f8151286605b2081c08d10be21dc0a88017003e258c9c288f31832238c9c1880f014a24bc595835c817f005c9c2808d014a5dbc26b80bf23b2005c0529385011a5dbc26b8f2b0642054408143218696428a081c44b059a21ac19e40bf802e4e1404688e302a20294bb784d7020602fc0e89501064221ac21e40bf82a202fc00b9385011a238c06a95dd002e007c4b19385129a2fec04688e311e61ea442188412ede02949fa8475171207c4a4e82550b762d4cc1d87231c19035600b9385011a035405241518f52005c00f8963270a02344798c1911c64e0c40788c10ac255fa05fc017270a0294046976f09ae02fc1a581511e56428a0a8c0bf0642005c052834b003e258c9c2808d11e63064bb784d702a208945d0838387e60fb45e584751711054622a80bf002e02941a59385011a5dbc1c18151030a110c222c017270a023400f896311e630644608933125e4a5ca7b8b6f04a6087410f823707b70e445c441518642005c0529385011a5dbc26b8e47016205444a693bc82a3005c00f8963270a02344798c1911c64e0c407976f0376230455481508643005c052834b003e258c9c2808d11e630644719383101e5dbc0dd88c11552540416a80b102520e0c0a8cbfb1da2367205fc017014a02fc43995ff02060cf422183830642005c00f8963125e4e1404688f31832230447180a52ede02fc0e8929716de23ec00e83b5050a1ea41ed8fd7088a49fc53392f705560ab40a8966c888b005c00f8963270a0294046976f03a20f6c4798c19118253dc130892f252e00747ae8389088a14a4ac4816c888b17e400b801f12c64e1404688f31832238c9c1880f2ede2aa4498892f0a5655a430985490a864c0cc1d8bdd0da2594c65243dba7ea0f6c8ee443dabba26749fa83db927e5a742944321802e4e14052808d2ede135ca1981db035e0c821c1c017270a007c4b18ba1011a23e4a7c433d802e4e1404680a52ede135c22681d502f650cc190c07d02db005c00f8963270a02344798c19014a5dbc26b816d2d72150c6568528844b23044a7890e82db005c00f89630f524e1404688f31832238c9c1880f118255fa081c017014a25049c2808d01ab48acbb740bf8f52005c00f8963270a02344798c1911c64e0c40780a52ede135c0dd88f911822aa4499893110d6413c29281030896113c8c2894106ee05b40ea8ba10d9e2e245fd94f704c2098cabf8d9d2d7222ec84f80bf01aa2fb40698c7d16a5040e2f1808d002e4e1447180a527ea5772040c86f010221b2046c017270a040c00b808d133e4e12046c32110de005c052808d10da0204169801f12c64e1453d8ba1093a135c261844500262f2c2f485df07e61234112893f129a2fec49983bd192204142238b52844b005c190886d014a21bc169938509ae004c2ef85e9091a007c4b18a7b1742130c5e583f30c721884222849d011a02042e4822518222aa44998931125e0cf45fd83bb077a32441298105022e2d4c54d80e9183203442528c4104c222ec08085150a6a60ea19ec9332b123ae436742258642023400b801f12c602949c2879710de21b4169833d179629ec5d08383129a562464c89a3206a004c24e8b890c7208943674383802e007c4b19385014a29ec190879710de02344368081059a24c45fd83830a56413c28c860d01320d2c246843d13463ccc226893f24e630640d980d1020a04d49e08bdd07b660ec4d386ff1cd910f600b83210f2e21b41c1860d014a1464246904f0c4214ac00f896317f60cf45e5938514f62e84437808d010217245548933126224bc24e843d1296126c60c87cd2bfa2dbc41e8c412d72145221ec017011a0c843cb886d014a21bc169801f12c62fec1c1843d093a183428c848d0696413c31c852b270a29ec5d0808112660a64a658101018e3064c1d96210fe257f44d38b6f0e4620f40dc918b03ea58fa1c1c0170642))))) (q (q (q (ReplayFast.packedGroup 6 0xf946178fd316ee10145a0828917760c3c5df86d904e60484a4c949b03ae1b34a349679128e515c41a8c590ac251bc7a9801e8513013c37c90d30511079e9f281e6851309cc0278288861f04944099589061d0dee38b801e86bb1c7400f433d90ee2caa144c381106e1b3414497d31bd10c3e4aa86cd06f603ca157c721003d0a8e41f9611009e434c32c8cb9143e18f44918ffd1cba1dd444b8dcc851309cc1c09177055e454477f41e7906a09cc4a9989b297e35a42918945023907565c483ff179507163cc879b025505ee29593ca82eb0ab420f805282db040404888df30961aba0acd1090ff105464df89ec818b03144a4414f802e30645d085b51821040e29a846318cd02c64718527133e02c40548277289902fe3c38789191502c6054849d016252ec29380bf2c022eda05fc8e30152149c6279401017e2b640548527013a007c333801702060da49278369002e26c47ea8c10826b339482a40e38db215ac6ca40d58f0624eca3092f506d20edc9e08ba6816302a44718c4f15b202fc04c94590ca256fc4cc894101621dd43bd80d501c607ec37d935500f21ac49c490df1499038e4718999128224f40548ad92b7e51640fa814f02b23ecc7728f79010217a406840d581321be409a81fb2d9e4d54c1a80d10bd215d431f40b191c602a456c95bf133224f4c0d894124ae1944a2c86210132313c05f809d003e26349c3906101aa06d40d881ab036e1df49b780b110da18fc43b80e31b4215d45e940e3836e06d437d80e32b3a0c3a071d127002e1f546179357027e038c081cf351741038e3ea836120aa361449d40b18ca202a456c95bf24ae238c4cc893d30364e1c06a81b10efa1b440d58941036e11449b781b50326263462790610e4610aca2c86210136026405f809d003e17242f4886501620344494892321ce041409a883f05463aac09c8c2f002e1c2438783e7038a05d49e190db13de27c44f489d51362038c8bd8b8e81ab238c04e87590c1e3de2054d07b2c4613c4266846b020605ec054940b22e902a6b1184cd11c641ec278846b020605ec39196d301aa1944261849d017e2a2c00b91d3189e2b6404e898d20c205440b6921d015105ee3288775294a16c20b6c28909123b92054d62b093a4f547e296b30d22034c0a8815b242a02a410f8e152a81056e5d78b4b173237d45b34151a6423f54c11410381aa588c83d84f108d619444718999098602fc5458017127a313c56c898d108a248c49588591dca13bc27994a52b2e1df49c381b526423f4436890610df63adc0828af712761f5c35f8d8481ab588c83d84f108d619444718c4f1ab60d546a08ee5113607dca52877d117a4e1c89486fa817f588c47180bf02061e5c44a886d189e207406a84f12d3e2ca43f840bf8f2e238c44a886d017e0274a6d8651209e588cbc7801309ae5a7a081c4c32c4503564a59879105a442205fc895149502964de8a12811b194c2e04017802e5e1404e950c802f24bc00b801f270a02944b1808d11825dbc47988e309ae30649c1880f02a20df44a79227002e007c4b19385014a0234bb788f309ae040c05f8c1101aa05441be8c19126204140ea812d089a2fec0ad93c10a8e2f720adc017003e258c9c280a5011a5dbc47984d7020602fc608803d01aa05440ad894f06fa007460c893102da1f4c0bd89cd07c64b5c21e812127ea10a20bdd2b9107a04140968bdd27822fea0b6c455002e007c4b19385011a23cc60c88e32706203c460892f043e386c00b801f12c64e14052808d2ede23cc26b8103017e304401e80d502a2056c5c492d707ca3bba0adc94f06fa007426b867b2bf2056c28d87d1048a273496b83a31acd054606a8017003e258c9c2808d11e60294bb784d7020602fc608803d183223044978ba102da05441bb8d53089605ec166807d0a961f44122929716dd05460b68017003e258c06a9385011a23cc052976f09ae040c05f8c11007a23e44988b8902a214ac82785470a9a152caff8bdd307601f42af86df02f62d4c0f3868f0d261c8c112c0d3037105460b68225002e007c4b18ba101aa4e1404688f3014a5dbc26b8103017e304401e8c1911c64e0c407833d0fa2005c00f896317f62e249c2808d11e630644608aa902a20a745b74151843e054219ed76f09ae040c460892f0fb61584294943310d607542274151802e007c4b18bfb07da4e1404688f3014a5dbc26b8103017e304401e8c1911c64e0c40781bb11822aa4499892f072a1f6c0a896b901b22c7c5f6422581aa007400b801f12c64e1404688f3014a5dbc26b8103017e304401e8c1911c64e0c40788c1125e251cac4851b0fa21f2c809883d06b905b600b801f12c62e8406a801d270a023447980a52ede135c08180bf182200f460c88c1155224cc22a838302da562428d87d117f6087c14e8b6f048a0f6a0b6c017014a007c4b18ba1070611549c2808d11f6035400e88f3050a5dbc26b8103017e304460c88e3118224bc1128b89067a05b421e93f51fae4a5c5538b6f043e20f497b443d802e02349c2976f23ba3d720b6c017003e258c1128b89087a029406a808d270a5dbc26b810311e630644719383101e2304497844302da4fd2221c017003e258c5c48455270a023447d80d5003a23cc1428ba11832238c9c1880f2ede23044978fd7252e2a9c3ed8b6f043e) (ReplayFast.packedGroup 6 0x30bc204888b167652e4a91487b85a20bec0dd8c01170a25b4ba78b7713662e1c44593211fd22df478f988709b90bee5c182d116ee156c3bb82fb3151191e3c588cf19e9177e43d85df116e191a43dd16d198a22ac71a42fb96ea0b445bb888b114e33fc8a98a6b16e63214774875305f60bfc1f78b57107621ec43287d30f32155a3bbc55b24ae0b443b3d8a916ed156e16898a116ed0f863c987911caa398c4219147016a1cca168cf7f07c20b44279855b0ece2d5c6ad8b79102a266a3b3c3e105a213cc2ad8817133513ce95696311fa10b461f082d1170d0f8626584cd267e1d9c956855b07c22e1c61b8f13104e252c47e93f316f10f8640284cb267e133405888ef0ca224ac49184f306aa0d4c3bd8b571b9a20ac40b8b791706252c1f04767a67e07e43bb8b790ece19443bd88bd22523f445ab882b0ab51d9e99f877716f207e45c388270ece1bbc66e91b32ffd1d9e168876718022df4333855b255a2dcc53c84c3267e2dd499089710eee2de449d878d19451dde3268ef88ab71ddc5b98a7913162d5c2ad932101ce130c0e38b8316fa389414e455b96ae25bc24e80b1170a267c69688c10ab62e0a4b7cc0101622e144b683bb077a323c12981051706137c83b893b0cc2199c5bd8d2f16f91dde5c3896f0eed262e4c581c716f9262e6ad8b7916e63004333898b2c622cec08893c1133734b45c1498b980202c45c2896d06aa130c99f932111de19447f4892b107641da4b7cf7f121a2dcc53c8c0105a236ec83d84c31e265d3c5c08b8315162dd4ac59321170a559c8b09007127621546388ccf1e5e19bc15c906b26890b4648682d10eef2434a8e4767a0f62e0a289c11716390b466008f1f16fa199c83d8b83133e26744f0976f05a22e14990834687070f948f392ac82cb107c28381b302c905566b0815487031e545ff42a392a61e8413c967a83af300463b41678dda144c009400596ee30bc7e98405168200140bb8bbe800b30bc7e981d7178a2ddc2028b4107020e0c2018c2d07ca1ad44b78bbb107e013c54186f90cb2464c31e82a31cba31ac5e680050ece059c9c397388ecf1ad40af90c9177900163108b41150618e431e86590df2013c41f85c70d6a1d743b3815f177a1ddc32f807d000a15444048bc28eef07d439f87768ecf1be40b387392e7100163b38b410df20e0c4e886bf178e04140028c450f0207d47bc496f985e0e044458b77080a2d041c08c2f03ae2f147e983830db22f347a98c2f16ee10140eb8bc507023f4c5a0838323d6205439e91eb179a274495b8bc6800b1f8418b900b000a31a21c1c56107062a0cc558bbe91f73eb47ec480d8cbe341205fc935017d018603088fa8ae320342b841fd909607f24b1cdd9258d0c4e41a831291bb2374642495f926e400a43ad4b91d51103e33093c283bf20c420741cd83be07321d2d05d0749139e41784e690c301dc43a408196920202421c96d10c11d6647e88428b631e642d8469b92a21a6a38fc0772fcd1bf637e875880331bf400c418f8dfa063a341c6fd0d0517d637e85f48be71bf42f945ef8dfa17ba2fbc6fd0bed007e38f801e8e371c6c00f492fac72007a0c5c18b003d06060c0801e8bcf179c00f47418e82007a3a2c745003d1d263a4801e8e2b1c5400f417d82fa007a0c1c183003d06260c4801e8bc3178400f47478e8e007a39fc73f003d1cf639e801e8e771cec00f47398e72007a2f5c5eb003d17762ee801e8bdb17b400f45e58bca007a340c681003d19e633c801e8ce719cc00f490f8f3e254400e8585271502fe49b80be80af009402b48fb8c0a352a47bc3631965166e4b78d1c8b3316642cd4571801215c20fec7a903f923ce3ca966691c731cc1c9431388320c4a46ed04b21fd231e00e8ff68d4336ec35048bfa182625a21bcf150b19103e207843682cf1bdc0b341cd8ebe07321d2c677074900ee1ba803a89cf138427347e590661f9245dc7a9262d119e1ff8466914325ac67c411d81e60472443c7511af921d6181954e8b53145c2d4486b9bce59aa434cfbf1c7d04ee379813a90cf25448f148659076608204ec09d15252186330916290bf20ac72148478816266a421c09b20dd20de4aa89b89027009483447f992a638da2dec82b22850c9e1ff89fc80ff0c9c03f410f94ea16f202ec05d021d185630a98c48fe71e74c004533805214ca114c027045112e641b84b88faf00a466c475780f66112399c02918c51c86262932c8b6335943ab41638b62058a2d9cd6d0b651c7620d87f28e2f1e8c4c5470d8ce23b2a17cc83305f11c263ca97e28dff20dca2f46c3906e414234dc79f2919005649f80148cff19c4a62467d86fa631a33dc6710d85196e338870c8c671034589461d927e580a306c48b2fe117a693597f88bbf1bdcc2b45bb92a64ca22dac8eb261916c641b8f908b5f25b489545958832393228ec82f0a39150e37a869a8a4f1e7490f45238d963dca187c417061d14663388a0c89c3107452344df91d2211a26ac75522dd129645087328937164cb64448d8f363f6a223c9512f711116c0595dc888735cc741443d816229da0c6c79503190f9e28b84de87b7074ca2443b78a8e45ca1c1c8132b1230fa1c0c1d71c7a2ddc2028b41185e5774a348a05013a52e45e38d370b2a618a0ebcfd3185e0f940eb81e728d22a5c9ad89b483af)) (q (ReplayFast.packedGroup 6 0xaca265ca351a1111060fc84411169123e887920a88830c9c45c861723a90ede0278f711e423e5cb268579076d05f60be871a864f0d3c1819710863f26acc34401b985e3f441f292ad00360c7c5cf835510760c9c5d1905b0706229c45497830996375c009438386aa4a447a288f086e717741bd43498f2a350a193cab91fa20c7c5cf8c2f06aa4ab41f281f904265c3a18fc01b185e36ec18f426994ee1a04076c5eb06f502ee23b847926cd01ce3778efc803701ccc3486e9185e02ec5d0807330d2006cb0692ad1fa20f940fc907b2e2214041a784c31dd64c840768b8c817701ccc348973063d01ce00d92ad1fa230bc1f28a7e80372dcc9568fd1185e01cc00d8b9f106a2e6c19381f9017656bc55c8213891e35ccba089f881774ab461781f908d6194445e877a803701cc00d890d10821e646174073ac1a01cc05d9869063e30bc23d9321171a5d04076c21317361e0c13480ed30d509a649d86b51736006c2208c2f06e6374c4e08dc2842725c44b5946681db4ab48968c2e81774ab46178fd101761af432b8d0881773f44617835516e64ab45d0832703f233540f9826880e74ab461781f900363f4461783e500e60d2413882ab277e084c00e8383012e026c19798110ffa25442c4407380e6011400d84412c1a20849568fd1185e0f9441e84f306aa335400998912b5e03b45ff877b2d16190464f80ba97ff4cf455cc9a5174105961aa952d12a21bbc32b86c90ef205946848dde81db07641f286d10dbe30c436c8ab9172625448f48d7b01da252241ecc2f30d21e664d5907b174501ce7e88c2f07ca01cc1aa8c2f30d241ec374c9ab2b5d16b62f5886c8037006c956426980062e3209bc83f06aa026c3278e95026d006e7e8804f185e0f940fc86f90dd209a40b5801b0ca609d41c18501069e06cc9fa849884d34ab437c92ad268630ba00dc6f907ca3f440278c2f03f205ac6d181d90b5a006c7e88c2f07ca194c32680130692358415882a91baa09a200dc6f9009e542c2e285bf036a1a9c41e801b1b8916b67e8804f0df20f9461781f91b460764950857b002635841a482b10b5a1df2374d2ad2da630ba35ec355241222b46b98d091edd100e1c484032b8d19fe4a78948814f029ca2296d8814f03dc05345c3907a03dc02785c288a32e8469b8bb6814f005c053883d1f865114a9095dd2e965dcc60086f325361e2c9b590cd0e464e1c4a2879921d20d3c35e80c32a3a21dc17b830330ca1144bba93211d5e14667f48bfa814f029c41e867f0a323f0c3cc964d17fe1ba46978a4fa5ca3092374c0a7107a19fc3c085190dd23f0c52787991fbe1584b268bff185a34bc6124c2da23e34bc60d4bff931a54825e9c1f30899123604891db091a0b0c9b34b2b8e46389c39e43dd92aa59d41ee4b29a57a39c21eed7c507b923be5558f1e83f7026404d865111de1dec494892303f620ec03b8356963f1e2c40c4b1d83161c6a589cd1b0cb220e4bd797cc95ef260c8f54aef927e5164b7b4ad9a4ce0a2a55dc07b00ee1bf2412c8251301148636385210b151fe63ca882d0ff12a6e2c589a90c521abc1238b2295272aac6654a7b8e961d3c3a689551bbe4f1a53bc73b0e7e01f253ac1b7105a40cc836933494c307c49f2463b8ca218eca5295c894b717740094a4d905a490a194c34d065224a2525c18f01850fd639d873f3112292a149c04707ea0a4a525cf45125a07cc1404a47831207c438d8679279d282e328877a90bb109428047d38f221f4a103c65d126a1994331837b0b92217415f82071415287e41683fc941b4e5c0094185830a076a4e7c659139d27f641d835503e235d4a8449f1893a58c24e6c17d06b9147e28f90c28fa71e4c409455b8b7229ac17f807b0ab61e544a587d31d4a27342ab474790761d1a4f6c353270e60c403e49e9a25220ec1aa889100a6626419682ac93c3199c8d049d59e0e5ebca6c49cd8a363b024dfc795105a47243e549b992a24e2cc02812d0c6526d6157871b0c1e3d02229c34b00263774c12845282eb0d540ba8dc6918f20ec4969899124a0cbc194844f0896060c4a28de110c918d607b9157105a266c31a93f52066231c26084bf27ca43ec1fe943b1245231e416899b069640cc7aa899b06961e54809844d02fe478231ad3f5206620b43ca84bd12a63dd4463820f089e06140bf93e5306e01f4c3c86351d89268e3cd8ed893371e642a687ca8fa71e5441897bc8e9319ccb054747848a346c52c87d288531d243a3420d875a0eacb5d8932819b083411c84290199114e0c58452931712f422585a52cd213fc79f982a8e8f1d1c03e496f831e00640754933ac4e441410743a590660e9243dc98513061d1c68440ed8f421e7c076482f8f42573a3bbcb2513a51d9e06b87d68d9b577c5b6882b17b50f5655588fd129e161cbaa83d527790876a09821c819b0dfc06683de87030f5436742fb8f421e7c1ba841124da1b341c042d185f6252c1688d0b170d156e4178795191110c649c89371266216c218870e85f70bec058855a85a30b444d98b7685f70b443b38c0105a22ddcc5082fb16f22e145c1925711164c841a38c01131a1974330962f0bb22dea17dc59305a22ddc4b782d105f62e043bb887b17062e14404864716ee62845ba8c0112da2e0c1688b7714f2222c5b993211dba0d1c802911892df) (ReplayFast.packedGroup 6 0x1c6a42bc6790d89210657489db15ca2c3c29e8c3a8d0f181c3048e628cff19e462b462b8f0e204a30bc735143501fe24083771dd61cf49dd807f192a03ac06545d992765cc466845cf90261cd472a449b92d65af224ac6610a7a42a2249d001171506a62e480d58e7a19e41bd40cd8a5a174c85d40cbae7a5aec8c640838d022c72006c08301964de4bea874d2c8212540d7800d0de61de2006c0cb2faa4de404180cd0162590424a81b303261d344c18877140a09dc0f582d108aa3ed40068b072642006c09f83912b9622c481b8783136630ec83f822717762e945df89dd11f5033606593dd28d1032e06680830e9a43fcb2086f311ba1acc2a980cb2e4e125432c81af0efd033606a9251010606a43a690ff2c8207ac8a98ee9092a06bc3bc86f50926126c0d490ff01aa49440419641092a06bc3a6915303d618ac4c18a97019a173a24dd525136622c2249c74d22a6252c65495c081ab020c0d48c0103d6124c75886171116495c990958b127619743338bbf035207ac30b8687001a495cac5862d0106222c99084930e9a260c43b82d107fe30042ec86b101fa14ac24f849b17aa2f5c5e8866701a9126e758849b1fd22fcc7ce8bf68c2f124c0d490ff08aa07ac3a689832c82020c16883ff10ae28cc45c8d370196185c3ba80fd06c20e4ca9280d313661ac432e9478892706a43a680831ec2124c67188568927252c65494ba835306a43a69469114e2bda1e2cb8b200242f20d4cc850352124ca348eb1078a35ca0d4c4931d62020ca3492572b1626b45c596791772049c6398457190a35cc0d48fe917fa3c648864493990a51a46b9849317862f1c3c283c581062ddc92b8ba506c6562c3a690ff0d0e0f148868fce892751a46b9808324ae562c4d68b8b182630845dc878518e60fec5b8824f03521fb424941a98e9a06a487f45cf91663bb433f408993be0224c17884088730d9421c45158b9e14524b8c971200a24ec2d7866f15e22cd24a1d58b127522265da8bf9182e2e7c6698971026920be31c85ee8f9f1e1447d47a192da10fa267c8891c9102be05787a1099d1efe24d91a88b0b2544b0786c90b0a20bc22444cf92aa02bc55a879f099e1344095945d0d9d1b4e2f2801f0d2f297c0c488e6843b1b4c62f81b32fa90336080801d128e250c4a787790dea1a5c06687cf1f724fa410e467f8d6215343df80f30cfd345e333955c9a1f2de45be8b831a0b199c9574cf996c65bbc7f446878e9a1a1a67ac7952c1506a60d981a917931ac486f801e87ff0ffc002400d8e9a260c37a8bc9001907ae33881ea99b325c4b5e4a338dea1d344c19641208622e24b0c1150b351fb633886e70bb11b4e77d90ac89230d847f443c58ce606a438d40838922020c63683c521fd1246248874d1d9a31b460094030da61a7c51996ff0c5a185c3ba86e701fa0da43aa8bc3177e59945e3475593661fda248c74d0fda1242249c9ad12c2304a1e2c94f214a1d5424983c50d3d32764408c9c885f0dc42178cb10ba617446c645678ace1d6c7a847f7ab16303c5da8c1d173e1fdc5fc4cd3acaa2ed2665c9511fb933165ef88211825327e37986530ee90e7e1cf8c9e997f60547bb4cb99012304a03fc2c925b601fc00c4cb389ae063a656c58500d9327ec5e8948993b08ac3d946138c2652822fac6110be9325600e918d031e025c7b1807e8bcf179c1bd4bc9992a1aca458cbc917691fb685284811f7622c42aa87ed1c8a1ac264dcd3300f9325628d90f6991b3e4ca8883b09917425475a40838e9a5f5c67b86f5010634cc852437f927e19c4080855904d60dfa644c5e1012131f65ef8c1318423e9cc0c4c7b83f21bd46d34801897a07e440386f52296369c1a988012d7d31e6339896d020219743c28c7112760d845d184bd18f2453c5b84c79928e24fc1358dda98ef00dcc47880698e31e146384c739af619cca3491eb24ae049c7f44c71ad062ee2635c27906fd319e4458c2098c72d447188b4e98c319842af4c5b81324e42520c7b10fb6302a4e2c9c5148131664c1898706060dec38d8cab2eb1183e30785f4988b194400e834b1f660b54c1a847923221dea621c01d1f6632fc03c85ee9883007404d928b05b109b607d818d106237042aa854d00fa02441368ed2987f01f4b0283ad0df643b261bc73b14ee50ac1a9889b0d12141a155c2a9055620fc0294c319aca502404847a3928a1e943d198be985f251ca048100985b17944394bff848a62bc7fa4aff949222da55cc08118b5162623a858924ca07cc00981891aa5297e0c18a271f66062a513c5ed0f4621b24fcc88f045e1eca4e0c7a119a5059641a835503f229fcb1892911bae366c0b248f599ba405a478cc0103f21be47b88779036a289c37e489f913e029a1f6c3ed2e82542c3298d08917b17941bd4715859a57fc0f987152d3522d62f581f290833cbc41e878d137920f679787dd0fb6098c2b447999e5e15a43f146e98dde297a11cc23904da0d6a35ec6ef2b1201cc4a88db284d317ac38f928304d116b6932879d169221b42f585ed0bca07cc00993f5064116263ce88f50b590ede0fc86f9076d04de25c8099026d0fb6b888989069e3baa18fc86d3036179403e401b80360fb41688b8b063e3f449568c2f07ca0d54b87801b07da0b445c592ad185e07e4109935289e7013c41f8aff0602))) (q (q (ReplayFast.packedGroup 6 0x1934ac6469f868a00340af8dd914421b544d98bf88603197c67d88fd068a1b44002894d1bb21a7c78f8c4f310e51044b18c8b05ee0c0c1808a5509ba4b0c98497072f2523f61a28005131a00340a590611bb233eca2082f72b1618b41b488fd0daa411c49d48fd97d227ac5f2434599f60d123b3c96d0e1e214421d44698f1611a226bc0dd0ecd0d160028c01001a376434f88770cbe510417b958b0c5a232c45c8345152e18c44608eb109ae26cc5e38a850cc2471c49d98df00c61ca4bb38371180e1a4410f95bb1681135e0028dd90cbe22e41a2863118563ac454b88c1001a232ca2082f70c5a562c34f8877180230745528661238e24ecc6f80630e521ecc1b88c0709ae1a4245ccbc31366303a1a2c005180200346ec865f11961984a2082f70c5a562c45c89b3068922e60028c01001a376432f88cb0cc2510417b862d2b16120232fca630ea64dd2318ca971ec223f455544d781a62d4410f95d8868b0d145e34481983a078c5cf42f78d3e30042408377130e3bac17b93bb251a589c26b801914950546470865e8233054408c43118c620c42198c6610661197e4a89350871f00a47c2878515022c1449d83670fae1a4c1c795328c0319943318ae1134228b45828cd10ae1124e2b68b0d137a0aec4688a370fbd11a649d895f247a381483343c58f0a3272198c6912162451a014ce3915d5009e44e898319de06dc3cb886f10da0bd4655807c804b00a40128027253229e2089c11313b502fe2408984800b02fca34800d078a3764198800518262f345f78b8b08d21b5437188b917fa2d545dc817713b911a61e2800528d20cc460998b31bb22e2cb3c800d17de2f345568897109602fc486897311722ee40938457207e0fecbcc8b6516e2093c0bb8c1b17fa11a43438c5c88d31e0c3d987b1189a340462983670e464312002d469017e0f1423483311bb2124c92b849b135a2a145e18bc5174a2ddc00288090f060d8c3458a81030e08bc116903f0cc2197c5828ae116ba1cf45df96eb02ee5b34b244493a8d229141e24331912e0cc457b43c5801a124c5f79469161e229c57b866124ae30846368127078a0d1c60d43c5892651a4587925717722f3463683c483c3198402381e118e616f434792410c02317a639c5370a5a317e56c8ae09877191c3c586610ad6033456396a50ebe2b72587c00d09262fbca348c2118262c3c60d88b92b16376461d4c5995be202471c86610f0a31643da86930d1e06843c289a116fe537262cc5350fae26f459787291aae451a61dcbb910121e145569679024e2e2c49d8a81166b38e47c2903f160a2b82587c49318262f3405f9469049e2dc445c8bb907f637645c5419390ee35cc3d881930fad276636a86df17fa1b2c5ef496b845a25b4330878513d60d941b38f850f6a2adc3eb4493935a51a42499257114e2bdc0068bbd0cc225ac5e28bc70f16276257bc73d13052bc64d38723224226224eccdd92ebd12c6466875d085f25a449d98df132a12c4259842e857f2334404866112d224ec5408f85156e2bc41b389b716fe276415f8cb095e32adc24a8aeb9f0a2b8255bc6610e5247fa55ac7231dd62cac34782df0a6a204a52fc8771ae61ecc3d88193150d28ce0508be717c23dec5e748e381ba426a249d4690926495c0068c6d135a2ef44718bc689271cf424992571bb2562c00689ad177a2f1c5e18b77174a5e545df4a1b8ffa0a7e3cf829e88d300344d68bbc817f51a400680bf08d2376452f88dd0662286c5f78ba318362e2c609866106c21e0c92b8c4917710cc66ec889724ae1e5c677898314663ba41988eea90e721cc2f782ff2aed286ea3480bf14be23744b48dd9001a26b45de8bc3171e2f1450d8b7694bf51a42348a45912e23843ce886f14674adc5758a5688d302fc00688b908d223745198bef174630845dc8a45183528ce51980bf08d2237445c800d135a2ef45e38ba5178a29163308369068d28ce4d68b8e91bb1cf4249c67918b111a645c958b017e51a400688dd08d22f345f78ba318422ee433081e3182642f46ec849288d325ac46e958b001a3764990846917322e4cb828b9c88d3562c9b989ad08d22ef2471cbc3174a2ddc330968091bb25446ec873d0cf2035438d88e30a3e2374b0748e39dd239ba46ec6cf0dde45e2234cbc305e62dda141c52317222e645c98b9d16e614ec3c288210cc21b7c34987b5071e331a05fd4690506225c6ec80bf24ae1e5c67789831dd23bac39e82f506630bfcae988732aee17ba05fd4690506376400d884b121a00344b988b906624c8405f8aad179a2fbc609906117fa2e8c5dc8b8b08ae62cc36a92ed11c611a45b283fb16e210f460d8783189a5bac62e40bfa8d20a0c6ec88b926420cc400d800d135a4dc424d8a85177a2f0c5df815f171e2ddc05f975111b902fea34889711c21e7443782b51466197c49d909d207e10ccc20845d017d28ce39e92b6943719842a249dd87f62dc2141d469001a495cac5828313ba41845d18c211772576c60d49dd850651a492b958b001a26b49b99371177a29145df4283a8d20a0c4b5c8a7105a1e5455b8ec291f71c9440948dd801a26b49b88bbd177e39445c74283801a22e4ac588dd182641845d1828318412376ac5800d135a4dcc9b88bbd17862efcb428b8e9173495ca3448b397d21e145f248b18312) (ReplayFast.packedGroup 6 0x1d4c002940d00fe02fa10acd4d000906de0028dbb00e9042e023884702860794085869c80eb01d40028dd30e9a35e410a86710dce25548df86a90a56087413d821b296635b400990990e4206dc15e427b8dce19c435486130ee90876373910d0ce21d340028f8b051a03ec51a86a281471b9c33891bf12aa44343a680051ba6196c6b6801304f6028ca5b821d09aa337ca428efb22890af689c8c0f183a2ed45c38b510f0a0d8c202901116d90876002865b1ada1b9c33891bf002609eca5b895501461d34354910d043a260a10ac135001a00146e9874d1af2562c27282151fc2049c5fe9665182508564d58135001a00146e9874d1af2562c6078c1d176a2fe45c387851fd501d60028dbb0e9a01d433886e70d5214ac0028dd3026a06dc002874d1af24c8433886e70d5214ac88680d3181e085460b93cb1cb656ca10ac74d0ce21b9c354800512a208540fc877f29ce52842d3960e842b44344a8865b0dce19c44318ed4836f26acab9407580ea06be6dd800480eb0034002874d1af2374c09a81af00ea4c840db89ab17fa304c5c586672d0106de5d78bb31f3e2eaa0d7d321181e30745da8bf90cce5faa09acd4f000901d64d58c20804f2ee45c68bab2bce4912006c0050e9a374c339887b1b7643fc181976906f5001609a8005004e33fc8a981b7114e01d43688301001a495c77584831d9e0bfc4e780a11e3e313c602968d1901009e0138005140a06bcac58301000a0b440138075131a003431888ef0c5a41841b182150daa2fdcaae8bf4842b2f9c6748be8835f001469b8027857a04d41808005180216e47748027057a06bc002830100ea0b44600898d001a08544a68f1f189e295498441af860204d400285b900ea1b44006855b1a6249ac0d78778857b121409a42058cc21a443478c8712da08142988056840b25b43308c870d2226f45bf89ef244505be1988c871b1101d6002830105a23004006820500ea02c415e816f171e2ef45e28bc706c215020b7c07502de0af6445800482df001403a80b1180205bc33082bd071e115c1a38b9c88af01d41c7816f000a3004330813522a61c8c67f8455114e0c041688e99043e121466c904c871f0c048dc42bd800a3004330813500ea33fc8a98723114e02c4102830105a230545cd896d06c23bac17f904c82df04d4002807519fe454c22a80b1040a0c0416883ff0f5200345f38be92ab22e4c2428eeb0c5a0b7cb258361180225b4546898d200a0d1c1c98e99086651fc32e90610cde0af415d816f129a2cbc57689711916279c4fd86030c0e58bc23882330b7a2f3a17ad419182d01d61028301000a0b441ff81351802003417a8bbd178a198424285b919b22e9422a836312760d1c8c38bc7043e01d217ac00505ea081418082d1026a30042428a050c5a0e3c33089b3182e557460e42f5840a0c040028135180212142dc93211dd20e3c4d98457183a009e44e8797004e260c53588f905ea21ca22bc541182d01d644e80751a8e260a1c7c00d1195081609a87950b7208148a988a714e908160028f61093a04d424283010b723ba422a894b0c6229546008cd904ee18b499082d107fe2634006855b1a6249ac0d7935920c2232c49d8ce107220e4c2198435040a0364170817108ae26cc5c78bc7071e2efa22bc0d9173e30745fc838fa00e1f4c2cd875b1085053655b8ce112da0e3a09ac00506020b4409a8a051a6e18b41b186311d62222cac58c01001a24ec33088ca826b001418082d1180226340068457026a1b4423386db19b21a7c4a68f1f189e537c645814d2b12074c4438a57003a1de42f78eeb24d6589234fd0610d3e1b545d58d851fb11a7e6c38fd91751119e09a86d108ae0014233869f129a3c7c627988714aa322c98484dd263a56240e986c7003a1df432c858a8d3f115c09a8301000a0b44600898d001a0852241d5f70009119e3688301000a0b44600898d001a495c10a894d1e3e313c34f93ab191652ecac4863719ba120c3ba81f51dd649ac00c92da842b41840a5871306c21b545fb834717e904d622b8301000a0b441ff8c01131a003423380b118561b6c9908cd9026a253478f8c4f029a230410a893b0cba19847648be520e22f9a10ac8b90f06085460b4135985604fc83088891276361410a8b991816231409a42158f060852310cd8718922ea2233c457060200141688c01001a3ac43e7894d1e3e313c24e88c108ce4c84ac58cc71d622f945f3880920e204f2233c0050f9e3c7c24e8c4f129a115c758830105a20ffc600800d1dae52ec61586210c7a04fc09e8661156e1d5449d896d178e30745ce8c0d182a119c1de8ed11082041408686c70dde2d3a09ecbe9172625b409e47cf88ae3ac4180800505a230044c6800d20c21f3c92b932112851f3e7588713156e1d5449d896d183a26cc5e347559856593c1b083672f8231345cd471397d22e4c9068be688af001413b98a52b1618b418093211ec256f416883ff18021c4c3308755189e621c6718d9b09ba409cbc986ef1276418c22b8e1707262abcbcb8c5318c51d56002871304ee6294316830119c6300433082d10eaa2f1c3e78bc28eab1d546004713800a003467188ca85ef3764a2082f68d3f5d1c64c420d86ee109c1064345a2f259343ab871286030d14180869f11df1b44002800d1e3e52e447784db2926)) (q (ReplayFast.packedGroup 6 0x6c1688b9f06c213546078c170f060c0c60e896d000a147c716443b998e2faa1c7c005001a149426a8303027a1b4421d8f1f129a313c2668dcf19161b1c9848cdd2b1207e4097413d801a0c0c758800505a230044c6813d20c20e3c55b8755127625b46068b9d17ee305424a8ce5308241fc76897da871f0e3c9908620827b0c0c00282d118023c7c4a6849d0986373c09e93212b16331a292c01b001a00141688e2d1ba613541f88eb12642562c28fd0ff0e9a1154684861b12760e4c32e90d489ab003483d800484233edca8782112355132eaae8c20890b15340c044839ada0f72240c7970e2a17ac38f4467880a2d3a22bcb45080a2dea220c67904f50fb633898bd1ed90cc68758b4e854f1c8c38d427b81da1c6c0c4801284eb2e4c5cc8b73167a2e4406f91cc843b19e41bd871b15f64df2092cafb06f503565fa866710d501d658087b0804f0d2caaf400d800a36ec0028a8b001a009c368807517de1b8c5aa86df17be03545b8800501562e2c6098c25103e308206ac00507da2a2c220400d800a36ec00640a397d61b7c5ed400d800a2a2c00680050146035422b821d03f21054883812500aa512c6b68807226252da10ec027014626ac9db40d5804e1b4421d80d502ee524a06ac95501aa001420988ff120208743ba875104ea35b42bd863f0d8a1494307421d800a104c32686530901028e0068027000a1d3410e968b227204d4002874d0da20cc4338910d12aa028c354827b1d620a9c295854f08ce52121dbc7bd2b8d087601386d1076e009c368821d066112066b68274866326ac9bb421d8e9a00142208982801b0c0c006833113560872006c027001a26ac368800517d64edc36f844107da2f6a006c0270da200341dbc671076d119e43b8efb311a1584520400d86060032198c3030661115e22b802686630cc4013800d08ce12044d58482871f0e3c5f2448392a21b446078b9f183a2fac5c389670f0a1b7c1b08bdb0afe331c42b4481800a03fc067c41b03f2033a233c331001a009c368874d0ce21aa42958135135644e46078c1d16da24245c3400d804e003422bc9ab1021003600689691356009c0028b9f26ee2fe436c8bdb01562fc2198c3030661035639e80d510ae1dd4305851e88771b4400280a108ae58aa198c02713560cc21dbc74d000a43fc265898286630cc44088beb276e1b7c33b8bda86631d34368800521fe260c6848441146a19c49bb4027800a36ec013429b8eba491491f8994843b2e7c60e8c1702a62db210dc1bd160644720b9c3690cc205cc0848a42836f107c1db41a986c61d740c390d9156e408c421879316322b9459785d110a22bf421d4027800a2a2c013407f973e2e1c2a28c1680532cec5ab925916f1009e01381b700fe00a45f78c25182630843c2821b149e08745c58483126219840d48fe2843b21e4002828d043e5d9a10dc029182630843c281b700fe009c10d8b8b09061974ab98c57019100a601485d48437086c0024029935600a2103d11520ae2f62014c07f004e06dc5528beb183a259c3c2821d18560a9c14d8b8708ce0cc449c86610cc62a0439e8e391f0a2c14aa18813005242bc1034467880a100c0bb8b5085370014ac9828d01a6087c14d421d983a1e144b38beb154a25cc10e8b8706621974330943518ae2d445838bdb01be38e47c28e19042a0f2210ec005043a10343308d9f12750a6e3d98b2b10ee3e2a10ac1a30e6901fe10a8c13184a308443c8ba3036e2fbc002807f00362e2cab9976718a6509c595898680ff2fbc10e807f281e2ee210ac9ab05360a9c7588c2b036e2a945f58c0f173e30744b3846700362e1c1b0868b042a48f4540822f0cc2198c71c8aed2a86204c570873d040e117cad94467836e2fac10e807f0cc212045da429b93560a6a1c7cbe916f60a94a97429b804e06dc5528beb181e2e7c60e89670536006c5c38361042a19743318c57160e2f6c29d8a811c723e145828c3d102600a40d195b2842b0854607429b8f0a06dc5f5821d0cc201fc6258bb480ff001403f8d78804f00145458027185606dc4b98eb1071e2fbc5fe90611826306c610846717160a6c241cc25000a5a0c40f8bb916e2104c934429b9716304c6128c2110f22ab45d1801b06c20d1c49d95731c725d9c83f829a88cf06dc5f78c2510f2001410e8467258a0a32233c96d155a2e8cc20846888af11041f6421d800a1cf46a64027836e0014013821d08ae41845458c2518262e2c0028c210f0a5a0c40f8bb900622dc222bc303071f17541c781b7057a087401389ab066300145f58b87183a0cc439182151b3e10546ff8b50871f175410e8027036e26ac39e955b170e0cc41818c1c866300143c282151b3e0d8c2098bb522722db423d822d2dc2262210ec00515160872181ca8b00090c0643b87af1fce262215ec6611ec9087610e8027003606dc4b989ab155a2fbc6108ba317fa41846098b8b0f0a21e440d8361127655ccbb38e391f0a25b414dc29b0c2d087601381b7000a30946078b9f2ab62e1c1b082151516307210ac96713d5078e08a9244817f24dc1b087b120522dea013c005043602fc002940d036e02ac10a873d00fe562c013821d18422e8c83081e3182508764d587f6817f001405f821b9e960a3205fc005281a06dc10a87230e7a01fc3fb89ab17de4184064868e80ff) (q (ReplayFast.packedGroup 6 0x208c4b483c5004a0c0c5bd8b750cc227acc6f83710326301c391898287371e143ae920111a610ba181c823078a1e14116896b0f6a1ecc5d4887f06c628048038a2913a502fe41180a9076e524c1e28025017e2dec5bc86611c7214ec023923b11c61a4a05fc823078a1e1400284e5045a25ac18187b5179e280429c80be868700146ff87232da213b427c430390460f143c2800509ca25cc4b5822d0f6a2f3c3d98b0b1f8214e429783090686286421c8a1284eb12b42558b31141e5be457a42138cc2381480386930d1e408c47d41359d620e6a093c78b102e0d1c337866d21c21f6ca76864715ea15a457e9096817f275c0238a1721f102a60028dbb001a02fc0028213024e376409a8bfd172a2df492b80a91a5241ec1b0958b20c25dda09ac127001a001410982750cce04d423d925720f6562cb284135800a617c69480a9026a10a213ac00d000a084c05f8c01092e0c0c92b8b8b1a52418422b4127801a084c44583030502376405f8bfd0cce00341ed8c1b184209d4093834688f7199c6098ba318421e845c5445798e23082109c00d24ae084c006800530be04d46ec801b017e0c0cac5932108ae2a445f98b9517ee2eac8238b7d17a22d1c410893b14023fc4910847b1a520af223dc0bd000a34a479c8e391502198c47b445788ae1d7433383032b160034002985f017e084c09a961b264224ec7e487852f41115e140800c826b04d40024213800a003405f8413042609d4181958b07b63ac4c2f972105020af4519847b18162ec45eb84570916001223dc213060600341ed80bf000a617c1408a33057a5c8475882752b16104c23d8bf317ee2eac5e8968316fa122e2458cf088f7084c181800d07b602fc002985f050228cc15e8eb104ea2b8c5ec8ba717aa2a2425844579466343c1b1849a87b700142098355106a00141ed8d09115a57cc4c143dbae5e0012193cda9055d0a06193800484eb0014209847b097a365a109c0051a52003209ac1f9042644a205fc00d040e04d405f800510762afc4538891109a0a0209aca9f000902fe002800d026a34a405f4135800a07e43b5841f0dde4cf48a69484817f0034002985f026a081c18180bf1d622e2c6098bef01922d54b9084290abe101406f873d0cca297ca138988840f071c00240bf91ba02fc002841312aa04d4006985f06065c84758805306aa081c5bd82a517ca2fa45f3845717520d8c310865d13a226dc2b082530d8a0aa4ba4821f0f6a0c046674207800a0d5420983f130be524c24d835f0e42081c00984f90ca244cc42483db0ef5081e002841306be119cc2f972109da081c13a904506c60dc41b78b8114f22de45c18edf10fe220433089d10aca2bb457087291cc9119e002847b1315081e33080050826617cb908eb1027e081c6058c0d170226dcb4182530b4a2eba103c661000a617c1aa820708ce12543308969000a2a04b418ab5057e5b445d8449b8cc225a4bbb446796f22e0c66889b70877087c12982aa84eb119c5c240bf826a0034002985f06065c84758949311ba25a409f849b0cc210ec49d88772c9e02fc13a449b92d2006c4c682a517d21aac5c98be7168a2ea4990900707761d84710443b800a198449d964f26425b443918b2b0d1e14ec8674281800a0d54276989924120cbc32b8d0905025212214cb8b17de03246308b54884334fc00943f183e2131c282432790f622bc6b984291b6d04d600687ed001a00141aa883530be0bdc00d813512a241ec1938bef16f60a945f28be9179e2e4c1b0849b17521e14410893b0cba3fc4973810504a605d410f87b50f6621dc180942f0eda1b22193c00d000a617c1f88355106a0bdc00d907b064e304c5cc8b4b1702495c5d784af001a0014c2f814b906a052c6aa4327801a0014c2f83f129260d5441a82f7026a41ec4b98327155a2e2c5ef80c918422e8c5aa882101be38e47c286931c324aac3308214864f00341f8800506aa20d4c2f82f7026a0a1c19388dc87e300143b5841f02c90c9ea49832687d707cc281414b87d6094c0a5438f8cc237fc394872507d64aac1748e66864f25a43308327071e0a0c5bc96cb17210a0e33088210a760a0c7028e3919c21a3c820872919490e3e5ce904117090c9e3c2820685ef104c18780531bc50a3641a8d5504a61edc0a5c21f02e904d600288e1112e5d72067c1832d350036002800d131a300409e8d4d19ae1c8c43b813520f636ec7a5865f05ee1d347758cd91d620a3431682df0296418406791391276228c1b4837106de2e645c98c071679052e002813d0916003466b8d4d1dd60bf4c368dbb1e960a343a9865f20f63c7c4a68c4f1b9e4c2431b952d25862b243674135800a04f43068cd7083204d40a5807d064e21820a5c005001a04f46a68cd7083217a4266848b2b2e06d4a788efb2ede266209ec0051b7600140068f7f001a0b441c78403000a300483d8303027a2e7c5b68c1d182e0d8412f896d17e23a6c78f413d800a003483d83031d620b44600898d08760fc409e906102960d847c6842087e310ec002800d20f60c0c758838f18020fc4990958b1fd25a6226ac6f30b8d10ee0068303000a41ec78f894d03d6313c266813d1b9e4c243688637013e1b1c9a193a8871f00140068f7f001a0b44600838f181e2e7c1b084d5182e1e0c1818c1d12da10ec0068c01071e) (ReplayFast.packedGroup 6 0xa400d8113015e1e744708703292606bc6088b4b1732593c06f86d7241e2f0c2308baf0846606c8e78fab14ee19e41bd85ed010506be08980af0e06524c0838029042a06bc4d28456842b001438188e112a22e845a9939d01be43ac5b788350a4e270481284472b12103c34a945d125e0a9a057c0052ae2041c01480af022506be4d28b54815f005c00280af18422e8c3c283611276197462b80c918f902be4d28017000a2aa45d08c1f25e22d4c1b080df127619743308c5717ba208471c8f851c3208549554029800a044c365949300520f0c36580af28ae094400281af175e000c60841af835e000c5ad8b3f08022e9a128c8e10f3a515c5d6981b2b12094413c835a835f0014be48b52815f00143658343035e269400b80051552307c5a9939d17ba101406f8821005e2edc349865d015d00a600281130d96524c4a886b50faa24345c48b8116f62cec5bc88210a765ccc1ed945711c22d5c01485bd24c215843118a3b1c9628b49de85730a1204aa1edc00517022e2404390771c11089623c83ea82270014089962b07b61e744708107085e2f945f78b4517da2f845c981111b260d845de8003175233cc92282a5303616b424e842516c229dc44c8ee51ed6362c9fa81f7044910be0029571020e044c1ed842f16aa115e21e8b7121d62e8a217c10702260f6c47089a5085d10fe470879d106619649b1885900fa29dca52442f800a58ac5fd8ba116a657d4088842f3052022a217c00516a6037c1b080051b16415c5b78d5d17b90f6e1ed8106885326945f643db802e0f6c4d28c131842418421f8ba287b7001400b8ba125e257d4b65411382260cc21dbc7310fad0d0e127813c866300148f5430386aa104c1f881e684270624523918f14ed044e002811328ae084c180c8e10f3a254c41986590b6a3ebc8b385bb124635b42bc82790fe63b940bc803f03e2076a140c9a51715044e002811300a6081c109d7cb134a5242103c355106a3792089c005017e041c09e811317ca2d845f488b32a722fb209ec005184e304c5b8914f1841044e00280bf0226307c6068b6b222a021c8ef89371b15044e00280bf022604f40d7c9a5182104f6002878523be26945b74113800a1964419962b10ee021cc4295d5125a30449478b6f00260d4c4b581f114ee4f3a083c025171502fe419835504e61b0c2098d5d07e21fd41fe4025800a4d4a00bc017000b06bc002400d937e372c7614005800a37640064005800a0094694813c804b00340028a8b004902a61b18df1072a117c54a80e513ce2cb40c3408f8ca235b2012c025050100be3c28a81166a061a012c0a9000a0094047802f16e22dac5b0925720f625b433096ef2eed023e0128005181a2f94609896d0cc2495c445907b2ca100be012808f000a00bc1b080bf17d23084330925720f63364bbb40bf86c200144b6970517de081c92b907b20c21882017c0a9011e100c05f802f18ce2e7205fc00517de3dfc5c9402f92da208c047896b0dc602fc92b802e817f2cf44458b54811f0b445c54025815225a4012808f16ce2dac5ab82f316c1023e01283b50036023c5c08c0d2c9e2f9405f9257175d03360f9801303e2140205fca9902a6302c05f80cd17aa1b7c4b48cc70f261e442578213156e408c29b876125ce3fc44e98ae104b6044c4de40cd8df2041a05fca99000a13940008b4a811f495c01280bf076a006c4b49321011e2fa45c28bb30cc20334368956b020e5dda066c22d0cc2208c4b48a81030e1254811862b0729023e1da9321000a02fc0fc801b12d202a406697051752054c0478be6832724ec1168785078a1ed46f883950a72117c75f8470820f00140fc80370cb220cc89f8eeb09da422a047c22d12d227ac32e82bd0dde0e941ca8ff100aa023a05fc10724ae02fa083cbe906622e1205fc3b5264202a40288969121a1e14b828b4502a63fa405f8be717c21964419859e819b2deca078b74804b25a40548005004a07e40668b6716d62d645ab8b610f0a105499e803700aa0f5c8838cc719f20d9c52f96d0819b001401281f912d202a40668a99170230345cc8be5082a198499e803700aa2f5488386df17e61d740d48e7b175e254c1be8466819b495c4118005004a07e44b480a9019a2fa45c28b9d1766100c116841506c64cf401b805517b2441c29d8cc7208e2bc443b9338819b001401281f912d202a401783e50036100ca71933d16f600dc02a91071a1e254c664800503f20d7c7718a0b002500be00281f9005e1b4406681071726105499e8778820f5c1436f86d506c62e9c01c973a819b00140fc8b7316f6105436f933d006e2de2017c785104600140fc802f045a25ac3da87b317262ea420a8363267a0c02017c785104600140fc80a916e62dec5ba84150cc238e499e89eb006e0dc402a8b79220e14ec80f8b7d0d1e033439489a0804b25a40548005004a2d9c5b58b5916ae2d843c2866112765bbc25e80a906862ce2012c0a9076e495c0128c0d17d22e145d98b4f045a0d8c7444025a4ae25a40128b4516762d2c0178b3e804b495c05483b7000a13940128a9917022f945d7800186c6037c37186611bfe1ca439290070d26408c1ca8b03045227d48818001020e07941f4402581520edc028890d104602fc01286d12c561b8c291963717ce1e143da852b269a5c62012c5930f0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100c2028a051a6e132475883c303f2201ca728501069e267c24c87bb1209044e00b80290802079c600866105a2044c4d7807f082f00142224113800a30643c18005002e044c2e58a0517f661645d04401a0f6079a089c0050fce4bc40898c1e83cf00140149520826f104c0f340af823a02bc09b411d882604720f3c20700a609cc0f384c729310fae82d8382823b1b0c3cf811c87b723842d64177a20e05dc02a43a586aa357420983f1055609ae4aa826b25fa56249a542f3815e25d2176c017127502be1aa841f09e500be237903c805300a40178b7b1b0e01845f780b1000a2fb40438be523be26c45b08003015d01a60348ae1147e2bb4322852f0aca1672030c005085100be00b8061005e30040588029054e1984bbb42a785a2593c1b18d37175d0186014802f054e005c60080b105a2018433097210e4e37fc17689b1010e3ac41798edf177607e4bbb83a506c20d5420f8dfd17210bce6f98bd685db2d0c45d8b4c80c30014b908eb1180219845ee939d0dbe0182153c005005200bc15393d51012356ca2642a7800a00bc05882a7010e3004393865900523ac433082d11bfe0bb436882f31dae5b343be8abb1b9a0f0ca5c96d303de56fc1e4cd1928f6004a1e1cb4f2d062cfa179c6d10cb258ac4d8934302bd0bb61688c010e4e26c41768ab71a010bb605882d1180230545e28d5b12d62da2153c017000a00bc0588c1f00523ac4600866105a20a0e49d9683029b0d842284113802e00146008661127605341b086e32c422e84a5c8b52805f001401795708093060c7728696805f041c014802f2e42012415f8783134a2f7c06486df00c25b5c7048cd10cc6223c4bb822710261a52024c0052e4224345548bdd273a30643c186df1cb208b4113822f00c224e46b18b0500ca272451d8c3d2476068c907804880c3005c2ec402f80c2164c0838029050600bc00d8113054e202415fc9a518350a9e00b8593022626945568c1b16aa2e8c3c18361127619943319583150226f411796d7051b3d644e94113800a005c5548b5318322e8437180df10121e0c1b0893b0d162a0491e866307922c14116822f137a272402698dd13a62a1cb758694805f0014376865912aa00bc6138b55080a1b8c06f91cf06861df408281dd028100be4d2800512aa1bb45a984050dc600bcb668723022637fa017c005002e30643c1880915521eb460f8561005e0afc42b4283800a005cb158283184e306c5aa906110121e0c20280df1bfe24ec398836712f64c9454383988507269400280172c562aa45a995f518322fec20280df10121e0c49d920706ca0d9cb1f96fd25a214d41ec843915ea27dc4e589ad009a27940a3421586aa104c1f882ab11ce09bc21041138cba198442b83430aee42e409540e1802e393a014c00500520b4407382a700520b4407380b11802198408982d101ce03840eac003175d03861688c010cc2039c0588c092642005c0018214809723a405888330df21964495892305fa37343ba4029800a0f0c002802900961b7c1ed80050506012e083828d03aa00a4025828905da0f5c070956f020e0a34014804b0512075417683d701c226940648bdf16e208b48168cd120a625f48c340e1800a005c6088bdd273a2a0407042ed92a2238441a89c10d7903860028b6f195e496c8168cd120a649248c3860905da204a025c04b2ade03840258107051a07544d2843d31662ff40648b71134e08b44bb897b231103860148061800a5b4c8f5404b800a005c083828d03aa00a409c8c2717f63044afa82f317420d840258bdd273a20844d3918112761a4c3c380e101b20184409822f230e0bb43dc404b800a0754083828d184e0bcc5d088e10f3a00a409c859310661be432c804b009e2a0c2e385791bda3c342ae404b800a005c1b08c1115524a3c5b78caf127657bc59689c900960a54199892a85e700146088aa910962434a2b928f16de32bc1798bdd24b6334482480e123321a1c1768c5c85e7254c470879d05e662e47d742f392a623843ce88331f5e459c2bc827901e61a0494e41d5800a00a40ea86df05e60f6e1448bdd061f26945ef42f3800a0a0e36a9621134a2ff20eac107051a00a40ea82f32ade005c0148107051a075417986ef12a209441438835061e19dca3a811f068626946108bdf0f0a0a0a179c005002e1bbc4a88c27183e4bc41798835061e51d45d0811f20820d0e33c86c885e7005c0028c1115521bbc9478b6f005e25ac5db86790b090a3617983fe83ab0754ab7800503aa021c083802906860e9441a83db23d626941aa841f2c6230840648ba31bae12740f98785051a2ee21edc9a5049d0e9604383d73012607499c4343800a00a41288a830afa12e48f54251934a04f20eac005020e00a45fd8c1f25e257d4002825103aa0bce00d830308050946002801718220bcc128939d17ba20842ec4251802e0014c2c8ba1082e0942179c005002e3044554928f16de32bc4b591df13d621fc44083651a721ed439a868d034639ca144d70710660e949f2861c84a302fc1444029800a00a407382d104a20a9e5f680031751094600b8c010cc2039c05882d10226302400d932104a22d2c5a782f31679094600b86611e86620a10ac9eb176506be39391fa8227001400b92f11fb22eda014c00500520f0a057cba9054a2ef2014c005020e) (ReplayFast.packedGroup 6 0x9441404065800a01149ea8029171230646578c272a4247ac4d689ab014a02bc0548064816b5b349c3874b11360d4c05c86892a12239a054c0050dce19c45db8b6f18322aa4747909310ee181c50c8361174246fc4738b49017256d442296c080cb00145fd8c19135602bc5db89ad16de2aa43428e8f2126181c50c893906c22e8425e80b5015201944c7961e815f001442580af16dd02e632c884f2d9902d600286d90dba2f74b698b52815f00145548e8f2126408c6f8860708be3172052c005184e26ac4d691eb195e01145c48029000a02940578bb7183e2dbc60c8aa927aa1a14747887f1432001460f8c191d1e21fc8498aa90f5a142c222853e815f001460f8c272b422dbc60c93d517f6001455486851d1e21fc50c80a98f06206446a853e814b001460f8c2718322dbc55483630f06061c747909315be37c41ca850f10fe117c05c89d3202a26f2032c00517f60d845d0852b15521a142c986f318ee14fc0288b530a12142cb8c86dd1ea61644339873901d90116002804518222e044d289b1135e304c5e18c0f1ed20752022c005015e00a413b952123d623840229457106a0d54bae8d5d087a1c344958ee511362694190865103ee0894b0c90912b61011600280af04ee548447091eb0f3a00a405e83d7008a26945c58b7117be000c5dc981b270e01945fe8d7b12a2196c00286e7045a269455691eb09ca5484486924901521e248c3845508da02d40528b54815308b48ef87b512f24072032c00504ee5484470879d134a2ee4c0d9387045a2ab48f584e5121a492403289370f12461c1ca846d12f2034c052902d16aa14acb6a4065800a005c4d28bb9045a548447091eb0f3a477c3da921b10ee25dc4bc888f088221b41c883990cce17241b283670e1e065402b4045800a02bc13b8029171232bc002928f16de1e74a9091eb184e243447080bd17ba015406d86e7008a2edcc0d9387019e492403287b3205a24dc29591a3072901960028bb709ca2aa4222806514310116002842b0dce13944868aa90d0a49248118045126a1e240528b5303f23a045d09619015102960238deb014a43e206dc00517ba1394470879d10961a145fd924901b62edcc0d9387023a24dc8c3839508aa034c07283db1dca060cbf440e5800a067c36c893506821e24554875d248a423459689e7143a03942398fc1066a017208ec6d923be1ed4022887705ce0f6c14a85971ea5036e0028bdd17f613944868aa90faa0d8c811839501b61ce40228935023a5a2c5a9411d8db20d045858fc125a20c245074045a3be1ed4303804481b7005c36c875d0cce3fa4846834116022bf45298995051e236a057c0af18ea001405782d100522aa497880db023a308cabd87e704cd047600b8c010052039c604846f26423fa206dc005183e4bc405782d100522dbc06d881f1845036e0028b6f01ce2edc1b180db07f62f2a06dc017000a23a46008fe917f6196cb8b899e817b1bcc0c940af800a00a4a9091eb015e26945c5813d017a20845ef86f3137502f609e824f17460d8461080db002e2f7c1278ba306c220d46108785155a24ec7c28fa32562486c7fc821f044e05d412983bb1666127405e9631137a0a345aa40db802e1e1438c842917fa3fa439c40af800a47aca908029184e4bc460f80db023a2e840cb882112b22f7438c8429015e2fec39c8ad116a5065e002952123d604746138b890052065c43b8005002e2e245d08361106a24ec3d9865d043e066c0ba825308a22ccc4a886e72d5d066e002871908522fec3338738832f00145d0836106aa20d49488975125a23049f2870d09c62edcb0c8017000a24ec4ca8ff1020a1adc5fd8e0f2165036e0028c27171247aca908029195e4a3c06d87b2832720cc32c82f903264e1c17e89651255036e0028b6f10ee21fc440819317ba0154022c005155213944868685033601142178ba1032e1ce406d84210dca2d4a133c005050e30043ea92f1183e1ecc7c282270506197449c86670cde19b45928bfb0cb634bc431810517ba133c4e98435176e34dc5d08b33062a099a21ac017000a252c6008b2f08be280421a8b53093a58cc3744283802e00141418c1e88df0014233c1eb17f511863ae8c2888af49dc5dd43218dce0c82228c00517423c944f883ba888321dc1ed8086819f0f6c22088991dca12fc16980ce888b001455484e506c210e45d08a132df62d4c0238fc105ce43e2217caa7033e349206dc0050e72108406d8b531ce6011cc6e4321906a3bf44a888e1204a149c4e0945d02521b220d1c321002502d60fc93970dd1019600b80650c0e18242fe87b5253224d43c4878724461c3c4f780b51379066e0028aa9034610ba0cbc017000a036c1cc8395032e066c49c870b108e1d7489e40db800a034c06d8b530dea452a0c9c83305f219648459386808b001400b8c230d0a31744eb89d30f0a285c3da90f90a5601142228bdd2492011c21c819314311116419865909a9068e0d081a3073110be4e2873688533cc45308d5c884707dc112411d823a04da210c41503f21bd4a718a0b21a6004a17cc8330de600dcb16805127ca0be47878401869a004a1e1c92f03b5044e32c8833124500a6089802917d600147a34113800a00a4aee80050052044c60881e7935e303a089c00503ce300433082d10052100408983e50036)) (q (ReplayFast.packedGroup 6 0x54c219ac0052c310c2600295b085f30014b1f42f3802e33a2173c005251d0b3600b8cc6854f001476d428f802e48f2146c005234d0a060028aa884cf005c42d4265800a307a131c017132909460028ba0849f00145e5422f800a2e22116c00516a5089e0028bec843b00146114215800a3062105c005184d079e0028bdc83ab00145fd41cb800a12620cfc0170865066e00b8cbc832f00146084195802e21520c9c01710a505ee00b897e829b00145b740a9800a2eda022c88f2305002600280091822079c00280091822582400480a90162011475882a7029a005c6008fe917e505360e380a9800a0024ab840578ce6012402b88b5003d01fe39c86e7015e1de43ba968b246a07dc32889a90b162c8c3594057805601249fa969b089a0b341a5807d0bda1d1400f402b8e8222643694009800a015caee805700120b44015807f011725347428003135e2ed203fc02b0012015c0228c01135e2fe4333800505a2000c03f8d372ee901fe00b89af00fd00ae002800900ae00a402282d100562024032808b129a172c373806d316e41c2045c017000a1e0c28c8c0080cb00141b1814c80af011400482d10056015c03280a91dae022a08ecaab0ca221d2054c2d11802022c69b80170f0602a449d866727fd02a61b08f348117000cb004065801200a402282d10056001460080650cce119a032c0b10f060a0c1684057801200a402282d100ae071c00b80651ab602c4043890d00561e0c4048c01000604fc66793cb011624ec3338bf717a22eac08e80e5168d022e00b8227045e02c40438c0106c20d9c1c5897f14221cb45708aed0f7e2e9c69b8b9080cb02c4043802b002e1e0c60080031d1e2d6c0e38d3716c612445ac4057801200a402282d100561e0c4048057000a356c5ee80b1183e2aa460082831272199c337866d0c8e2fec6978ed71a0e04145db8ba10116300c1df4057800a002402282d1195e00145b780b1183e1394015878310123a3c7c2887f000a307c5548c01050624e41c88a1908be082c3bb402b800a5d2c002944d000a005c0588eb1183230040018bb1038e34dc5fa8491173500260029521000a47ac00480290056064c5c580570ce61ce40018bb900921c6a02bc193171605ec0158057001200a455687831012000c5dc80e516aa06545fe8d7b0dce019409e8bdf24361b940cb89f90151065e5aa8f5924a60d8410f8215174502a600b8783121a274c054918112760d9c21c80690a5e159428a40a9927202a20cac0170f0620241aa82870cce1b7449d918119d648041b08ba3233a104c2b583f117be239c6ae4193934a00220c1c929202e195c16993f51afd05ee0048045057d04f63738ee50e9e60c2054cb25044e3a42015c009008a00a44d28b8b184231e401580a9024b1ce40579235024902a6014802b008a00244d28c1b18422e2c0438eb100ae1b9c4048aad121a000c6678f851772087c11380e516aa04745ef8d5d074a23045d18cb506c21734054411d802e202466782270b5e3e1490d86e501520d9c1c580690e5a25fa054d17f1eb21dda052c6591aba397c562402b808a00244d28c1b18422e2c0438eb100ae00a45fe802b00521ce45fe8c1b101230845c580871d62000c9e58ccf177214ac10f8227014a2f7c89a856b0db21efc32388d11ad6094c05480e5a25231ec9fa40a997fa0d545aa82ab00ba104c360981f039631fa052c00500521bcc32c8d5d12ea0bcc56286b30c7a469c59185908057005c40482870cce16bc49d8c7106c20d945d184bd2c622d5436e9201233a15842b58bdf0de6036a004c00500ae309ca9091eb005600140148045014a01940548c190f06202400488d9062e2c6c2b08263023a2e82054c6710e7204940574009800a00a4052806517ba011460c88090f06235c42589ab1712039440482871636094c054800881cb001401480a500ca2f740228c1910121e0c46b86e7109626ac5c482871182264409e8d6b04a600240728ba106c248840458b53020a44a478d920481cb00a403283550826403408e82ab15f6087c5338b17199d002600b89df01ca280c004900506c2099209ec0050ac21f6408e951f17410476373900881cb001400b878310122aa44e389df14a210e449d93d3164a089c4498cce814b00140228c190f062024554802917f60294072957f2dfa35ac7a9898f1322094c33987390d821aec08289390cd231bc5d0801101da35b2072c0050dba1b645a982f317b900ae0028c1f008a309cad091eb2a4230644048b8900ae00a43d68561014a02bc01580050dce5df48048ba08057202401540db8cb225d4562887702f502be373873910ae5a2c91a8955043900ae00286b51636094c054802b0b5e191c43b897517b902a600b80050ec6265424e84b3096e2edc5d0837d12aa376a015c005002e3e143c18aa9138e277c5748a3101522f742b2843912762c94015838d142a21fc0cf8ae48153164c4ba90591d1502960028561008a30643c1880900525ae4379865912ea0cf45624065ad9a502c4ba4057808a00a403280a5015e001400b89a516e208b460d91eb2a42000c74790a121262ee443b897712f2223405483911ce624e41b0836506ce2e8c02b925316aa5b4c02a8800815319cc39c80a91162033e42280b991ce248c4928651080102be140806481531ce491a40a580ca) (ReplayFast.packedGroup 6 0xb8620a895303f2282c2f8877b1ada29c448d894702b20dea0cfc0a90012068c13281d505021ea414381372252094419a845525da0d8c24c85271be2067c4e182e127cd0d9641687950cb25b4c116830712a616d4988801303e21dec39f8a77116e422a183c251066a33ca078c009044a08b407b81e70e7219cc0ea882d0f2a5a1c1288953060623cc0a6825304f22c2c42f8fff043e0ccc2a68c8103ee03c40c083cf0be1089639c968a839300244d280a906ca0cd4004836504a220b40e48227044a0d8c33f81e70cf225444868ff125ce041412983430d9e4d4430486ef0ac223049f2814d045a098c0dd882b008e096c312830686cb20b43ca8d4306061fe46b68adb03e204b456983c2844b19e433f89510da2524c08fd60f023e0d0a0e4c9510e725a2c373910b1dfa0d0c3bc964d03ee4a9a0d1c82d0fd22254bce8aa32065015e22e805700120e1c5c5833104162fbc60d87a903463084112878b16e2205c1fa8bfd20c21b548bf836506ce53b4675848117be2b1c63f81c9278112068308bfd04162fbc2c996d316aa545406f91950e5e29b43998c7f21950fd640b81a318422ab41058bef121a17fc27a8bdf29262d5406f8047214e53b432383e9028606f41838ae913be1594584843922fd0e1e0128331070e269410a4387801211740d183f5070e2694210427f897a07e420a94b529c60584280827f036638021c3c05708ba00240d1822500c20fd43d485932da658ac4d2822d03aa126c0a683bb04ca037c40b878b070e0bb417c90a706ce2354302873284d3529445b41a38f2e2254024826903e6068c72388e70d0222c439d848114ed0fd622e8057001219e42ff80610bb213d4a498225134a0994116814d03ce011c40b838d13a21d0c4aa8df6844b29a441d822527ea1cfc45b83f489eb07e4a9686ef0ef2195c3288a7727ea07cc8a4445d88ba12ce27a820a88bb015c259860b01422694140822f042a089c0f381d5093602a428a8815030e444c81f878d0f1e2b1c4c985cf08ba1cd440983868b9f40fc1b182811be2173c170819e8c1712cc02b8331001226941178215093602a4303955d04c9181e41c8659112a02e44e781f106a629dc3bd44b38662009400485ff0c0e015c4d28281042a089c0f380a9077609943c5881506c6061c33186650fba235c129860900aa05341c68add220e12cc116826303820fa2304c5ff10760d5430481f90dde107c3bc952714ed1826029822d055a087c74445ffad9a17fc39f88b68c0f181c012412b92aa19e4076837b15f617b4367812d2e3a04aa303c009112a17fc272867900ae26941408215044e079c05488150dbe40fc3038055029a408c7f9825112aa441c11683e9008e1d0c08281bd0d9e07942b089f5130214dc5724607907622543cb90dd218117feb6689cf06a629da02bc0570661108610a81e703aa0eec89a826482fb205c40a8b5e80ff0084a54883b1345015e004805700fe1ce42ef890d0c0e0a04105822f042a079c0ea80a90a2a205436c89d104ca05f40a680551fe6408c1288421045a011c5908a011302168c3b285ff21361912303c00900ae180e4d284f4858b000c5dc40578e72015c11285df00aa01fc39c8673116217f4009834d084607cc45b82c512ae4b8ca5484250a0a13fc05d93f50ee6155430f85e101050b162fe87390ce622c4009834d0846108425e837d116e0b1432b85550652544c35842c5a7ea01f4162867c8bfb1ce43398651294a0dec45b85dd0c7508961aa8a6927ea231c45b81f7141608920bec83b14d21ce43398797017205f443245f1941635b428240b9912a02e22f5c7e915ce40c22ecc679009217649fa85e5055d176633c85d483470124723886f10da0c7c51382d30bd611e40d145d580920abc2f685eb06962f4a2dcc5b912ae20ec44a85d513360d2a2eac83b112a0a644d181008b9b1d143a0807c8b9319c437585f11f125b0a2dcc83b0f2e225486089a313361554432817f2d7d16b6c0d8b968b4f36b4ac64543a70e07e463d93f500fa150ca7e8e288b4b12f40fc8c7b082a5ff22cfc09b11ca405a2cec4bd1d2d165e39c80568b232534a6f94bb133916161b082ec802f005cbbb4127802e049a14dc017053515f600b87608353005c0d4416f802e05ba2bcc0172099124e00b849288d3005c23441e1802e07822aec01718e5156e00b8c588a9f005c56c4005800a2aea2a2c00511e10f8600b83e08a7f001437e4539800a39820a7c005029d0f2e00b83ca81c7005c071402d800a00b2298c0051a9114be00b912e8a4f005c7024209802e0822292c0172155148e00b90548a3f00147074519802e637a28ac0052d71143e00287ac870f00141c341fd800a07f2019c0050065142e00293a689f3005c7f444f3800a62da276c0172009135600b94ce899f0014af641e9800a07a225cc0052a3912de002931e881f001420744af800a4e7224dc0052be9116e002845a8933005c86c4497800a5712248c0051a79122e002978288f700149784473802e27aa238c005289911be00b97fa88cf001440542dd800a0b7222fc0050fcd114600297b08517005c1454445800a5882220c0052ee910d6002974a8867005c35c442f800a5dca214c0052bb90fee00b87de87b700149f843bb800a56821ccc0052a410e36002958687170014abd433d800a))) (q (q (ReplayFast.packedGroup 6 0x2ee10585df17de1c9cb699514804f026c5c5820b00fe015c01384c1030606f4047cbef035e2d52013c09b0012015c03f82af17be2e2c105802717de1c9c33086df1bfe2d54b7d81f9030e200c55b80ad190e1a3c5d18b71272e14b41b0845504520e42013cc1b17be205433886e7004e055c05d8b710e9e4e1c04788b706a6308410d878b058a1dc48a088c10fb63a1c2b08a7b1745026e012805702de026c4d28188846707c42d28c7b2336150a099ca690b720d549fa82330e9e07dc96c8132846729a445b807d048627a2099c35514d2004c09986512949070e37a85a501ca07e463d805527ea150c9cb88ab06a623d4009409b82de139403f805700121ea404d81bb13fa13040c181bd134a08b414081e7029a089c06f86611bfe157c394852d214e08cc1f441bd83e21bbc091952d0ef2076c32b81ab0a7d060e0f886e71b4e1de4c479508813705bc272807f00ae00243d489a5050208540f388150386089c33086df156e026c029822d01be157c2968183029a0fa402390a70e8606f4119c1e5046610e44fb418390760d5405c8265068e26dc1b0825304a2104c158409badf6061c401838d0136060a0e1c21503ce20540138157038609941c689d10ac229ea0c1c8e7002607cc1a68423116e060a162c5070a0612f4212421b83f25c3c9cb85031586004a0abc6b51af61b9c05d915f0cea561400981f30b160d340ab8423228a1b1a0e1c6e70f2e225405c808f11ce406c3ba8921202d009e35a8d7b0dce02ec41d80e50436457c33a958503e6009a0b7c07f0856015c00486591072177c4d28281042a089c15781d5088a1d740e18895017225d440e81bb029a230440b90e521c223542b0816f021e1c8c295803705f1070e00482af03aa1d742ef8445044e198410a828107760994162814d102e0d1c7a9856f0ada0f640e18262858b29a44ba818706aa4fd445b81f70a0e140c209849d06110abe08f82af058a00e402842c5ad9a1bb42ef88390cb21714c6a857b0a7e004c1a68422855f5b3437685df14d20d546ae853f03ee3374211407f80fe0cc2093c099237e04b4290407f896601fc012411f83e233f203fc07f03e213940dd809900ae00243d4811f06c6049c0018281042a089c33082af03ce341436f82cd03aa1e043c7878b04ca2adc44a8233045a1bbc09187790d8e001457d84a90b1508ce06f855f1d120e4c29b82e915ca275c4fa89ff03ca0fa411942af824e000c0f8865919b6075411382af0e463834b69822c855f07c432c877a824f07c404b85df000608540f38d0503aa147c6bd8da7237e1de4128874f270e0d4c0938133916e20ec43287973131049e7f9814c811f1d3c45b93870f2e239c8a086512c76004a03fc057001201fc39181330c06082c11782150152079c1b183311a0a075404782270cc21b7c166878d0f1e1e2c132868f0d22225447385371122204c811814c811f002402b807f0266180c105822f06624e1c3a788b701520d8c0f382150502086c41d814d055e11547f98251011e0eec0938264811f0d4c47386892282023c28142af90760534373867101520d8c1058df107263fcc10f80d304a218a43d58e68855b3fcc128421b8dce4e1c1a9874f116e02e44cd892d124a3d14c4c821b0ee24bf42c5832f00a629ec2828e1f055a109210dd3870b9208f44cd8f45089226a436341538e9e3202099c0090bbe015c0998c1b17162ee45f78661066220e405c84ca8267002402b89a5045e02a419885df044e19841b18215107202e4085c34704c901fe02b813300fe042c6878b8a8217042c0a98189842a075468281e682a7000c5d88bab1a0a2e9a03fc331020e042c272813300ae00244d28281042a02a40f3836300fe089c33086df059a1e2c1328ab7017220ec02a814d1fe60944883822d01be157c02388470a6e086c3a1407f842a079c40a8363050219c4373910b0d5219d48af80d30aaa17bc0098189069a0eec132807f00a6049c0a68395136e20ecbe1407f8ce20854806807f04a2054c0a6418980261e5c44a964482670cc4b6680090bbe20e405c8037020e04cc1058159977257ec5aa4133823e0d8c001821503aa089c132878b01c1047e4d280a882170b1410540d992a650fa02bc00900ae0364198810b023e056411281f10982062410981db06960df40994225905a4f9411281f7055d0566085882d0f2a07e4b69822502b21cec8cd8a7682b30624458870706ba24fc2718158844b20b49f28225055f22dc49189250cae6222112c73f08f207265058a0c830f29a49fa9128823f455c3398739044a17f467a93f5116207cc9f2801322460d3421284fe821720b43ca89510cf2350c0858adb023e062445889b50e7e238444a831e823f20b43ca815508a5042e416810b0f2a350c33c867f12a248a4009818911620abc39f8a770fe222dcbdf410b8cf2254439c86e7279a1aa206cc4b3004a015c06c833081e319e44a886ef023d036600484e5034607244d2828103aa02a413280f1044e126c222836503ce0364116810b029a04dc183410b81be0d8c6ff84991eae429c968810a81b3269400481c903aa068c05480f1044e0d940f3844509360d8c1328281105a1e540cf814d0932061c81f90230f260d041bd87230e6a14dc170869304a203647f892e715ea045c12d8ae886f7481c73185370fa5) (ReplayFast.packedGroup 6 0x2ee15e80bb241a03ca06fc0df0e4e481a079cb93254a2cf205dcbe9254a2d3a017cc01057a02c405d8a9d182a2fd45f38b9b0daa1c9c1b0802f2da62f5c16680030a5e221407940bb98020af405d96d302fa0d1c1b3836114fa2e54072cb93172230ec5ac40bb81625b4c0aa4015804201cc013800105a202c460080091076052c99080bb01ca0054a12812081770d54b18841f1bae11ac278402180e6009c00082d101623004004890d0bbe049c0aa80212c3602ec54e8bf517362f5c5a68b6906c2044402384f90f261e4418a80d502860cac6ab40bbac361e2c0be80bb0cce33ac1a3930f06c21d7c59e8b9116b2054e2b581568177586c0be802317a22e545a38b630c8e0d84bbe825f068e3fbc0239007161619bc0df82211b190086004807300020b4405d81530dea245c0108c7b13da35040fc846b0a06546403e8e1f0d42267a0aacc1515422fdc5ce8bd915ae2daa093c0090bbe01cc013800105a202c46008127025a052c00a815380062ec20a5ca691076130c6ac89fd27ea25041c18c832245005699083470cce0052096cc1517ee2e745ec89e1169d049e1aa883b122e00841f5410b8162042a090cbb10f160b345d440e597662fa488a917c81c35a9c4cf8013118206ec41e40d9969a0d1c5a74073838e000202bc21503aa0994333878b0505009e7bf8000801b3464373812680030cc402b8001001a03841058b8b17de1c9ca8a80e104162e2c02b8001001a0af40398ba306c22fbc5fe86d5005e1c9c55680d90856002401381870bd63084166879301e6221410240e180e6003400080e101ca26944c981d5044e08b48e0825081c303640398057000200340138009030e17ac07040f38e4e149c102846d02f5038615e80090f522694140822f03aa11141138251029a09941b0875d01c2079c16687910f262adc421984103c60d0440687d315ea2ba47ad825b096a3d2415b831a81c31d741b08593006e1c8c1f080e081b301cc006800101e6036419840f382424c84074c9a5026d036600480270346015c000800d01b212cc15e89a5050208bc05481d5088a03a206cc02700ae000400684b3057a00240db89a5033e08ba039c33101b200340008009004e01cc04784c703e20c0c4a9882d0f2a23cc13c82491ffe40cc661805b0a363e3c4a48915078e0fc206cc009004e00040068073011e131c1818051105a196428e80f301b217ac8438ad30546497ca44915b2d7d036632c8009004e0c0c03980510a3a03cc000800d12a6015c06c8121841605645c540d9801220b43ca80d881d3089c13281a9029903664a486831ffe14ac4d2962b05f1023e4a9882d0f2a4f9406c85bb30f21bec009858328761dd43be8923036222da039c30303f21054a7180730132131c09083f10a023adc1a981b30b66072a039c953105a1e549f280131d7a61e432882790b06248c93688b701d23ada00ac0031755003619880270012455c000807303e20034047801513fa13049fa885c802b0024013800100e6023c00693210002052a006c1f101ee455c41687950dea023c006870d22525464432400d8dea025c07b882d00aa003487d801511e6008432a899b047a1c12006c6f50019023e4168303025901ce004802722ae000441680b900e6023c0a993f50c6a22dc3a781f7058a247ca5240e581ca2694117836104a1054e0478009004e0004039882d025a4c840a5c603026f082c19a80e4825b03dc3ca89531e76329c4a48ab31ffd023e004802701ee000402b80732c364f948ab882d0f2a04dc386835510ca24ac3a781f70ca2004c21182710ef24c841fe81750b52158410f86b101a62b3c24e808e81cb26940ea822d19220942047cd11303e3d4c5be4073a7ca20b4039893f0caa0084b2c40738dea07e49a19091001a19440aa8e1e8003000419840258cb21bb42bf8719288d0036416879502a61de2000c00900ae009c072816f001a0004105808f17150036039800c80030094004816f03e2025c072882d069200040f989fd037a2b6c2f585f7025a1094066847927ea195cb4e814b116e325a0a5c9a5044e47ec116412d825a2b4c0c24001801205bc08f80e509ca20b43d481a3134a0a04054822704ca069c45b8073045a06bc19a8251029600040a641af83e20c0c263812d15b62b4c0bc81da80e722a408f8097105a0d244a8879500e61bbc9a186bd037a155c4898d6d1b7a1fec4e090fa834f00240b7811f105a03944d281e7044e1b7c33080a906c6003411680df0d264bbc744400d823e07c4416834912a21bbc35e81bd0ef2531c6b6800c82df0394416834912a21e5400998051bba4c4491483e71ffd0396416834912a21e548ab867101ca4f9400987f930221fec1a69229034e0084212848a81cb1b9c3388951105a1e540f887790d924e1c0a981d91c3d02ee2ef80e5038601541194027804e0cc204dc189041501fe4d88bc4804f01fc02b8009121a026c60d8aad1716009c5fe8667017606ec4fe8b71102e05bc5ef80550ad61b6456b8ba319ca4f04082815716aa169413f416f8cce082c2ef8bef0e4e37fc099d6d316a902ee5fe8667155a082c60d80bb17be205436c8ce52782380c082875f02662fbc39392072a2a034c0fc81871d6e2dc420a8ad7174504ce60d8bfd17be15ac48681c302662d545b881579412011c12e830d0fc5)) (q (ReplayFast.packedGroup 6 0x49c1f88510824f000438e8b55121a2ff41aa835316e24e1c91a815317bd029600086730e7203b46b6840d311602263398741117901a6093806906620e6404482150152065c11382510f060da4166800304a20da40cb82150f06089c105828105da4b9c7f98261029a2c144fd80a503ce119c70482eb26890296000841901565b344ba886114ed02260348127134a306c5f78bb918262e8c3c18369059a000c4d28bb900d22e8c1b48c13183620243c18aad024e2fbc1cc833105da02246aa8c8f04c22dc458289fb014a2f7c7048cd1111e4d12052cc130f062ee45d1836905da047c05294ff1ab902266098c1b0f062fbc147836905da2024556890d093a12b425580a517be032441e8fa11cfa0222052c00118261e0cb6b8aad0d6a0294b66872314ee05ec16f972b08ca18045b8412b800207e420d86ef186e1de2052c001010e1bb432c811f2d9a1df40c384fb186d01a60008127014a0854054820b032e089c4048331073226ac01c9155045a1b8c03493cb199e14ac257821f0dda047c1d296f127f901a601c822d032e08543c1820b050204ac33084950a320bb41b8816f03ce103c23388d701ba0bac034416f8002198443b840d007245543c186ed023e25d4b7880510b7e14ac352412b800621dc01c822d032e08543c1820b050206140f384af08ce0bac09583bb0a1e099458d856510fe07fc14589fb14764984118412b80020614206812a814b0cc4ab782bf024e00541cc89a500722fbc5568bb916aa02945b890a1034e06140b780c9279502963c18355033e4f2c29580c90dda029200ac001081a25541ba8c2b27aa5c8401c87210dda005408f81670d8d069e37186610e4e473c28c81a381ae301a0cfc00122aa10341f8818790ee14440434185800219e44aa86ed237e5bc442b416f8002021c206816f186e5b320b7c001081a21dc043812b986e04aa093c12702de0854054820b029a0ab41988159073105be000812727aa1ad41988399136226944d780af0e3a2ee45aa815902dd05d62958fa282df2e8c1b48c1b18261e0c5b88aad09da0bb4850866f10d23a1c64783190c5e12b413a8ae913be011c57a8163945e15c20acc0010ce21b9c8ed91bf02b235b4262915f2b4e61bc3a5823b2aa50566000840d0ce21b9c8ed988b00f661ba093c0010dce19c48ed814b024e0cc41cc84190e3a0d5402f95d10556358408f8a2b2e99052e0008241046e4e1c64d405f80020d5438e84190dce19c4b9691bb00be195c3a58a351cf207c48af892925fa0aaa096ccb91835049e19880010dce19c48df895506ea1c8403580130e9619243ba40af8ce21b9c39c86a906620e648af80af246a26a2083c74122dd000e1c480018002000c21440df80da158424b408b88ee3cda032c34f20b65c44bb790be80370b242274003803641ec001401b80020e62004c7950e91000e0008003050208bc10a821d07320194600808b03aa199c0048403029a041c128825f053a0bb44648513077d002600083991802000c04581d50cce08bc032821d042a0a0414381070036094400487a90052079c0938073045a089c1c7878f05d9022e00083990006087410a880f0b9610bc3c5894d180208bc00082830cc2125c1138561246500a62768ca2800700041cc89af097210d40148b5101162db400184411a6e0e745cf84e917f1022e00084b9135e2d4420280090732300400184411a6e0e745cf8bf90222199c9e08bdb00e6037c5f54029800226bc5528399086a12e40458bf900522db41ac8b9f00061104261812d0293230414e412d933e0e62014c001073230044d7808b17f22a9421a84b9020e006c5cf800906c200a40938bdb0006110467284c30a46389419b4127883e00040398544820f000420b408b800212e4045839881c719e4a1a40bb9a562a42039c6f3113d00a60148bf910221b642e18bda80531b445a893b70dca227c5ed4001800200a416883ff005200047bf801a8053041c000840508060ffc0148b550002101420183ff00522694116402986aa000400d9631225207e46b68cd50ca220ec01486f519ba1dfc9358928807300e40bb40158aee15ec6b68902800300546718000805f23a43218163133d009e4a588e930f220b4660899f0c8610dc9dc8aaa802b009c00082d1016200540174057902a038a00ac001180202c41688015004e015c03982bd136211c4163920d171d015e013801500020b440588c010012177c05d8057025a26c45e28bbf171e1e2c3338584817700242ef80270002005403980bb1ab224f432a807b00ee2194090c9b1150a042e5e28bbf171e2eec56b8b5c817701cc0138001002a02c46009321136211c48fa82c680e7009c000801505a202c402bcc011a6e26c423882c7177e345c5d24027800200540048ed700e6009c47484df133e094c1ea82a6804f000416880730162099460082150f16015c01340738002253468580011dae00541688073017503ce32c81492ce6336a05dc05713622ef45d28f43168101ce0008ed7002a2534a5c86ef2b7e3c7cc438c8b263a004cac486c703de00746d0858a80af07ac000402f80ae3002013c2270cc20a0a010c8b71ece01f200ac07300020b4400a81d5004241ec10a40219802199c032810a802b000483d8073004e000416880b11802008415e8015005e02ec5f392a51699) (q (ReplayFast.packedGroup 6 0x49e6ad9720817300040058f7f06aa10640588eb1010e300405c8127122e1c746ad805302d24e1c07e83691aaa0ef41768253020a199c1558d2f258a2fca0b4c0010832121cb8a963528d65caa093c001001602c40438eb1017204fc7bf8c01093a46ec22a817b0e46245c02f80fd06d212b417684ed09f219bc3808bf317ee099c66785af0402166a07ec0fd22b2584a08ccb9117a2018c5a140b980020d5420c8baf122e1c746ad8ccf00a62e9c10f82a904a61f842b0856b17560236373809e8017002c198407986720bac14a400b87320004046820b015208540058b15029a0ab40468079001602e410581b3036e062205cc001011a002c03c82150266177c38e81bd03aa079c11689e104a101e61cc8001011a082c054821500162c540a6807905590236046839881670004393872b01a6473c90386e317fa047c5aa408d800202344d28bb9155a306c0058b1516e2049c5f787270cc202cc5d1836901722ff414e834715ae230461086e117bd02e65b88ba304be0da45f7866101722f7c02a86df068e0bb4610868f0f0246c444a852b0fa2041410f80e316162d5205ccba306d22fbc33080b9068e3082059c001011a26940938bef0cc21c9c60d800b162a2dc440b890d155a0ed40d981b717fa2f7c67389a7240e15ac29684d519ca3d44ad1875f0166055c08c4127800226940058b1516e22ab460d8127174604cc5fe85df15ae2f7a093c1bd001502361cc8001134a2ee45568c1b00162c545b8807917460da40938bef011a2ff48308ad722fe2f7c3038c20811b2dc412f8369102e243455684e50bfe2f7c02a86df191e46c425584ad020a038c5aa808d1615038e00081f908361bbc0b4408d90be042402382e3141e1e6431786270b4501e6000800b0376038c046915501de3acc39d870680ef000403c807703ee122461f41b7800245542068b15107206dc02881c100f212243e1988b0a8e35b42ba85c08383000458a81b700a220e48aa88b71d6620744e78551069a1704860911a837b00041ba840d22aa3f1c45b8eb30aaa1d2c73a926f0d62187c87480910bb61f446b683a90a0213fc0f88400811b03bc046412780021ce40e088b7009a0074937823f0f3635942aa8fbd199a50ac1a983050586049a026c0010ce61ce40e081bd116e013435890e90385013600085550a9a1f1c02641c380021ce433987d10d6239dc04886570bc245c20e0c0010e7219cc0fb848901f606e43588379090906f600088b723c2266c4a2879b21d2237c35887c1199903be000840d00f207dc39f988b141635b2046c001162a06dc02880ef1072455445b8eb3139e207439d8551069a023430f8639121506ee0009155081a0dd43398fc70e7222dc759855524de187c64486b081df0004206883924fa1a043cb84a521823c1c690807d0a8e50ac0778e2e836f0004206883906ea16c44ea417d95822db20bbc17d17ae20ac5b4411f8002360c0bb40b99072047c05c41b380022c541ba8955081a00e485a8b372b1207144a440e380022c544aa840d01c6455459b9101216a20dc1238a77294a3acc98c85e106b906a6b5d871a82e30004206837500ee122452497430771051e3f884a90aad04ce00086710dce476c9b3807b1d66121c12388b706a618a41828d651e46570c2468e770d4e049e8af94a30ef102960008419048a158c07d907917fd01a60008bb1102e203c5ad8b15176901366b280912b85002e198800100d2013410a80a90416065c0ea8783001609444d5821d2d0e08b438e80ab093600de02b81e6801700040268197042a20243c1806903aa082c0548281081a0294113849b088a0bb428c83712dfa0e648aa8127001626f457a8a3915fa00dc3ae849504c6236446689df0bae05c43884037800208540ea87832dfa0a0457a800b147226f4222849b026630dc01b870682670eec13288a105760fea01bc7832dfa0a0401b822d25a2277cb768317029a124c4ba8265294a3b92093c56d11aa263c86440a5800201340cb821510121e0c03481d5041602a41cc871d045a1b74b7e80a50312199c7a992450de614642b6805d1d465bb40a640a580020dd42068fc70ce61ce405284210de604ec0c386ad00f65522026c00100d20e644d289af18362ab45fe8bb918261e0c404804d1746018c5aa871d0156418402b8bde80c70da436e811105da19ac3348c9123620c542568261159a2c343ed8ef7119e0c42026c001134a304c60d88090f062ee40348bfd07324554093906117de1b549928519019201343918063111e0216231817a80c70bb41b88aad180e04ca026c8090daa1e0c28c8aad0a6a0a2c4f989c905da0dc457a8ceb0a765b5c272803716aa06a404281af00c64284447846303ca01340bd868d028d06be5708731180d06a629d85350daa01745748e6d14ca423c06e804d21421f5a093c00107320ed44d28c13183620243c18bb900d22ff455689af0e3a2d5436e81a90cce049c90082ed010e30841b88ccf043e5f84aa984550e9605ec396852511a2082491a8bde835300044d28c13183620240348bfd07321c745aa86dd0f0619cc39c80a5010e30847d18ccf0a561ac435480d30de62f7c2b587bf0c8e35ac18b81ff00ba050436081c118fd061e00086f30bf505be3798ea2824f000420683751f8e2ff48aa871d1dca2d5436e920119ca) (ReplayFast.packedGroup 6 0x2ec44595cb01ca04764d88bc70f1604ba036c001013e017c002800b129a03cc08e86710dce01b400691db2b7e22dc54d9366823b002c02f809f01e602c4600960100fe524c01182c713621e2c5de84b717762d04330869102b61a3a006c11d001904e600086710dce01b48ed88b71651027e02f8005001602c460080d902a6027c0b9815508e204e40058c010f1607940cc96632d2e199c2b58ce51c0613e402b93c1062e1d7c1b88c68833326c422b41738002091441d8ee7083a44949da82bd06be0bb4238878b058d027e0a980d900be001400580b10dde081404f960108e2002c60085ab070a1e2c33081c105d9027e0008245107610748f9912500b6562404f41538002002c06c805f000a02c460083750b4216c4a5c84110206580423880bb057a596c4d882c716ba2efc5dd834702330dc461d4103a9a6000206cc00100be0014005883909c2177c37c865918021dd46d08615036214fa034c0010df2196441c83750b6210445898f072f5e2bfc93d8a230a161dfa02fc001000a002c0588c01162a017c402806902ee03547bf85df0cb2071c15e962b01b2040c2788b9b17ce0da439380011802177c0e382bd05da1a3c3c0852b1e0e5ebc3e5942b00fa1f147a6410f82220da429382ed02e6401c1f089bd062a355a081c2bd100a205c5ac8b6116c61c9c08740d58156000202fc001000a2c54272800b0162300402f8a9d176230545b48103169a3dfc5cd836902322f5c372804702a62f9c0998bf5226e0354088920109561d6c0cc41538e4e19842938ced110a021208cc0011efe2e6c0818b4d162a300441c85df0cb22f9c0e382bd0e4e57345fa810f8222269c2958e2b021d040e000841b03f213c4282988b133e1f14b4e91cb12321f2a02fc001000a2c54272800b01622434600898d00be3dfc08181c52c3605543c581e50046046432381a702a6018cbbe911116c612b412f80470521054e5ac8153172906de9008156834f2ce459e8433168d038624e80e082b714b406e854f02b61572081c00100163dfc02f8005162a02c460085df038e0af4b1580bb01ca0364081878b068e4bd41b4836f06e233ac9008b9316b21c9c90394ed01ba276c57c815b9106021206ccb3d06d20362081cb9d16d660fc5fb40e581760af40ed8baa80bf00040028b15001602c47bf871d2da6071c0aa878b01760392002c05f000a0256b04880908e1001602f8471001602c402f8087012a00140058c01027e58044d88bc316822ef425b8085034d001604a800b0162017c75880871802040c0ad81b7000a0af41004005ab7e00120dbc1b72c020da44d8966105d900160588c010cb25b346d080051b9a07bc1e44103810e3004a5c82bd05da58041b789b117862ef425b815f27965b5c8e7810302f5049ea76855a812b002c0f5805f012a049c09f800b01623ac4486898d03fe5802093c13f012a049c00580b100be3ac4043890d1802086c0e8961b058e26c45a08b5d177e2eec2d78153a402054a10dc00115de02c460086590de621d48ed813b0eea0b7c391817b058e26c45d28b4116ba2efc23294ed0cce1b749008d0d08620bb204ac00b00be06cc093813f012a0814104c9b10215081600081b30dea25349e2806d2b7e26a204ac00b0162017c0d981271d62300404a96630cce0806176960103830da479a40958002025432c80f90ce2530c33d8ad503824eeca3d41b3800203e457797d719ee0bfca1c4127801602c40438eb100be049c4868c01131a04fc0d981d1111607940ffc9b1025f04bc5c741e5971a2eac5d3866700ad07464a686710dce34bc03681c12f2207642c087691526169a0d9c001024e24344c686590de648d443e958d0efa1c8c120835103a205ec1ed8d2f1362116c5d2812f977e018c5a04127800230041d7835f03d626c427c8bbe80bf002c02f812727a9017e02f800b01623ac4600812f17622f9c3308f7f03662e6a097c00b0162021c02f812f1efe3ac4600815b027e03940e282bd2c560bb497a81db06d22cf45c98b592142069a0edcb8d17662ea40e5d84108d107160e3800a836f382c5c940e580163dfc0588c012da6071c15e815505da4bd40db836906e203920dbcb8d00ae2e9a097c00b000202341aa84191efe02c47588c0102b6333c10f82ab2e0604ba0d9c36905d9056e5d78b99268e2f92097c0011b320a12046c00106aa10640fc963118ca29fa02fc00b0162023460a8c0b17623ac4600805f1efe2e6c1b480b91f3e2fd205cc6e70171017e0058bb118023dfc5cd836905da199c5fa84f100bd02e6000891723b63dfc38e894d1a5e4714c37848706a661b43ff8d19272204bcaf08af2811b000405c93d5001602c475880871802245c38e8f7f011a06cc0ad93cb0a5606dc88886670a320bb41b48371167a2e745ac80fd0dba53b42d790a10e4648045748533038711940bd41b780023dfc38e8917129a1b9c0e091db0d5e316c23541b380023dfc38e891727aa04fc27280b11d622434600898d093a06dc0e097f70366055408c8ccf06d216bc00b87bf09f22cc43378b6304462bd20e0c6e7133e397c04f41b78002127448b86f322ea1f1451a942b30da34620d9cc01131a2cf45ce8b59172a53b42d786dd240212ea046c0011efe1c7448b8b8d16b63a1c12f88c10fc215844cf849d011a518205cc00b0172))))) (q (q (q (ReplayFast.packedGroup 6 0x3660318330817b00043ca97ae810b29dc4e64063800a41ec000800500e6018c05580ff004a26945dc8bfd20c22d545f78ba3010a304c378805101761c9c088868f0a5638ac53940bb800220cc3ca97af1e0e01f439f80ba810b0da40428473184102160398bef11c210fc0898727240e21dc4d380dd01ae146404287d68177000441987952f5e3c1c03e81f7004a01cc0528a0b27ca004c1a6830a817320cc9f292431e1e0a341a6835300fa004c30d8f02814b07c49e7408f800235745308d12804b20cc0124073800202f4020897480c7001405f83010d96002c05e962b00be26945568bb918422dc48308b5517de304c7df95350f0a11cc115822306e24c941db8c0680bf000405f80bd001610343658795011e3c1c8de403f800220cc1ba840d0546002c4a980c1075618cc8d59884805b00fc319402980021e541a489b8801700041ba82fb0fc90016016802900be075400580050152018c21440678002253c1ba803d00cd018e11686dd1802199c10a8f7f04a20444031405f805a0014054800b0852000410e8215101e30042e584f304ca017c2e5894d0dce037a02fc05f06d2094473f8490805300b4002800b042a02a4214821d0502300406a8f7f0146079c128802903a900b60029393135e00b2031c36900871afc73582ec805b00040058005005a01cc02180a51802263460b8bb5154a2fac9db8b510cc22e7c1b480b917f2018c402881716da01c43c082ec80c7044428680628173300433085cb05e63072052c00106ea103426484591ae24afc122907d065a267a021c9af0085028e0fc86ef2ffe54b4bc593ac8087000400580051efe03540fc841b00e600b46008c17176a2fac5cf8bdb014619841b482f50b96010c8e78bf91282034cad184a3020a3ada039c00500e64e4a03ccc01135e303c5f58bdb0146095a039c00b1efe26bc002802d001630046078c17176a2fac55e8b9e80db1c9c0bd402d800a00b49c9402986d200a2016c001000a002c03c8435135e3e0401680a508b22814129842f1a7623044ae402d800a26bc03c800b00e600b405c800102e201b475940a5800200ec6008bb5173e02e41b480a5048a106417a85630cce03ec5fc894d0dce5e8c9c840b9982e2ed45cf8b5116da0da412f976b236241d45fc4079801600147bf89af00f100ee00086f501f2106c0fc803b02d60ebc02a40799802303c60b8bb5173e0da41e581eb17f101b63a58c9e80cf39d414c402d8002154c07c86f7219a1acc0808e7524d60de2006c727067500160058c01121a02c400282150152099405c824f005a0534036822d017603640f3806705ba079c10a80b104ca00340ea8b1f1182234446780011802075433382150a2a253c1ba822d03ce205c05882650f161f849e0825304b2041402e83e30a122aac2c686510c7e183c2fa81fa80cf011c37288170f160a04113866103c2191c03382b9067201e4237885f04ce1f642e985a30a9e244206cc22d029a205c12780b104ca1e2c140890d1802263432c80f31072177c0ea962b20c2017c031835f06de0dc4128894f039a53b458687e10fb61afc12988c1020a0f8c26c946281770014036822d042a00b40a688170172093c00580b104ca1e2c0548281121a30040cb80bb03ce1b94177864703c20b74113800d03aa14540e681568177065c1168215029a205c12780b104ca1e2c140890d1802263432c80f303aa199c36e8063002e09441af836f06e2253c0e694ed024e2c341138d6b0d7e1bcc129810507c6136cac6406d800a00b40a6800b017208540588265015201b405d833d0002079c40b828118021684a5c822703aa046402f40bb849e02a403483ef04a101b60028215005a053405c800b01520b740cb8817016209941408c01036652e4113844503aa017c1b78371024d00b600280b9042a002c05882650f1602a460080bb005a20ec445825106d2036402f806d129a56fc09c40d9980203cc036c4f903a900b6116824f016209941408c01032e202401680f30a62079c1b4849f068e401c337864700d900b60cb8809045a02c4132878b050224344c681d5005a018c12840bb8002001410a800b016209943c58c01083a02ec122883b1dce222c8929165076632041138251099e0b3205dc0b9000a085400580b104ca1e2c0548c01032e222c1288369009e0f2c0ea8205059a089a027c001083a196441f86f91506013c2e38517272a21f49fc40b9800a085400580b104ca1e2c0548c011efe09441b480d9029a02e405d81e7234a017c09981d4817702c41328c010bbe017a05cc14d102e3dfc1288369017608b405882650f160a044868c01131a018c0ea80b900bd036600082151efe09441b480bb045a02c4132878b0502300458a8d5b224e079cb818347200e19bc32380e100d902ee00080b104ca300438e805e80db0da46aa83bd021a2b3202fc541044d0016036800500be027a03fc0bb102e01fa05dc9b116b900160058c0100be02ec07980050bbe0af4b1585930f5202c444580d9153a2ec460a8b4d17362f9c5fa8727021d036660082c713621e2c5d28b8f177e0da427c40bb80da017c06c809f88e226c44f1406d80be002c058890d1802263404f806d0176586c011888b2b9604745d9878b03c903962b58ce5036d02ee00580b100be027c0368005121a30044c685df2c56) (ReplayFast.packedGroup 6 0x14012806f04a20074416812902a20d24487802902aa417c0a94029800200940f38151029a20ac41680bd0f2a01d402680f114ee417c661822d0052087c02385610b460a54320833304d224b200ec02503ce01d41b4890d04160a040cb882125ce3fc4129810502b600740a6805501c608b40848165044e12bc330849505da49845808a3c82cb254468a401d8002079c0cb882112a220d420c8dc722ce538410f826500a600740fe415b8002065c01281e712a21ad433c83430d9e147c3778561044e08b402984af104a053420c94e080eb000436f86e5044e1c74116406f800200940f38375023e10340298207029a20ac037882d0692120a037c025023e014c103814d02b2524c116822703ce065c25788250ac201bc207849501ba01d2037c00112a201bc42b873b14ee1dbca15835307a1009614480248273000441684df02a204e4c40905f047e085c45b88a91d1905560009157105a19c41a485b710ce17cc7f68d6480eb12bc0f38197121a0a04116805301ae081c0a69261147628f4596807515ca0bac80f412f820a07745058632800f0014003833119c64e4a06fc45502f502b6a4980a30141001e003800520f60e62042cc01073100be5b8882b17bd001e0008005000e00bc094882d0f2a04bc82f8139134a2ab45dc8bdf18422fbc36f80850e4e198434780ad02ae14b4093817b08aa118c0598ae50aba2e8c49b8793165e50b43b385d116610216000882d20be054402a80bd14ee055406f8085116e12240fb8113279d021641687950f961fc4042415790ee25dc868413982a220b43ca894b09be37bc09c41538002054441687952b12054a06fc151105a1e5448780df010a0d740c088b682ab01bc087415390ce26e2016c00112a620b43ca87cb285637842a5892311d600b49f24085905a1e543e580bd149a07c4042969d00f90546000882d0f2a063403882451622297445b412f80020014003882d017a1e54017870922ae50ac03e80fb0e560de44d2812f1296137c09cc27d012e1ffc988412f800201348ab942b105a02f403e80fb06f20404395870917722f7c5b88ba30e3a4e1c56a81f706d22d543588bfd03725db42a686671dea05e41298561143d01360009157285620b405e807d01f60de40264129905a02f447087e9206243048328aa302a2630c3fe40078252001c9c9412b93622f0c5de940f171d001e0028ce3000d04a6003907b0009049e39681c2800f001c1cc411d800210341ba895107be347c36784c72075046600089531a41001e0038330801b0004339961b0e725a22003c00d005e001c4d28c1317be03244108fa28227000420d84f703f20d341a98a0b0a02004c0ec81610e0e03d4a0f410f8002455438340ed81923e8a06fc951121e3d0432b86110ef607c4921406f800219e41ba840d22aa1dec0f893e500de0f74c4585dd24e101be4a894710701001e000800d005e001400380df134a2ee46098c2116e21c74a9a821f00de2ff433398511746254c20697e12aa656dc025874b1a661a641cf406f800225443388ccb0dce32b40b6401d8002010420c8164800f0004006802f000a19cc00e806f01be0f5c4d28bdf17fa001c7d1871d0e7214ac5aa86b1008e034c423814303ba04140888a0b174635b4c4940df8002001441a8355008224b4ba2831280df000438e961a803b0004339800512a21c740ac87390dce442c8ed8e2306850036006801d0009003600680b106610036002800d003b09dc1cc400d803a00bc058800d01c20004037889928563b9400680050162238400e802f01be03ec108872b134a1d3c5dc8bdf16e22ff45d18b550cce3bd41b4976d0ac2094ca52891d0ff901be00680b1003a00bc03780e1814203464d2808997de03243f58bfc80df000400680050162139400e802f01be02244d2871d17722f7c5b88bfd17462d54b0d866706d23df40889201008e1d6c94f831500dd022600280df001a000420683751f8e238438e9155009657548a095ab05ae01f404885e310e1003604480b1003a00bc4d28bef17be032400640c589d6347a044c00101123b9444d80fb15a9022600288e10112000433889510f3a332c7d4886f236e0c9434d40898ce20c8200ecc01073200040eb8c01005e0014062801d0112038477280ed0df626940fb873f0efe2f7c5b880c901a22d52076d3a10001038600080c5005e001400e80a101122384600879d10da21bc51385e51d4e3594a1583b101a626940648d8e811300144d2843c803b0004470867301be022444c8ee5113650ac07d874501da1ac49c481f7307a007416b82351e110226000879d011221bc5138ea71aca570c07d82cb0121037e00088e100825d72062c001121a300401780050faa1ad44a8867901be03141eb89a50256304c5f78bdf16e203245aa80ff008e16f43209733130248ec311859914760774516877b0ae61c8c331868e81a319042de40c5800219e44a888e10f3a20d491489c1204a111ca2e8d65025224bc06280d081bf000433c895111c21e740708f99236e1a6c22385ed106a0c9465b402f805e037c9c940e19f52000206fc00520f600bc1cc40d980020dd44a9948325bd018e0008681046e43c2025c95318d500be00080051066196403180d9016223a4321802f049a1c64089892b0dfe012c4cf82fd10fa13740e98dcd279d)) (q (ReplayFast.packedGroup 6 0xd5441a811b0e3a29fca1586572be61c1a044c3f9172100a60058003005201dec7289a500df05341fb82508053000400a800307ca20d40a88355005200940298e41056624ac49688e127ca0a342218fb080bf09441fc822c8053000c1f2802880170cc40008375002a000c1f29155007203040058795105a02f402f807700fa41b4383400b8182005400183e50072045c04c820b017e2fbc005806f13b2022204cc01500060f9401c81170132030400a89a50002089c00584af00060f9401c81d50142455473187230e0d0296be880a48183000400a800307ca00e408b871d017e02664d2810e807300041ba803902b2044c08a809911d6161c3fc8e4b2b12030408e411780020dd441a8273290e0d545128ab131364f4414f411580020dd42414113906a23fc1aa82f6821f0534205822c802b00541984109849e0fcc12840f196d2101c5e240e1a7c21b540af80c9880e2d82062c00106ea16c40814063849e101c0a640158002000c1f28015042a018c116840b07f205341288b15032e202406281e70dca000458a82150416079c064822706aa0fc48aa819701c209944db82530556087c23340e191ce24a443b8ede819305640ea8f7b00020dd4035874b06fe05641aa83f1019247c41b98012819304c492f935d2c9a2f041ae40c58002005410a800300c608b4205814d162a065c3c1880907f209441aa820b01520a041f283f112ea357443b88c111ce099406282270dc603240ea849b09621e0c078876519260382078c7830d7615bc2b680e185da1ec40c9837106de123a064c00106ea1bb44aa826b0e42059c68140c582de0002031c001002a02a400183e500c609441fb814d162a1c74014849b029d018e00a821501aa079c105811f00de34140ea40158006018c064800300c6005406240c7800245543799235270e1d2c243988b2aa61cac6b6823b0d4e36fc0484015800245541ba80c700c6005400183e50e3a07e4b6980e1043201dc45b8eb3134a306c5fe8bdf17de1dec30c87d101660ea4c3a8eb6818f018c00180c7019103be000871d06a629dcbb88112818f018c00180c500df00048aa81f90ef61cec53b942b06a613da031c00100de018c58a8015134a306c5dc8ba317fa304c1b483ca80e32d341fc8b9a80df01bc001806300e101be000801500060f94055871d14fe50ac39d86570e0d018e0008b1506aa005400183e5033e0fc4031806f134a306c5568bb917fa304c5aa87830cce202436e80c717de3b7c5ef8d5d12ea23044738c21051a4acc0848594818f000460d8b15182645541ba83e51d463f1c3798bdf2646000460d8b55162a304c3338355118224a47728c21119e23442b586dd0f060bb43df836f00ba1afa037c001162a0d540cf811b0e3a269460d8c1317be3b7c5f7406380022c541aa819f134a306c6098783101203c45f780631be62f7a031c00100060f940638b1506aa067c4d28c1b182603c403180ef107e25d4037873b0bd216546b696bb064d01be0008015134a0d5400183e507e235744738c2111822c540cf8c1b17fa304c0788bef20c2031c0318b550dba20243c18bb9155a01bc084c5f9264a0bb40ca853506e20dbc15c8aed035d03c6000800307ca031c1aa83f106ea1ce4035800100060f941bf88092796333c295821f0d620aac16d826f14b60d72074c783199e10ec3f0406f81de01ba063c00106aa07e453f85f10e7650aa00ac003002a031c064c9a531c9031e00a8003023e03164d280bf96e2102c5aa401580060f9400a802900e102ee5c983f9168901c64d28f1c809b19e40924029800253a453f401580022c541aa800307ca0dd40ac811f12aa067c1f880150e4200a402689a51836304c0648b2680df00040d48594809b00040b3944a807f2cfc1fc8b8c805b20e4794402980022554be28632800f193c4728926800b000420c809280070014001800720f610a200ec001106201c2003c00319c60012001c001000e02a4140800507320cc4105801d03aa00a40f386d9000604a4132802d04a20cd41b4803f01d21d7438e822709f21e4c3c8857d04c6078cc208f5b1b1900fe1b481e702a2015441680bd03aa1b64140804d14ee126cb43822d0932149c0898ff10682115408b8960805b000400280290732001c054833104160074001882d0f2a254c1ba9155081a06f41518077116e3484761802d0a36031c39540038002000c0ea81e70db20a040cb803f04a20da4b438ff1045a045438e8227093612bc1768e630d262cb40d0979e807f00040ea81e70db2065c410895306ea103401f814d00aa01bc14d86670eba159c922851921ae0414052822d008e0c3402e40a580021c740fc822702c2034c207406f800200fc0a6840d06ea254c0ea81e70db201bc38e8739045a012c0238af301a6211c097814280df0754113810f095e1c8c731403f80020dd441a8273290e0d545588a1a80530004003801d03aa082c1988399000a01cc222802909ce017c11680bb15a20942014c001000e00741cc8331000a082c054802904a202ac1b481368053065c039849b088a089c0ea8281017e002c180814d05ce08b4132847306e20dbc1e28e39180e00a41cd872915c100a60008723001608b405f895300e61114113883305021cd405280dd033a4f940a08f0f020a031401f401d8002001c19883990152) (ReplayFast.packedGroup 6 0x46ec0004171867e00020b7c3130001024e049800082db37e4000416b835a00020b4ce1d0001059e7ee800082cb403c00041618e5600020afc3790001056e476800082ab1f0c0004153858200020a8d7e10001053e2528000828f43a40004141b116000209cd8d7000104de6918000812302440004131a3b60002097c8a5000104ae8f080008253417c00040ff81fe0002093d627000101060208000824b063400041239b720002035c06b0001047ea818000823b1654000411ba48e000208ad6910001044e3ab800082135b7c0004103aa6e000207ece53000103ee749800081f30eac00040f5a16a0002079d27f000103c694a800081df4a0400040eba31a0002071d18b000103867e3800081bf3c9c00040d59aa60002068cdc1000103266938000818b344c00040c1881a000205dc0fb000102b607a800081570ec400040a987660002052c3ad0001028e1bb8000814311f4000408d88fe0002044c475000101e61d1800080ef0e9c0004071848e0002037c23f000101b61228000809f1064000401d800600ec0588d37180226340738ed700d2418400e8227088a0a040cb826504a208540ea88090395007601d898d00063b5c034906101ce02c469b8c01002a00749ea89b1058e11c45428bbf171e057c0e58bbc803b00ec0588087000601a40738015009e0072034c0011ab224fc1bb80f92d1250e49dd9537210652ec4cb8d3e80cb2024833406380020ddcb23405b800200a4340903480ab000420e8245224a040a01fc00124fe354a00fca77003d00ee00a8330803f00041bb80490052007a019c00106ee5b7c024802914ee007e340801f04f617946e440298002012416a936f0f4a49fc44c8c2c802b0004001831d07320004019820b0006005420d97ab06ee11d41d68daf01d6152c45480d51d8600a40fc8501272e1304401818880670e6400080150836000cbd5837708ea0eb46d780eb0a96034cadc88a903f2195c9cb8501019a13042ed88030c3e269439187ee8053000400a800308ea0ddcc2d80d508365eac1d68daf01d6152c4548ec300f60eac1508681129200a427a8956805300046d7868108360ddc23a83ad30b65eac03d83ab054203ac2a585e10a525bec2ce8c410b1d009e2ec8956802b000c00a80270732000420d84751802348c261900f1d4e0bc41d984fd01ea07b44b740278002000c23a802709860f4a013c399002b0004001841b08ea005418e80290416035402a802703f213dc9cb85010982200c0ea80a501dd00a60008003002a0c74adc841b08ea035402a802703f213dc9cb85010982200c06880ee804f000400195b908ea02840fc80e3272e048c40140158002000c20d847514fd000e00a80030851002ea4980f32c55000e0058003002a009c445941c804f0054214800100b6002c0018015006600ec1f28029186a00fc07093e11802018c064894f06ea26c45dd802701e2473c069943730ea4a2202dc033000600a400a8069186900fe0c88000807700040018015006630d42d0802880670054214800100523b9c00183e5048a449400a800b1802031441d8d1b0212320443b8a5d08aa01b400a9591000500a60148033000600540318015272500ce00180150052018c0058c01016200cc01d80c92c0226c41638a8517861e143938661024e05ec176846306e20dbc2168b7f285900ee0018029001600540d98c3480530054214800300520054084800b180202c4bad803b0256580201dc0010052000c00a8109010e03e42ac86f528721ab47cd872301bd00a60148015085100a6445800a803b11c44d88bc3177a3b7c5dd40158016005400196a3002a002c001803f002a000c08e803b000207e40018015003a047408980ab022a1b7c0058c010cc200a41f281c70272256c1fb8b951736473c0698eb7020a3b1a014c0150016000c014803f9efe01ba014c0150016000c7bf8029007726bc06040298006005400e800b1efe044c06a811507ae02c4019895b07ee2e64c198b9c803b000400580ab007500560008003023a005402f803f003a2c54014403f8006047400a805f0052002c0018015023a3f3402f803f017602c483d8d5b010e01c476f808916850056000803f023a002c00183e5023601dc03c8245224a016c00a821d0146023400081f9048a046c10a85151d3e099401e87d100ca5a740a34015801601e400a808d9ff6001200ac001007e002c60080770236047403c80a3057a02b422089af17d62e7c39383690002091417a80150af1016e00082450236201419195a918721f3402d8cc303d2186c3ac942b00fa60141a784cd1c2501e60008077023600fc08e800b18022c1c03c80a9032e089c12884af06d2028c0ea83cb042a09dc1c5847b0f6101e6000811b00ee00fc03c800a80ef0234005403f80020474001803f03be3b9c58a80fc807f002c83d811d000600fc03b80fd8052017a01fc11d0016000c058807700e2017c01f8fcd1012047c6ad891700a605a49c380fd0016300400183f906d20f2c5a3411f838e002a08ecf7f0017002c1cc40c981922ef208bc80f289d04565af83f71721044eac08b6081832e7c1fb8b6c813319c43739366803b1e5400e403f807e000a03bcef3000100a64d78d90802b07a483c400b86620054005807700050056014800b002a000c1f280991e3a269402f40998002))) (q (q (ReplayFast.packedGroup 6 0x1b9c9c8400d80ba26941cc83310036005400180a3001a00ac02880ed017201e626082128057000c0448015014620d40b7804f06aa0a340659669019a04744758f4e801b269402e8c2100060cc4044801516aa304c1cc801b014601cc39c8001008200345ef802b17fa2dc405f804717460444a9a821f28ca02aa02ec003066202241cc89a500360054051879d11c210f4c0d801f00d6092c02e80ff17de473c06980aa80bb606c02e817101763b92035cc451885018600a80032912167406096bb1d4e02a201dc003011200544a980c1317500063398003002a254401d81a9006e036466f81070f3e03cc000404b8006028c022879d002a254c0c882d504f2012c65f835b00f219f2015c67312a604640b3879f16390076001801d005500e6001801512a219e401c871b159645e404186cf0b0e07cc00982cf02c900e60608038807719c44a880a3006e07440d4879f031600ea020c003011201040b7405db03606bc5a481f302e202ec2d640458f3a254433881670321006e035801b008a018402e939280c3011400a806b0006006c0148d371362300476b82bd2c5604fc0ad805d800600540518089026e130cb5d81651d4e02aa022c01500d6000c00d80291a6e26c40228429084e0b1c5ae8bc3150a3b5c6ac810b04aa54d410f80ee808b01ac00d80291d62021c00184c302ca0ad40148d371c4a0654acd4029935e000c0589393082e10d45b68aa509860e745cf899f02922fe200dc39900ba006c022802900d6005403087270cc226945b88c13155a2d5461080172a6a080c1158c07016e473a02ec0b500370cc400d8045121a00a400a806b00a2000c0518089134a2dc46098c1b017e3084a9a821f02a202ac7d188690a56158402e80c50de65c6202ec01500061b9c0c1938f0d8d006e19886d1008a00a400a806b00a2000c4d28b550dba1b946bd8bfd17be05d4098813b03060224b8c86af0aee15ec04881f30032006a022c33100d600a40438045016a3ac400a805100c226945b88c1318362d5405f8c212a6a08ac11187b101da53b42958535019e41845fe8ceb00ba39b463f84d714d9033e37681852e321584434406180c22fba05ac9a5009b00540724045866219cc00180291d62021c0358015013a04d43d8852b134a2dc460d8b55009a1ce4c6886a90de60c3a014c399016a033c01489a5002a58ac0358bef16e2304c5568c1b16aa02fc5fe8727134e481c3c1853d0a6a037406b89a10f6629bc2508ce5008a2ba2014c331000600a434080890ba9033e067833081cb63b45f740cf8d6a02d40358015000617644d28bef16e2304c5568c1b16aa19843c186e3264a0bb485096d7239e14ec06e80b70fae058c4e940b5816a0cc2062c01516e22d545fe80e517bd00ae0518673005601240798127089a3a9c07d80f9079a06c205ac00300d6005404e89a516e22ab460d8b55174602945fe98d1053a2f7c4608659246a5b9c9c340a5827a060c05a80ce813b02242ce8ea702a101ae03580c5014a10a403580c5014a005400180e91a6e30040518d59001624f44a6809d027e26c40adc471058e2ef45c781cb177d03a603580c5014a036e0588428814b000c00a80a30112013c09b96bb01490316198806b002a000c044804f054a036cb15815b1d6226941cc80c502e641845568c1b16aa2ff4610835503ba12f45d18f1d0222015c2348bdf00b220fc0a282531865036e035804f002a056c04389a50732304c60d835501d2158407686ed01b5056e02780030112044c1cc8117818a0d5406681f71dca167a089c4bf05a60592035c0150006044c0358117180226c42148471177e2a145a080b11a6e1b74333941b058e2e3c08880430a4e0db44af977d024348045864117866201ae00180a30112013c0b6815301c2045c0d3812100d6300409b84c3031e059404b820e80d70484758800302a6087c03589a502b9048600180a30112013c0b68117034e03840898f930022255c6008137031e073c0ad40118006013c0a98089002a12f4a44925f00220a5c27f41138006044c0908ed7085104864a680a325c23004044804f02da071c0708137035a1e9ca29818e8227000c0518331009e054c070811280d7021c4d7812100d602c40be842880d704844d2833100d65f7a090c9a5010e048419880332fbd05f66008bf90cce005400180a30112013c08f80e11a6e071409d9478824316440014117823e05c2089c6e7029501ae043800302120d540b6815302e206340cf8956806719c4001810901460224027816d00d605c40d385490e2e07cc0b9401d8066000a00ac015003a10a2056c55501e501a608b817c80ab1d043a280fd00e201f201dc1130b9a19cc5e44037814619cc4a4401d802a000c01d80b11a6e007402a826504a2356407380691dae24f410a849b03aa02b43c5803680ab000c051801d00aa00ec0588d37002a35640738ed7127a0484056c6f90cb206e478388b701e602b40fa815f0efe06ac0754001868a00020e8c3ed0001073610680008197032c00041c5985e00020e1c93300010706937800083732c4c00041b78e8e00020d9c589000106c66468000835f2ae400041ad8f4600020d4cccb0001069e6188000834309b400041999d7600020c9c1d7000106467c38000831b0e840004189997600020c0ca59000105e6503800082e7) (ReplayFast.packedGroup 6 0x463cb80a301123cac0c89079291e046a004c003000a130c0b281370112000400a80b100125aec0af8103001b3bc44cf4009800a02c400184c302ca04dc6008001001206940e788b70032063c3ff832905b2024408140098112028c281939706a63cf410780ab01763ef2002c399002200140048001001a0cc4416801504a208b410580030146005c23081d5004a00da006c39906620054008822d0012094410a820b0002000c04480df029a0e3412f803d0226003423081d5055e079c42f8333202e167c5f188e6801b009c02d4009800a003c198400586620014000800d073200cc001400586620034000804b0006002406084bd000a455c0a0400d8662004410a8015045a00040018399037a177c099825103ce07544f0800c8023000400a8003014626941988399155a2d5404480df00a22dc401d8bef009a004460d8795007220b40188ba31842005c3938661239e1a3c0ab852701a614ac0bd80ab043e00d45ef82e519d900d60128a7318a22ff200bc0150006028c03c82248023269400a800100060cc406f80bf073200ec0268bef16e202245aa80a300221c9c33091cf01661a3c0698ba30a5602ac12f821f16162f7c41c82af2182005c6104011934a005400080030662037c05f8399007601345b88b55155a26c44d78011001e30845d1878b29da097c74396a5119e005c2ff8bdf008e2c2c149856521c60b8c5098a0f006a06fc7f7401797de2ab45fe9061002d00ee00180df16e200545aa81bd007600ce01880328077177c5ef81bd183604ccc6840398006022400a8953018203c40b080f5120e351201bc1292c8d001605180050112254c06084bd01e205840a8801f1a8a59d4037943d2c9a0b6427e844f039e063a019c00301460014044882d22ae02f403e80bb02be02ac08080330c6a1f247e54033811220b405e915700fa02ec0af80628063028c00287950fd220b444a88e1064a43040d9886d0ffa3c2c623882e805719c437381310131007e03d807101dd0076036883b036e37ec45b80bb01f9005e02c8468801f000c0448015216e0582006c6730376255c01b8181028e01543584001801a00040078017043a10a483d8215032e000c05180890986112c15a801d1186066a00ec015000604dcb5d84c30112028c1328f2b011605c200bc00f001a000c0218015001a08b400082270dc6000c00780b11a6e09441328c010cc20a04250846901ce0852007c00f0661004600f80a10021003e1cc800d003a0994019820b0002089c0cb800f0cc200ac0a684731c720f14018801704a100c60068001044e19844868015045a1b8c0cb828106d60db42308c0703aa1ca401287d715ca498c0f3402b801a0004113847b000602240cb808f02de079c43b8df2801f2434006847b04ca00541168001044e1b8c0cb82810006028c03c80310056094402f814d051e38e41e2800f0cfe00e40f384af03fa1c8c023923b04461a3c5828a3a801f005411682270dc60a040ea849b0a4e301c39a819d01ba003a00ec01d073100c600180890062018200ec0330f3a000c0898089001a082c00a822d00022384008801d002e01ac128827d08c207540978a8e806700041cc8017001a08541cc803304ca082c1dd8001032e005458d838d04a6013c1aa82ab043e07f4667887712e900ce001800d032e1e0c044820b0002089c00a822d05020044330801704a2017c176828f06d611840ea801d029a5bb412f8e871ad626442b083c1020a043436385690dda079a00ec1130112013c08b40178006022403084bd02e500460518049072e007a000c0010852004483d8016802300440018089001a065c00a80a3042a1e0c00b84c31a6e0e74128805f03aa199c019805704ca079c0458f2b00374e1c0c34017801a000429c820a80230214000c003002e039c1988001002e003400a822d00063da4020820b029a043c008825100e6079c03a801d008e000c04489510ce21b9c0c1865b00264e5c0ee96af0289004604e80028003064c00a800d045a005c008800103aa1b7433980030112010401d814d021e0944088873900e622c40f38047028a07740e44017801a00441328015045a000c10a801b002e093c20483311a6e094401980439dae0752019c00d032e005411682810cce1b74088804306d6257c1b6920100c9005e00d800d042a00441328015045a0a040018089006634dc26181c704a205cc0ea814d0cce1b740888017053a1afc1b5836d11a20482019c01b001a0854008820b00660e3400a8215041600cc02881590182031c04d403380060224051804f023e054c07081c50276052c0f38d050a3d006e6008331001a0044600820b0776000c10a8281015e075400d814d013a0a74128401b811219cc39c871b02da05cc0c585e703e5004600a800d045a000c05180b10416006c008804b008a0074128401181620cc4006801b0162082c0018015045a004404e8251014a007623081d4802302c40018109006600440b6815302e2255c0c6401b8006165c00e400d8006003400d805d2726130c7b0405d801a338c00d400d803600544d283310732304c5568b5500ba3084006808301fe2fbc393866100562dc4a9a822b0446068c8e740839842000c044801516aa028c039804117be2dc405f86e5008e54d410f815101562e8c06980bb028604445fe89510306)) (q (ReplayFast.packedGroup 5 0x160008003000a003c0058215101e205c40a821d029a079c6ac865902d5002e000800b00fe003c0008069016205dc0018005100a00540518089026e130c0b285df2d7602ac0af8103041e3bc41a68f0e8017001400180df0852001400180df001e300400080190e4e027c0078c010cc2001400180df002a0074005806d0146004465080aa8033000c002801d01be596a007c0050002000c0078215102e0534009c0df0661003e0078330800f0004402801500061e5c0a788951e0e00b480d87cd06ae03cc03e806f000e05fc0aa801301aa134421340118002201400180a1011a0082007c0050002000c06f89a531d6306a006c001100a000c05180d300ee1a5429588be801302ec0a388b7025500160008005012a0004b9093d51856356c00289a5025a0002002c001032e202410a4001801210a4001800501ce0002004c00120f60012000c01108520034008821d002a002410a8281000600140008089026e037c00796bb029a09440af955704ca1e5c01e80810052230414e81d48023003400280b1003200440ea4019802a00341168009044e1b8c00180051a6e09441328c010cc2085414081ca8023000c76b80048013003400180050002005405180091a6e00440ea92e10036051c0cc4011801a004400c84f30006001469b8251002a08b410a8281180200043338111053a4f040a680a703cd006e0008003014200aa00cc00d000600440048001003a007c050801b0032075200dc00100060024008801d003e03cc2aa800d042a001469b8251029a0054028822d1802199c36e811130721afc0f3856110725eb200cc02b0001004600a800d045a00241278409042a0a0400180050002028c3cb803d01624b8410e81d50022094425381e70aa607040b4801a80231e5c03380ad004d002600682150006001400084c301be00240b2814d05e200441328d3709e61e2c7438250801b0034214800d002a000c0028d370032300400080a30016008c0cc80d3239e596a011c015000a003400c800b000634dca0e8023000203cc4548d591dae24f40648f07041100a64a695890229006600c800d0852000c0028001003a007c07988a90e96356449e8178803f000c00080051a6e0054213801f1802028c0cc80fb017601bc01481c31966030a014cc010146112c22682d90186025c0c740278146134c4a78f2b0321006600680db0009003600180050002005404481370986059400c96bb02be040c00680010006037c01480048033000400180df000a130c0b2800905e204dc0448c0130da140c0d28019031e04040488103270e369403e4011898604dc0448797002206bcbb781cf2dd1) (q (ReplayFast.packedGroup 4 0x6ac0af80ea801700240008805000a02f43ca80070006037c0a6882b03ce3c1c03e8089002a014432c851d02aa40cc4e7806f09de05fc01f4009800e000c002808900020b9c0cb8821011e079a003c0070852001483d8399000f001400180e70662001c00580050002000c7b48018800f001400180071ed20032003c007002600143ca8f07000603cc00d8009001600540e6400d800220140098005017a1e54783807d000603cc00480150246002c02880170cb207dc28e939702aa26945f78727003a00340af401d800220140098005017a1e54783807d000603cc00d800b014605fc13e844d27a207ca00bc013000a002400b40078036004c0058005000600c4003401b802600140048003007234dc19840098006028c00280130002002c07b86cd22ae03cc402800902be040462a8019934a00ba009c00b000a0004001913901ce002c00089a51f7d002e009800b085241ec002401380160e62008c0f30a8e004422880ca8023000c0368005024a034430d80fd0146024c0008805047204e2007c00300da001409280d10c3603f400a80f700a60682005c0050002201400a80030146002c3ca80bd00da049400e8189190222a404680fd2d76003c32593ec801f000c009800b800a000c07383310002002c4d28cc48017000c0028089011d) (ReplayFast.packedGroup 2 0x3002a00044028005000e002410e845f1052209c3ca814d03ce038c03680d1001e186c00880fc8013001400180e70662002c0008805000a002405e8795000e000c06f814d1056079c783807d01ee005401c803103ee009404493cf036a))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h59 h60 h64 h111 h112 h122 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z798 1),Z3500,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1389,Z4134,Z1389,Z1389⟩,(R u6 Z1920 6)⟩,⟨⟨(R u7 Z286 7),Z2760,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z948,Z3911,Z948,Z948⟩,Z1514,(R u121 Z2109 121)⟩,⟨⟨Z472,Z2853,Z472,Z472⟩,⟨(R u70 Z1102 70),Z3983,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1636 u128 128),Z2281⟩,⟨⟨Z613,Z3204,Z613,Z613⟩,⟨(R u121 Z1258 121),Z4056,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1783,Z2488⟩⟩,⟨⟨⟨Z35,(R u60 Z2661 60),Z35,Z35⟩,⟨Z847,Z3610,Z847,Z847⟩,⟨(R Z1423 u124 124),Z4161,(R Z1423 u124 124),(R Z1423 u124 124)⟩,Z1958⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2786,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z989,Z3929,Z989,Z989⟩,Z1537,Z2154⟩,⟨⟨Z506,Z2904,Z506,Z506⟩,⟨(R u71 Z1144 71),Z4001,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1681 65),(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R u6 Z651 6),(R (R Z3262 u111 111) u128 128),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1303,Z4075,Z1303,Z1303⟩,(R Z1823 u164 164),(R u121 Z2529 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2694 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,Z3746,Z882,Z882⟩,Z1460,Z2011⟩,⟨⟨(R u65 Z396 65),Z2806,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1027 u5 5),Z3947,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1563,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R Z550 u140 140),(R u121 Z2938 121),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1186,Z4019,Z1186,Z1186⟩,Z1716,Z2360⟩,⟨⟨(R u7 Z695 7),Z3324,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4093,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1848,Z2577⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2730,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z913,Z3868,Z913,Z913⟩,Z1488,(R u57 Z2070 57)⟩,⟨⟨Z440,Z2833,Z440,Z440⟩,⟨(R u6 Z1063 6),Z3965,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1585,Z2238⟩,⟨⟨Z574,(R u57 Z3110 57),Z574,Z574⟩,⟨(R u57 Z1220 57),Z4037,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1746,Z2396⟩,⟨⟨Z751,Z3386,Z751,Z751⟩,⟨Z1373,Z4113,Z1373,Z1373⟩,Z1883,(R (R Z2618 u59 59) u179 179)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u60 Z2649 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z806 1),Z3519,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u60 Z1394 60),Z4139,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u6 Z1925 6)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2765,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z953,Z3915,Z953,Z953⟩,Z1519,Z2124⟩,⟨⟨Z477,Z2857,Z477,Z477⟩,⟨(R u7 Z1116 7),Z3987,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1640,(R Z2297 u173 173)⟩,⟨⟨Z622,(R (R Z3208 u125 125) u128 128),Z622,Z622⟩,⟨Z1269,Z4061,Z1269,Z1269⟩,Z1794,(R u57 Z2497 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u60 Z2665 60),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z856,Z3635,Z856,Z856⟩,(R Z1427 u124 124),(R u7 Z1971 7)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2791,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z998,Z3935,Z998,Z998⟩,Z1541,(R Z2164 u122 122)⟩,⟨⟨Z513,(R Z2909 u128 128),Z513,Z513⟩,⟨(R u71 Z1152 71),Z4005,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1687,Z2336⟩,⟨⟨(R u70 Z667 70),(R u64 Z3268 64),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1312,Z4079,Z1312,Z1312⟩,Z1827,Z2541⟩⟩,⟨⟨⟨Z162,(R Z2699 u124 124),Z162,Z162⟩,⟨Z892,Z3757,Z892,Z892⟩,Z1468,(R u112 Z2039 112)⟩,⟨⟨(R u65 Z405 65),Z2812,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1035,Z3951,Z1035,Z1035⟩,Z1567,(R Z2219 u111 111)⟩,⟨⟨Z554,(R (R (R u121 Z2945 121) u122 122) u125 125),Z554,Z554⟩,⟨Z1194,Z4023,Z1194,Z1194⟩,Z1724,Z2365⟩,⟨⟨(R u7 Z704 7),Z3351,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1353,Z4098,Z1353,Z1353⟩,Z1852,Z2586⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2739,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z925,Z3899,Z925,Z925⟩,Z1493,(R u57 Z2078 57)⟩,⟨⟨Z448,Z2837,Z448,Z448⟩,⟨(R u6 Z1074 6),Z3969,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1614,Z2251⟩,⟨⟨Z578,(R u57 Z3117 57),Z578,Z578⟩,⟨(R u57 Z1229 57),Z4042,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1752,(R Z2404 u48 48)⟩,⟨⟨Z768,Z3415,Z768,Z768⟩,⟨Z1377,Z4118,Z1377,Z1377⟩,Z1890,Z2625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z826 65),Z3546,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1404,Z4151,Z1404,Z1404⟩,(R u70 Z1941 70)⟩,⟨⟨(R u71 Z308 71),Z2776,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z975 u148 148),Z3919,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1525,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨Z484,Z2886,Z484,Z484⟩,⟨(R u7 Z1124 7),Z3991,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1650 1),(R Z2302 u173 173)⟩,⟨⟨(R Z632 u69 69),(R u64 Z3220 64),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4065,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1798,(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2677,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z866,Z3651,Z866,Z866⟩,Z1445,(R u7 Z1978 7)⟩,⟨⟨Z368,Z2796,Z368,Z368⟩,⟨Z1002,Z3939,Z1002,Z1002⟩,Z1549,(R Z2168 u122 122)⟩,⟨⟨Z522,(R u57 Z2924 57),Z522,Z522⟩,⟨Z1158,Z4011,Z1158,Z1158⟩,Z1698,Z2348⟩,⟨⟨(R u70 Z674 70),(R u64 (R u60 Z3277 60) 64),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1320 u122 122),Z4084,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1833,(R (R Z2562 u58 58) u178 178)⟩⟩,⟨⟨⟨Z188,Z2719,Z188,Z188⟩,⟨Z897,Z3817,Z897,Z897⟩,(R Z1479 u125 125),(R u112 Z2045 112)⟩,⟨⟨Z417,Z2819,Z417,Z417⟩,⟨Z1043,Z3955,Z1043,Z1043⟩,Z1572,Z2223⟩,⟨⟨Z561,(R u121 Z3039 121),Z561,Z561⟩,⟨Z1202,Z4028,Z1202,Z1202⟩,Z1731,(R u112 Z2369 112)⟩,⟨⟨(R u71 Z717 71),Z3373,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1359,Z4103,Z1359,Z1359⟩,Z1866,(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2750 u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z931,Z3903,Z931,Z931⟩,Z1502,(R u121 Z2093 121)⟩,⟨⟨Z454,Z2841,Z454,Z454⟩,⟨(R u70 Z1086 70),Z3975,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1619,Z2258⟩,⟨⟨Z596,(R u57 Z3124 57),Z596,Z596⟩,⟨(R u57 Z1235 57),Z4047,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1768,(R u112 Z2476 112)⟩,⟨⟨(R u112 Z775 112),Z3446,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1381,Z4123,Z1381,Z1381⟩,(R Z1901 u69 69),Z2629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2657,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z834 65),Z3551,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1412,Z4156,Z1412,Z1412⟩,(R u70 Z1949 70)⟩,⟨⟨(R u71 Z312 71),Z2782,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z981,Z3925,Z981,Z981⟩,Z1532,Z2147⟩,⟨⟨Z495,Z2892,Z495,Z495⟩,⟨(R u7 Z1130 7),Z3995,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1673 65),(R Z2324 u111 111)⟩,⟨⟨(R u6 Z644 6),(R (R (R Z3258 u111 111) u125 125) u128 128),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4070,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1804,(R u121 Z2522 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2685,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,Z3670,Z875,Z875⟩,(R Z1453 u157 157),(R u71 Z1997 71)⟩,⟨⟨(R u1 Z377 1),Z2802,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1013,Z3943,Z1013,Z1013⟩,Z1558,Z2185⟩,⟨⟨Z527,(R u57 Z2928 57),Z527,Z527⟩,⟨Z1174,Z4015,Z1174,Z1174⟩,Z1705,(R u112 Z2356 112)⟩,⟨⟨Z682,Z3319,Z682,Z682⟩,⟨Z1339,Z4089,Z1339,Z1339⟩,Z1839,(R (R Z2567 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2724 u181 181),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z902,Z3824,Z902,Z902⟩,Z1483,(R u112 Z2054 112)⟩,⟨⟨Z431,Z2824,Z431,Z431⟩,⟨(R Z1053 u69 69),Z3959,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1578,(R u60 Z2231 60)⟩,⟨⟨Z566,(R u64 (R u60 Z3069 60) 64),Z566,Z566⟩,⟨Z1212,Z4033,Z1212,Z1212⟩,Z1742,Z2380⟩,⟨⟨(R u71 Z729 71),Z3380,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1369,Z4108,Z1369,Z1369⟩,(R Z1876 u5 5),Z2613⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2754,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z939,Z3907,Z939,Z939⟩,Z1510,(R u121 Z2102 121)⟩,⟨⟨Z463,Z2846,Z463,Z463⟩,⟨(R u70 Z1095 70),Z3979,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1627,(R u112 Z2267 112)⟩,⟨⟨Z607,(R u64 Z3173 64),Z607,Z607⟩,⟨(R u121 Z1251 121),Z4051,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1775,(R (R u112 (R Z2484 u111 111) 112) u128 128)⟩,⟨⟨(R u112 Z784 112),Z3472,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨(R u60 Z1385 60),Z4128,(R u60 Z1385 60),(R u60 Z1385 60)⟩,Z1905,Z2641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2646,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z800 1),Z3501,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R u60 Z1390 60),Z4135,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R u6 Z1921 6)⟩,⟨⟨(R u7 Z287 7),Z2761,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z949,Z3912,Z949,Z949⟩,Z1516,Z2112⟩,⟨⟨Z473,Z2854,Z473,Z473⟩,⟨(R u70 Z1103 70),Z3984,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1637 u128 128),Z2283⟩,⟨⟨Z616,(R (R (R Z3205 u122 122) u125 125) u128 128),Z616,Z616⟩,⟨(R u121 Z1260 121),Z4057,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1784,(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u60 Z2662 60),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z849,Z3611,Z849,Z849⟩,⟨(R Z1424 u124 124),Z4163,(R Z1424 u124 124),(R Z1424 u124 124)⟩,(R u7 Z1965 7)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2787,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z990,Z3930,Z990,Z990⟩,Z1538,Z2156⟩,⟨⟨Z507,(R Z2906 u128 128),Z507,Z507⟩,⟨(R u71 Z1146 71),Z4002,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1682 65),Z2329⟩,⟨⟨(R u6 Z653 6),(R (R Z3263 u111 111) u125 125),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1306,Z4076,Z1306,Z1306⟩,(R Z1824 u164 164),(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2695 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,Z3749,Z884,Z884⟩,Z1462,(R Z2033 u48 48)⟩,⟨⟨(R u65 Z399 65),Z2807,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1031,Z3948,Z1031,Z1031⟩,Z1564,Z2200⟩,⟨⟨(R Z551 u140 140),(R u121 Z2942 121),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1187,Z4020,Z1187,Z1187⟩,Z1720,Z2361⟩,⟨⟨(R u7 Z697 7),Z3325,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4095,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,Z1849,Z2579⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2733,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z916,Z3896,Z916,Z916⟩,Z1490,(R u57 Z2072 57)⟩,⟨⟨Z442,Z2834,Z442,Z442⟩,⟨(R u6 Z1069 6),Z3966,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1586,(R u60 Z2239 60)⟩,⟨⟨Z575,(R u57 Z3111 57),Z575,Z575⟩,⟨(R u57 Z1223 57),Z4038,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1748,Z2398⟩,⟨⟨(R Z761 u48 48),Z3388,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1374,Z4114,Z1374,Z1374⟩,Z1884,(R (R Z2619 u59 59) u179 179)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2650,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z814 u145 145),Z3521,(R Z814 u145 145),(R Z814 u145 145)⟩,⟨(R u60 Z1395 60),Z4147,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u70 Z1935 70)⟩,⟨⟨(R u71 Z301 71),Z2766,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z954,Z3916,Z954,Z954⟩,Z1520,Z2126⟩,⟨⟨Z478,Z2858,Z478,Z478⟩,⟨(R u7 Z1118 7),Z3988,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1644 1),(R Z2299 u173 173)⟩,⟨⟨Z625,(R (R Z3209 u122 122) u125 125),Z625,Z625⟩,⟨Z1274,Z4062,Z1274,Z1274⟩,Z1795,(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u60 Z2667 60),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z858,Z3641,Z858,Z858⟩,Z1428,(R u7 Z1973 7)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2792,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z999,Z3936,Z999,Z999⟩,Z1545,Z2165⟩,⟨⟨Z516,(R Z2910 u128 128),Z516,Z516⟩,⟨(R u71 Z1153 71),Z4006,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1693,Z2337⟩,⟨⟨(R u70 Z668 70),(R u64 (R u60 Z3269 60) 64),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1317 u122 122),Z4080,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1828,Z2547⟩⟩,⟨⟨⟨Z163,Z2700,Z163,Z163⟩,⟨Z894,Z3810,Z894,Z894⟩,(R Z1476 u125 125),Z2040⟩,⟨⟨(R u65 Z408 65),Z2813,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1037,Z3952,Z1037,Z1037⟩,Z1569,Z2220⟩,⟨⟨Z556,(R u121 Z3036 121),Z556,Z556⟩,⟨Z1196,Z4025,Z1196,Z1196⟩,Z1725,(R u112 Z2366 112)⟩,⟨⟨(R u7 Z706 7),Z3352,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1354,Z4100,Z1354,Z1354⟩,Z1854,(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2742,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z926,Z3900,Z926,Z926⟩,Z1494,(R u57 Z2080 57)⟩,⟨⟨Z450,Z2838,Z450,Z450⟩,⟨(R u6 Z1076 6),Z3970,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1615,Z2253⟩,⟨⟨Z579,(R u57 Z3118 57),Z579,Z579⟩,⟨(R u57 Z1231 57),Z4043,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1754,(R Z2406 u48 48)⟩,⟨⟨(R u112 Z769 112),Z3417,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1378,Z4119,Z1378,Z1378⟩,Z1892,Z2626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2654,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z828 65),Z3547,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1406,Z4152,Z1406,Z1406⟩,(R u70 Z1944 70)⟩,⟨⟨(R u71 Z309 71),Z2777,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z976 u148 148),Z3920,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1526,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨Z486,Z2888,Z486,Z486⟩,⟨(R u7 Z1126 7),Z3992,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1658 1),Z2307⟩,⟨⟨Z633,(R u64 Z3221 64),Z633,Z633⟩,⟨(R (R Z1292 u58 58) u154 154),Z4066,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1799,(R u57 Z2506 57)⟩⟩,⟨⟨⟨Z88,Z2679,Z88,Z88⟩,⟨Z868,Z3661,Z868,Z868⟩,(R Z1450 u157 157),(R u71 Z1988 71)⟩,⟨⟨(R u1 Z370 1),Z2797,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1003,Z3940,Z1003,Z1003⟩,Z1550,(R Z2169 u122 122)⟩,⟨⟨Z524,(R u57 Z2925 57),Z524,Z524⟩,⟨Z1163,Z4012,Z1163,Z1163⟩,Z1699,(R Z2351 u48 48)⟩,⟨⟨(R u70 Z676 70),(R u64 (R u60 Z3282 60) 64),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1321 u122 122),Z4085,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1834,(R (R Z2563 u58 58) u178 178)⟩⟩,⟨⟨⟨Z189,(R Z2721 u181 181),Z189,Z189⟩,⟨Z898,Z3820,Z898,Z898⟩,(R Z1480 u125 125),(R u112 Z2048 112)⟩,⟨⟨Z421,Z2820,Z421,Z421⟩,⟨Z1045,Z3956,Z1045,Z1045⟩,Z1573,Z2225⟩,⟨⟨Z563,(R u121 Z3040 121),Z563,Z563⟩,⟨Z1204,Z4030,Z1204,Z1204⟩,Z1733,(R u112 Z2371 112)⟩,⟨⟨(R u71 Z720 71),Z3375,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1360,Z4104,Z1360,Z1360⟩,Z1869,(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z2751 u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z933,Z3904,Z933,Z933⟩,Z1505,(R u121 Z2096 121)⟩,⟨⟨Z457,Z2843,Z457,Z457⟩,⟨(R u70 Z1089 70),Z3976,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1621,(R u112 Z2260 112)⟩,⟨⟨Z599,Z3158,Z599,Z599⟩,⟨Z1237,Z4048,Z1237,Z1237⟩,Z1772,(R u112 Z2479 112)⟩,⟨⟨Z777,Z3469,Z777,Z777⟩,⟨(R u60 Z1382 60),Z4125,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R Z1902 u69 69),Z2630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u60 Z2658 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z835 65),Z3555,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1413,Z4157,Z1413,Z1413⟩,(R u70 Z1950 70)⟩,⟨⟨(R u71 Z313 71),Z2783,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z984,Z3926,Z984,Z984⟩,Z1533,Z2148⟩,⟨⟨Z501,Z2895,Z501,Z501⟩,⟨(R Z1132 u151 151),Z3996,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R u65 Z1675 65),(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u6 Z647 6),(R (R Z3259 u125 125) u128 128),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1296,Z4071,Z1296,Z1296⟩,Z1806,(R u121 Z2523 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2686,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z876,Z3689,Z876,Z876⟩,(R Z1454 u157 157),(R u71 Z2000 71)⟩,⟨⟨(R u1 Z379 1),Z2803,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1019,Z3944,Z1019,Z1019⟩,Z1559,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨Z529,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z529,Z529⟩,⟨Z1176,Z4016,Z1176,Z1176⟩,Z1707,(R u112 Z2357 112)⟩,⟨⟨Z686,Z3320,Z686,Z686⟩,⟨(R (R Z1344 u59 59) u155 155),Z4090,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z1842,Z2570⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2725 u181 181),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z903,Z3825,Z903,Z903⟩,Z1485,Z2060⟩,⟨⟨Z433,Z2829,Z433,Z433⟩,⟨(R Z1054 u69 69),Z3960,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1579,Z2232⟩,⟨⟨Z569,(R u64 (R u60 Z3070 60) 64),Z569,Z569⟩,⟨Z1213,Z4034,Z1213,Z1213⟩,Z1743,Z2393⟩,⟨⟨(R Z735 u111 111),Z3382,(R Z735 u111 111),(R Z735 u111 111)⟩,⟨Z1370,Z4109,Z1370,Z1370⟩,Z1879,(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2755,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z942,Z3908,Z942,Z942⟩,Z1511,(R u121 Z2104 121)⟩,⟨⟨Z466,Z2847,Z466,Z466⟩,⟨(R u70 Z1097 70),Z3980,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1630,(R Z2273 u124 124)⟩,⟨⟨Z609,(R u64 Z3174 64),Z609,Z609⟩,⟨(R u121 Z1252 121),Z4052,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1777,(R (R u112 (R Z2485 u111 111) 112) u128 128)⟩,⟨⟨Z786,Z3488,Z786,Z786⟩,⟨Z1386,Z4130,Z1386,Z1386⟩,(R u6 Z1912 6),Z2642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2647,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z802 1),Z3505,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u60 Z1391 60),Z4136,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u6 Z1923 6)⟩,⟨⟨(R u7 Z295 7),Z2762,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z950,Z3913,Z950,Z950⟩,Z1517,Z2117⟩,⟨⟨Z474,Z2855,Z474,Z474⟩,⟨Z1105,Z3985,Z1105,Z1105⟩,(R Z1638 u128 128),Z2285⟩,⟨⟨Z618,(R (R (R Z3206 u122 122) u125 125) u128 128),Z618,Z618⟩,⟨(R u121 Z1261 121),Z4058,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1786,(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2663,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z850,Z3613,Z850,Z850⟩,⟨(R Z1425 u124 124),Z4164,(R Z1425 u124 124),(R Z1425 u124 124)⟩,(R u7 Z1967 7)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2788,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z992,Z3931,Z992,Z992⟩,Z1539,Z2158⟩,⟨⟨Z510,(R Z2907 u128 128),Z510,Z510⟩,⟨(R u71 Z1148 71),Z4003,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1684 65),Z2334⟩,⟨⟨(R u70 Z661 70),(R u64 (R u60 Z3265 60) 64),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1307,Z4077,Z1307,Z1307⟩,(R Z1825 u164 164),(R u121 Z2532 121)⟩⟩,⟨⟨⟨Z141,(R Z2697 u124 124),Z141,Z141⟩,⟨Z886,Z3753,Z886,Z886⟩,Z1465,(R Z2035 u48 48)⟩,⟨⟨(R u65 Z402 65),Z2808,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1032,Z3949,Z1032,Z1032⟩,Z1565,(R Z2217 u111 111)⟩,⟨⟨(R Z552 u140 140),(R u121 Z2943 121),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1191,Z4021,Z1191,Z1191⟩,Z1721,Z2362⟩,⟨⟨(R u7 Z701 7),Z3327,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1349,Z4096,Z1349,Z1349⟩,Z1850,Z2580⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2736,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z919,Z3897,Z919,Z919⟩,Z1491,(R u57 Z2074 57)⟩,⟨⟨Z443,Z2835,Z443,Z443⟩,⟨(R u6 Z1071 6),Z3967,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1587,(R u60 Z2243 60)⟩,⟨⟨Z576,(R u57 Z3112 57),Z576,Z576⟩,⟨(R u57 Z1225 57),Z4039,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1749,Z2399⟩,⟨⟨(R Z763 u48 48),Z3390,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1375,Z4116,Z1375,Z1375⟩,Z1886,(R (R Z2620 u59 59) u179 179)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3524,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1402,Z4148,Z1402,Z1402⟩,(R u70 Z1938 70)⟩,⟨⟨(R u71 Z302 71),Z2770,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z972 u148 148),Z3917,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1522,Z2135⟩,⟨⟨Z480,Z2859,Z480,Z480⟩,⟨(R u7 Z1120 7),Z3989,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1647 1),(R Z2300 u173 173)⟩,⟨⟨(R Z627 u69 69),Z3211,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1275,Z4063,Z1275,Z1275⟩,Z1796,(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2674,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z860,Z3642,Z860,Z860⟩,Z1434,(R u7 Z1976 7)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2793,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1000,Z3937,Z1000,Z1000⟩,Z1546,(R Z2166 u122 122)⟩,⟨⟨Z519,(R Z2911 u128 128),Z519,Z519⟩,⟨(R u71 Z1155 71),Z4007,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1695,Z2339⟩,⟨⟨(R u70 Z670 70),(R u64 (R u60 Z3271 60) 64),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1318 u122 122),Z4081,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1831,Z2548⟩⟩,⟨⟨⟨Z164,Z2707,Z164,Z164⟩,⟨Z895,Z3813,Z895,Z895⟩,(R Z1477 u125 125),(R u112 Z2042 112)⟩,⟨⟨(R u65 Z409 65),Z2817,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1039,Z3953,Z1039,Z1039⟩,Z1570,(R Z2221 u111 111)⟩,⟨⟨Z559,(R u121 Z3037 121),Z559,Z559⟩,⟨Z1198,Z4026,Z1198,Z1198⟩,Z1727,(R u112 Z2367 112)⟩,⟨⟨(R Z709 u143 143),Z3353,(R Z709 u143 143),(R Z709 u143 143)⟩,⟨Z1355,Z4101,Z1355,Z1355⟩,Z1860,(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2747 u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z928,Z3901,Z928,Z928⟩,Z1499,(R u57 Z2081 57)⟩,⟨⟨Z451,Z2839,Z451,Z451⟩,⟨(R u6 Z1077 6),Z3971,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1616,(R u112 Z2254 112)⟩,⟨⟨Z580,(R u57 Z3122 57),Z580,Z580⟩,⟨(R u57 Z1232 57),Z4044,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1760,(R u112 Z2472 112)⟩,⟨⟨Z771,Z3427,Z771,Z771⟩,⟨(R u60 Z1379 60),Z4121,(R u60 Z1379 60),(R u60 Z1379 60)⟩,Z1895,Z2627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 Z2655 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z3548,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1407,Z4153,Z1407,Z1407⟩,(R u70 Z1946 70)⟩,⟨⟨(R u71 Z310 71),Z2780,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z977 u148 148),Z3921,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1528,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨Z490,Z2889,Z490,Z490⟩,⟨(R u7 Z1127 7),Z3993,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1661 u161 161),Z2311⟩,⟨⟨(R u6 Z638 6),(R (R Z3237 u59 59) u191 191),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1293 u58 58) u154 154),Z4067,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1800,(R u121 Z2516 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2680,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z872,Z3663,Z872,Z872⟩,(R Z1451 u157 157),(R u71 Z1991 71)⟩,⟨⟨(R u1 Z373 1),Z2800,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1004,Z3941,Z1004,Z1004⟩,Z1552,Z2170⟩,⟨⟨Z525,(R u57 Z2926 57),Z525,Z525⟩,⟨Z1164,Z4013,Z1164,Z1164⟩,Z1701,(R Z2353 u48 48)⟩,⟨⟨(R u70 Z677 70),Z3317,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1322,Z4086,Z1322,Z1322⟩,Z1836,(R (R Z2565 u58 58) u178 178)⟩⟩,⟨⟨⟨Z190,(R Z2722 u181 181),Z190,Z190⟩,⟨Z899,Z3821,Z899,Z899⟩,Z1481,Z2049⟩,⟨⟨Z424,Z2821,Z424,Z424⟩,⟨Z1048,Z3957,Z1048,Z1048⟩,Z1575,(R u60 Z2226 60)⟩,⟨⟨Z564,(R u121 Z3041 121),Z564,Z564⟩,⟨Z1207,Z4031,Z1207,Z1207⟩,Z1736,Z2372⟩,⟨⟨(R u71 Z723 71),Z3376,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1365,Z4106,Z1365,Z1365⟩,(R Z1874 u5 5),Z2594⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z2752 u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z935,Z3905,Z935,Z935⟩,Z1508,(R u121 Z2098 121)⟩,⟨⟨Z459,Z2844,Z459,Z459⟩,⟨(R u70 Z1091 70),Z3977,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1624,(R u112 Z2262 112)⟩,⟨⟨(R Z601 u5 5),(R u64 Z3160 64),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1246 121),Z4049,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1773,(R (R u112 (R Z2482 u111 111) 112) u128 128)⟩,⟨⟨(R u112 Z778 112),Z3470,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1383,Z4126,Z1383,Z1383⟩,(R Z1903 u69 69),Z2632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2659,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z840,Z3598,Z840,Z840⟩,⟨Z1415,Z4158,Z1415,Z1415⟩,(R u70 Z1951 70)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2784,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z986,Z3927,Z986,Z986⟩,Z1534,Z2150⟩,⟨⟨Z503,Z2897,Z503,Z503⟩,⟨(R u71 Z1139 71),Z3997,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1676 65),(R (R Z2326 u111 111) u125 125)⟩,⟨⟨(R u6 Z648 6),(R (R (R Z3260 u111 111) u125 125) u128 128),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1300,Z4072,Z1300,Z1300⟩,(R Z1820 u164 164),(R u121 Z2525 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z878,Z3690,Z878,Z878⟩,Z1456,(R u71 Z2003 71)⟩,⟨⟨(R u1 Z383 1),Z2804,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1022,Z3945,Z1022,Z1022⟩,Z1561,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨Z533,(R u121 Z2936 121),Z533,Z533⟩,⟨Z1181,Z4017,Z1181,Z1181⟩,Z1710,(R u112 Z2358 112)⟩,⟨⟨(R u7 Z691 7),Z3321,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4091,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1846,Z2571⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2726 u181 181),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z905,Z3854,Z905,Z905⟩,Z1486,Z2064⟩,⟨⟨Z434,Z2830,Z434,Z434⟩,⟨(R Z1056 u69 69),Z3961,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1581,(R u60 Z2233 60)⟩,⟨⟨Z570,(R u64 (R u60 Z3071 60) 64),Z570,Z570⟩,⟨Z1214,Z4035,Z1214,Z1214⟩,Z1744,Z2394⟩,⟨⟨Z739,Z3384,Z739,Z739⟩,⟨Z1371,Z4111,Z1371,Z1371⟩,Z1880,(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2758,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z945,Z3909,Z945,Z945⟩,Z1512,(R u121 Z2106 121)⟩,⟨⟨Z468,Z2849,Z468,Z468⟩,⟨(R u70 Z1099 70),Z3981,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1634,Z2276⟩,⟨⟨Z610,Z3178,Z610,Z610⟩,⟨(R u121 Z1255 121),Z4053,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1778,(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,⟨⟨Z792,Z3491,Z792,Z792⟩,⟨Z1387,Z4131,Z1387,Z1387⟩,(R u6 Z1915 6),Z2643⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2648,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z804 1),Z3517,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u60 Z1393 60),Z4138,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u6 Z1924 6)⟩,⟨⟨(R u7 Z296 7),Z2764,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z951,Z3914,Z951,Z951⟩,Z1518,Z2122⟩,⟨⟨Z475,Z2856,Z475,Z475⟩,⟨Z1110,Z3986,Z1110,Z1110⟩,(R Z1639 u128 128),Z2287⟩,⟨⟨Z619,(R (R (R Z3207 u122 122) u125 125) u128 128),Z619,Z619⟩,⟨Z1263,Z4059,Z1263,Z1263⟩,Z1789,(R u57 Z2496 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u60 Z2664 60),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z854,Z3632,Z854,Z854⟩,⟨(R Z1426 u124 124),Z4167,(R Z1426 u124 124),(R Z1426 u124 124)⟩,(R u7 Z1968 7)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2790,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z996,Z3932,Z996,Z996⟩,Z1540,Z2161⟩,⟨⟨Z512,Z2908,Z512,Z512⟩,⟨(R u71 Z1150 71),Z4004,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1685 65),Z2335⟩,⟨⟨(R u70 Z664 70),(R u64 Z3266 64),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1309,Z4078,Z1309,Z1309⟩,Z1826,Z2537⟩⟩,⟨⟨⟨Z161,(R Z2698 u124 124),Z161,Z161⟩,⟨Z889,Z3756,Z889,Z889⟩,Z1466,Z2038⟩,⟨⟨(R u65 Z403 65),Z2811,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1034,Z3950,Z1034,Z1034⟩,Z1566,(R Z2218 u111 111)⟩,⟨⟨(R Z553 u140 140),(R u121 Z2944 121),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1193,Z4022,Z1193,Z1193⟩,Z1722,Z2363⟩,⟨⟨(R u7 Z703 7),Z3328,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1350,Z4097,Z1350,Z1350⟩,Z1851,Z2583⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2738,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z921,Z3898,Z921,Z921⟩,Z1492,(R u57 Z2076 57)⟩,⟨⟨Z446,Z2836,Z446,Z446⟩,⟨(R u6 Z1073 6),Z3968,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1608 u160 160),(R u112 Z2250 112)⟩,⟨⟨Z577,(R u57 Z3116 57),Z577,Z577⟩,⟨(R u57 Z1226 57),Z4041,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1751,Z2401⟩,⟨⟨Z766,Z3412,Z766,Z766⟩,⟨Z1376,Z4117,Z1376,Z1376⟩,Z1889,Z2621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z2652 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3545,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1403,Z4149,Z1403,Z1403⟩,(R u70 Z1940 70)⟩,⟨⟨(R u71 Z303 71),Z2771,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z973 u148 148),Z3918,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1523,(R (R Z2138 u58 58) u170 170)⟩,⟨⟨Z481,(R Z2882 u184 184),Z481,Z481⟩,⟨(R u7 Z1122 7),Z3990,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1649 1),(R Z2301 u173 173)⟩,⟨⟨(R Z628 u69 69),(R u64 Z3219 64),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1277,Z4064,Z1277,Z1277⟩,Z1797,(R u57 Z2503 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2676,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z863,Z3645,Z863,Z863⟩,Z1439,(R u7 Z1977 7)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2794,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1001,Z3938,Z1001,Z1001⟩,Z1547,(R Z2167 u122 122)⟩,⟨⟨Z521,(R u57 Z2923 57),Z521,Z521⟩,⟨(R u71 Z1156 71),Z4008,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1696,Z2346⟩,⟨⟨(R u70 Z673 70),(R u64 (R u60 Z3275 60) 64),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1319 u122 122),Z4083,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1832,Z2560⟩⟩,⟨⟨⟨Z187,Z2710,Z187,Z187⟩,⟨Z896,Z3816,Z896,Z896⟩,(R Z1478 u125 125),Z2043⟩,⟨⟨(R u65 Z411 65),Z2818,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1041,Z3954,Z1041,Z1041⟩,Z1571,(R Z2222 u111 111)⟩,⟨⟨Z560,(R u121 Z3038 121),Z560,Z560⟩,⟨Z1200,Z4027,Z1200,Z1200⟩,Z1730,(R u112 Z2368 112)⟩,⟨⟨(R u71 Z714 71),Z3372,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1356,Z4102,Z1356,Z1356⟩,Z1863,(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2748 u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z929,Z3902,Z929,Z929⟩,Z1500,(R u57 Z2083 57)⟩,⟨⟨Z453,Z2840,Z453,Z453⟩,⟨(R Z1079 u150 150),Z3972,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1618,(R u112 Z2256 112)⟩,⟨⟨Z590,(R u57 Z3123 57),Z590,Z590⟩,⟨(R u57 Z1234 57),Z4046,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1763,(R u112 Z2474 112)⟩,⟨⟨(R u112 Z772 112),Z3445,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1380,Z4122,Z1380,Z1380⟩,(R Z1900 u69 69),Z2628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u60 Z2656 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z832 65),Z3550,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1409,Z4154,Z1409,Z1409⟩,(R u70 Z1947 70)⟩,⟨⟨(R u71 Z311 71),Z2781,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z978,Z3922,Z978,Z978⟩,Z1531,Z2145⟩,⟨⟨Z493,Z2891,Z493,Z493⟩,⟨(R u7 Z1129 7),Z3994,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1670 65),(R (R Z2323 u111 111) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3255,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4068,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1803,(R u121 Z2519 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2683,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z3665,Z873,Z873⟩,(R Z1452 u157 157),(R u71 Z1994 71)⟩,⟨⟨(R u1 Z376 1),Z2801,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1008,Z3942,Z1008,Z1008⟩,Z1553,Z2183⟩,⟨⟨Z526,(R u57 Z2927 57),Z526,Z526⟩,⟨Z1168,Z4014,Z1168,Z1168⟩,Z1704,(R Z2355 u48 48)⟩,⟨⟨(R u70 Z679 70),Z3318,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1336,Z4088,Z1336,Z1336⟩,Z1837,(R (R Z2566 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2723 u181 181),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z900,Z3823,Z900,Z900⟩,Z1482,(R u112 Z2051 112)⟩,⟨⟨Z425,Z2823,Z425,Z425⟩,⟨(R Z1051 u69 69),Z3958,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1576,Z2227⟩,⟨⟨Z565,(R Z3050 u124 124),Z565,Z565⟩,⟨Z1210,Z4032,Z1210,Z1210⟩,Z1741,Z2374⟩,⟨⟨(R u71 Z726 71),Z3378,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1366,Z4107,Z1366,Z1366⟩,(R Z1875 u5 5),Z2610⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2753,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z937,Z3906,Z937,Z937⟩,Z1509,(R u121 Z2100 121)⟩,⟨⟨Z460,Z2845,Z460,Z460⟩,⟨(R u70 Z1093 70),Z3978,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1625,Z2264⟩,⟨⟨(R Z602 u5 5),(R u64 Z3172 64),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1249 121),Z4050,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1774,(R u112 (R Z2483 u111 111) 112)⟩,⟨⟨(R u112 Z781 112),Z3471,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨(R u60 Z1384 60),Z4127,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R Z1904 u69 69),Z2639⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2660,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z845,Z3602,Z845,Z845⟩,⟨Z1418,Z4160,Z1418,Z1418⟩,Z1952⟩,⟨⟨Z315,Z2785,Z315,Z315⟩,⟨Z988,Z3928,Z988,Z988⟩,Z1535,Z2152⟩,⟨⟨Z504,Z2901,Z504,Z504⟩,⟨(R u71 Z1142 71),Z3998,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1679 65),(R Z2327 u125 125)⟩,⟨⟨(R u6 Z650 6),(R (R (R Z3261 u111 111) u125 125) u128 128),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1301,Z4073,Z1301,Z1301⟩,(R Z1822 u164 164),(R u121 Z2528 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2692,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z880,Z3696,Z880,Z880⟩,Z1457,(R Z2005 u111 111)⟩,⟨⟨(R Z391 u137 137),Z2805,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1025 u5 5),Z3946,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1562,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨Z537,(R u121 Z2937 121),Z537,Z537⟩,⟨Z1184,Z4018,Z1184,Z1184⟩,Z1715,(R u112 Z2359 112)⟩,⟨⟨(R u7 Z694 7),Z3323,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4092,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1847,Z2573⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2729,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z907,Z3866,Z907,Z907⟩,Z1487,(R u57 Z2067 57)⟩,⟨⟨Z437,Z2831,Z437,Z437⟩,⟨Z1057,Z3962,Z1057,Z1057⟩,Z1584,(R u60 Z2237 60)⟩,⟨⟨Z572,(R u57 Z3106 57),Z572,Z572⟩,⟨Z1216,Z4036,Z1216,Z1216⟩,Z1745,Z2395⟩,⟨⟨Z745,Z3385,Z745,Z745⟩,⟨Z1372,Z4112,Z1372,Z1372⟩,Z1881,(R Z2617 u179 179)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2759,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z947,Z3910,Z947,Z947⟩,Z1513,(R u121 Z2107 121)⟩,⟨⟨Z469,Z2850,Z469,Z469⟩,⟨(R u70 Z1100 70),Z3982,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1635 u128 128),Z2279⟩,⟨⟨Z612,(R (R Z3183 u58 58) u190 190),Z612,Z612⟩,⟨(R u121 Z1257 121),Z4054,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1780,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u1 Z795 1),Z3495,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u60 Z1388 60),Z4133,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u6 Z1918 6),Z2644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
