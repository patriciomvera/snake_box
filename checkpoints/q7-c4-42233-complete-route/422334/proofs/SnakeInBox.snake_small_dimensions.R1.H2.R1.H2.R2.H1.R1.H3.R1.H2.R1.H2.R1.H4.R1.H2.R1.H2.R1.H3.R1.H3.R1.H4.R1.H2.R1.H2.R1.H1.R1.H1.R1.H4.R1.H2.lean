import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (lf 12819226795) (lf 7315529805) (lf 7584211023)) (node (node (lf 10256777031044749778962) (lf 1474612) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 31339772813353) (lf 12544308438262509879364) (lf 2072811)) (node (node (lf 10805829787) (lf 126458467762266) (lf 10805829787) (lf 10805829787)) (lf 9298023808194401697948) (lf 105180088500219139439820828) (lf 3227927)) (node (lf 1035923583082487970) (lf 1613893) (lf 108203214782563847118798918) (lf 3211591))) (node (node (node (lf 1417373) (lf 3441021) (lf 1417373) (lf 1417373)) (lf 106114751766697) (lf 6376005711) (lf 1080995317913796782)) (node (node (lf 18143619751945) (lf 138550679928886) (lf 18143619751945) (lf 18143619751945)) (lf 12953526455) (lf 12618104422856248672278) (lf 210014640652382)) (node (node (lf 53330676293657) (lf 131957099724906) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405495) (lf 6510338135) (lf 3211559)) (node (lf 128104447402149) (lf 56630151028807) (lf 57731273269289) (lf 3342673))) (node (node (node (lf 1812127763) (lf 109961363914776) (lf 1812127763) (lf 1812127763)) (lf 93089501971846011145191444) (lf 16040845519) (lf 132506789224625)) (node (node (lf 120407194820755) (lf 123158187999296) (lf 120407194820755) (lf 120407194820755)) (lf 34638576115739) (lf 1745097) (lf 3162371)) (node (lf 11476967587) (lf 11806208975238511067168) (lf 122610245099679) (lf 3375413)) (node (lf 837765199746654370) (lf 40136939708425) (lf 59930565173323) (lf 3490139))) (node (node (node (lf 10182981046451145187346) (lf 117659019165736) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 31339772698647) (lf 132506252353741) (lf 679987)) (node (node (lf 12684861595) (lf 119860995244116) (lf 12684861595) (lf 12684861595)) (lf 68723839311917) (lf 53332555817045) (lf 3244301)) (node (lf 56627600613411) (lf 9445602264933595545776) (lf 15101321377) (lf 3506491)) (node (lf 15906218149) (lf 58829040083011) (lf 68727060930605) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 100344827939109294114947140) (lf 7449960527)) (node (node (lf 118209782161559) (lf 138550545711156) (lf 118209782161559) (lf 118209782161559)) (lf 31339772715033) (lf 102762974726246480931749908) (lf 1925307)) (node (node (lf 10671579287) (lf 1835104) (lf 10671579287) (lf 10671579287)) (lf 35738356244535) (lf 121510733455565) (lf 3424537)) (node (lf 31339370061861) (lf 1459208065542299714) (lf 108203214782563847118569510) (lf 3424585))) (node (node (node (lf 385055) (lf 3359103) (lf 385055) (lf 385055)) (lf 864788446912544936) (lf 6375989319) (lf 62129856946257)) (node (node (lf 10330428900450345582600) (lf 117660227125306) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12953526453) (lf 14967038151) (lf 1720439936224313406)) (node (lf 123705863954589) (lf 105015911309471) (lf 52232909938767) (lf 3408169)) (node (lf 128104984289445) (lf 12027736550504854511682) (lf 132506789404873) (lf 3473749))) (node (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (lf 93091568025196665124454420) (lf 62127843434569) (lf 9445818464107209818288)) (node (node (lf 2214830107) (lf 131954281152576) (lf 2214830107) (lf 2214830107)) (lf 855787295844155546) (lf 1646745) (lf 3227907)) (node (lf 29139809902627) (lf 106115691421857) (lf 1004422578034032798) (lf 3506485)) (node (lf 7315234859) (lf 12101532530700077023240) (lf 61030076801067) (lf 3342687))) (node (node (node (lf 117110136348821) (lf 126455112319016) (lf 117110136348821) (lf 117110136348821)) (lf 93696104730989123407855638) (lf 1080987069898653896) (lf 7852433461)) (node (node (lf 14832345237) (lf 128657088397396) (lf 14832345237) (lf 14832345237)) (lf 95507501207548606221221916) (lf 51133398294605) (lf 3162383)) (node (lf 56628540137507) (lf 9445602263833815416992) (lf 15101206689) (lf 3350935)) (node (lf 7449485359) (lf 12175328513094859710530) (lf 139104396091597) (lf 3309929)))) (node (node (node (node (lf 145140366901257) (lf 3539315) (lf 145140366901257) (lf 145140366901257)) (lf 35737416605737) (lf 14027432133) (lf 110620845065368920025317422)) (node (node (lf 118209782210711) (lf 116560447045686) (lf 118209782210711) (lf 118209782210711)) (lf 35737953443865) (lf 14295802005) (lf 68727329366077)) (node (node (lf 14966841503) (lf 138553498501216) (lf 14966841503) (lf 14966841503)) (lf 4362592303) (lf 9298167940976811344076) (lf 3195163)) (node (lf 57728186064937) (lf 112163609419970) (lf 130857454854342) (lf 3195211))) (node (node (node (lf 1695903) (lf 3473791) (lf 1695903) (lf 1695903)) (lf 3959857203) (lf 14027448523) (lf 13577312605488510992432)) (node (node (lf 6789122479188201341064) (lf 126456320278586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953526425) (lf 122060220711062) (lf 17249050817)) (node (lf 1335331) (lf 860289795624386718) (lf 6376087583) (lf 3162411)) (node (lf 8560118009301034123400) (lf 127007486173379) (lf 16175145161) (lf 3408215))) (node (node (node (lf 29138736029715) (lf 131951596797976) (lf 29138736029715) (lf 29138736029715)) (lf 101716973625493) (lf 62128917192781) (lf 958563)) (node (node (lf 2214830101) (lf 119860189937736) (lf 2214830101) (lf 2214830101)) (lf 35738222026781) (lf 51133398278171) (lf 3449251)) (node (lf 99517413499043) (lf 141300197744817) (lf 53332555735073) (lf 3424567)) (node (lf 90673421238059478307651620) (lf 14027399367) (lf 1071986469458493610) (lf 3473761))) (node (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 5704933395) (lf 7986798679)) (node (node (lf 4228128799) (lf 123159664394326) (lf 4228128799) (lf 4228128799)) (lf 106115557138605) (lf 68725718605853) (lf 3293455)) (node (lf 127004935774371) (lf 6644342851) (lf 6913024035) (lf 3506497)) (node (lf 7449468967) (lf 120410282221763) (lf 1135037413930401964) (lf 3195245)))) (node (node (node (node (lf 368669) (lf 3219847) (lf 368669) (lf 368669)) (lf 11216124835161333678124) (lf 8707854109071898132676) (lf 132507192058063)) (node (node (lf 1253401) (lf 1490998) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 47834326425623) (lf 17249050813)) (node (node (lf 53330676293663) (lf 2064508) (lf 53330676293663) (lf 53330676293663)) (lf 4228341791) (lf 53332690034775) (lf 3211553)) (node (lf 89464347826477860678582280) (lf 1630279) (lf 130857387475110) (lf 3457359))) (node (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (lf 3691405347) (lf 13893198023) (lf 132507192107217)) (node (node (lf 50031738740763) (lf 109964048269376) (lf 50031738740763) (lf 50031738740763)) (lf 34638710399027) (lf 15101255833) (lf 17248952513)) (node (lf 2886000675) (lf 35738222010401) (lf 123710025195735) (lf 3522861)) (node (lf 58827831877675) (lf 1035945575462789314) (lf 1925227) (lf 3539287))) (node (node (node (lf 46731190542357) (lf 102265856147496) (lf 46731190542357) (lf 46731190542357)) (lf 101167217803412) (lf 12396716473473078771788) (lf 974931)) (node (node (lf 6241361941) (lf 128656283091016) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 12765570287405265141786) (lf 3383707)) (node (lf 98967590600869) (lf 141300197728417) (lf 1585320401457250336) (lf 3178809)) (node (lf 11879686309) (lf 13490495625) (lf 62129722712109) (lf 3228003))) (node (node (node (lf 47832447000599) (lf 116560312827956) (lf 47832447000599) (lf 47832447000599)) (lf 855785096552431766) (lf 6107586627) (lf 17248886969)) (node (node (lf 6375596059) (lf 131955757547606) (lf 6375596059) (lf 6375596059)) (lf 139101174472861) (lf 68725987057741) (lf 3178773)) (node (lf 127005338427555) (lf 13356277955) (lf 1892455) (lf 3195205)) (node (lf 11879702695) (lf 5436448843) (lf 62129856929871) (lf 3309935))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (lf 12819226791) (lf 6241755205) (lf 7584210991)) (node (node (lf 10256777044239291965458) (lf 126455917625396) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 31339772813337) (lf 12544200348022960848916) (lf 2072795)) (node (node (lf 10805829783) (lf 128657491050586) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401632412) (lf 105181121531399715726917660) (lf 3277079)) (node (lf 1384489) (lf 46734143692867) (lf 108203214782563847118798886) (lf 3342663))) (node (node (node (lf 1679517) (lf 3473789) (lf 1679517) (lf 1679517)) (lf 132503030833321) (lf 7449747535) (lf 1080995317913600174)) (node (node (lf 10330428900450345598996) (lf 105565599039546) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12416639145) (lf 12618104419007622332438) (lf 210014640652350)) (node (node (lf 10625612834976808796184) (lf 138554169589866) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115691372719) (lf 53332690001951) (lf 3227943)) (node (lf 101716705222823) (lf 56630687899719) (lf 62129453998121) (lf 3375445))) (node (node (node (lf 5570256915) (lf 116558433779736) (lf 5570256915) (lf 5570256915)) (lf 93091568025198314593337380) (lf 8781650092566125297862) (lf 9445818464107210014928)) (node (node (lf 837756402579759250) (lf 1572928) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051498) (lf 1745049) (lf 3187075)) (node (lf 11476983971) (lf 11806208974138999439392) (lf 1008928926708973774) (lf 3391797)) (node (lf 1053937981860438178) (lf 12101532530700077023300) (lf 59930565173291) (lf 3195229))) (node (node (node (lf 10182981059645553180693) (lf 119858042454056) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 34638307680279) (lf 132506252353737) (lf 13651122103079349665842)) (node (node (lf 10805813397) (lf 123159530176596) (lf 10805813397) (lf 10805813397)) (lf 68723839311901) (lf 53332555817037) (lf 3260685)) (node (lf 56628003282983) (lf 9445602264933595545760) (lf 15101305041) (lf 3522875)) (node (lf 15906349229) (lf 58829979623499) (lf 13429734148749316948012) (lf 3457383)))) (node (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (lf 35737416622121) (lf 14027432139) (lf 7449960495)) (node (node (lf 100615985488019) (lf 102266795671606) (lf 100615985488019) (lf 100615985488019)) (lf 35737953542185) (lf 12544308438262509764628) (lf 1794235)) (node (node (lf 12819095707) (lf 126458870415456) (lf 12819095707) (lf 12819095707)) (lf 4362592315) (lf 121510733455517) (lf 3490073)) (node (lf 31338833158153) (lf 1459212463857246274) (lf 108203214782563297027211302) (lf 3457353))) (node (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (lf 1080961229026328744) (lf 7449731143) (lf 62129856946225)) (node (node (lf 10268893333) (lf 119859250413626) (lf 10268893333) (lf 10268893333)) (lf 12416622761) (lf 14967038103) (lf 1720439936224313406)) (node (lf 123708011454623) (lf 864796144299327662) (lf 6376087639) (lf 3424553)) (node (lf 8560118009301034123428) (lf 127007083520195) (lf 132506789404841) (lf 3490133))) (node (node (node (lf 10403111059) (lf 1245208) (lf 10403111059) (lf 10403111059)) (lf 93091568025198314593222676) (lf 62128917192783) (lf 9445818464106941382832)) (node (node (lf 1946378261) (lf 138551351017536) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 1008923978503880856) (lf 3326211)) (node (lf 29140078370853) (lf 141300197744829) (lf 1843297) (lf 3522869)) (node (lf 7315267629) (lf 12101532530700077006856) (lf 13355938164705535475786) (lf 3375457))) (node (node (node (lf 810733705035423890) (lf 128654135607336) (lf 810733705035423890) (lf 810733705035423890)) (lf 93696104703966975552176150) (lf 5839167571) (lf 974951)) (node (node (lf 1302559) (lf 131955623329876) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 68725718605909) (lf 3211535)) (node (lf 56628540203047) (lf 4765294659) (lf 9445746397716005126304) (lf 3375425)) (node (lf 3154468903) (lf 12175328519692063703115) (lf 139104396091565) (lf 3359083)))) (node (node (node (node (lf 11275534473) (lf 3252619) (lf 11275534473) (lf 11275534473)) (lf 62125695672361) (lf 15906513101) (lf 132507192090855)) (node (node (lf 819742003801809042) (lf 117659958689846) (lf 819742003801809042) (lf 819742003801809042)) (lf 11511056563710617518104) (lf 120960574849172) (lf 1711436585663037532)) (node (node (lf 8191210140627843104918) (lf 1884262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592287) (lf 8265136760400524181660) (lf 3244315)) (node (lf 89462576903014139050622984) (lf 116561655931074) (lf 130857454854310) (lf 3260747))) (node (node (node (lf 1695919) (lf 3506559) (lf 1695919) (lf 1695919)) (lf 3557187619) (lf 14027448519) (lf 13577312605488510795824)) (node (node (lf 1269787) (lf 128655343566906) (lf 1269787) (lf 1269787)) (lf 12416524441) (lf 1761493) (lf 141304224686273)) (node (lf 2617548835) (lf 1581121) (lf 6376054863) (lf 3195179)) (node (lf 8560118009301034107016) (lf 127008023044291) (lf 16175145129) (lf 3424599))) (node (node (node (lf 46730922074131) (lf 138548666662936) (lf 46730922074131) (lf 46730922074131)) (lf 103915996881045) (lf 62128917192777) (lf 958547)) (node (node (lf 4093911069) (lf 123158724870216) (lf 4093911069) (lf 4093911069)) (lf 68723839311931) (lf 12765570287955625001034) (lf 3482023)) (node (lf 99517413531813) (lf 106115557171377) (lf 1585320401457348688) (lf 3473719)) (node (lf 11879686315) (lf 13490512009) (lf 1941613) (lf 3490145))) (node (node (node (lf 47830433718291) (lf 102266661453876) (lf 47830433718291) (lf 47830433718291)) (lf 104465954168998) (lf 6107619411) (lf 7986798647)) (node (node (lf 6375612447) (lf 1753174) (lf 6375612447) (lf 6375612447)) (lf 106115557138589) (lf 53332555767885) (lf 3326223)) (node (lf 100617059377319) (lf 5570617411) (lf 7181459523) (lf 3522881)) (node (lf 7449600047) (lf 120410416439491) (lf 1957999) (lf 3309933)))) (node (node (node (node (lf 630813) (lf 3375485) (lf 630813) (lf 630813)) (lf 97318524526761) (lf 1695823) (lf 132507192058031)) (node (node (lf 18143619768341) (lf 126456051843126) (lf 18143619768341) (lf 18143619768341)) (lf 12416639157) (lf 52232641372183) (lf 16980484285)) (node (node (lf 35736342732825) (lf 128658296356966) (lf 35736342732825) (lf 35736342732825)) (lf 4228309039) (lf 53332690034767) (lf 3277089)) (node (lf 89464347826477860678565896) (lf 47833655337027) (lf 1908841) (lf 3539279))) (node (node (node (lf 1812111379) (lf 100065759117336) (lf 1812111379) (lf 1812111379)) (lf 3691405331) (lf 16040714443) (lf 132507192074417)) (node (node (lf 50031738707987) (lf 116561118134336) (lf 50031738707987) (lf 50031738707987)) (lf 34638710399019) (lf 1761481) (lf 17248821441)) (node (lf 3422871587) (lf 11806208975238779568176) (lf 123710025195727) (lf 3522863)) (node (lf 32438747488291) (lf 1646665) (lf 61030211084387) (lf 3359067))) (node (node (node (lf 46732801155093) (lf 105564391079976) (lf 46732801155093) (lf 46732801155093)) (lf 103366241058964) (lf 132505178595533) (lf 974899)) (node (node (lf 6241624093) (lf 131954818023496) (lf 6241624093) (lf 6241624093)) (lf 68723570860077) (lf 14967070875) (lf 3227913)) (node (lf 1368103) (lf 106115288670369) (lf 1585320401323032608) (lf 3359035)) (node (lf 12685025453) (lf 14027399305) (lf 68726792478797) (lf 3342691))) (node (node (node (lf 47832446984211) (lf 117659824472116) (lf 47832446984211) (lf 47832446984211)) (lf 104465886920854) (lf 6107586579) (lf 2105529)) (node (node (lf 4228112407) (lf 138552827412566) (lf 4228112407) (lf 4228112407)) (lf 139100905971885) (lf 68725987057693) (lf 3195157)) (node (lf 127005875298467) (lf 13624713411) (lf 61029942616163) (lf 3227973)) (node (lf 12819243183) (lf 5167996997) (lf 62129856929839) (lf 3375473))))) (node (node (node (node (node (lf 141841429446674) (lf 3506545) (lf 141841429446674) (lf 141841429446674)) (lf 16040452263) (lf 7315497029) (lf 7449960551)) (node (node (lf 100615582834835) (lf 128654940913716) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558569) (lf 12544308438262509879316) (lf 2072763)) (node (node (lf 12819112095) (lf 131956025983066) (lf 12819112095) (lf 12819112095)) (lf 9298010295745849426076) (lf 123709890977997) (lf 3375385)) (node (lf 26940786663461) (lf 46734412128323) (lf 108202919607636519910162470) (lf 3375433))) (node (node (node (lf 1679533) (lf 3506557) (lf 1679533) (lf 1679533)) (lf 132504104607917) (lf 5302214727) (lf 1974385)) (node (node (lf 10330428896601853558792) (lf 109963645616186) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12416639129) (lf 12618104422856248573974) (lf 210014640521278)) (node (node (lf 10625756967207516225564) (lf 138554572243056) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115691372703) (lf 6510338127) (lf 3309863)) (node (lf 128105521160359) (lf 47834057990211) (lf 1621357445551800392) (lf 3391829))) (node (node (node (lf 82814444134824463330082835) (lf 117657945423896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 93091568025198314593337364) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051482) (lf 1843401) (lf 3195139)) (node (lf 93469629776035) (lf 106115691421881) (lf 1008928926708973726) (lf 3424565)) (node (lf 1053944579064422562) (lf 12101424440460528091144) (lf 59930564976683) (lf 3277149))) (node (node (node (lf 117110136283283) (lf 123156577386536) (lf 117110136283283) (lf 117110136283283)) (lf 65425170161703) (lf 1008921229322191048) (lf 8389566549)) (node (node (lf 12684894365) (lf 1736788) (lf 12684894365) (lf 12684894365)) (lf 68723570810925) (lf 68725987057755) (lf 3293453)) (node (lf 56628540153895) (lf 9445602264933595480224) (lf 17248821469) (lf 3277117)) (node (lf 8707709976289488486564) (lf 58829979639883) (lf 132507057873101) (lf 3506535)))) (node (node (node (node (lf 13020446866) (lf 3473779) (lf 13020446866) (lf 13020446866)) (lf 62125695688745) (lf 13758980293) (lf 7449927759)) (node (node (lf 118208171532435) (lf 105565330604086) (lf 118208171532435) (lf 118208171532435)) (lf 35737953542169) (lf 14832804037) (lf 138554170359994)) (node (node (lf 12819095703) (lf 128657893703776) (lf 12819095703) (lf 12819095703)) (lf 35738356211743) (lf 139103322218701) (lf 3522841)) (node (lf 57728185999397) (lf 117111478853827) (lf 131407277777063) (lf 3490121))) (node (node (node (lf 148439304618014) (lf 3408255) (lf 148439304618014) (lf 148439304618014)) (lf 1080969475564880044) (lf 7449862223) (lf 62129722695729)) (node (node (lf 10805780631) (lf 123157785346106) (lf 10805780631) (lf 10805780631)) (lf 12416622745) (lf 14430036119) (lf 17249050865)) (node (lf 123708011454621) (lf 864796144299327646) (lf 52232909938719) (lf 3457321)) (node (lf 8560081976655523119240) (lf 127007486189767) (lf 15638257865) (lf 3539285))) (node (node (node (lf 84672462880915) (lf 126454038577176) (lf 84672462880915) (lf 84672462880915)) (lf 103916265447589) (lf 53331750395977) (lf 9445818463007429755056)) (node (node (lf 4093878299) (lf 116561655005256) (lf 4093878299) (lf 4093878299)) (lf 35738222026805) (lf 1794139) (lf 3350935)) (node (lf 1315075283132653602) (lf 106115691389089) (lf 53332690051153) (lf 3359031)) (node (lf 7315234853) (lf 13490512069) (lf 13355938164705535475754) (lf 3408225))) (node (node (node (lf 954848893111279762) (lf 131952670539816) (lf 954848893111279762) (lf 954848893111279762)) (lf 93696104730989123407757334) (lf 6107603027) (lf 974935)) (node (node (lf 2214846491) (lf 138552693194836) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 51133398294557) (lf 3244303)) (node (lf 10847144907794660253730) (lf 5033730115) (lf 7181492323) (lf 3408193)) (node (lf 7449468971) (lf 113813212455107) (lf 1135039063399416012) (lf 3391851)))) (node (node (node (node (lf 13423018121) (lf 3449251) (lf 13423018121) (lf 13423018121)) (lf 62126769446957) (lf 14832738501) (lf 132507192090831)) (node (node (lf 963857191877664914) (lf 119858981978166) (lf 963857191877664914) (lf 963857191877664914)) (lf 106115288719541) (lf 1761367) (lf 1711436585663037500)) (node (node (lf 1318945) (lf 1917034) (lf 1318945) (lf 1318945)) (lf 4228341815) (lf 9298167940976811344028) (lf 3277083)) (node (lf 89464347826477860678582308) (lf 116561924366530) (lf 127558852591782) (lf 3342667))) (node (node (node (lf 13825851550) (lf 3539327) (lf 13825851550) (lf 13825851550)) (lf 3557187603) (lf 14966989007) (lf 13577312605488242360368)) (node (node (lf 50029725442067) (lf 131953878499386) (lf 50029725442067) (lf 50029725442067)) (lf 7084382990303170461848) (lf 14430150809) (lf 141304224555201)) (node (lf 2885984291) (lf 35738356260897) (lf 6376054815) (lf 3260715)) (node (lf 32438747504683) (lf 127008023109831) (lf 15638012073) (lf 3473751))) (node (node (node (lf 46732801122323) (lf 98967321215016) (lf 46732801122323) (lf 46732801122323)) (lf 103366442524836) (lf 12396644407632502292552) (lf 958515)) (node (node (lf 6241394717) (lf 1638472) (lf 6241394717) (lf 6241394717)) (lf 33539064504365) (lf 12765570287955625000986) (lf 3514795)) (node (lf 94569275629730) (lf 106115557105825) (lf 1585320401457348640) (lf 3506487)) (node (lf 11611234469) (lf 128107132035269) (lf 68727060930667) (lf 3514795))) (node (node (node (lf 30238650343447) (lf 105565196386356) (lf 30238650343447) (lf 30238650343447)) (lf 104465954168982) (lf 5839151171) (lf 7986667575)) (node (node (lf 2080595991) (lf 126458199326806) (lf 2080595991) (lf 2080595991)) (lf 139101174472885) (lf 68725987057749) (lf 3424531)) (node (lf 127005338443943) (lf 6644359235) (lf 7181459491) (lf 3547567)) (node (lf 91277957943850287122169894) (lf 129206509461699) (lf 62129856929895) (lf 3342701)))) (node (node (node (node (lf 630829) (lf 3391869) (lf 630829) (lf 630829)) (lf 106114751783081) (lf 5436465227) (lf 131407411994831)) (node (node (lf 18143619768329) (lf 128655075131446) (lf 18143619768329) (lf 18143619768329)) (lf 106115288719529) (lf 12618104422856248672326) (lf 1153060608667254972)) (node (node (lf 53328528777241) (lf 131956831289446) (lf 53328528777241) (lf 53328528777241)) (lf 4228309023) (lf 6510338139) (lf 3227941)) (node (lf 97318121824421) (lf 56629748359235) (lf 62129454243913) (lf 3178833))) (node (node (node (lf 3422724115) (lf 102264782405656) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 14966972615) (lf 141303419363505)) (node (node (lf 10404224882845128286226) (lf 117660629778496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638710399003) (lf 1761433) (lf 141303419248833)) (node (lf 6644129827) (lf 11806208975238779568160) (lf 123710025195679) (lf 3178801)) (node (lf 58827831861283) (lf 44535120453701) (lf 61030211084363) (lf 3391835))) (node (node (node (lf 46732801187861) (lf 109962437656616) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 132505178595529) (lf 811091)) (node (node (lf 10805813403) (lf 138551887888456) (lf 10805813403) (lf 10805813403)) (lf 68723570860061) (lf 999920078253801626) (lf 3178765)) (node (lf 25841275035683) (lf 141300197630113) (lf 15101321425) (lf 3391803)) (node (lf 15906250925) (lf 8560226109437932765320) (lf 68726792478765) (lf 3359079))) (node (node (node (lf 47832447049751) (lf 119858847760436) (lf 47832447049751) (lf 47832447049751)) (lf 1515577) (lf 1744981) (lf 1908921)) (node (node (lf 6375596055) (lf 123159932829786) (lf 6375596055) (lf 6375596055)) (lf 139100905971869) (lf 68725718556749) (lf 3227925)) (node (lf 127005875364007) (lf 13624729795) (lf 61029808365639) (lf 3342661)) (node (lf 16040468655) (lf 7315497035) (lf 7584211047) (lf 3408241))))) (node (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 7315628109) (lf 61030076833839)) (node (node (lf 100615985504407) (lf 131953475846196) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558553) (lf 12544308434414017740820) (lf 1925339)) (node (node (lf 14966595743) (lf 138553095848026) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 123709890977949) (lf 3408153)) (node (lf 22542605918217) (lf 46734412161093) (lf 108203214755541699262988326) (lf 3408201))) (node (node (node (lf 13691617436) (lf 3539325) (lf 13691617436) (lf 13691617436)) (lf 132504104607913) (lf 7449731147) (lf 62129856946281)) (node (node (lf 10330428900450345598984) (lf 116560715481146) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106115288703145) (lf 103367511432038389123694614) (lf 210014103650366)) (node (lf 106113677910173) (lf 105015911309487) (lf 6510338079) (lf 3375401)) (node (lf 101716705222821) (lf 12027736546106405347394) (lf 16175145191) (lf 3424597))) (node (node (node (lf 10134659219) (lf 119856968712216) (lf 10134659219) (lf 10134659219)) (lf 93091568007182266614972436) (lf 53331750412361) (lf 8892402629997261095088)) (node (node (lf 1286173) (lf 128655746220096) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 1843353) (lf 3219847)) (node (lf 1351717) (lf 106115691421873) (lf 1008928926440472734) (lf 3473717)) (node (lf 3020251173) (lf 12101532526851584983048) (lf 61030076801099) (lf 3318163))) (node (node (node (lf 117110136316053) (lf 1376296) (lf 117110136316053) (lf 117110136316053)) (lf 93696104730989123407855654) (lf 1080987069898670280) (lf 8389566517)) (node (node (lf 12684861589) (lf 126458065109076) (lf 12684861589) (lf 12684861589)) (lf 68723570810909) (lf 53332555816989) (lf 3326221)) (node (lf 56628003266595) (lf 9445602264933327044768) (lf 15101304993) (lf 3277119)) (node (lf 3288719399) (lf 58829979607107) (lf 132507057873069) (lf 3539303)))) (node (node (node (node (lf 40134926082057) (lf 3506547) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446959) (lf 14832738507) (lf 7449927727)) (node (node (lf 118209782145171) (lf 109963377180726) (lf 118209782145171) (lf 118209782145171)) (lf 31339638497305) (lf 14832803989) (lf 2072701)) (node (node (lf 14966579351) (lf 131956428636256) (lf 14966579351) (lf 14966579351)) (lf 4362592311) (lf 139103322218653) (lf 3162395)) (node (lf 57727112224777) (lf 117111747289283) (lf 128108608413863) (lf 3162443))) (node (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (lf 3691421747) (lf 100949364644900102929465414) (lf 13577312605488510992464)) (node (node (lf 10805780629) (lf 1523770) (lf 10805780629) (lf 10805780629)) (lf 12953526441) (lf 122609976533143) (lf 17249050849)) (node (lf 1008894837821505688) (lf 864796144299262110) (lf 6376087631) (lf 3522857)) (node (lf 8560118005452542083208) (lf 127008023060679) (lf 15638257833) (lf 3359063))) (node (node (node (lf 1220629) (lf 128653061865496) (lf 1220629) (lf 1220629)) (lf 103916265447573) (lf 62127843418185) (lf 974965)) (node (node (lf 6241361947) (lf 117661166649416) (lf 6241361947) (lf 6241361947)) (lf 35738222026797) (lf 52233044189211) (lf 3416479)) (node (lf 99517145063587) (lf 106115691323553) (lf 53332690051105) (lf 3408183)) (node (lf 7315365933) (lf 128106595147973) (lf 13355938164155175485482) (lf 3440993))) (node (node (node (lf 954862087519273109) (lf 138549740404776) (lf 954862087519273109) (lf 954862087519273109)) (lf 93696104730988573316399126) (lf 5704933443) (lf 974903)) (node (node (lf 2214846487) (lf 119861129461846) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 68725718605901) (lf 3260687)) (node (lf 10847144912193109418018) (lf 5570601027) (lf 6913024067) (lf 3440961)) (node (lf 4228243495) (lf 120410416455883) (lf 1135039063399415980) (lf 3457387)))) (node (node (node (node (lf 13423149193) (lf 3187075) (lf 13423149193) (lf 13423149193)) (lf 62126769446953) (lf 15906480325) (lf 132507192090799)) (node (node (lf 963870386017198226) (lf 123157516910646) (lf 963870386017198226) (lf 963870386017198226)) (lf 101717107974313) (lf 52232641470487) (lf 1711436585662906428)) (node (node (lf 53328528793625) (lf 1966192) (lf 53328528793625) (lf 53328528793625)) (lf 4228341807) (lf 1826911) (lf 3178785)) (node (lf 89464347826474012186542088) (lf 116561924391109) (lf 1071984270166769830) (lf 3375437))) (node (node (node (lf 1204243) (lf 92369177608216) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 16040730831) (lf 13577312604388730732592)) (node (node (lf 50031738724379) (lf 138550948364346) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 1843415) (lf 17248952545)) (node (lf 6644080675) (lf 35738356162593) (lf 105784551419033653416149022) (lf 3309867)) (node (lf 32438613270563) (lf 963883583378350274) (lf 1080992019110232232) (lf 3490135))) (node (node (node (lf 29139004497941) (lf 100066832859176) (lf 29139004497941) (lf 29139004497941)) (lf 103366442524820) (lf 12396716465226540220488) (lf 974947)) (node (node (lf 4093878293) (lf 126457259802696) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 12765561280206010400794) (lf 3547567)) (node (lf 98967590576290) (lf 141300197728433) (lf 12986944728738600452128) (lf 3522871)) (node (lf 12684992683) (lf 15638012101) (lf 62129722712141) (lf 3195235))) (node (node (node (lf 47830836387863) (lf 109963242962996) (lf 47830836387863) (lf 47830836387863)) (lf 101167352037526) (lf 5839151123) (lf 2105577)) (node (node (lf 4228112411) (lf 128657222615126) (lf 4228112411) (lf 4228112411)) (lf 139101174472877) (lf 53332555767837) (lf 3490067)) (node (lf 127005875314855) (lf 6644392003) (lf 13060772241828601151522) (lf 3178821)) (node (lf 11879702699) (lf 1053955576194228418) (lf 7584211051) (lf 3285391)))) (node (node (node (node (lf 147339658756124) (lf 3416479) (lf 147339658756124) (lf 147339658756124)) (lf 132504104607919) (lf 5436465223) (lf 1080995317913796814)) (node (node (lf 31338296188951) (lf 131953610063926) (lf 31338296188951) (lf 31338296188951)) (lf 106115288719513) (lf 12617996332616565440534) (lf 7449862207)) (node (node (lf 53330676293661) (lf 138553901154406) (lf 53330676293661) (lf 53330676293661)) (lf 96111964126363120197550110) (lf 53332690001999) (lf 3309861)) (node (lf 101716168335525) (lf 47834058006599) (lf 62129454243881) (lf 3211601))) (node (node (node (lf 5570207763) (lf 105563317338136) (lf 5570207763) (lf 5570207763)) (lf 33538661834773) (lf 16040714439) (lf 132507057856689)) (node (node (lf 10404368998033204142098) (lf 119859653066816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064487979) (lf 1843413) (lf 1157563658807279808)) (node (lf 11208532131) (lf 11806208975238779502624) (lf 122610245099727) (lf 3309873)) (node (lf 10994736874783114616866) (lf 57729259987013) (lf 61030211084331) (lf 3440987))) (node (node (node (lf 10182836931263069331474) (lf 116559507521576) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 34638441930775) (lf 132506252353743) (lf 811059)) (node (node (lf 10537361557) (lf 117661971955796) (lf 10537361557) (lf 10537361557)) (lf 68723839311925) (lf 1810525) (lf 3195149)) (node (lf 30239321546787) (lf 7121298999747529801888) (lf 17248821471) (lf 3440955)) (node (lf 12684992677) (lf 1663051) (lf 68727060930637) (lf 3408231))) (node (node (node (lf 10256632915856673923090) (lf 123157382692916) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 35737953558581) (lf 51132995624981) (lf 17181769912)) (node (node (lf 6375858207) (lf 1785946) (lf 6375858207) (lf 6375858207)) (lf 9298023808194401697964) (lf 68725718556701) (lf 3277077)) (node (lf 819750800968704162) (lf 111063963566275) (lf 61029808365607) (lf 3162439)) (node (lf 11745452199) (lf 5436448837) (lf 62129856897071) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x200440187d0957308bc33a8079050609ac50b84a4956f20743d84ab5938e2922362c6c500091dee409877a956719843d7477990321de23d9c8150f661282558c8290c612abe2728692955b01e44214aab8c0a1a82554c5d511d12a9e104815b03612a9638280a69547040406e812e9543131400a81b2953f11cc4704a9d8c621a542f7c81d0ff917b62f680250bdd1dfe40b877e953705dc1394a99846e0c541624a9792661a8c54ac30b11192a4e337866d11252a4633688f4865b05ec13d432b865a00bc1954a8f90421f3c27d869701a61552546c31d151714d43524a89946e24ca543c07909452a1632f8a5f0d452a0e05280a30242219400788d295030edc219843f0c8d1436286850f004d29fe22985f50b3a17543174a7d84b20954073806c94f70c94043827494f3104c2324a77850a08dc53ac30904cd29ce2d98a0a901320243314a7181c2009a537c231045e222a374c8170dd129b61bd83f694d713044684a158cc6285424e4a69910219a4472407f805a01fc37787f70e05299e118824294b719c452d4a65845e251231bc2170c6d298e34989ab09011e9e40a87a68937126c1e44709902a1c2252fca5f10611e2640a878894c3019412b47578eea1d5a52fc7e30b01297600483b3012612c252dc49d0b0229663f187b494af286c3504a558be61a8a529c2df0cce1a5a4b7c80310011eae3d5896f0489294618586a2949f17f41d18a4d93761a820b4c26902d2099a376c6ed0059292e4cf85548fa71f543e94a498baa1a4a523c1210f5e291651e855494870b2c34b4a4185b21a5a51fc071009928f63b387ca947717f43504a39904e1d2c1214a378c5e20a6414882b0ff528d64e386969467271c3504a318aaa1a5c517c81d0f9928b62fa8a2b8ada1602514c1210aa9289e02d8246944b05942c14a2388a6154a510c30f1382287e1338a1d905e1d4640a8750943720bc3f0c8150fc1286618a86aa942f1edc3ea8754942b1ec440f8808936f26dc50447af8cea1eba509c66913d51ebe03c84a08db31e8c33a80790db21ebc2504a11842e18c2507c46b090128362fb86a094170aac33f4a0988d61212503c17b0b3126c60bd85948ee704844d846d78dae1dca502c6050b01280e29086a0940304840078291015127fe14d825493fb114c31749fb8c0a160a4fcc29506d127de23a86c093eb137c1c0849293e7169c356867e8e9b1d3441587048783128c1e080a48d8b2064362493b927600b24f8c399094527be03c826a93db015c12246dd8dba007a4f5c46b0d87016c24246c18d861b024f4c3a309391fe602d82448c2300b430886f10f8e1fe20dec1b9037a135426980b701760f9c1f189368f1f0c2c3534395902e1e3a180c37b081a0e5217fc30100420bfa138c13f04e209624f3c69710361b64414893292eb05dc0d842f985f225d24f2c61b02f2164a4f1c29d04e527461da89d093c316442ca861b02fd277e48489dd896e23ca4edc9db11a612dc46749db8976131447849d9922e23542d1886693af186c32549d5851e003c05449d385ea095a4e2c3ad0b211d0e4e287429297186c4a5478b90061e2a4e8c6190b21273e18a89a4939b0ab433f49cb82b609da4e4c693138f259c40d49c5903e1ca24e1c521138319bc4dfc30f0d4926f629089a51377257424e49b9902a1eca393c5870e4e065a4dbc94109391d9e41587ae863f00b418f86ef0fee1d9a4dac3a30b01265621089948de70bac12a46cd805a1b3437949b385b20b124d8c4530ab11f763ee882b0f091e963d2881f0f9926be335860d0d411cbe36b872e8e57205439549ad92521a5a4c8c5e9132124a64948744935724a43d349a9864209d24d3c1770b252696290866d0d49268e21f864a93431a844cfc9670f9526764c987069337080c01a493d927a20a24ccc9930ed9265e2ac899588461a824c9c81f0e8526462f580268e171f54385498f8c0a162a387c74d10561daa245c8170e1d10b6352842d0d45120e24186530915263601680bf0dd61c4640c87109317127421586a093130bd414a8362930f0a6c13a472d85a61a5a369c6d30e59261633187411056201a4c1c5af13030abc33f497f8282070a40ec81f10391b3e367881d0d2d25f6154867e926b24d43a0497b852a09d24bcc54109611d2e36b874a92ef0abc11381b092eb0bdc01346d58daa1eaa4b9c24712e31eac4b7c7d50e9125b63c3896b903e1e924b4c78512cf20ac414496589ca1a5a391c8130e45258e358824b854219fa120c2410caa092a4b0c2c30eb71b643ad478d8daa1e324afc6ab12bb1ecc40a882e92b70aa44acc6b90cfd255e14d82768e6b1fdc39a495584620b64121495390561f724a8c2f1004d1b461178829105e1b6436887410ed61d44122833d013609a24a7c78f102e1dda4a4c43f129125360b885af0b29252e30c80348fd720ac3f54949840e00d2498c66712611c9e3ee882b0e4d05a603e807b02d11f8e40187e282d305a40b5892d925a00124a3c04f0909251603c8268928705941334941927a1eba49fc6cf0f4a121249ec6d90f4524ee37586c7803e1b1c36f49398bea160a360c6c1000924de002801f0d82205c36e493590561d32499c66f062a1a8a498c2df0d2924be338858087e70fcc1bf492d805a1b1440c86ea92571bac01649298da22082493c14f04b1) (q (ReplayFast.packedGroup 6 0x1cea4ccc05b15a626641224b5588d612825a9c079106d2d4611882d700ba091238ec71d02992d3e12280cb0589173e2e683fd0b9d2d363888733037e0b1c01d80be9697003c1e54b498246155a13cc2790d062462586c8350dae20b43ae882f0e8a08c418582cd161926360f6898c961700ec5854b4796720b1213cc27911012d16309859084f309e44844b438bee24ca59cc76310692cbe48585fd121d09e659782791672219a59ec4f709e61b1a59ccb39165a2cf25a0c37107112cf647f86a511ca2cf459b4b3f8b8e134a59ec4e108da08c4147805b0d861e8c3d687750e96135415e824492e7016c4b986c296732ce447f4b3b88de11c43604b39905e1e9c472846d09c21b0c59bc4bd10952cd6511885088f711ec3644b338d022452598c36b07512cbe2598278965b147447f4b2b88a617dc3174b29877a154a593c1230ab52c960b1816112592c8e2718b21889a154a58fc21706752c7604482748267066c0cc813302dd2c6e0b2882a96330fa41ca86dc95ef11ac41788330f4e26e457b873a962f1f4c2a949a18bfa26845114b1592ba1a82589c6d710692c461d18a5a961f085c145833a961b09141628ad3067a032401d80ed161702fc03086fd0e252c2618a8268960b20b43504b01887e0eda13ccad9056e09e448c88671212220447988ff046211cc580882f106220d44dc873b12de1b5c58288c306160b345698b078986212a582c681122a15b42b985751226130c42587af093a128444c807300ee0a8436484c10cfe23542cd85a7073e245c37685f708a62c0e106863496031a942a286a10616226446182a10d0219fc48a8a0d0c0a245c57fc5a712252bf618c831712752bee47c82a111ea2be62d3867e95e302ec49b427984f20c1c5784af78fa6127420f855295df0e24002877c883f0dd420f8485090201541de83ff15dd2bc657888ae95eb08c43dd4af191ca2b6447988ff08d6242444084e104621a94417882d10661e9c4dc873b0f6e1f4c2408a09093a0dd4269855307f60ef402a8af095e71dd43f581bd0b9909e613c88ae95bb2b7405e427995be09e2576c66d11bd2b7e33688f2854b0a9433f4279910223941188ad910ce242447988ff09c211cc13c896b0f6e1eec2408a0909aa134c1b8805b00aa02e41fd8adf093a2bb4578c42515df0e243bb877f0d8215c41d34adf8f321d9c41987cb0d4a0c5c1858ade95db12742508425077a154c3e589670d4a1514575c31700fd1c0638086ec84f311cc27087290f621f3441684a10aaa1a942a28071022a03bc18b830b1132230c56f82a106ce0a3c04e867f04f208242cd815b03312ba62a28ae78f7620b2572c1230d961c6a571c12307d21e4c38d4ae18e2e048a56fc46d09c2154c2aa89950dc61c6c09180c901a2135424287a70f7d2b76388892a95b711cc2504ad995b223f429588f095b3147429088ee952b08dc1334813902e204a4fdc451089624ea4c7c0790949041e083812e82f305e42cc482b8ada19ac4fd481f9026205c2a2866b1135206618583151119205e3528545152920562a2889f141a2272409c8a31382222a405c80b122d151633783150d49150e2a280310a8520460878094901f203442b8287106d203614882851075202e2ea89148fef1fdc404c90909ca23fa403c84700f22252401c8ef09ca23c23e1c7c30fee1a5416c887f09ca21f23ecc0070fb11fde52088808fe3008c0614499893209aa3edc899054a212a3ecc0650faf096412b87d583be05523e1c7c30d251f1e090829106851f0e45684e511551da6335898e803f1da400f40058ed20012016c7c700591b8e3fb86e28d971fdc36547938fee1e4a378c8130de11b2640986c88e3b204c38e470190261c0237ec8130df91b6e40986da8aef20642bb47c190321fc23dec8190f851e4640c87908e67206439946fb90321bea398c8170e611cee40a873a808b205402247bb903e20223dbc81f0f791d7640f875c8e7320ac39c477590561eea0fac77503e907463ba81d08ec71dd43b1470d8eea1c32373c7d50dcd1e6e3ea87c08f331f543db46ef90061bba331c8110cc51e5e40786628e77202c3314739900e198a37bc80d0cc515de3eb85768deb1f6c2bb46f18fb215da217c79b085d1bbe3cc842e88131e5c20441f58e7607d20e8c73903a1011637a80448dcf1bdc022402d8de200b2371c6ef0059007e373801e8dc31b8400f46cb8dc6007a002c6cb00091b26364800482d319cc0b446d185061b4251bc66d146d28863378a20950b196c54240578cce015a563c66f158d2a363378a8c9597199c5654a878cea2a1a56bc66d1405263e2b6898e94f70a7c53d4a418cce29024aac66712a92b5615486f294db103453649f184da09a40ad866113e2165a569c121051a0cf2568c8290d452b3e0968368886f191421b864c9593267c2ac47ef90061fba3a2c8150e891fb640f87ec8dd703741b146df9596182401686eb10321b7c56485dd0bb6007a2f3c051014517962f285e7004d1ba6374802c94570e8c5154acd87920f2c1b5838a959713ec173869695931a5434982e705ca13e400f41f183e607c41334ac7863a2b1629386a480af015c17382449587036412246e5803e1f1c3724ac18a5611cc24e4abf8baa1a5255ec4e511c12aee2b4864c88271914209864a946f114c51b8a029003) (ReplayFast.packedGroup 6 0x20dc146828310b6215c12584b30982218442e8b93017e03d407684a50ab20e8c22981868b8708c416c857f07c21a94417882d0e8a20743ae8a6714820b0c0e3813509f2169638e86e08b0b00a40df43e18a4212cc430437384620b6447283e1051e115c352882f105a1d144dc875d058a0b0c40e84cd04620b645208acb0d2a13e40e4803f0dc21b2c37e871506e5115e290803e87c3133411882d90afe00ac410881b0e8a1d6c4b38245058a1a9401d8527017e1c4c37e855100c100ae2bf823105b2290434a84f907c2153c352882f105a20cc38487450eba1f4c5338245058a0b0c0a4803b0d8e1b843728b910f3e1bf439b8029005603d40768061037e175422b454f8a9e15fe11882d90afd115e2ac80a7001e115a1b9cb9300c202fc12480f50292129425083730d9115fe565882110361d143ad8b4e8af72b2c49480568aa31494293823105b2153c410881b0e8a1d6c4b38245058a0b0c35180511319153e292852704620b64520869509f20f8436386e512561fcc2a786a3105e20b43a2875d17220b122a7c60b0c06178a1f0c23112c100460088866832720943e98554831f13e4590418790da169c4344011883e09e400888e5051e2c1a01cc03908ee1282050c6e30b921bfc00080608087052c1244011899a010c008808385b208c43a2824500a2015c533814916b61cac18b83190106208c40d88250fde1d6c4b387d302de1a840508b910dba0b1c3988b9b0dd10286350830b062e0c5418c823105b213e45b585550aa600b449580a113f61134392873f0fd216945a6416f862e0c6411882d90a4a1a7c376892b0d921b1c5a683e10bb615cc2e5408385b208c43a2824500a2015c5ad8a6706160c5c18a831914821a5427c8b910dba1b945cb86e90fe6149404182c70ec620d435086df0c02178a041c74500ae13e436e86e90a4a1cc4365870302921f84384809d037e1cec36f85d50b8a11d41b986a1010620c43778551014e061c0c7858511ca12cc2f3889280231d1416c8231048a13340c988250fa6004427d80d10aaa14845cf803f8966130c4224011832620943e9881b12ce1d6c3a28b5b06160c5c18a8319002214945b5899509f22b942ac401185b21d145338149046209145ad872b0dc600b4376892b0dfe1c6c392873f0fd21b6c3638b4d00c2048c27c803f0ab61cec4fd844d0ada0864008816e83270b643a28a67029208c41228b5b06160c5c18c8a4115961a5427c8b910dba1b1c36587310e321bfc0918061007e1ba439d8525013a0b1c3b087630fa620d44cb409d8b8606fa021c4cd0ebe1f3c410882f17321d1c3a087490da61c2c2bd8a4109f20b6434a8acb099a153c350876705b21a5452084f915960c5c18a8319099a1b7c0218995135e10ac30085590afe0274343889c813b0c2c1838afb0296072c25985e7094a01c404e819302b609ea57dc6e50fe6178a2f3cafb117915fe34388e880870c5c18c86e312561c54021454f862e0c5418c82310a4a14842a786e312561c5438186c703920b1c05f8b730bcd15ee2668b990e8e1b4c3a08821148213e416c8695159620bc3af830b062e0c645c78b69171a1a84021ca4109f20b6434a8acb062e0c6411886c70dbe052c0e481cb058e02fc021800100061ce42bb857b0afe06525b4c31706321494290892b0d8e17743438b68973f210c5cec4bd11bd2e664108b98973718240df45c98dc624ac37f8b4d00c200fc01d873b0b920b1a2d2c605043205be2d2816f03312e66417875f148213e45658317063208c416c8a6716b62e440a486c70dca0b1c49587370a4a06fc36f86a0972f299c5ad8b95829224da5c9c477008212825c8c23116b60914365803b0e2a02fa5c6c82f0f9e1c645c6892a971f20bc3e7871509161b8c38b8525171b26540918558970b03c42aa441f84f2107c5c28908971708c4410881b0e8a1cec3ad82c5058604f42e481bf0032052c05f805504912e0611882d9171210b4417882d0e8a20743ae8b5116b6290416284fd1702122c36e4b8984620b6437186e90e2a2e24520869509fa13fc36e896196b607244b08740971308c4410881b0e8a1d6c5c082c4970f12f445e4b8589ea290440d89670d4a149429386a305b208c43ad82c303da0b1441087450f4e13345ae86e312561c5405f805d0492121409a846e970701741244b8184622d441228055017d2dfe1248485029211ba5aec47100aa121220fc279083e24224c5c7e30ded108e299898a883f219c211828f09ea290440d88250fa620844dc87a704622d74290846b0aa6127420f8738884713d452088250fa6206c4b388210e8a1e9c18b831904620b645338b5116b609140a4805516fd031e2aa86a10aa60454211836306ce1ba40ed8717060a031c0914b7f870a2dae2928b6a870b1ba41c2892a96fb221c2fe888296f722142fb888696f3016405443858dba0e143624b778a422d525bac90f0bee2432237c46f08e21b125b9c041010507060a181c095d70c645754b718a7e2dbe191803493330b344cc4b6d8f562822380c3b500690e162378385090107c604080410589020613481f10e0202025b5c9950aa52da647b84bd109d2d9e2fe88c496cb245c2fb891496c7231c2fb88c896c30ac4150883a96bf0c2c4614b5d909612f44794b5b85aa052c5334b5995ca15525abc46f0ae6))) (q (q (ReplayFast.packedGroup 6 0x15522bfc7190e3a245a07ac4fb0afd028625a881b12ce1a8411882d910421d143ba875b062e0c644aa824516b6052405084e501ea2392050c2d904621d1412286310d4208c416c83170632028402a871908162d345ab86c48e33180448b40a1862e0c64050463180ba2392050c8eb0c0202822bfc4f909ea2bf430088ea896b290427a88e486e70b64118828f06e620843a2824500b623921b9c231051e15ec18b82d914821a5427c84f509ca23ac2ea85e115fa1b9430087370d4220bc41687450eba048e4aa8373161d00ae55e82d9046211f409186310a3a149c2908b5f0aa212d42bf802b1042206c3a2875b048a2c2c16244b5851612d22a8c231051e15ec28e85508c6311f45af85010eb21a9222bc60d0742297c4d7416f88ea1272091cabd0022048c0b784568a9f084c2f0863082df149c28e86b905b208c4147857b0e3205bc2a7882110361d143ad824512aa2d6c16282c300a2052405f87150e6a259c35186030bee06fa0b7c28f046215ec16c87f714822084411881b0e8a1fbc3ad824512aa2d6c02881490a3a05ba3fbc69f04620a3c2bd852509f215343e1c40b15fa267410985e10e8e25bc319473380a205240b747198a42170e25988f882472af457187f70e321a8430086a5062e0c645068abd15c600442e1833305b21f0c410881b104a1d143ad87d30246102c399855516320dba091c7c3104a1f4c18b831909ca130437188d10e36048a3e1c2b714822b2c3e184f90ec3178457e471980221ae448b45c38d720b64118828f0af6170c3b0882f105a1d144dc881d048a290402884f90966200c5cb84750e321cea3b0c6a50d4228343008317063208c4147857b15c21d145ad89fb0ec21394593ca41145e154a3fbc82d103a1fda584c5451131170e118828f0af60b6448284e50a02290418c83171042206c41287450eea259c3e9824512aa2d6c02881490b852b8e00886b9157a2c24416881d122e0b6434a85d515c52c863b387849633006411880d101920924587c2c7029206fa584c6b9122e2834571c68712291d86147895502922d6c16c8231048a0c5c18c857b081627ec4ce8b4d09f22c5c3b04ae1862e0c64118828f0af60b644108a410d2a1ba427c85e10db92b6e48b8ad38bfa244a36dc28d0db52af64338011157a2462561c46b09392af611886b10d5a245c461830b059a0a2c10b833b0ede1db43b587450eba259c1228a6716b60b1435286a3085a032c0a480f90a3a180c2fb8b4d12551c7649586e3167a1c6c38e412388a615643a1812293db1dd43e5499d851e1bbc5ad86c693330c2c4cbc2cd161d263618586a492c3156459187e9822e24ea3acc7591185010e11882d500851cc627387308f8b0c2c3cfc2cd15a51d661458b0c8e87114c51180d50ab11cfe22785d70c5d1cc605b84d48e3b27ec5a4471986ea12721e5c00f07922cc41e5471784621c5a25ac83f096a22f238bc2d715851c4e20386c68e0724ac39981be8ddf08c416b89ec8db708c44cc45e793f62c9a2e4c2db0d2a0724161441f8c062c0a205c319062e24aa008c01111010f164ca842b07910a4e11b8b0884f30c2c063418788161192063c2d3013f048419e408381361552008c01104f2020c063886510c6139428e850114820c6418a83170616208440d88250f4e26e43ba89670fa6061c42f84c3106e12cc2aa8861013e2b6a0c3c51d0d4211b436184d3084e1ba43ac8292818f020c0088279051e031c1e288fd1092130c0c388e30d4a13ac2e443c58a02211c1e2818701fe107a2e4c9c71481031e4848083051e0a2c13e801104f22c1c06343c58986211a063c31706320c1c15b868f01fe2904410881b104a1dd44b387d3078a147435085c9018e22ea2e4c51d0f4e0c64118846d0e76134c26a84270b8e0ddc05b84810aaa154c1ff8ae2878b22fc42380c7030f12f456c40ff89ea2af2041c011046209e416c808310ca218c272851d0a02290418c83171042206c412874513721dd44b387d314ce091435080f510be130c41b84b30aaa218404d8ada81eb11b402a873b09a604dc07a40839212004413c80830a0223fa041c3c508fa0adc18c8315062e0c2c04187470e821d2c3c58767104e1f0c5208acb080e139444a88bf0986092c423859b096629ac477800f030e1b1c370877b01fd020e1e2830b062e0c6411882d914ce2d6c12281490106139428e8a41103620943ba89670fa617242bd80510b85172652088250fa6206c4b385c596d6155437480d115c1020e23e8b990986020c42345c38a3a2dac2a9892b0d8e1b141fc847909a50f1611882d9078a140447084f51482206c3ad896705861a8c352842d03da149c5c4450189ca147420fca4107c3271c35243c591ca0c2c18b831904620b6427a8a411042206c41287450eea259c3e98b5116b6091402d88ff0a3a11b435084d30e76109c2e3837716320fe42ab836f82461ba438b40f5884e0ddc496404181ea010405f40ff81fe24ac1cf83c5093a0dbc1c543c5888e0e7c1e240ff81fe147c495437381ee2e42008c0111211015e11882d914821a5420381870336035406c8057133a02a20cdc5010d961f120c3c14b16b6072c3a1819a8023107c266823104f20b64008837310be170c1f086a5105e20b441989b9103a1d743e98a4115961a5416282c309f2072436587150986) (ReplayFast.packedGroup 6 0x11b400e84550b462a742a7818905ae1b1a00ec3ff0901006e18c83170d9a1f24376823105b21d1434f80f508161e9c29b846b0e7600741ff801b09122d5c2ba80550d91007618b83190dd21e7416c80f508aa168c2a786328037007400d402b8ebe20bc2df401985b208c426384bf096e131401580190d4a20bc4168745137220743ae8a410d2a086416182c50bbe175406786cb0e2a010c1478843108a13ac3d9404384620b6406786e50e6e1b844aa8245029200ec0df802917221b2427584d111be0e6c466401980320a3c42188450aee210200cc23105b20064410881b0e8a259c47280390086211200cc2d90d2a17542ef8219148206540998a4109d60062163c0a703771c343dc4133908623343708afd0b46003c3bd860108921a844b48acc80570b64118885111d623e446d828f0072016c23586ef001e1d1c3a087490e72208441786d30ece1b5435285450d4212742438319062e0c2c2be842b077e04ca00cc2d914821a5410c85d5032a177c18b8803003218040158b390d41065618b831904621c5c06787470e821b4c3ad8967058e1a84300862b0c4e1c0c0a48139032901061b9846b05b208c45208695043213fc27e85d50d961b84363871512561d64417882d13721cec3ae82c3058a06ec05f80410006128c1d186f08ec7017457e44f18a6214bc16c82311482086426784ef09e20b143638763125620d43ac49d585b208c45c08b91168e1d624cec2d904621d6c4b382c50eb210b407c8b888c67102c1188afd00ba2dfa00dc7110462006c1ff848900aa2d3405f813d058d064631781910c6516fe16185bf0d451ece0208b548aef11ac021882f105a26e440e849d073e0dc2021c01908d60c543508a0d0bfa1804021837100aa208457587b286e3290410c88028087102c16c8231008609240a48803148220843d3873b09120dc42bb480389fe13f457e47f990361fde3ba84d28fd31d8c41341d183a2219a3e1c6d50f2d1ef614687f88a0711ac42f41d18022140c0e8473d86161cf2281c9190a96245c26289d913be131425f84c70a6a14cc295854b166617dc3e187470e821d244b789670daa1c2c3ac884b11ca2354495805b13d61cfc3de89d501aa140a3e1c7c3105e212c47286ef11a91f0e2fb87591096239446a892b133a1bbc3ff873e8ddf003c235805b051e08c43d387090e8a1cec24380a5048e1bbc5ad838706e201cc5ca449b8516126a3bcc7e113721cd20e8c011122e246411884c513b21a043bc882f106220d43a2896f098e12fc25b89150bee074446a884b11ca1cfc14786ef0dc223cc5ab89b908d62d5439d80730aea1b223bcca0d12291d863508a0d0bfa246a3acc3170c061a8a38dc78d0e911b8e2b687ba85ab115400f87a083a30b540a58213037217640e842d784620b5c5c1449b86161cf458986a4824b1bbc0078b5b0a6a14cc3ac86a30c061b8c495871b133a0494227849b014d1d6634f8afd089e18bc2028b4a8e7b0b3458f473587461cce2c0865d09391c8e14882788e3b13ec16e86968e33114c511818f0ab213ec3f445e787161dec37045c58f9e2a3c0c786dc84330b6c2f08694813726e43d38b5501362822041c82f10661e9c4dc87d31412020c5aa41338dd21bb439e8723026608640e582db0d29004600888808b0b0a4409083408aff059454a457b8ae205842c1455786f610341c845518616027a2a6c7d30aad0e6e1cd849c896b0e8c25243c5873605ba0c6c04f0925027609e809c82471d1412240f586320c5c374879d09fa13fc57e854f0bc2084c2d184550c6500ae372873705b208c4091401985b21d043a58967104e1a8452086950c0213f427f8760802324244338abd05b208c4008802b0032140407a86b9031a13d4520881b0eb6259c16286a5085a1a8c07c81ec831b063428088bb05162c340dbc9a5173d063616c8231031a0a3c28088bb0aa22c3435240f58a020b640db85270a4a03d427a8a4106e7206c4b386a303db08c440d875b058607b416288210e8a00b4371892b0e6e1c545c5847108de02fc0a48b8281eb03d40db8521173d06de352882d103a12d207ac50101ea1544352418d89ea00e40c5c929148103d614782310af60b64417882d0e8a20743ae803912aa2d6c5208695058a0b0c475814909f217543728b910e6e161200cc2d904620c6418b830b003222ec27a8a411042206c41287a70e8a259c3e98039107e2dac2058b7f0b8a14845c34039851e1fe200cc6b90032148401c80f5173e1474290818b04620b6452088210e8a206c3ad87a70a4a0c5c18c840b0dda1c445bf805500ba02fc163818d036e11bc364873b06e212020c6ca410632017429283170dc61c6c41287d30616179a0c5c851097a23e207ac4f5173d02864948244807308c4147857b0a3a0b6401c8a411042208c40d87450fde1d6c4aa824516b61cca01cc231051e15ec34f852509f213d42a687c311d5006618a837316c2028425a88250fa6206c4b386a1104226e43a2830b062e0c6407a80190086171418a830709ea224447588430c02102c37d8b1d00c200e446f40f5896a20943e9881b12ce1a8411882d910421d143c487a701ea23942bf801b00ba09240c6818b02920f1438e871908151c763d3877908de1cec5a08488878b0f14242846f081515fe350830b062e0c642bf463186de)) (q (ReplayFast.packedGroup 6 0x2cc63378b30944f19a451346278cde189a532c67514c91d7e146875e8ec719b43b14bb38cd21b0a01cc6690071263e33a898e940b15b450243738b3a0dca587c605161d2d7633689e88f6719943d94a4d8cda29325a8c66916b907263348b50813b072404e41c183fe0702049c04b012527164e28034957b012c55e4bb191da265447d4baf862a2a525d6c2cb009e095a395c7090e56029c4e58196830b199c0c24bab8a3a13942a94ba9827e16525d3c52114192e96252895d13492e8e53e8b4d000e2c625d0c00901852cae2d18b2a973f0b6439e4b9b80b60a0c12249af8a4a26ba5ccc66705b21a5224cc4990f5d2e5e37787e6828305040aa4b95800e04fc53e4b91845e09aa5c7c00b076d2e3627a8692945f28bc3494b8b8cda148423584f5093a2adc34943438396073c1a149f1851a27c25c4c13f02a92e1e10586e8970b14744e04b83937220bc4e149458cde14844a28a17131d2e06239852b070903ee35280fb09410b8e33282e316ff13fc34b4ae38cca13f41c38480841f083c5714b77850e199402d82df045e1bc45b044238ece259c2114b7385a61a525b4c2e106752d861878944969f259c3524b4d84b2011c53e4b49822e15520d2c27b034a09d2531c5d50cca298a5a3c7e310622b5a5a0c46b16212cf60908a4a8ffb199453f84f50ffa20745244b39846e262a573c47315ce27a2598c31b0c061aa24bfc15b0b2907de190829500422cc406f80e305920d7c34481f712fe0952598c29504ad2c861138644963f16cc151867e893319d43308498963b222c58d88b2963309dc4a08274961f19ac351473385da0bbc013460d8d261a5c2ef82dd0db911564a987670e661274252860d0cba11d423b84548e67254c3b3873295bb1e6c419447b840e0cc40188622820311e423d40dd89ba1a2c08080dd0185136626c84d301ee033c56e4b0d8ca2175c1f185ca824f1ae45868363024e009a586c6b9044a0d8253ac18f0aa6155422380d3127524be351842d01e207a449547a5919622dc53a88a08f2724bc11c86c880bb19a402e811f0f4a282238ac3e90f261c52585c22f04fe099a575c45109e6255208fc11f09ee15520e3c651038d09a62bf867504ce09a40b28079109915fe47a88a90ce615fa571c215127505be1b5816e95c314ac3504acd81c2030a1a6c2f5069a038c12b4ac584ae096c15581549513114c54449558a42154a214c4a30852128214ec29d06422a6a051c0790145062e0c58954957b042404a45ab8b56269a52fc4730a3212721cec00f073914ce29989ae949b11cc52649cb80e2272a526c52b09410e761ce83c693e313d43af86610d8527ae189893a93d314ac35249db88e6146425049d589ea283a4cec6b10cfd26563368b76831316bc0c440f181e203cc352497183f608b24b4ca59094525061018180927320743b641ef83de079c19d4935942e128a497c23b08e21eea401c383126d1f7633a8751137227c23e4c66509d61a5a3d9c46d09d612123d5c21708a618d23cec4f51481061616f830f045e09fc41788350e8a1d4436b824304ce06143b2477b89d614ac1f08a528ecb0b7c19d430d8cea08bc13f830d00fa09a20a5c14b17291d8e299839f09391d7e16f866700b613d412287451042294a1e0c46b00b619a40e882450e821d243b3870b07811d1e02d87ab13d51b66236866913d614ac36c473d8cce028434a471b82fe166238bc6090dd101d6337831d00ea09a2381c4fd0d251bc649a824483d707ac374434584b20d1412d46ef8eae09aa2bbc5770ea918ce23686328da7148c5c2469f80fa1282174c6cb0eca0ba2319c05b03350c6618c8ac4803714cc00d462b8a32288a313c30f04cd16fe2fe8a9c837706ec052457d8cee15aa2bbc799150d0dce1d1856d06e514de33a894489e311ac1c28a3d144513463d2855488ab161c03b8b2488571ce440d43bf88d61ebc4a086c28737148440943858ce227a21b9c5f5125d019e156806704ad0dc601180210be10d9633884a3062f29642c342fd8ce20e8c2d0800f0b0e1f741e442d796420f220f6c2fb05fa009a0e8c46b00b61eac24341c78cbe090a0dfc29b04e5066e33482d909d6065612289710909024e0848092832309a40f7826a831305dc15181ae8267014411a8244824b15b449c40f58c26164a02bc52b11e501561128364808711b426a40418032219a00ec135038e06fa00dc601073e293200cc1d10022152c00c89170036131c25f84b7098a08c416c801d051e210c4228841008614d42958040803b08c416c801d00860154410881b0e8a1d6c4b38039058a1a8c42280f90a5607b202ac2d90462290402b84eb09fa13fc3a08039108a14d44ea401d803a015416c8231103a1d745208695043213c416285df019e066a02bca4109d6267202ac76d0e79006e48b801905b208c42a5869f098e12fc25b84c500aa0a3c421884100860dc420585a31042208c40d87a70e8a25bc3ad896701ea153c00d8b7f0bbe1d8a02ac23105b20c2c00e804300aa1d2c413837080ab0c5c18c82d904622d444aa824516b6052402a880306e226ac1c240438a6610a421089db108a168c00780390e360f2200ec84311be233429585a3001e015c410882310361c243a2878912de259c092401b85b21d143d3869f062e0c640c88995081603d4374879d0036) (ReplayFast.packedGroup 6 0x81c10181fb14da137426d8c39064612fc53684dd07ae166c25984c30cee19f45498aa306d203840618009076e1664622cc1b188930e638d832a986f0de41db471b8966130c33e82770096025226dc08903f6081c01984bf09b514564918605123d136e18086770c910c061ea841108c904462d7871a821714ec01a40898d161a0c0448c51189a0c04088810b09b60e4c01a84430b6216b428a411187ae022418084dd0222145c1838381006a14fc29d8c371232315c5fec6590cda2ff261bc3070b362f2e2d38c368cf30e8c4a84561809230e2044c1fb0406081c0178c4d060e1a0c2cc80890cf20c8c6218c010b36315428b8c470b6a0abc62b86bb0a721584263836917960b2c6298c191041315e60086a5105a207448c880b18413156180859b09ba0e4c2da8c468cf30f5c33c4c5390161a5233cc59b0656313410182070b3200bc18083070b6e0e4c15184dd04ee145c33c8539186d19e601780330956151a044c6831802313410182070b3207ec017803318a20c040a283070b6216cc324839707261ae435b8679004a313c26e832b04ee055428b854704aa02243f886a5002220bc45388a3116e22b4439883d0f4e27c23f8c66b12250e4e1c9839700121fc2628c3d508220e5a627c023004a0c0a626c3cf06f20e4a0a2c68b0289103646182df110105162068c25028a00d25e5c8dd1246247c47d892510a6228403c8bca989712a41db4c258222042c26e868714d9051634383d702891cae10b88c2828b05142068a6d005e309400580070722008c06184dd0a2e0c1c2cd84b3186d12be46189151212219c4258b0f02f32c4c39141598e5620ba0a2c207028a0f3c0bc4145881a29b41018207005e002c003859b0722008c0128145018613743418179076e14e425785a70b5e05644ab8a89951231264058918951322bc48b8899122a242446a85f71511311e4338913122a22645878a1b1635311635286a3181617f46064c438cd619bc44d4c418d7a1922600cc01123105160a282018222042c26e4145806a266c1008144881b0f5c2064c3f923230f630b8c3b802222ba61cc0df018530ce441887b10fe221c5e78c32940f10ec324440d80621a2c01983310016001c1c88023081a030c26e86870a2e14fc50383070b3630de5488c1c936708c44d94c3580160e42619c88310f622141b98876986315b42c14c2f91d611ac47c4c2d91d215b44734c2b85e630a614a8254984f22a423588a6984b002c611c3d7072530863498bff97fe239260fc82f0d4930763528c1b905e30663f08c17922a23cc48988d50746187a60ac9150c0a244a3b0c91715221d8441787e1122a23cc489837311a9304e1558254982323ec2908910981f300c4794c0d9216148447a4c0b91f214844874c09923a0e8c46d4a918cd62a42603c9150ada244a602c5f7146d300e2908908980319944724bff89ea24225fec8f111be23e447b84f514c52fee5fd86750ce623d25fdc8930ce2226a5e1c66f17852fe648f84eb12010c16011802506092fde08b855501fa029a5fac1630c0e160a516c56d14592fce191836689331ec43a78498829f283c240846d11dd02360a7808c95e302dc5784bf185b22e643f4c7e905892fbe2708bb296f30ecc006433d85be0cf208dc11b16f12fb604784b096df0c945b741dd8c96190c0ee822897d70a5c54d4a9d842e2a72389c2970e250fb61f6844308220dfa5f4c2d3018e1db440e896497cf03a40364be5836206bc0ec822c942b29f4036802102a908ae0ec822a886710cc1db495188d619b450a492f83f208aa38bc60b0e2d0a7e14f89a88e2705dc13b456f89d6135a179c2f312a1035616f876f104220bc3b2833d1262294c0e5892f01aa1c4a0b4c7510e7615bc0b44be382fa09ca5f0c5ad1339295e3028a5710552f7e10b85849603164c5808594857f20bc41687ed0e760afc2e64bdd850a08e40af86268c2f199c44046158c2a185c01a42e9839e0ba2285c5a90c320eb42cb45098a1614240134bdb88e614641c24bd983be055a503c43d0882281a5ebc30f11912f56333804087bb09e449c8b72802716b41ee84c900252e363328b8c96c309dc2ca8b610b252f4e187831511962b5445b44478742111c1e44bd1861e1aa25e7c7e3106217f456b4bcd82ca16842c34bcb874619c41b98a5994b212925e4c5af0b252f1e0048094978b13ac349421585c2085419d47938f261eea517c22506d110c63258645088a174c5178552830f10c40c34bc3862a08dc1374bc18d2619bc5194bbf94a2271c5b9408d82e206ba026c08d018201325dec7bb105a1aaa5ddcb731773271c4c6461192ce1dd435286a109a607cc2138610976f05f41508272976b21cc11b8870885710ac34948fd850e0c2406340ff81fe238c27588fc945b262c51644d1824213445d9417382e609ca378c6f10a6d2d86086894894cb081401a47938cb61e4a00cc1830031066e236819a87370ccc1cd4a05850e2d820c2c66f030927c633489f08c430a0c532461f8cd6281228ac61f00661882288c511004614523c9c65f0f252d3e33a8b4e8e6b19c439a419b8462066a1cdc66d0735010611e804092e719a44b944238cda108a5b0c66d16c118ce11886328ef719b43bd47478cd21d1a3bcc6710ef1074633481d0877f19a41df46db8cd21b6a5d3c66d174d)))) (q (q (ReplayFast.packedGroup 6 0x240448299078614e41eb8397057216bc65f8599988631f462b42b9804a008c60085b702aa19e46278ca1151229f40be85990be60ae233ccc49176e306229cc3c30532145c00580090a720f5c2cd8397183600942db8155004619e46278ca1151219f45f14679976e308c5444541855209521e1c299005e30da15ccb5f0d4d0a6628b83810b36042c6608c050a82300414c85b50b5e301c5488caf0786315c15c86788533166c48c800b00122fc414c85ad03022a440df8c3c853330041c0891918920e5c5b88023004a2ff40aa82990b1a0b2c34a88210f4e319c50689168a8314fc2a08034980b042c28b8379001600242cd838d0966301460dc5af183632e2602ccc10b6e0444261881115be261c61f4b71879e312456f801116e2326464d88a5180a22b2660c4410c45321612b8c848407080c4634cbf854605ca65ec89709ea2242610c5af0ec12fc61bc800b0222166c65c882f105a1f8440e8bf1189230046104cbb983632aa65cca91195529f6416881d1232245c48a88811952230a255c089020e002c1bd868714fa1a2c2d385b30cfa32e413a8273021e12ac0c080330a8d32e62cd8ca699672ffc34b4a7d8d06041c34380890d16002c00485a70a7216cc2d88517097e0e5c012867d098e05544088a7d04ea29bc6008c070cf3235447288f30cf2244a4f7c89113de210a639cc73115d231646286a097af1a946598a0d17ad32de46189c1113132d62358384886b10d422086489967231c4e0889c820f1a2c0834cb188a624225e7c8f3122e305c5e78908995f31bc65687f10d4132b6416881d18a62462655cc6f0d412ac650685f715612f5e5eb889e99530b7c55f4c238cfa131c53e43919122199445041078d0602246118cad020e16bc1c884b3190b0f3c634cadf18752a261e7871b19550e462d68391004a169c2d7859b092219f412c8b89037e1a1c5444c198b1a1c6c40a4aa396562452182c10f0129041e6568c230112166c55185b10b6631a42ab8023082a30641828677098612cc33e8c83020e0d8a641c68715220f3c606801104e622b445888b31152056c6424c198b6231a401285b30b36320c1548491096609645c481bf0d0e30644178c151911320e62784910cfa095a606ca911952280c641881f0c0a3032551ccad18460f5c25986870ec3303c3b04107820e2a8c26e4cad897e308a655c8af00822202654c82f0fc22c74623c899062a311a653cc7d188d3296472890909ea24621e1c8a5116e22b445888a7116a0f0c4544ca3991a23ea650c25b04aa0ab40364bb997721cb264fc72d138e294253bc16514ed327634b8c5510e6294c4514c7798aa1bac4394087810e00d25b3c98d16ce1a82633c92311ee24344ea88e8918b1a9463b86051189205640a8c671165326e45a8041110d326645980411109012e025800c992f22dc45684f5114d2316458830b1189043e087810909b9226e44d86a098cf283445a4a039406294463388ac96cf2d9c4644c9591ee1ebc4274c938c6a072c31743c388a60e8c4ea896d07851bae16f88a281c30384375457f9152224c45e83090afd324603c8848991f239c46f83851199323647884f511bd322e64588908e571cac4334c8b861222ea644c8af190f24cc44c489b913617f444f85451169226e45885451135042e29e810a976b228c187888a940722f450188c094df29bc5da4c858a42295a641c8f7121a31dc4d24c81862a224263fc8b7062a228263ec89918f70c544574b5f96be22ba63cc8b70616232a63bc8b30616231a63ac00702a931ce18488c298e331bc3518a1b18e131be63785fd0bee246a638c6a3106225bc31a891d11b623e4515892098df2474302892098db288c45c4c6b8552095a634c5b10721188647d8889114218844294c6795ae22a2632c507004d318e476846b11f53186453804110f10a6612d8255053201b2198c0310661317e454807910790226343808898ab0b641698874989b22bc39688c2988b0bcc12b408981121234622433180660cc2622c683011210541cb84df0b6216b43f889191892300418386931036259c617cc150d451cce399825a81131a1c0444c2594362c3a26dcc2f08d6136a5f8c9231142247c58d886e896308c45f84093896212f40494b1d91622c7442c446988d2110a60ec8b10bfa22d22bfc8930afe21825b8c8a917aa21ea26dc5d511ed080e45e88b9118a0dcc464414584620b3416240898d161a0c0448c2518aa0514101833109b612fc6128203189a0cc238dc66f1131080e25f82030a2e30941838b7107ae1c6c2d787608e37312456f86a50b1b20c4180c96f06010f5600883cf8c2e2462180c8d5122a219c4848b2b122d080e25f83070b36080c2598a9107ae3112101c323184a16b42ab84dd0e3600d42c7858d08861044234414598aa3094183859b06021af40a283310066081c10181fb09b6192428b853907aa2a4c1e78c1c98bb30543554c5b8c42287435543cf879e16625e5c2950fad0c0662a8c25028a0cc4019820703f60c0435c86489283011c006414581120514183859b1282145c1eb84b3179531663bc882e928330942d885b30b4e155c4a0871b09b931560448c25065e136c61bc4bf18990196032800c879f0f3c61b4c4d806612cc2a34c39811e00320bcc179131930960188c2489b702241838033005e) (q (ReplayFast.packedGroup 6 0x4fc5ec815706d2078455d495981be0984452c6b70cfd1d7e13f8283107d183e45d8c8b156a22422b0c75f1079113645782311101037e4848913089a037c548444d81be113448c40df81be300425d8560889b037c60088e5089a13d44a088f31096303c0418ad6889b037c26488a482470a3402d812301a90b4611b87bb0e9e281206fc91301be1a1c30741df8092095c12c8c4f03bd037e06f82d1055e0a846218c3e85a309844ac40df84c2256a024c04901be01b20f4c12110321dbc3e7882f0aa20d045b5855b06322a5c16782d103d2113449d4af58cc2251e4a3825693e326ac4f84ab5850e031a554c52117712a162d0886684c31a0c130408f811e2c6236dc8c3115e2204472890910960c2c36d4a2d96261f124f5c7c3090109861308912937b0a04147883a91672aa4459498b931626d22b0c687194a15820b4c8af11ca235444c88f3128211ac18a83a311323224417801b02d107ae548891711ca2354479846b0746293c00d853503d5208e5ea88808ac3312448c86931046245c46a89090ac224524a0c5fd122d227645b88ed1222214c465888918f21b6a130c89d0b6a0984137859b0d0e12fc2598bce913b098413784c10b6d1ff60c081be824b255c4c3815b060e309409242619232098424a826f122e239444e85b511aa1a1c48a87fd13bd227613784bb0b6d16264a087d6857707640ed825a84c3246444e8c0104de166c3438c07152222bc48b88e5122a23cc60a846b04c216d446a8c1707461f7c00d8a2d05762a12130c4c50b6d05a64dc87e102d2128c130858883d717f445788c316be0b4c5df8a51193e2a142f085df105e20b427f87e10eba1b742c481eb058522ce42f84591175227648c826f0d0e2272452c8d5122e23944848bff181e13c4479489d980220ae48b891512122ffc4798ab5174d09be343826e8ff72a1c03c828911661ee237bc13f0019140e33583a313790e5e281886084df244c1cb826f0b62166c48a866b0966303c60b8a1b15550e5e489826f072e183e48c8c0114b6206c4b3891516be2c3a1cbc919180209bc2d9859b11ca2454457886712122ffc60a866b188e0044150860f171a1a5c1658257009e176c5c685dd0e3a19ac36e8397105e1e9c3f084850af62cea1cbc66b072e2aaa307c66b1042206c3f089671056056c4f5426f897e244c13785b10b3612dc46a8a9111ca300460388f3182a305c5af846b07461f7c54287ba84df277425f89130b6616c42cd8c0104de16c460a88d5054212545488c070b66166c1d188e508d626d43ef87e50f32128c0388b1904ee001c09f8c23092f22bc57a888084df31f413743679902229a137c4951522301c600860f04de217446c88cd114a223c2358b39163509be4da87df0fce1f8c3ab88310d5609bc2358b7f0f7509be453889106ce08dc13784970ded183e24a8a91176e2fc4307860508d60e8c43587fb11392fc630288d8976f18144744b7f915e2dce11b88988ff708dc4c58bcc8fd71fac3fd47e9846e0b4c5b983090fd1289e45d8875144e20fa5b8c43b07ed29c64868121109d077e0ef8a7096d30c2429b4abf912221c45d9883a8a0f10fc21d8506956f22bc551c2d311852a761538c4481df03bc1b74a8994fa235253fc4930fae09640a8850894fb244c4728cb511e5296e5ff8c4c8957315434a43d791ba12ac1eb4a5991f6328c45e872d115128ae47888fb1152031c45e49eb84e60c1c35140e581c6039412b49c9907a20fc396885292f308c439c48b38eae09b2458c46b11211fbe2f582f70d391e86003806c8e2f21cc4c68874872f1494293871d0e2e1b741cb86a287af229439688b886230c441eb47178e3a2bf2108c21116d119f61738b7e828307540a043d785c627aa15fc82d057e0f5a33ccb6f04e912e625c88648c1f22c430288b28b9f1fbc41844fd89fe13f436e42bb903a1fb415d8abe88b30b4c54e43c7810a003216ec6cd0f420b72053c0fd014d03ce16c82310585029e07980a685bb0f1c1e483ff08b10aee16d82dd0576173c57e45998e2e1b722b0c96f14fd12ae25588dc8a732adc529450786fe0032255c8cd09ea234a246c9c90d450f5e40e8abe8787141463242e585ca1a5a1cbc60f0dd10e3e3028a5a86030aa43eb42b98602208a044c2b9011210541eb839680ab141c2b3856500aa009a1c6c86111ea23dc449816518610dee471845311990d9e42f816511210ae62468088853320b440e8c4c834b16b41cb41078ce2041a088c415072d043e43388d515462422083ca2b07462962070ca23122d03765348c3a803321bc45b888915be0062044c089020e0024005837b06f21a1c341829909ba1a2c07082b901ba0f5c1c98031005e043c48c862312f204442d781a5181e1662088c59b0b6e2dc44c3811081bb0374628857c857303841bd800b0d1600241bc838d096612fc61082b88187030c2b08acd00422b1215cc4b30b6e0ae4018802f021e188c088867d04e90ae626e8561159a19f464240e186f6002c34584dd0b6216cc2d380e1072600bc087818104f6166c2d985a7194d03862d385b306f6002c34584dd001203742cd84b3071e12fc07082b9005e043c0c0827b18190ae62d385b309ba166c0618561159a0084562867d1905038635c867d01c20d8c1b381db004d0a6634584ab0a2e041c34383790016) (ReplayFast.packedGroup 6 0x24d2317c7990945183602d80a089fb20743ae8a5b0c5d086610c84fd0c1910a647188bb10f21e7c42141d58dc21b74364842900f606420e1c1d5038517ee2fd8b0288531ba4360807b085131ce63988988e7f0484420469f82e210fa291c5230d3d083e39f820e9a0b229c063c0c711d9340e1bd88ea9a03242c47188d3196a23c267fc8e3141223c23e3c9171212212c433872b0f8e230a3f5c11713f50ffe20183ff0aa518be67f88888b97114c2e587eb0c5d33fe45b8145119533f6090884a99f70df42c84caf809e028e05188c297cb0edc2c84123924a048c4644b6982ee2f9245ac28b106d227e16f8cae8933208440e89b90932263a428c8fd0ede1d445b4412390a2227c48788f9116a048c47e40a39212212c44c88af014623ca050c667014133e65cb83a30cba2a1a5cbc3a30ce205941448079172e2f1267bc17705462d8454d4cf590e6229c451888b16ee20f2667c43906fa333a4a4c5af02ee0a8c5e4859512922a6a0d2c0df034a022250aca150fad33ce3328bba99e30aac4dd4cef8e560cea676c6b9049528d60be859693cb279401a4441946a1a8221ec8cb061e228220bc43d088216420d2c417034933ae40d8ce992ce32da206c40d0d2d339e0fe81f90b2527be4f788de9617230444b8b0b10fd266e667899b1292164a672c2070c45173e2e585cf0d45338e46f88e31176270c4484ce186fa003266fc3ad00250fce1d883f283570abc0ba821d03553376358898299b7233c46988db174e2362669c70f19a52f464728bd1121133666008cd8987730ec4404cd99056246261bcc3710f1335e2ca8591040a188a66ac5af02ea1652669c30f143d1aa629086a893770f4c0d846a993761aa2668c8e511e6303c5614ccf8b2a29942c84ccd876e25340064439887610e42c8443f8b2610fc2ca4bcf8e1e2f3a5f8cbf111ad05ce1518172999715b42e64cc98b3e2842325c3f1083114ee23587ae869f117c29d864b044a0d3c1e1856a950b2a1446a4ab58b662ad42638014950b2a144894cc78d4a271c34a4cc599662262661c1e102ad32fe03c883e81c7038c1b448b19162224a36fc22f0dbd32ce18788c2995f08bc13f80a09937016c1244c998506287a5dbcbb711cd322e5e08898990b204c641c82d103a296c48c4c6789ea319a367c2cb0d9d3206326864303fa08a263ecb3d0d4927c627a89f098f313d443889f1107531c66008cb298cf319c46149f193e2294a633ca53110118f631e81b094ef230c44c8a7710cd319625e86da98af255c4cd898698a32aec48e88690b46235a0b9c32702e53096612861e943f287c35140a181421a5a3e1c7c31765313e35c85b3130125064a08ad69897199427a85210d4a24f45044c478f4e284a5e8c8c3113224646078bd11095311611d86c8987b20bc4dc8a88936f11ac4db4bd188d613d45234a438cca290a3ffc23315dd083e229820e8d5314845e8420f841e18d208ec11d0aa90cde41787ff0f9e156435483370c69037e34580de987708bc44c4c3791be238c45d88ed1122270c4e38a5298630bcc1b44ae98d0e314a3a6c23715d1028e090828707821d340514c238fbe2f12610c82f1372265260dc2ab0b6a19fa60cc84b11322bd63d78a170781290e4b5881d0f76290c57a41938242064a606c15b037d30161188bf497fb16c446a4ab5855e2ad25fac8c30f7a212a53cc64b14f219125f7c82d13192f3e146883a973717d447441eb8d5a16cc0f546df8cd22e6a0f4c33303d1182e30586de857f175415f460d843218325c5c665171514161178504811f001c047456f88da15ba0fbc2ef03ed2bde3348af688ab19c422a4b6d952231c255ac6bd15690b4633a82d0931719c44c541258cd60492527c66d149d2bd632a8af48ff719d43fd4ae78cd22db21c6cbfb07191bc63368ae6803719b400d44578cd6115a282c6690de10156282805494af19ac52b405d89ee01725bbc67516ed0e762d0839c8f7b19a43de4a258ce6289233ec6670cf9136e23e84da93ab19944ea4bcd8ada2fd24dac67113692f163398bcc973f19945e24b7f84622e7a1cdc2b707352aae3358aaa94ef19cc53b47ef88da2fba149c66f05251c060be87008e1f0ccc38746b38d661fba4e9c29513a5181e21e8c4a8bff1b1c36e892b0bfe1b0208cc523023215522ffc5ff02ce160a0b5c60702d630c25b4c3c111e52cee46f88bb10860f0444844378c9a10dc23240df8d06037a59cc48b017d2ab655688de84f31cb449c8278961f0d5c0d94abb957616842ce886c9577236c2cf885c93ef11dc4fb4aa992ba273a378c05b05061bc24acc933112d1c3e3af8287107107ae159867e82d313d455440c79916224445d8843050e238c46f88bb1122210c06381238e1e0f0206fc91901be12dc09180df180209840f586bb1226131412588f311aa245c2ce8671115e226411b816883d7048c06f8913122e131446a859d024630040f54577853619fa1e0c237050e2da2091c0df12b209f447281230542131415482b1096e29bc5fd88af113223cc440884b11aa01e416c83c08247037c25b88af122625642bb829b18aa097460088e511861f6c47988810ce208c45af81228aef22bc48980df12b223944618899061208dc2bb40d58ea203522bbc27d11e611ac26284c711aa212c1d185770a6d2ad611381b10366))) (q (q (ReplayFast.packedGroup 6 0x30d456241f194d622544778847117e218c403800f169e048455241e9812e02043418d0883c71e245a54017802e020434185a7097a025c4ad88c31212212c47f81210a3a15540b4cce90f9502062d38017097a025c4ad82510102341c07e85a712b6230c25e884b097a203c04b8d0718022264472830f024205a45c288fe82d320b44198835103a1f4c36b82e30d2615542ad834108020d0c28e85250a4e1b745c3886281fb214c46588a1120e02c6090851d14962e12040c2510b4e256c04b8c01002e12f43458081016220844e48c4d10de232c45088b7101a19bc0f484bb07ad02c648c88af18021d4424a88c318e6203c169872d072209e44f3881b0cde08dc14989670eb62ee407e842d03e102062d3895b0d16094404b8017097a325c48c84f5010222ec3b682d3103a31c2040c4f50c1e210a00bc097121223cc2d3895b01021a2c04b8ad90d0a05a44618a931132270c42588330fa620bc4dc87a7012e341c28782ad0992005c250855500e20454058804f11fe18e4472416981021a2c34280971a0e169c4ad8ad904a2230c063ca93024215543e58967018e26fc44940c781322f42040c0970b4e256c04081e30992031c3418ad9109605a447888c1112e2bd4456416990962b640b488a9114e222c45188ab09c2291a0b4c8c315b223cc57a889102422bd444a839b09c2292a063c5a712b6025c0f184c9152630046828251018e20f441f884502d2214a128c0971211031e6008bd111f6323445e88a9101e09e2040cc731526194c45883970a1e309c3418c6304a2020404c8289018e11ac27a827911790946478846b11c5020645888e518c6309c330865308d611c427a88bd14b2327c5dc82851042149429387510101078e04b85a712b6078c15689f311e624246008c73190626920f1c097099504a629089a512ba2b0a04bc5a712b61adc26384b70aee282c33f84bf04fa04a400589e107322a4c04b86850d0631cc287879f11fe23cc4f083990a5609344dc882f0d5617cc2c9815b03c509362958ac283c71ee43ab826d1131025e2d384b70d6e15dc505812900162a4c4f083990cfe09f425f84c712b6025c309859302b605fc67386450ba61a1c344850f0f3e24640f1888d11262254445852b19e5078e2878c7312321e7c5498b7f04da20843aa879911e6128c5cf8806812f169c35b85771132169c35b84bf12b615dc5058129001627840f1868b098e12dc48c832b18020ec41be8009012e19fc13e824d0be6186c01a82ed01662adc177424d98e627841cc859302b605fc5bf87fb19ce208455186450ba61a520f1c6b70b4e131c25b8577141612fc094800b13c20e6412680090a96256c44c82510be6164c0bf8ce7082619142f8837103c63282128c50f152614f44ef88c304a20c3c28f4251950e2b0c2958846849b04a42d386b70aee282c00589e107620e6426384b70012025c33f84bf0a96256c126825102aa0aec0f086450c9a17cc30d855d0ac615a401a869d04b61a2c2878a931132277c461884b11fe14ac187895f150d14f645d830f0a79096e549832b022602cc48c8ab704b62262094c5a70d6e131450584b712b620640948ba90b4e1adc2bb8a0b12b612dc26289e110330edc21980331a2504a62d386b7141615dc09489e08a7b2a4c44888df155a2384526851f92ba1a8a287ca9f0a3e237a177ca9304b7096c4168bb484b71d7454c88ae8253169c5a286b70cfe09f42bb84b7098e256c2c885950be61864532815b028604a412d868b18e62a4c44c826d0ea220bc5da42ed8a7a13742b3811284db2a5462f826c84b7169c35b84bf12b6131c505867f000e143c60084b70aee2a4c13e868d04b6013c024806d05de0c1c351882f0f4e1d44176851f090a246444c84eb04da1cce40388ee8c731ecc48c42ed91222ab4136425b84b61ccc17686388a1f143c12d82fb03da18e62308c808a1f093c03680e90d3904a62f985a70d6e19fc13e84bf0aee12dc4ad86391a321a144c8850f025215ac28b8a93115e2064355882f0ea2275c44c4d198ba6001c1b88ca10596078c181868b1526300448c86951036259c68bc6a30d42015c68ac895061e22fa689c61903b92a7e28f8a9e90b321144788a2911791b3647d88df0cca1b323fdc83d1152216461387fa96ff2a4c3a889b913ae20f44548c27150d275e40c8a948e7b339c4eb4391912e22344508391107609e444542ef85de0b22323c5930c8e339c0bf46eb96fe1bac39e4d118d261a5c1fe80cd05d1343e44b851d112934362aa8908976b2a5c5da86a29a1701e433a89da89cf002c09f8b00823b139c08e4d0991ca23fc27089089a0f03fc483891109c223b2644c88111fe242423684e109a11fa62b985e28f0708cc2f185750f751c962d7867e8e4316bc67b4271815606fc13887d68d9b224c45487e911790fde5b28c88874f10e41fb407f8d9a1e0c2358b55093a01fc00183a6844306c40d7822102ad0e9628f83a50909147e236846b11dd11d60ba821d03610e9607f84e1120d05b654d817716c100b60b687210e4a1b1401684750a3e0e9424e40d58cda0a3418780d5140912a629f84a919ad116622c8866916722cc4754b3b8d1622ba581c5db0bba1b82381c5df0e0521ce62a88728ac322b42b08872926b16bc50548b3916623b23cfc8df114e22445568b3b0cea) (ReplayFast.packedGroup 6 0x11b426983e50b7a230c18886a6828329c446340d1818e23cc2d3895b00c627cc0228919097a3004068868b1186212c47f81210f66155402787cd0d9e095a068cc011186212c0c98c4c818f27cc48c85a712b6025c031804513e630040638909013212542bc866d0282208440d88250f4e26e44b387d316d62b5c4d281f3060e03446718987153609c2068c6d30aaa19b456189d514122ca4068807f061e0dba0a0c5a700c627cc0228c010d2e0b2c04b80c71212095c02780ab11ca19b424a8a09136e312c3d18399060e259c4c381e8818f09442d3895b1186169c4ad809700c627cc0228141092a05a4063883a82d3169c4ad809700c627cc022814102d212542658c01031a155409088430cda2ee441e81f103822fac0bb81730652142c01a41f182f62d8413941c18cda09b43eb8987009e0c1c625418d808a27cc60080630f96259c3e6881d0d2e2694165830704aa2a6c0df8987027e09b20b4c4951802214c48888cb114223b4090866d0aaa1f3c3d389b914122ec4561804f00e20e6412c82570e2626c43ea4141892a09745e84045812e242425980450a4223ca022c18d0966130c2d389f300c6025c4ad81f1008a034e0e08852808b169c4ad809700c619fc26184b3031a07c454984c1002a011411e81690aaa154c0a0882f105a26e440e82010d2e1a4c069840119fa223412782b705d1080632984a1109601e444c4141902626940a0868b1a2905064618b85028105a62d3895b02d107c645e889310b2267c4e0418d858e0112051c66d1749011604b8909096623cc2d3895b1186169c11e895b012e018c4f984c3098212cc051804515b2063467e8554831b19b43e787cb0e1226e44b386a5060e06fc4c3817b00e21f5c526804f065501164848ad908fa07c402288bd11262164064c99f170901165498ad908e6230c4078211031a26e424e839903d220b441987b70fa6134c26a85550aa60fe40648121008a20ea0f4ca930d4217cc2c8418d8f9e20bc2aa89c30283048441d40a38986169c04b895b0282063430c861b0402002c05180348383232c0f488a081471f6425987d7009e123c34581c10145080626084b30fb20034580817b09ce09640ebc68b195d06363ec84b3098206342c985910dee181c1db8255006209643458acd091e13720c6c4b3001616442c98379076206342a387d914fe123c34580c309b906363ec84b3005e05fc0e0848f14fd050625984c10b4e050467d843917c9050626185a713e6025c4ad85f30982155c53f804f0d16075a031c0970b4e256c26f8063053627cc15d84c3098212cc16787d905da00c40a0868b0d0e070410085f303ae29b40c641d789662b7c0eb42018b2616440bd8ce083af280c41788350e121b5c0eb89091186212c4338723115d075e429886f1222232c50088dc83830c1410089868283018c14d82bb059e1f6417685a70966130426189f3012e256c56c82ef05f62d84194817b001a1f5c034868d168a184c2f2837d0ba205040e081d704a90bee336829b037e261c0bd80710fae013c17d870512ce1d9c35084a5068317cc1cc859085f70cac1a084e510a621bc17d88ca8683230443282fb10910cae42388bf10c60bee1488a8285df23c447d84e511dd0bb6031829b05760b3c3ec85a70966130c04a8c5704ee18640bd800d07621642167c063058f169c67b42bb80c60a6c4f98097194909b63eb80471429018e04b826d09662ffc04b8063055627cc2d3826d09660aec683868b192e08dc4ad8c73097a12ec00a88531222232c4768287024213cc27b866f059e1a8c56385f31792056c1338751058e1a1c49142cf919620bc41a87510dae1e945538340858f1dbc41785510d460b3c2cc426d80c60aac4f9891904da130c04b8bfe857732f4450426d9132169c4ad809700c60aac4f9890904da0aec16382851196139434588be858f214c272868b108d0aee47d84e50d1623ba0f4cc1103d22702136c5a712b6025c03182ab13e624241368ca31a0a325c27a846b10a6232c6088af484db169c53982ab12b6130400a824f109609b445482858a4207a44e1426d91e6270c50e83c0849f20fc45e88a30a4201e44e7882f0ea226e45e1898f02b60e6431e85968423214c43789111196228448388dd11f60484685800f00f20b1a0f6c967170907a6417875113720a12031c5a712b6025c26f81e903da130c25984c1049e09b448484b31526139425984c300c620fc446885b117a22fc14480790a421a2c40988a3105e1d44149406389ca12cc261880f00c6224c42b883b112a14840bc868b1115018e27c84fb098212cc261847d047a23cc022c30f1386148441788350ea226e436b8285106e21045ee8211078a1b8436e86fd0d9227dc031823b00f62e4c022428595662812136c85310de244446588a1182223ec46e8bd302420a1c0078079169e2a92127c1e909662a4c26084c30b4e256c04b84df03da09b400589e102aa0e641bc83b1004a07842498465009e191c2f98909049e214c46588a111f60a1c354830f0cc22512127c4c309662424272824f15b207c2127c4c30966093a136cb01171204fc0ec81e11502278212dc00b1601093e34580a283e3225442388bf1a2a0a1c0f841ed8b4e256c4f986ad0982096c17d824f0d3607b464084110925096e356869d0bd626442f480690926)) (q (ReplayFast.packedGroup 6 0x226403881f112ae0954191817b045607841b485670d3903be472886718020ccc24188f30ca6006c1dd864f1212132c04c80ef166507a61dd8a691802120c31288e503d212dc35889090e0a084438a41e9892a277c24188e51186300434288af0c9e114c0f487158d0623fa0f4c2e90a3a13840f447058a96037c2738d0906e51bfe290887a8df301e414487af142e0a4a2fdcc21174d03be22985a3174e20bc4188833137225bc3e98b550bf615643a180ee89e3146427846478b46191a37bc94310c51bd6329864f09c214744628add09a51b9e39f88b88907120c48b45ff85522f822e6c8c9167a2632241cc0114d21a0c2e68909090616c425d88f315b217fc264884a8bff1ab42bb88990d0a22bc34188ff0ca6193c04c8d0b082626e43408045105e305450c448394d2300434185cd1a12242434286ad14e6120c25e84e7109617fc4ad82a905ea038c34e825704aa03a45f38513000e00940aa40e385ea264431f80e304ad17fe32788c316be31f2241c8e518021ab45348a7310ce173448488d50d06342434288af11fe19a432986510c9e23cc2658ad901320ab44e680450b36244c53e8b4107461ec43da896b0f6e1f8c02184d30e62161c05c80bb084e058c3748b250df20db402f84828b9b23946008a690d0623fc35686510a96025c489868114e6305426288d5150a0e461c889de837319442ec81b90b991606586864f0ca2160432984d509a606f405c80bb084a0f9c2e685d90bfd1b4e2d187aa86cf0c1c0f883668d9f2e9c4148b2a8d9718fc1b446a98d7625f2323c7ab105229420f1c1e30f9d18f632786510b9d18c61db8433134518be317879685bb131435f42158ede208410a82e305b9186e03c83a88c1f13ac47f45f5977e230a2f8c6a3138e12aa197c03100660cba2cbc045099216d43898beb02ee2d340868153065e25c41038cf10b2d0dce48987f1122e268446a41a18b5e16cc0d08681092a12fc06f850f098e12545fd891711aa244c425891511320e8c1b9807912d1068625f84c7055617d45a681a10be117d62d78495097e2a4406f85b3130e0c1c3408c6f0bea30f435545f1892a16bc06f850f0b6606fc4ab830700e21a042f885f58a5623fa2f8c49515221284637895e8bd71f3c3e687a7103a18e45d687c88bd3245c41987d30bcb288c46a45c18bfa2b8208cc1190aa602f420e87148b3322f443a888d077e20fa2b7c84b1912230a268cbb312d61f342688c6c8ab720042a942ed88a60bb22abc51d1781154606f88e712021b643428bf8837706ec5aa454793721e9c2878d01074a323a29ec8e311c2340c5d54525973e147e4d587b28a170a6c58c802f021a1ff2283c0e5025d014e332846d0f661204571805900a6200a27cc4e50ff22aba0f0c1e102a913de28e88e289e7147446944e7965a242223dcb790b22141c66b433188f60cc41b0821d033a13662c9843f0c450cc60828331133511ee1b48363033a11ec2c944718d6225f2153c2a70b5e2c3c4be446f8402226455488ae880716bc153899c800b100c16282c3019e04f457780050d920e1437081b90de9119656c832a885b19b424e441385360aa419544118a3a2b1c0f98a7487f308e411d86c907ce13621ebca1714990ea65ae895d14990dae362846f06d6121a1cdc4e50cba194440e87b70d26170426943978ce2297a0f9c6a103e61a92020c5a70b5e01021c8c46d0a562c421c7c52b071d0d0e1668bf511c90cfe5cd88ea865723cc4618c19115d0c4614d8256860b2f7c42542fb909a2474485877311ad0bb6090855a85d314744c642dd8e061b1a167c00f05b90b1e2fa8cc885772dac318429989c211b44b94133846211cc05d807300a204cc373874884e319b4526852b16290946239852b149d093e03c8b83132908fe2d9897684530594140822f00f233e450b8b90810302040eec2ab008903f64888d0701f9034e06988fa831b29e40c681dc8423138423684bd097624d431289d90af2125446a884b10ce114c28e800f14461f3c3e687d10f961e9c3c487b712de259c5a583c909a60e1c1c1842507521e043c883e9165628342ec864f0d8e016424241f1855206fc4bd817b04d9018e1838c0c802f0114031829b002d035e40e896b08da1f243498481039e035c20286dd0d96007c37f877d0fea0844114805f047e07c43f487ba8453000c1c4421192d611b424084050f6e0e0c2f181f100be00f401d87bb0b8215ba0f8c96b090210145a887830d8107a658b8832838317f42ce81930a4219745274193968e26d20c6c465004a08a20b9c8e501a312cc47940b1812e24242d3895b00c6011414d80d10d160ab4058416985961102058c8c3109623fc05888988283342c42540d1808a0aac14d868f010209f404b85a712b6242406880630b4e256c62640d198e6206c41389670dae269401f8c730d1e12cc51540c78532204a022c9f31232169c4ad88c301a222bc06384bd109627cc0228c010b4e018c39688270dae0b4c1858097121212f425d801502421c8c47e833f041222644ba8866818f025c60780c681a3031c3458b2d04a1031e02288e5012e24242d3895b00c627cc0228919180203444b587a70f9a20842aa85530d26100462685a712b6025c03189f3008a031c48c8c010f4e208434b81cf0f461dd44b3868b11e612f434488ff0282) (ReplayFast.packedGroup 6 0x3304311803114b9023e33688bc800b023c00240e589662392002c683000a23fa071c8830ce221ea002c0050b4e244c00285a708260564479859b0a561a046038c15162103761d183170709023e259808f11c902ae5cb887a811f02ac0478266815700142d3808f1886037423e80b7082616cc2cd86ad0d0a0aa434082f501c6301c34e825709be013c24287a312a61ce45b98b1c811f037423e8683000a16cc150812b08ca023c05582f513a6095407280af18ea01b2055c12b000a169c340868501ba0a8420986830155023e34180dd0256001404782f50d0a1a0415085a7082602ae2cd80ab02b609cc18382d48157244c3f88c0708fa02dc60a85830fbe113419d408f8d5a001406e82a103ea07a4095847d0d0616c42d385b30d3a0d8c1b483250c8218ec01a82f901d2144c20780ab0996023c03640ab825603741508683000a16c42d385b3097a02ac2a18b190886002c1dc42f981ba0a843568363060e001409586810d0a104c34185a713a60b5660387f1182a0d0a0fac69b0d9504ae06e82a1000a1ab409589910d3618fc567412b8d5a037415082d5096e131c34180050b4e16cc34e82f908c204ac0f4857d06920c940fa8548869309d41398497102104ae1aa83490256310413a8273012a081424bc00703010b562b382d48687139c23e80b70d56125c416415997fa001206ec0050b62235423e80dd0d0a02dc20980050b4e16cc461891316be0d0c0ac84c7097a242428188f282b31a14457868311fe00142d988670b62169c2cd884b001e056417b8a7d0f6a1a043f18c168687244c33588af113229dc11b874f0d020cea0acc49510ce212c14889130cd60a6c5d189df028e056206ec47d016e104c00285a701ba12f444088c3122619ac34288af04620d0c3a081d10e71037634188ff0d0a00142d3847d082616cc479852b0ade131c06e456f922611f41c287b11326220445788c3068708c41a144138d06104c168415985d204840ac44f789ee238229bc8d108da2332241c86308da217a232c0250042144c35944138966104a21ac8f514ae23da209c68303d623ca19dcc070f75099e4408c3b113200142d389130ce616cc433828102ca0cec13383150d0a22ba19dc0050b36169c48985b310ce1d4c3f18b1b166507463408c06800b1ab43418685000a12cc25f84c315b207444c08b1f0655074634186ad000a12cc25f8ad9098619fc34281d105360aa4195c8f3065607ae23988fe83a31a0c3568005096612fc56c84c30cfe1a140e882a110ce22bc4798899109623fc23986f883a31ab400284c3097e12cc33f8685056a09744408b5f09062c4c2a840058d5a19fc3428005098e0ab425e81eb01b90016356867f04fa1a043428683000a12dc0e8829b14e60aa4472801711fe22bc44c846d046e0cea0e8c6ad000a12dc33f86810d0a1a0c0e882d191fe11b447241d1886a0a84537889911ca23fc337884b016e22bc18a89091102245468484e70fde1f0c3d189670eea2cfc355400590961a0c16888f30d5a19fc13e8685115e00141508a6f113204cc03c87550f32293447f4133862a14da002c41311aa1a14356867f04fa1a0c28782d1115e02dc44088e511e62d7c4618adf11fe0bdc118805b059a0d0c57381d102661d041c1875b0ece001439c42d18d06143c20986ad099602dc33f827d0d021a1414d809714e622641548a93180e2a144618465115e08dc16887bb0e9e15fa232c83d108a213c420884d046e18144c544138d5a19fc3428683097613142878ad908261ab426284bb0d0a1a0c06e84c50976260458f84648aa32424286c9a511e5120e48488af0fb61f1446144658a1e119221ac4e70ade2392045c08b0019037656f80dc880712544ef433b9886301c63980b70cc61d5c484833b0a3a343c37b89008677310c60380b70e7620bc6398c5c860b154442642f780ae23fa0fcc20503f219120e9c2751312040c283408586be0bdc01081d305921a2c53d829f010a031217bc92f04e50b5628682f7145d07d634e8347086907a610f8bf2837b0c2c1748b130b09059e31588010da504962aa87eb0aa503be17a86b50d3902e620e82d4816f300434080ef118602dc46a8a6918021a1445784830c4a194c3278b6516be294441a86d702ce1abc48480b909920c1443382ab0976165c0924167816e235426280ef016e23545348c010d0a194c05c85ad099212ec2bb8125981e0caa05cc8e51212120c3128b6518021a1445789150c9e03bc4618a51105a1fb40dc87b7105e1f8441a8b5f0ca6244c06f88ff09ce342458686f50e6206f426a86dd07ce0f942c08ccb01722bc4374862d02ce07d2077cc010d0223945348c01016e23542ff89130d621a142418915183611c42cd84c50976242447985fb194e01c409240b798021c54600868501de2d7c24181e911e6194c00d83bb0c9e1334295825116ba244c417882d106620d44dc87b70fda1f4c1e280b71212342431540b78dae29a4600868516be230c24186250d5e24d443389d90e5602dc165833b05220576263884a816f30043578685115e120c31286530c9e1a0448a8b65161a06e455885d30d3a137c26a81bd017202dc578893b02ba07d2077c1e911e629a46008685115e120c312865305520bd4358868311fe14ac12889130806219c07784c70d02212c5b286f904e2))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc341806d04b60134037867b004201ac0108015035a088c2848b010b2a0de40eb849280d7069c6618157004a10da010c25b002a03040d681570042034c1e78593160216542f9800906f201ac24984df18921a4c40d89671526303c35040c18182339c11640c184361362037c5af0e4a030435f404d8b5e0a8c026406d808e130c0ad8177097e12cc44c806d0d0612cc25f80d3018601bc44c8a93079e0354463883f118222f4290807909322e443058751105e2a3206ac4bf096603543a8882f181e270206ac22f0c4d030e0fa883b10e20a3444640c1836206bc12d822302ad01be44c84b3152612fc0378093045e334c41f88c1117a01e456b80b3943a2e42049c30f10e901be5498a1f045e01b643a883910f60a1443f4049879e1032023c0230992037c2d7806d0092269c023404982ea2f22023c09301be16bc01a841701be16bc01180470d16024c01a84c7009207743418c7300da02dc4e8843f0b2210e4549806f02b60e64059406f98e601bc41685508127008c26380df004612f4549806d008e16bc34580b70d0601240ee80930a2e3212049c031152631cc05b85930b22056c1cc83b706fa024c059c0b309ba137c61b80c1105e20b43a8881d161604a452c40c198e61542049ca9318e601bc3d88cd080df02dc27e406d808e008c06f868b0d0617cc263806d097a02dc5498c83176901b615985af02d9012634184bd19b1011e01184bd0d06008c62784c719b1008e0238c4f0d16008c02484b70db501360c4806d12e9012601180df0b5e1a2c3418049002a01341518177031225d412d806d83b2055a026c88118e62a4c5378919009a22ec46f884301aa2242026ca6f11862f3c425889905be016c3de8b770dd61d1447b802b11510126011868b098a1b6a023c049008e1a0c624868b016e24644618b6515be2efc4574049808e008c25b8412808f011c06f85af055e0124060806d012601340d984bb0029013615780070046037c2d78157004201bc25d801508ea013401a40c18d76260a049c04701be16bc29f83b517da024a024c21d00921aec1ae8351008e037c2d786830e423364254809319ae00d425680c10225024e34188990cde246462480df0d1602dc1da84390b22024c2f984dd09be31ec24640499306037a023c68b01be011c061812b02222f240ad8a93004629bc34180491246214c49288a118fe22242fb8c9880931a2c02380df018601b409585af0d06312401180e703562a4c05b8c730be20122073c0230d0631242f680df0b5e011c07380c300da002c095811117921a2c2c883ab02ea042c0e2819f002a02dc5bd81a3036608240d58c7316c624c45e789390ec906ae35d898083472dec53785af028e2f640d18b630d760cc20d1c93105be2f3c51c419f95261a2c05b8683055e067c0d182ff18e607941e184dd01661b3467a85f109622dea088c0df008e030c036812b15261a2c0118a6f0d0631242d780b70be6044466a817519ce0eac00a81b1035a09f4157814718e62ed4417882d0e8a1d4440e8a270c42314c49888728223037c2d780e70d16042c311803107e61314088839309b904ae06f85af1292269c018802f0c45030e00585af16f210ec66a859502ee04aa036c68319b1011e06f8683004616bc345800d0d3e05c44a685930c4607f4672802f00da011c1d78095065a06ac06182af1375030e53788c31a0a227462a8560808f037c2d7869f02e2164c31181fd00461a2c023406d896e037c2d7800d0d3e1314666404999ea22a2023c01503620abc36d402381be16bc0ee82ab008e076c01184170952335c26583d3075602340064023808e008c34180df03ba16bc50581db0d7e0aac345804909ba2f9c0ef800b02da095c54e82cb082a11ec0d5402381be07742d783a701ce008c03681de8093011c02480c303bf113400640c38092011c0ed80df0b5e0aac0ee868b0d06002c0b6825701860b2c01881ab16f2335a0edc2ab01be16bc50581dd0d161a0c2af84c50aca1aec00a808d001a039c0ef84dc81cf0fc41d340478556037c2d78a0b03ba1a2c3418009008e157c26285650d7612dc0ef84dd08720edc66b404781be076c00380e7158a011c38981dd0d062464624868b12120fdc416881d171a2392073c68301be07742d78a0b0d7e039c62482ab0d1602dc165825306ae0d2c5f581ab0976005448c81b10d2a056c410881b0ea21d6c44c88af15322f0c0598a3e83572a4c6248465181602dc60886951036259c0d5852116ea256445641ab816e224c47b88a9194617dc4f340e783b6037c2d78a0b0d0607742f68c4905561a2c05b8c13169a09641658713009e01240738303004e1aec15381ab06960d6400a83d307b612ec1ec8a9308ca145c60881130d2a00d441083ef0f4e106422184df0be633fc246852111260c544544465816e32b440a41db8556037c2d78a0b03ba1a0c012815318260bcc0ed8aa10d7d1136155892688271a2c36d43a7882633ec1d3443b87661642209c43b0c462dc40178cce881f0acc39243b98ab228f43d7435581fe147c5294349862a14021a1cbb310950cee60a86a08237046c276893f0e0d0be62f082e10b7d0b5616a883f116a20e216ac2d5051e0a3442d42d590ea0a4442a426791762ecc41f4159921a056447441f58e1e1d7c43a4159909e240c3f788848257) (q (ReplayFast.packedGroup 6 0x174c5b786b9054209bc116827286af01c425d88f30d1e202c2d485910be619b4262827111fe1304178435189662a421a4c03d1095008e2a5823d00460d24425868f00960b6411883d50cda23cc25988e509ea18321a4c68f097a0d24479402386ae23cc01188c306a223fc259804680470d5c479880b0b66174c11386b9097a1934259844511ca008c27a88ff0a3a2c9a1a8c4bd06a20a3442543578a96300c336835709ea239427288ff0042202c15b84c3189e212c4618a2d11890d5e40585b305b2199c2e98441177217cc46186b916410d4625e884b0c6603921a4c66d07a90d1e14d8044868b04cc19fca1d139d00c6347880b113223cc33a80790096169c4ad888100620cfc005825b076e056c2c88b910be61d444178ad6867f00bc44c80791016169c0bf868b0b2623fc2f982708647202c2d38ced024f0c8c42582b1024d0c8e0ea890911ca226419188d51016169c4ad8c3b067e2ffc4408617122a177402d828317661e8c3d6896b12ce1d2c3e6824505b222bc345866f082223fa19fc80b0d1e196417882d0864707545ff88e51016169c4ad88811212132425d884b11e614841df41d585920c8c25f880b03aa131455a8a84864712fc06f82d111fe239405b803d1096244c603880b0d7224542ee84b711e6131433888d507460c8c44c81d50b3615da191c4eb00f22a1c31787b104720c364b5805283ab239406f88ff1226301c2a584c511aa30541c841518f4e1cec11c80528277202c058803c80bb24542ed85dd045e077c02d884b098e12f448488f30a420172093c899101600f448a85db0bba130c02280b711ca220461d84c7097a24245ff88f30a42017446180b38d722be202ec67508d609fc529805d10421d444dc8b570e760c342ba81d4807b244c60389150bb6177426384bd098613244848bff11e602dc47280df11aa1484338846b074623fc0a88127136e1ec43da803d12d61edc3f189d509a602cc2de813b0b150bc606f80170d16011c61f42c9896e131c25f884b0592131446a42c991ca202c04b888100b623cc34783bb156a012c433800f005622bc3458adf11fe0bdc27581bb0db201c444c8295854226a2015c8670d1e012c479846b122a176c2ee82d9046200e43a387410e8a13fc56f86c70846102c015426f929600d410f864484330ecc1da809113ca30e20ffc91503ef177449d40fb8a6a03ea093c50f016e1e5c3cc81508097049c13e8c490d722be402584c30992235425e8a8501be23fc287891511e6244c0e1c3a30431054656c8a88824f2464025827d1892219c461828b110201142648c071226235426180df11ca23fc16884eb097a131c4798ad90ce20e1452187b08213064c479404b90ce212c14888c3021222644258867051e220413e8c490ba607ac025802505e2049c0a8404b90ce212c624828f0212226435c824b0b62235413e8af9122622042e981eb130e01c40df815b180e166c0258b8905d62e8c25981c311e507ae1918325006a0c8435c8af902a207ac4ff834518562e8c1a3845b091e1244503841883d705545c48957012a12cc06f868c82a31ae4022802505e2089461589f902a2141c58c84bf04d9070e1d1826f03d60d92084c8670512212a025c86710960a2444c81bf171227fa013c6bd05e60d8c1b0812d044a009a004c5a908ba190a003c2eb03ee0a5419089a904e6001c16481ff0286070c37940078012042400340098096042400443318a620c4c352432d85be1f22181c05b06a90bfe14d827312ae04345e342b3853605ec1398957055f043404a4215842a24aa153c4e109e1094e3388aab105e26e43f084a513961da2126c4e50a3229145ed422d82f6022a114c3131515088e2938b4881af25ac06b87b283ab19d40ea411b8cce182a02cc0590235088605b8546843b13042cb421b88fa0e92046c6670119037633880dc8147148405142198ada0e3a10bc665043107ee621889a83eb19bc50f41e5816e31820efc667113d076e337874c83b319ac2e041d78cde0d22099c237026507163398942837b19b412641b38ce608a20d8c6650e0506be33a8522835b19a464d416b8cda2b8200bc1dd002d0316339816a806f199c654400d806e0032004c0090189001e00380c4812b001c04a41ab816e239c453833f1165069e2748484834721ec477884500b614920cfc59d0e6906763508b67183904a6420884902522cd20bac8250fa63432049c09310e105b64fe8a111171055e407883f10b60a2444641538cf615aa095c217037904a6424851d108d044e45b88a111f621bc37c885281cf0da40738362822313d45d9410b806a18744e240e783f608aa06ac3a308e619cc2b686e31845030627285568167135426980cb06da24da046c9ad048501be343806d808e008403484b309821d82034c4bf008d008602386830b5e130c25984c1097e005401081dd14160aac0468c490bda1afc23a806b00da06cc03482cb05d62464549890911e6303c44c88af08de0c54663406994c2054c00682570a1201a4248802707e6119c325406d86ae13640ce825480d725d41a88bea8043011c26184c1002a12cc2d78021055e01ac0bb85af008e12cc26084c3002a0084157806b02b6313c25984bf11022a4c4258b6511e6303c44c82830d4201e4059406b84b60882010c0470986130400a84bf0966) (ReplayFast.packedGroup 6 0x11cc01e889900ba0e8c263884b150e26e4417805d0ce2008c66289e8809700f444c805d0746008c4618521072e26e441789c0807b012c4848521007a220414d805d0746094c48a404b807a220414d805d074619c424a83bb0046230c0048c070092202c34786b7098e2c7c425886700962a1425f800f016e239406f850f174623fc0a38059012214a429681ff02c61c9a048c4eb0012301c02e8cb501ba24543d881610bba0c3201ec80b007a024448486b7163d024602e8915007a0a8c1d1852104a500f602e83bb0046230c004880b0c4a219c542803d02c60204425891501220e8c30f8c250fca1f8c189878d106214cc167409180ba00246038c15032500f6004803d069200241dd8a850d1e012c433805d074619c460385870fce1cbc3f2878d0e161f7c40e8023118601244058625001e0bf405381990842245410581f7059e13ec529403d80120eec542868f0096219c02e83a30ce2301c2c387e50f321f7c4c9881d0046230c16f8667009203741e2866108ee090c122814b01b2294a011c05d0012301c40586b9012200f404f888101d6235425984bf11e6242433883a3004622bc088889905422c7c1908275150a09cc038815b062e1292088c05d01d6235401e84b311e60e8c26180151096027c4408091101606cc55c886702b608fa075c4c10079027e01e809f018b130446a409f80ba00f425988f30ce20244004809f137220bc19d409f807a2c1c02e803d096623cc1d180910132027c4c78898813f1a3c154803d0122202c35c805d0012174c58f81eb04ea12cc03888f3152212d201ec09110161a3c35c805d0012012405b88e501be23fc275803d05520754484809f11aa245409d884b12b629cc2cd88670096003c07587070e521e1c3e687df17ee111c08e81ff02c603140cb8899028e2e8a075c03d10161ae453980b7013e235409d884b122a177447282a90012037c47f846d09d60174603896b14861ecc0298673009e04c45e58898813f00f440586b90b6225f201ec88111ca002406f88ff08da13ac048805d122a00f4555893d06850246004809f01be23fc28e8090813f024429080d0812307544844081801200f202ec009122500c6339822f130a1b7a004c68f00122264405866f012200c442584c709860bc2018c00900ba230c04880210062049a02ec09f012200844338009113202040c288808063202c34784bf1212002444c805d0cde252c2d3895b09820f542598031115d027e0488009113201742f9893316750246004889910160174337894b01d617cc2d3804911fe0244461895b1102027c4258111104220bc35086a302d614bc18d88f303fe12cc33e88e48223002444c89b9064612fc25989091a1623ca04fc00911fe024446184c3024d0246004889900ba19bc2f9830f0d4620b440e80810c2e220416f87c90da22c1c472408180ba17cc4058009113219bc18786a3106a1b5c0228097016209f415689090d22027c425405d9016020402e86b712121ae4461800911320244425828501a1024626180818d1e202c02e86b712121ae44618009113219bc472801705e2319c47f81ed103501763478009113219bc40585a70ba6190c2228091115e044404084c305e2341c40584c311ca169c4e688810c2e002444c8af90562017446140818d1e242440585a700122264425815d110202044ad84b311860a14479415d909624241ab800911322eac3e787a713721fbc685817282230244457880b097e025c472868b110223fc27584c71096016c3d987a71042294c0ea88c28123002444c8315012224240ae880b012e220416c84bf11ca002444c850513b90246347880b0b4e002444c8023110202044ad89cd0966230c428884a8013002440585a719d901262ed8914805719b456040098d1e024402588c3001223cc33680491016174c1a385a70c2e220416f8111115e0c2c1ea82310d6e12fc32288e5041211ac3b2802b0ede1cec2dd89148223202c2d38049001223cc2c88399068e220430b88c30cda1a2c47f852b037a242425f84c711ca212c02d84eb136d024602485ab1015002608882c90432024413d81770b1e09d401783b5009200241dd880b054212dc33d818c84330b24088880b0e0209ec2d38218859304441da8327006a0ca41644327864e0b26201880b068e22bc01188808223202c02485a70b210126405894b009223cc04884bd068e212c44084b71212008c457832904ea0a8446189f101c90126088880b068e22042d3868f0be624240118ad7115e20b440e8ced009213941ab411190160d1c44086170cda12542f986b7097e0b2446182df00560a8c392402b898e2394425802b115e1a2c47f82f709d61102004c80b0222186446a85d300120d1c26286b90992220448488c3109627c4137c4c111c9044640588d50b520444137894b146a00d2137c3590c2e220413784c5115e008c484426f901616a413784bb11e60ca413a868b0b2223fc2f9852b0cda131415089091186139416f844086b30d1c405411191aa13241cc88d51096131425d88f31212202c1a38881098204421abc68b11fd06f623984e50a721272088c023115e2394345846b022223fc3d18767037909be25d880b06ae0e6413788c3068e2204262807111e6242401188af0d1623fc28c847309ca14e424f426f86ae0eac1d6880b0b52))) (q (q (ReplayFast.packedGroup 6 0x12ec05c81231a0e004c05b8ad901fa074c26485ad1096230c4848a91122e044c090804f02ea049c48c40fd9526048c05c8ad91a0e004c05b84c901fa031c344882a8247004c05c80df0d1616b426484bb03a6048c0ea81ff8d0e2d9205cc91703fe2d9434381ff0c02180c2f980b9099212ec00985ad03a62a4c461820b10a610f445088fb0c36241a105c8e5016e23cc0fb81570452082c2958cb68417345444a87330fba08520ffc0b9099212ec00985ad03a62a4c0ea8d1703fb23940fbc82f03d726e40f1c2f71096226429d88f283ab07540ab8a930d1622bc6398bb5106a1b5c46182d319dd075654988cb10a610f445088fb0d4601e441782710ea2241c1e08b3a8173152c00983bb01be230c47281d5122e2b4c3f886a1105a20c440e87b712de246405b82e3036223fc48988670e560b44275859f05f218d405c84d283ab037c25d82f680271314009859b0b5a037c0ea88e51a0e139c48c891701be0ccc11e80b711fe244c43382d10cd617f422086a1059620bc416883118d61e9c3f0881d0f6e25bc027857b03621354269854f091234441b68af083ab0aa435884c9037b04140ccc2f501ce0954283802f0455044e56c891303d628ea009c2a90976078c264801301be212c2878113033206fc0de898682272b6447988990f5e26e4417868903f5004e26484bb03c611c40ea882f0f4e26e400985f30c3a07b46078687022507b65b781f08227341c28780b7152607ac0278c6b05960bac220811283d7341c287882f0f4e02dc24288e480270aa426484bb08e202dc2c8859307320f341e88b9500260c043438a93009e143c56c8d07093a121446f41d58552132423884bb016e07542f985910b260e641e683d1172a004c18086871526013c56c8d070d121a944578367062a26dc44941d583aa1a1c56c41e388e233620eac6a10d4e2a4c18381f083a70b742bb416f90661f4c41789b90f4e283c575816f16a21ffc57b41bd972a09b20ccc2a9064a06f45e38198837b0aa413b8b1909822e520ccc0950b11065e4b68b4a82bb22bc16c80a0825f1f240ae87b2824f049c34b4091812218d2082c6b105520bd41b08369020a0d3409740a7814e25d40fe8b68832702a4402418d85660c02009c2a10026337c1d58b6f17c609cc13a822d006902a6148800f0b460484229870b0f1a1f4c0548b4b05da013c4fa4185918e236448682ed109d05ce51682e882c7148433689550aaa18a404d8821171905860e980e7064a141a0a8c5190e86258209dc4730f5d007e16c86de800723fc25e884b122e12cc25d84bd096e04c4201800302a2125422980b70a3a2eac3e787cd0f961e9c3c4881d0f6e259c34b86931492073c2ef801f0cb211e4241846d0d42168c1c585fd0c021ddc3bf83ca803f0b2c26a84d3019a0db42f384530fde1ecc027831110aa007c00785a30f2a0f2421283e880071a3c28880b711b613cc29b88cd1082000c09d87cf0f9a1e9c40e87ef0f661a5c43b815d809e049a001c8cd0a6e236c53180028277155409088b90aa611141c0815d0f4e1fbc3d98877009e0c4416582eb05e61f24457881b12ce1dd426983df0832174c09d85f7141a195c579415d8f7e2084524813a800702dc0a888db09e614dc466884109021e8c4b587a712ce1dd43e68821151e010c269855304461a5c34981b1083a18a40e786dd0d4e122c1ca8afd07d2000c05e4151816e05444218d0311d6217c29e85a303c50546236848112d61f3428e80e0827714742698bab14460ffc1b6841d0712253c1f44131896e12cc5ff412785960c42073c2f501ce095208dc3a3131d044603c839912fe2f0a084c4e505c9010605b871b008103fe22485f9073e0f94294842e815721c443b88390156215207cc5d5058d03ae275872c81cb26f441c828910e1014e275805280330f3c457801901b32b7c41140a78b5e269a04fca11012320a40b54081904220bc563811a80d3139423984f90b8e10aa02ec899097e33b4260859b0b4e12cc02ccc071226305446a8109121101263028192806300c4040884a806300c446a826f0062235425d802311860174335800908fa037c47f846d09d6301c40588f30a56012435b89090606048412788810aaa22643e6829b1485012647980231186002423e80df11fe00c446a880b0b6213144848303049e22042bb8898807b13ac06b4031807a23cc03488ff01220204024803108da0392018c8991102008c46182df0c2e212c02e8009180e00c4072404980ba024444c867300d223fc01e88f30046230c0048c07096612dc4728049121203fc23682ab148620b45c240498102212c433800f0122226401188c3050e0174339806911fe00246038049016e239423684eb00b224542ee8b030dba027c1c180a70f261f7a053c06911fe2394275805d0122226433980b708da0204425804910ce003c01188c3050e01640048c07122a17740a887bf07762a145e28a25179a0e842de81ff09a603e426b409f8ce627ac240823904761ea4360878b07390246347806911fe00f44798023118612cc25e84b711ca212c48480ff02420c0c440829b0bd614742aa4069807a23cc004804b8966037a01ec023118601740048c07074600f444c804b11fe024441787e1178a219c0348909050a0d22048c0231186002406f89c3097e2422025c04b1212) (ReplayFast.packedGroup 6 0xacc390834705360f7c05b8c6b18521244032837f05fe0ec40be867916de00d4115810306bd06a606780d30aee02dc25f827d020e130c159834705360f7c329864f0d021a0c238869916ca2b6412b86a109220194417883306fe26e43e98399017e127408b88f082e3145c26e8ad8820f033c069827d002a194c328864f020e23cc48489130a4223541c289b901ba20bc0ad81bf060e1a920b0c00505360394358810503520582069c10701a60f3c002868116ca1a0c13e801504f5034e067872111aa219c1e786810d06041c002868f01a609f456c8b65002a193c484823f11e6245447f86a108a61b3c1f288330122072c3e9820d02a2212a067c0cf01a7130c05b40cf84fa23cc069827d1132033c05b84bf02e1066603c87511372281452688be82e3226406981711221041e25f80b6819f02dc06784bf1091033e34288af000a1a045b281af0d0a22bc18a80050d022d9434180b7019e12fc327887f15b2316a067c005016e041c25f86b1020a0aa40678471035206620d7c6550c9e281450e8a50820f02dc25f88c081a7226410085210a9609f432980d310821ebc4dc882f020e00143408cda820f034c100854b02e22372069c2010a42152c13e80150ca6193c0d783cf02e2214c06987af055226e441789cf0d4222bc3448107008a2d920d7c521002a194c32780050d021a0c3428b65115e0c54355882f105a20c441989b90fda25bc3e987af0ec606bc64a8917108e0f8c22981b90e86083c2ac420184fa23ca0b8c17104fa0f3c142864f122e23cc4848c0f11aa114c10089b90f9e20bc5d58ad703fe23fa142c2a9189e01141428866852f32c448b40a9922e02a448c42918d1222ba031c6530ca21484281806301b90a1e032850b178d0136333804d10e90a1605b86530c9e130413e8913109623cc11c88d484fb12cc05b427b922623cc56c827b11a9027e2fe809e84870594121427b8ca61944588427791e6194c457884b10ce226460786f8815323544618867109602dc25b89090152114c40287710c6e1a443e342159222199c43f4171835a212a0a0c4530ab627f208bc845117a1dcc46740a791fe050444c406b90ea21c4026c21510f5005603580b7014e001400a84c113b1005605b859b097e1a3c11f84b311e6045c46a859d1226130c0b8884b002a013444c8cdd0359045e26080b6814f01ac05b84b311e6166c23888c3016e12fc484868f047e1a14457864f0982130c46a884b08a604842908ac9131901ae05b891900d6226405384c10966130c46a84bf11e6212c08b8c4f0359045e4848653122e114c290801b0f5e0ee44dc81170f9e20bc0c78bab174e2cc41f587911255029e1e780a700d6098e156884b0552226405b84bf035a0342053c0b709822a1402289d880d70f3c05b84b3098223cc0358a85068e2762035c0b70b36130446a84c3002a212c25f85770536097c48b859d122601ac053425f9212194c0ee8c4f1226230c0908503049a096e1ab8b5e84ab233c2d088f484a7234c43285a3121d090e5c28a1d0c4d05c60b8825a844700c4349420f841e2b920e3cb390db906b611188c2826f11cc03c82850486276a084c47d0982130c420884909ca199c09b87b1137220743e7882f0d2e04242084137845e199c272825308e60f143b189db035e04dc4168833103a1f4c565810916462d6209bc07b0cce08bc4d281f3035a097c37687450dfa1b2409b81c7048e0b9c03041ad8f9e06b2129c4730de21eec39d831d0f621f344168d0b0359090e4dc8242849f21ec239887c849321ec43b82391071090e3df8821105e135426985451a2108e62d08238847f245c002891884770c3c03c8b77075221f211cc3a302ca01e41448a8706ca1ee432f86ee845b01e4425422990c2218c434886d04a22172083c91f11f6237428a892310a601e40834223850a242210cc909118623cc142884a842b0a1441c41698be605a2105c277055e09ca0eac957037e131c15741d38cc214844d28263094106b60f98a8f0575062625e829b09662e8a0bac4e5155e1a5c26984d5039e0ff40668afa829b08e4622414789aa0af4352413582ee2fac14b8b60824f1bfc43f4123803a20b2089c8990db2212a079c039081903ae68b868b1769039617a8c28819f0bd42a040bf920a00ac47c409d802e022635f89348073183c47240298c8619142c9859108be118c6738b8f02fd007600e84bf005100de11e80e510ae0a0c41b401d9212207433382d90d2e137c5cc84070ba62b2c4b280370c4a00a400e875d132608c401885b9118623fc35c8afb039a17241248315009e22642498089049500de40e866705b224244b28ae911fd00a640e802911ca1e74484402991ca00a406f899305b208c4263884b098a007c0d68039002a22640a3818910cd00a647f88e5103a0b643e4401d803a189440e8a530eba0c2c4d980cf1262101c33382310b921b943f985e30b7200c200ec81d14a61d7418589b3019e24c420380f30cce08c42e4833313260b6411e811300761b9437086dd0e3e1cdc37e848b003a299c145828d00c203ac3ce847f017e00a404e87bb0cda00dc16a84b910c100de03788fe803b04d40a68a53019e0c2c48b8037132e00743b580290c06259c05f84cf0f1d044e333824504920a2c09a85a481fb112c28d8552810f2f8c04382748173)) (q (ReplayFast.packedGroup 6 0x242427a86650d0e088c01882b88183244c33589a0806f00ec06580bc803f00dc00f88ff0182310c44c89090a3a11b427a8665019220b4419881d0f6e1f4c34982230d2e134c26a83fd0b720334034c1cf00d10326484851d09ea19942a288af01921e9c41080ea8193242428e86a115b6242427a851d0d4230542dc8ac703e611b4332862511aa244c57189af090224ac1c187910f820fa426984f90f36178c41281cf0d2d0306484801f11fe147423680c9006e13d433285790296189407a88211036259c3ba84d3023a00c444c866f158e151406086a503e6184421385c70dda0fe439d411d8d12047207ac6b90b4e1a4c11185d3189e184c07a864303f2061c0bf81430ba1052e0ca851d0e36056435081f30296245c27a86650d2e1a4c0e78601036222644408ac7159624ea0a5c51d09ea052c41241958a3a11f427a86650552005c38d814502b21a9448b8195104a1f4c511888f0d1231ea0cac4f50cca1a3c34b8693039e235444c85eb0821056627a85e882971f4c2f28916828b2d945198222803f242427a8665003e20b440e86870445007e44c847d0d1622bc4848545181e0514440879d10421d1425e801f1095051634580df002e1a1c1fb40c9806e242427a80c9029623fc3458145115e31cc41389a50dae226446188f311fa2cda0a5c0c90a3a32da064c4f5105a20740a280c911fd0516332868b1899032627a8665105a207411185b90d2e1a4c0e788330fa61edc236851d09a613541fe80cd00d323545118afa806f242427a866508fa01a406f8c4311fe147401b80c91772230a064c037121201a423e80df11fe14744578ceb121213d433280ea806f11f403480df0976242406480370b62310c27a866512b6132400888af01d604de0f5882081d71a24111403d8aaa048401e403788fa037c47f851d18861a3c27a866501722264440822f006e026448b88670502244c2fe81650486322c22086a103ea17842ef82e710660c6c18e8ae513f6153201bc899045e14742368c4309ea212c01b805b17660a6429280a10f4625ac0e682e712ce1f34075891680d312ec064868f08fa01a40a280b901df1a2400c40699526303c2d680c9121211f427a8665002e132400888af0d1623fc28780ef168a00c411181a31042206c3d389b912ce2afc0ac86a103a601a2077c39901de0496344803081df2e2c0d140c9819212ec07784bb024a04dc34481458cca11f4415413789762a4c484847d024a1a2c47f851d0b6a13d433282270d72132421885f303fa1a82077c4c901dd049645784bb121203243ce88210f4e11f400e882d047a13d460785451162132455f40c98992032434588af0976303c479884b113215144ae853a8193132448488ff0a3a032462784bb152607dc3508b650d12147408ecb09115d032647f84c90b6a242427a868f0192282c08e86be8193147441c887110ea0324514411d921223fc28e84c908fa13d43328017188612ec08e883f111a04dc45e411d913207dc5c240ef847a242427a8c0f0b32294c4f88c791036047442240eb83e60492039c919098a01cc07f80ef047e12fc46a8881115e03ac3408683096e143c0028b65016e0c2c199814b105e0514472414b95be29420a2c4b70d0623fc4798b5d105226e43d386af0aee166c25b829b0d021a0c47f800516ca131c01581a10b6e0acc3eb804f090e0ef4099c72b0c6903ae3408683000a2d944578333098e12dc54980eb105e226411b884b033223ca077c07301fe2464262823f097e22bc166823106160ccc26386af0a9602dc42588d511ca2fd4146805b0e82264c4b3875b0eda05144cc88670e2a11b40778195099e32da07fc685123103be1518725122609444ef407392321a1425b89190d0623fc03980e588e623ca039c919098a22bc46180e50d0623fc26380731102212c4798899050604cc03c83d680e722bc46184bf016e2464357824b0b361314072868311fe00143408b65098e2b7c440884b047e235447982f7122a2394118805b0386244c4c18867001e0a3c0dd807301de091c5ad81c9034e15cc0a584e90bae0f8c3fb821281df02dc3a087490e96259c3b389790daa03fc355842d0aea0dac20540e58d0623fc34084c70d5e001425f86a9096e0aa42cd850f11aa23cc48a822b0386068407280ef122508ae2638899109623cc17b86f90342219a077c0e70566159c0f080ee842b12dc576421389d20e1c22783e30811069e295823112f225445de87a3073e069c57e420f8d16072c05c8018841b20b43db882f0f4e13b424280cb09a9080619881f31255072e3438046838b1a243458b6504e223fa0c0c33f052505461fa83ed08d1024647f816b08e6024400d8833042608343e98150827f04fc0c041b9952600420d7c04504c602c2026c68f009a08520d4c0150c7905b60b689fd10b9067e14d8097097e131c5d141718d7226a40098018823b259c4e14107883e20a43ac41038fc226e40cf40d385120712067c289026628745a140358e6227b408e4015816e13040838015019e034c13e80b709861c8414d83df016e0acc3eb806505fe163c248837e802b033c083872101a60d1c14d827d016e130c2bb82b3097e06a435f8035069609d40388abd060200541ef80b70ca6193c247849100ca05c41bf88f311aa212c433839909420a5c00782d6806b) (ReplayFast.packedGroup 6 0x4dc5cf400b810e007c347800b008e00a435b8b1f008223fc275888111aa212c433800f00b60a3c0cd8639115e1eb43d3870d104202945298071052a230a020c0290016007c023866508fa037c34585a7115e029c3438c77006212ac4108745180a2202014c01f0d1e00a4020868b096e0062020c8ff09d611b401480470016097400f854b1102010419984b7109603644ef8adf05ee02ea020c66508fa03cc410884b0f4e1b0a014c04708fa1a3c0e588ff10962204275805b0a4a18e401887a710422904148400b803e131c00f80410d76021c23e800b0052260c06f884b11aa226444084b711fe245c02d8283045e23cc275815d04a20c12014c00b003e1c6c4408bd5115e1a2c25b808a8017002c47f84eb08da199401488210f4e2204361884a8053002c47f84eb08da18945cf87c9039e00a44408665044616e438d867d18762bec20289ea8053007c00588ff173e1f240e785d309d6199411185b90082021c55a86250d7600a44408a85122619f42b888d51096219c57d8053080a10040cb40298b4e184c25b80288017021c23e801f00822ad434780df0d1622bc343809b00aa17cc005409b80622e6444040559036259c643400b8d76169c25b868715f216442c9802906e20154005837d02fe00bc39e8ba10aba158c26e4055896e1aec30383b7086618c41a7835306b601540a94041803e010402384b70136032634388fe808f131c00f4041803e131c23e801f01922a4c04d88ff01be1a2c02388af11020ad45ea80411149032625b801e8177284c04187a2814f1aec125409b899a026c43a887b107208ec438409b8136211441f883b061e1dea04dc4eb00b6026c19681df1042311c449409b917a1b64446408b91fe13ac08988f2810f131400f407f937201a605388f280bf245c4b7816c807b16bc5b282230bde166c018816c8077026c425401f803e01a425e805f121213d403f803b007a1964332840d104202163d38343110101a656f803a80bf00ec335801f00fe0d1c489403d8cd62bfc676403b80fe007c12e890908fa13d4332803b066633b462785a701be23fc236851d007a00444578083103603aa01ec90908fa01fc00f803b19da169c06f88ff0a3a11b42d88c4f0d720a8434784f50cca17ac2aa811503d200f409f81bf060e1a94417882d041a1e9c40e87b714861204349869709a60e6c1fd8068807b242423e807f003e33b42d380df11fe14742d88c4f05421a3c4ff825903120b2c02787c90442208201dc07f0c4a242427a8665010e022c47f851d177222bc042823d0a3a13d4332803d0d4a07cc198805f0f9a15545b583350dda1f2437e803a80bf13d4332881d01d500f627a8665105a20cc3e9803c807711b4410881b104a1e9c3ba87d3090a1354514811f0076017a042c90909ea1994043808b11fe14745dc80851101022e03f866508fa022a043c07f0cca11f404388ff0117037c3458017115e072c008408780fe189448484f50cca11b428e8087056e022c4b387750d4a1a840f9831909a6135421380bb058224ac39c85c706ee18442b886c48117007c48484f50cca1e8c40d8697193a0b2c045408792121474236801f04ba13d433280830f46206c34b82cb010e21d4045c29b128d021e48484f50cca206c349847d0d2e073c3e587a30a3a11b403f86250fde099c56584c911722b8c06b8555105a03c4572408392ce1dd435280830d41021628e846d09ea199423e8a5305be206c22089670eea07cc19884d309aa109c4958711006e0d52041c1f309a6135407b8427063d01fe00f89090192303c041808508fa037c28788ff1522097427a8665110223cc07a81450776021c0f9808b1042206c3d389b90846245c3f780fb03b201fa045c79d0521021e27a866502de245a042c085060e242427a801f0192303c04180cd0d1e199400c83210d7e021c152840d103620944b387d3134a2162042c01f0192020c066868f010a006434588ff010e0a844d4807101162d94056408b803e1a3c0648083019a03ba043c9090b5a0324607847d003e1a3c27a8083019a006434581590a1e15e412e8665122e2b7c20688f30d4207cc410881b104a108c4dc87d301f6288c0b1807e810b11f448484f5003e03246078083019a1a3c33280850d7e0a94265820f003223fc2878917056e1034410881b104a1e9c4b387750fa6086c0a784d309aa155407e885907fe0db4065803b01da19b45d38119013607cc1b74085803e1a3c23e80c901060334150827302f605f412580850992083c0b888ff00e2021c04583ab0b2217cc056c27111e5021e4e2810b0be600c413881a2810b007c23e89090192020c27a8c0f019a0a84139817b0cca132c56f8011115e0a7c04383c7015a0ec404281690b21033634782a302ee1c9435f89e30b5e05dc21f8b6e8107007c04180cd0b5e04d2066c0c9003e242434784f50cca0334417882d0f4e2074349869705960c44027848504361a1c26d40cd819211f43478083003e0a6c6078909019a2b7c35286a1060e17cc5b28987037e021c0bd8687078e23fc2a183f50762110c22285eb1755033614d82b304da261c183850c810703245488c0f121213d433288f301ea132442580831212033447940f582b203364a089128193242423e84f50192037c47f851d09760dca064c01f0e42000c00f84bb0e42)))) (q (q (q (ReplayFast.packedGroup 6 0x230c627806d00ad014e029801f803e01ca029c053000a246400580210002011c5fd8689113201fc6278059110a220c43c88550ada130426182490cc202aa02cc04700421a244ad859b0b62016203fc0671185014e342805280d31ec45ed406781fe04940008899061e019c0108001008e2fec3448c2e80cf019c0008899061e00843448915182a06a2033c82d103a002c0008899061e00840238bfb0d121a4c34a80db05c2019c3458bb711c223a446f8c2d0b9e13bc1f386f1029a1b82033c82d103a1a5416589310002226419980471102019c25f821880b7001401d405386ae1a245b28919006200840008c4300fd00a6229813280431a24010803101fd00861ab80291212022c02d8021000a0f3c48c80530d2620844dc84cd00820004259806880a713340108005123200a440440218d0a1a2c01080291232303c02d83cf0d1200045498809028900861ab86890052016c0108685123212ec029408b89860102043c82f137223fc17b88f30276212a02dc0290d0a246400086891132016c15480b30cde2d9434588ff004601fe48480378a3a00dc582405b8d0a2464000802100821a2444c81af16ca130403f805b06ad01fe337890d121e230443282530baa0c3c5688a1080b71a1448c8001035e226433786890a3a2f5c4168031006d0136607813b11e100863448041009a008447f8685123212fc2598c0f03ba2d9401884c30002226433786a1105a00dc478884900f2071202bc6891232303c5b286a1105a207447f805711ee21ec47c82ef0cce292202bc00100ae2262026c041009a12cc0008a930d12337448c84bf181e313c5b286a1105a207419984c31132185c010822311fe015c177404d808e0132027c5530aaa114c373404d80521a2401080011132010426180c30d0a2464344804d11fe00c402788270dae016c043815b104226e460785af11e611cc2ca839900fe129a043c67504ca21ec47888bd108a048419e405b8d12000444c8919009a23fc018804f181e016a03fc07f192223c202dc8210ea20004061889915260f8402d822f0125020e05b80b080c322ec27088c080b7189c1358cbf1179015e13884bf00f2042441c40018d16000202ac919109623cc12f88d4800303fc014800111fe1a24484851d0fe223fc0188037105a0cea01bc81d0f6e13945578653002a134a003c8ff18a2001c28e84e5098619ac65588330fa600dc0c28920806f12cc47f8c51000e14743358cab105e1f8430f883112de08a410180f9006d001e48788c1121a242c43285d5013e12cc4784001805223fc0208125000e000414e82a10166130434480539212185c15c8aae80031a2447f8029024a001c30b804f104a1f4c40d804109861c8423e825d056e011c607890909ca000445e808f08e6020a000c4e50c2e000451488388003139456f886711e624542398000809f2abc34a887f05be2302023c4b30081001e09280290d1e01041a384c1000e1afc2598935181e1a245b2804700e2261c183858d0d4d011e05688fe805312fc020400380062462000ca5305be0a2c40d844112ce1dd4304800109aa134c0148201016a0f9c0a486c4808719b43e787cb1372259c01583410d4100960128b5c80831a1401d40398fa600e201dc00d123100e633584e10a3a132425d85550076216201bcc090b8500ce18389a4800f1a24003402994a624a416f808d03160904330865b0466135426984410196109c014402f845e0642000c2010df6294c41287d310421d1416f866700520004119824514520182014ca5310361dd4352831303e60b7c10086ed0e22040426a8037014208d405e4027803a2fba012c95d0055007e25f800d91ca002e00f800b004e1aa425b86bb098e009423e8665122e23cc56f884b08d600a406f868b034a1a1c4c188af16ca245443380cf113207b415981f107e6003418386a3105a0afc40e85750ae61b0410b40298016007c25b88f308d6131c0128917010e235435d8333047a1a3c23e866511fe0bdc01c82511226260c01487bf104220bc02184d30f922d7415e8d10805323fc3d389b90c72078c027818c804f007c25b88f3004a245c0058029053600bc183827500e2096c52680270f6100be01488c3005e23fc5ae8027105900be01280870cca11f434581cb115e1a1c4ec803116ca1162014c01f098e00a447f88f3113232cc11683a880532a4c01286650d1622bc343803116ca17d2013c00b12d62074097402588fa002c00f809701be23fc275846d0d6e131c539802f006625f415484b71522010401485d3006207ac3df8821105e1f24165802504ae011c0aa8ad5115e015c0a34025804a08940138053060e2954620404785961adc34487a1115e04b4074814706d2145c320857c80831adc2638a73012e01040cf4033805e007c00586b7098e29cc04b847d096e00cc0cf829b008304fc4ab81d504d900ce00f84b7008100be043800b003e1adc5398097150a11f406f88ff09d6199401780330be618541028207044606fc410881b0fc2259c0b584b7071900ce017803308fa002c00f809701be23fc35b84c714e6011c15484b7043e014c32485d30052067c33c809503c1014e2b484611861011e00f84b7005e00cc00f800b0d6e131c539847d00820a6c62b809504d9010600f800b012e11f406f84c703d620bc17b8cb68053) (ReplayFast.packedGroup 6 0x12cc48c8131016e037c00588e7117613dc3358bb8800f001c01c80170006007c00088af152200840128005123200c402a8bbb1185009600b8003152200040038021118a20cc3e9882f0fc226e401c801f040601b447f88d511e62e0417d4021803e303a003c003005e008448c800b0072005c001800118a206ac2598025003e008435f8003000224640058017007231440d5804f000e09842bb40258006244a010c041002e1a0c47f8039000600145b280471886147401284b30041010600189130d0623fc028803900060014628804080a3005c0028b650d0600e400189130cd6009201cc00312260144137800b1232001423e80b711fe011c001801f000212ec56c8a91033a20bc01c883280a3000c26080de8083005c5b2829b0006301c02380010a3a19ac0ce882f0fc2160c0ad8957037e043425980950091005e00088af0006010406f88ff016e005c023801f00a2001448c8d07001622ec42182d302421474518405180a2000c0208017007b037c47f8047003e0004457803d0a3a138403088e7108623ac185866b024201644cf86a4807b011c06f88ff0a3a0004489866b033a00f441940518006010406f80170d02007c48c8d07097602dc00f800b000222bc45d872d104a1f4c02388430242303c2aa404f803e303c010404189821a0402040438bfa0674417883302061f4c08b4041803e12cc60780430002005c00180471522010453988c311e6067446a88330fa6245c0e082fa808712cc4618001115e246416980031522007c60786bf002e0104021882d103a011c02a89650191010e00088af131a230a020c0170d0e24640018a91008100860008c7302ae008450e881e807b1f4c0278916805323fc54880470a3a000461e819c802f000c00f84bd15221a1c56c8681003e000445789190986341c00580b7177222ea001c003002e00143408b64804b011c47f851d003e000445786a110661f4c01284e10252013c2e64025805223aa00bc003000a245c00b84bd004900a645d88cd0c8e217a012c017000612ec012868311fe00140238001115e230c185851d0d4e20a4014402580061a0c47f801709760094023801f000222bc3908899118624cc28e88330fa60164027812109c2210a014c9d900522352012c4b3002f005c4794003802e23cc012804300a2166c2d78053097a02a448c800b008e000c259813111d61a1c01e405380a216bc2cd8043004a000448c801f097a014c02b80a90966296a02bc8990cde0004457881b12ce07fc54b4053913219bc020c001115e007c02040518086007c029808900a1014e021801f0d7e15da028c4bd02ae24640058047000222bc2598131016e22ec13c8842808724641a381ae804b12ec48c800b002e130446f4017808e007c00088af00a202dc02988ff004a2464683800b010622ec475872d104a1f4c31588cd0992005a012c005122e1254028802500a6143c47f80470a42000445780570086210c45d8af511320a6c576821d0256217a021c0570b5a014c47f804709c2009429088c31096010c5144057892a014400f84cb004b19b44618025081e001448b84c900a2014c47f80470d022d9447288d509c2059c433402580a2007c24a84c9000a245c029850f11fe02dc0238521000222bc02b889918e6205c0ed8025075220bc416883306ea0e6403d807d0ea21d743e980590cee16540ad8baf0d02335c20d88c30672017c22884e312a9017e11b8a99058604f43648af1036a1bb202cc5590aaa13841bd4057800a1a04000805311fe2d940b58271105e01c44dc898700560cbc1cc8ce50cee1642029c0510d0600ea00bc051002e125400f809d0172132a028c05100a619b424a8687003e011c000806d0d0631245b28a03098220c44ec805e80a7014402b88990cea014c00088ff0986011c2908495003e1a0448c86bf09ca24d413b80c680af014c00084c3003e22bc3908681123219b40204053898619b40238001115e014c390834709822d9402b883f122e20dc323884080af2d9402388c310ce245c46a81930da5014e0238521092a00041954051808a001448c829b035d01263eb82871631011e00f8908805f001448c800b11ca244c002800116be19ac00f84c3000222bc48c802f0d0e0106461890910ce212c2738178805f0004457801f095d00360068072804300044578899046e09a41498b530afd000600088990d120084023801f00821a1448c800b181e00bc46f88f510c213040b28255086900be02b8047003e1a1448c8c0f00a6002c020800111320084344802f10d221ac42f84c10986217441b811b13720162017c057008e007c3428919181e002c029802100022fec34488990502012448d88e70982130c46b884d001e01e402c8709137202944c783c500a20e7c3a88281045e2e4403a802f02be24b202cc82f01022b5a024c0530002226414086851232199c005822f0042011c5fd868902ca0124345850f11fe23a461687bb01aa1d3c46684c913dd012602b86890982130c02c884f108215b42d0804880b31304000889902ca014c1408057008e08bc0108bfb0d1201e40d9826b0ea220bc5f88ad680af1a1448c800b0082007c000889900a608bc02380210d1223c4485890d11c621942b684c10986234c5cb88488083010400f8053047a019c0108001008e2fec34484c30d0a)) (q (ReplayFast.packedGroup 6 0x1254002800b097e00344878c0f149d00362818006800b000c008800b097e001c00088af0d7212cc5398005062a004c0068019002e218428188648033004c006800b000e00044578005062a130c25984bf1092140c4224017800a004c00680070022000c00584b305520114548823911e5004e002800b00060044154804509861ae453984b3097e0004457884d10d2242c47a8289068900360058007000222bc00283150006004426186b914e612cc25f800d10c220dc43283a300f2028a006c65d0016001c00088af000a0c5426184b3097e003442488450746269450d8bc4801b19840058001115e001418a8003002212cc1548045152212fc60780d30ea2307a002c0050006002c343805c800b002c25988ff01ca000c00882a9008a244c00584b311e623fc001801112b6166c00584bf000a24642598c0f0552011400384c30d7229cc3128b8103861ec44dc881d0f6e20bc00688990092082c0ad80dd121219440ba400d801612cc25f8c0f00021514457400b80b6000c008803b08e2004c2d7800d0d06002c25e8ad911ca342400b89088027000c008803b05ea1ac400582a90026039a005c00d000e0eec001801111ca002c48c84cb0d0623fc35880051a12245c48484e70422005a008c0250002004403980190016007400186bb003e260c0f2402580320044039800b0429004600e8019016e007c0038003000222bc012868319ba23fc01384bd0022245c32c890911ca14742708a23010a1f3a013c003004a007c00c8cdd016e009a012c0190075007600c805a8037013442440198966007c0018019098616bc3908cdd097e226400e8918803312cc00f8003000222bc00c8005097e169c67683cf0371006648b84b30002006443384c3097e001c1dd89d90966000445786830d0223fc5b280250c9e19443298015121223cc48a84530a42212c01a80290bb2175c138801b020e01dc49d40298b96001a012c4bf0966009a00ecc0f003e00044578545105e20b43a889b9003a21ec41c8111131d007e001801f01be0094627868300962a4400088af097e0f52012c0250d0e007a012c01f004a242425f80de804b007c3418919000e0eec00088af0a9600940148cb9024630ca014c04b003d009600f854b01be00862598c0e803f007c47284b3004223fc0038001115e009444c8315005224640eb887b1106093c2814029804a22642598a9111fe008428e80050d02130c5b280870d410096001802512c6166c00383bb004200142598681152223fc28e8cba804b000c2598a910042152c00088af1232009435c8b1f07a9009601088ff09ca14740038001115e0094014845303822c9c43d4029800e0004457888711f20074034402591fe00842728007000222bc44188f5123a00743e6862a8043100c00f8909004212fc43c4021803e008425f88e68043001c00088af00e600743d888ff003e2e0425f88de803f002c039890911fe138428e80178016001c060823e802702bc12b400791aa0314003801f0976005c5488013016e0004457803b0d1e01cc00840138006007c00985b119d9007e00185b512c600ea00bc003054216b45f08017008a04d405c401780060a845f089190016131447184bb15da237c00088af10f20f5400e8177105a00cc4f14007818a12ec003803b1526031405b8003000222bc2628cdd0bfe0042003c4bb007613140e880df15b2143c00088af113202dc0ed40039186001c44c866f008e005c012827f000222bc16683090042060c014800314de007c4798917181e06b44e781811442212c417882d106a01f403d89b90eba1b5c16181ef0272132446a802d0bfa040a010c021005312cc000801f00063192003c0031102001c25e884b0052002c48c8715002e00a400384bb122e011c23684e10a3a1342014c8e50966001e00388e500522a44014891311e6001c01480df11fe011c00b8917000222bc01280b70a420a9c270816f16cd00a600380b70e42000c00f8027800231a2003c0170006011c00f802109821c84013800710ea038c43d8887024e21dc2ce845316fa040c19b4007802e245c261802700421c8426080070e2a00044578a91002e011c28e8043108205cc45c402780421c84489402580062202010c001115e005c0018047122e23cc290866d10ce230c24d8880802f001400088af0006007c00b83d5003e001448c800b00060004457802110f222ec576801d061612f43b684288043193c00b8021000a24640018047000222bc26182d5004a21d441c830b17d20f7447f86870011009600088af008e001448c84c3118600743b687c51095005e01080170cde1c8444c4017800a24640058001115e000c023801710f222ec00e830b0eda20b43e281b6802f008439084c3000a005c48c4021800a016c2618006802f12cc0018047003e00044578c0f00d6048c40b400786a2007c0018001123231dc4578047098212cc607800710ea220c41c887710f61c5c18581210a060e8c4168833049a194c3308477014620743ae87d300ee1c742e482c5031e071a003c001115e009c4614003808e007c00088af0006001c01080050992246400b800b016e037c68388e7119a22ec39688ff104226e45ed8b9c8043001c2648003002e037c00384bd0051005e2618007800600e40038017096600f200bc0070006007c00088af000a) (ReplayFast.packedGroup 4 0x740078b2f18b21a82007c007003a0e8c0018011001612fc23889190966303c2bc8a91001a006400785a1000a000445781c108aa206c3c28447003e20bc655831903f607cc374868700c6171447f82db12c9007e003801d0746002c25f84b3181e00342d0800513721de40ff80be803b000c008800b097e11c448c84b3181e15e4548800d000e006400785a1000a000445788f911e217f422986a1020e20bc41888330f1225bc3e984470a9e1c6200cc019000a002c25f8007122e21240e0803e8033130c005400d8016003401f800d000a245c00584bf000e130c0e08848801b001c00584bf003a2194002886d08a60eec55d800d0cb2197404c8579002617f43508457105e20c441987e10ef225bc3e98583003218d4649891903ce1c6200ec00d0cb202642bc800b097e001c009801d00322464484801f11fe13944d08021800a245a00fc00500dd00760058005097e001c48481c1122d003600680d10015006600280030022002c25f800707760004457868108e2041400b84b30b36082444c88f911e20c542298b6c8027002c25f8020801b000c008800b097e0aa40038001115e12541d18671001a0c1c18a889904ea01c425189b9105e303c002800b097e001c5278013121d005e0018011001612fc0b08470802700144a0400d800e))) (q (q (ReplayFast.packedGroup 3 0x1400383bb13b20024010845310ce23cc048884a802f005c0068011003224d400c80070776011c0028b65001223fc00989d9003a246462484e50282245a00ec0110016130c0028003097e0aa40de4019808e00145b2800911fe003c00186b1123231245498036802f002400580010986005c3464009801612fc4848005122e000c3418919000e0eec006800f000a00243438b6500461c8447989d9146d00260008013115e22642a2883112de1a1c3418919000a002c25f8007077600340368009021d00360068912801f12cc005400d800a001c1dd8579001a060c2db8007001a16842bc8005001612fc2598a91181e) (ReplayFast.packedGroup 2 0x13940704003801e23cc00488ff002e1a0448c804709ca000400988af08e619b400187b1137220743db882f028e134c00a896480070044005800d0986003c00383bb003217cc15980030552005c39084bf0fae0194004854311fe00140158a4d073201c40a886788033002c25f8909001a002c261800f0e42)) (q (ReplayFast.packedGroup 1 0x2c00488ff0002130c0078013097e22bc18a866f0d4a20bc4dc801b000622643378005002e1a040098001115e0c5435288330fa6246400488ff000e) (ReplayFast.packedGroup 0 0x31132))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835598 : (runProg 6 (evenMask 217) (s1835598,get4 s1835598 0) p1835598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h50 h60 h63 h64 h108 h114 h122 h123 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1150 71),(R u6 Z1921 6),(R u63 Z2814 63)⟩,⟨⟨(R Z496 u3 3),(R (R Z4056 u50 50) u114 114),(R Z496 u3 3),(R Z496 u3 3)⟩,Z1377,(R Z2138 u44 44),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u71 Z714 71),Z4134,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1530,Z2351,Z3425⟩,⟨(R Z947 u67 67),Z1693,Z2615,Z3644⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3876,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1200,(R u7 Z1967 7),(R Z2854 u127 127)⟩,⟨⟨Z538,Z4075,Z538,Z538⟩,(R u124 Z1408 124),(R Z2193 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z758,Z4158,Z758,Z758⟩,Z1561,(R u63 Z2388 63),Z3500⟩,⟨Z981,Z1752,Z2657,Z3696⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4020,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1290,(R u71 Z2004 71),Z2904⟩,⟨⟨Z619,Z4094,Z619,Z619⟩,Z1440,(R u124 (R u108 Z2263 108) 124),Z3317⟩,⟨(R u65 Z824 65),(R Z1612 u64 64),Z2421,Z3563⟩,⟨(R Z1051 u69 69),Z1803,Z2706,Z3739⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4038,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1330,Z2051,(R u57 Z2928 57)⟩,⟨⟨(R u70 Z667 70),Z4114,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1496,Z2330,Z3375⟩,⟨Z902,Z1635,(R u108 Z2468 108),Z3595⟩,⟨(R u70 Z1102 70),Z1858,Z2768,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1163,Z1926,(R u63 Z2820 63)⟩,⟨⟨Z510,Z4061,Z510,Z510⟩,Z1383,Z2142,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 Z723 71),(R (R Z4140 u50 50) u114 114),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1535,Z2360,Z3434⟩,⟨Z962,(R (R Z1716 u2 2) u50 50),Z2619,Z3654⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3880,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1210 u72 72),(R u7 Z1976 7),Z2862⟩,⟨⟨(R Z553 u44 44),Z4080,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u124 Z1414 124),(R u108 Z2201 108),(R (R u63 Z3236 63) u64 64)⟩,⟨Z769,Z1572,Z2393,Z3509⟩,⟨Z990,(R Z1772 u3 3),Z2679,Z3712⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4024,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1294,Z2017,Z2909⟩,⟨⟨(R u6 Z635 6),Z4098,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1475 u89 89),(R u124 (R u108 Z2269 108) 124),Z3321⟩,⟨Z847,Z1616,(R Z2434 u127 127),Z3569⟩,⟨(R u6 Z1067 6),(R Z1824 u44 44),Z2713,Z3757⟩⟩,⟨⟨⟨Z466,Z4042,Z466,Z466⟩,Z1345,(R Z2063 u72 72),(R u57 Z2956 57)⟩,⟨⟨(R u70 Z677 70),Z4118,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1502,Z2334,Z3382⟩,⟨Z913,Z1639,(R u108 Z2479 108),Z3613⟩,⟨(R u7 Z1120 7),(R Z1875 u5 5),Z2793,Z3799⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3841,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1174,(R u70 Z1944 70),Z2829⟩,⟨⟨Z519,Z4066,Z519,Z519⟩,Z1392,(R u108 Z2158 108),Z3176⟩,⟨⟨(R u71 Z732 71),Z4145,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u63 Z1543 63),Z2376,Z3443⟩,⟨Z969,(R (R Z1742 u66 66) u114 114),(R (R Z2641 u113 113) u123 123),Z3663⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3884,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1223 57),(R u71 Z1988 71),(R Z2881 u64 64)⟩,⟨⟨Z574,Z4084,Z574,Z574⟩,(R u124 Z1420 124),(R (R Z2222 u105 105) u123 123),(R u124 Z3303 124)⟩,⟨Z792,(R Z1586 u127 127),(R u63 Z2398 63),Z3517⟩,⟨Z1002,Z1784,(R u124 Z2690 124),Z3718⟩⟩,⟨⟨⟨Z424,Z4028,Z424,Z424⟩,Z1309,Z2025,(R u57 Z2916 57)⟩,⟨⟨(R u6 Z644 6),Z4104,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1484,Z2283,Z3333⟩,⟨Z876,Z1622,Z2450,Z3575⟩,⟨Z1079,(R u108 Z1830 108),(R Z2749 u113 113),Z3761⟩⟩,⟨⟨⟨Z474,Z4048,Z474,Z474⟩,Z1356,(R u57 Z2074 57),(R u57 Z3013 57)⟩,⟨⟨(R u7 Z694 7),Z4124,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1518,Z2339,Z3388⟩,⟨Z928,(R u1 Z1650 1),(R u57 Z2503 57),Z3618⟩,⟨(R u7 Z1129 7),Z1883,(R Z2804 u114 114),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3868,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1187 u8 8),Z1952,Z2838⟩,⟨⟨Z527,(R (R Z4070 u50 50) u114 114),Z527,Z527⟩,Z1404,Z2185,(R u125 Z3188 125)⟩,⟨⟨Z749,(R (R Z4151 u50 50) u114 114),Z749,Z749⟩,(R u63 Z1550 63),Z2383,Z3470⟩,⟨Z976,Z1746,(R (R Z2646 u113 113) u123 123),Z3684⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4016,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1231 57),(R u71 Z1997 71),Z2888⟩,⟨⟨Z596,Z4090,Z596,Z596⟩,Z1429,(R u108 Z2256 108),(R u124 Z3308 124)⟩,⟨(R u1 Z804 1),Z1599,Z2409,Z3534⟩,⟨Z1013,(R Z1796 u67 67),Z2700,Z3724⟩⟩,⟨⟨⟨Z434,Z4034,Z434,Z434⟩,(R (R Z1319 u89 89) u122 122),(R Z2035 u8 8),(R u57 Z2921 57)⟩,⟨⟨(R u6 Z651 6),Z4108,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,(R Z2302 u61 61),Z3341⟩,⟨(R (R Z897 u66 66) u114 114),Z1629,(R (R Z2460 u44 44) u64 64),Z3581⟩,⟨(R u70 Z1095 70),(R u108 Z1840 108),Z2757,Z3769⟩⟩,⟨⟨⟨Z484,Z4052,Z484,Z484⟩,(R Z1373 u123 123),(R u57 Z2081 57),(R u124 Z3096 124)⟩,⟨⟨(R u7 Z701 7),Z4128,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1523,Z2343,Z3412⟩,⟨Z937,(R u65 Z1670 65),Z2594,Z3633⟩,⟨(R u71 Z1142 71),(R u6 Z1909 6),Z2809,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1153 71),(R u6 Z1923 6),(R u63 Z2815 63)⟩,⟨⟨(R Z500 u3 3),Z4057,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1378,(R Z2139 u44 44),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u71 Z717 71),Z4135,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1531,Z2353,Z3427⟩,⟨Z951,Z1695,Z2616,Z3651⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3877,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1202,(R u7 Z1968 7),(R Z2856 u127 127)⟩,⟨⟨(R Z550 u44 44),Z4077,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u124 Z1410 124),(R Z2194 u44 44),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z760 u8 8),Z4160,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1565,Z2389,Z3501⟩,⟨Z982,Z1754,Z2666,Z3707⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4021,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1291,Z2005,Z2906⟩,⟨⟨(R Z627 u69 69),(R (R Z4095 u50 50) u114 114),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1450 u61 61),(R u124 (R u108 Z2265 108) 124),Z3318⟩,⟨(R u65 Z830 65),(R Z1613 u64 64),(R Z2429 u127 127),Z3564⟩,⟨(R Z1053 u69 69),(R Z1820 u44 44),Z2707,Z3743⟩⟩,⟨⟨⟨(R Z447 u2 2),Z4039,(R Z447 u2 2),(R Z447 u2 2)⟩,Z1334,Z2054,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R u70 Z670 70),Z4115,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1497,Z2331,Z3376⟩,⟨Z905,Z1636,(R u108 Z2472 108),Z3596⟩,⟨(R u70 Z1103 70),Z1860,(R Z2776 u50 50),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1168,(R u70 Z1935 70),(R u63 Z2821 63)⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,Z1386,(R Z2143 u44 44),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 Z726 71),Z4141,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u63 Z1538 63),Z2362,Z3437⟩,⟨Z965,(R (R Z1718 u2 2) u50 50),Z2620,Z3656⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3881,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1212 u72 72),(R u7 Z1977 7),Z2863⟩,⟨⟨(R u108 Z557 108),Z4081,(R u108 Z557 108),(R u108 Z557 108)⟩,(R u124 Z1416 124),(R u108 Z2203 108),(R u63 (R Z3237 u61 61) 63)⟩,⟨Z775,(R Z1582 u127 127),(R u63 Z2394 63),Z3510⟩,⟨Z999,Z1775,Z2680,Z3713⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4025 u50 50) u114 114),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1295,Z2019,Z2910⟩,⟨⟨(R u6 Z638 6),Z4100,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,(R u108 Z2271 108),Z3327⟩,⟨Z856,Z1617,Z2435,Z3570⟩,⟨(R u6 Z1073 6),(R Z1825 u44 44),(R Z2721 u61 61),Z3758⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4043,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1346,(R u57 Z2067 57),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z686,Z4119,Z686,Z686⟩,Z1508,Z2335,Z3384⟩,⟨Z916,(R u1 Z1644 1),Z2485,Z3614⟩,⟨(R u7 Z1122 7),(R Z1876 u5 5),Z2794,Z3801⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3854,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1176,(R u70 Z1947 70),Z2833⟩,⟨⟨(R Z521 u67 67),Z4067,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1400 u60 60),(R (R Z2168 u105 105) u122 122),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z735,(R (R Z4147 u50 50) u114 114),Z735,Z735⟩,(R u63 Z1544 63),Z2377,Z3445⟩,⟨Z972,(R (R Z1743 u66 66) u114 114),(R (R Z2642 u113 113) u123 123),Z3666⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3885,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1225 57),(R u71 Z1991 71),(R Z2883 u64 64)⟩,⟨⟨Z580,Z4085,Z580,Z580⟩,(R u124 Z1421 124),(R u124 (R u108 Z2252 108) 124),Z3305⟩,⟨(R u1 Z795 1),Z1587,(R u63 Z2399 63),Z3519⟩,⟨Z1003,Z1786,(R u124 Z2691 124),Z3719⟩⟩,⟨⟨⟨Z425,Z4030,Z425,Z425⟩,Z1312,Z2028,(R u57 Z2917 57)⟩,⟨⟨(R u6 Z647 6),Z4105,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1485,(R Z2297 u61 61),Z3335⟩,⟨Z882,Z1624,(R (R Z2456 u44 44) u64 64),Z3577⟩,⟨(R u70 Z1086 70),(R u108 Z1834 108),Z2753,Z3762⟩⟩,⟨⟨⟨Z478,Z4049,Z478,Z478⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2076 57),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z695 7),(R (R Z4125 u50 50) u114 114),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1519,Z2340,Z3390⟩,⟨Z929,(R u1 Z1655 1),(R u57 Z2505 57),Z3619⟩,⟨(R u7 Z1130 7),Z1889,Z2806,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3873,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1190,Z1958,Z2839⟩,⟨⟨Z528,Z4071,Z528,Z528⟩,(R u124 Z1405 124),Z2188,(R u125 Z3193 125)⟩,⟨⟨Z751,Z4153,Z751,Z751⟩,(R u63 Z1552 63),Z2384,Z3472⟩,⟨Z977,Z1748,Z2647,Z3688⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4017,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1232 57),(R u71 Z2000 71),Z2892⟩,⟨⟨Z599,Z4091,Z599,Z599⟩,Z1430,(R u124 (R u108 Z2257 108) 124),(R u124 Z3309 124)⟩,⟨(R u1 Z806 1),(R Z1609 u64 64),Z2410,Z3543⟩,⟨Z1015,Z1799,Z2701,Z3733⟩⟩,⟨⟨⟨Z437,Z4035,Z437,Z437⟩,(R (R Z1320 u89 89) u122 122),Z2040,(R u57 Z2922 57)⟩,⟨⟨(R u6 Z653 6),Z4109,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1490,(R u125 Z2318 125),Z3353⟩,⟨Z898,Z1630,(R (R Z2461 u44 44) u64 64),Z3589⟩,⟨(R u70 Z1097 70),(R u108 Z1843 108),Z2761,Z3774⟩⟩,⟨⟨⟨Z490,Z4053,Z490,Z490⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2083 57),(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨(R u7 Z703 7),Z4130,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1525,Z2345,Z3413⟩,⟨Z939,(R u65 Z1673 65),Z2595,Z3635⟩,⟨(R u71 Z1144 71),(R u6 Z1912 6),Z2810,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3831,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1155 71),(R u6 Z1924 6),(R u63 Z2817 63)⟩,⟨⟨Z503,Z4058,Z503,Z503⟩,Z1380,(R Z2140 u44 44),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u71 Z720 71),Z4136,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1532,Z2357,Z3432⟩,⟨Z952,Z1698,Z2617,Z3652⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3878,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1204,(R u7 Z1971 7),Z2859⟩,⟨⟨(R Z551 u44 44),Z4078,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u124 Z1411 124),(R Z2195 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z763 u8 8),Z4163,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1566,(R u63 Z2390 63),Z3505⟩,⟨Z986,Z1757,(R (R Z2668 u50 50) u60 60),Z3708⟩⟩,⟨⟨⟨Z391,Z4022,Z391,Z391⟩,Z1292,Z2011,Z2907⟩,⟨⟨(R Z628 u69 69),Z4096,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1451 u61 61),(R u124 (R u108 Z2266 108) 124),Z3319⟩,⟨(R (R Z840 u89 89) u113 113),Z1614,(R Z2431 u127 127),Z3566⟩,⟨(R Z1056 u69 69),(R Z1821 u44 44),Z2710,Z3746⟩⟩,⟨⟨⟨Z457,Z4040,Z457,Z457⟩,Z1340,(R Z2059 u72 72),(R u57 Z2952 57)⟩,⟨⟨(R u70 Z673 70),(R (R Z4116 u50 50) u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1499,Z2332,Z3378⟩,⟨Z907,Z1637,(R u108 Z2473 108),Z3602⟩,⟨Z1105,Z1866,Z2782,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3839,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1170,(R u70 Z1938 70),(R u63 Z2823 63)⟩,⟨⟨Z513,Z4064,Z513,Z513⟩,Z1387,(R u108 Z2154 108),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u71 Z729 71),Z4142,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1540,Z2369,Z3439⟩,⟨Z966,Z1721,Z2627,Z3658⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3882,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1213 u72 72),(R u7 Z1978 7),Z2872⟩,⟨⟨(R u108 Z560 108),Z4082,(R u108 Z560 108),(R u108 Z560 108)⟩,(R u124 Z1417 124),(R u108 Z2205 108),(R u124 Z3301 124)⟩,⟨Z781,(R Z1583 u127 127),Z2395,Z3512⟩,⟨Z1000,Z1778,(R u124 Z2681 124),Z3715⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4026,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1306,Z2022,Z2911⟩,⟨⟨(R u6 Z641 6),Z4102,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1482,Z2276,Z3328⟩,⟨(R (R Z868 u2 2) u50 50),Z1619,Z2437,Z3572⟩,⟨(R u6 Z1076 6),(R u108 Z1827 108),(R Z2722 u61 61),Z3759⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4044,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1347,(R u57 Z2070 57),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R u7 Z688 7),Z4121,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1512,Z2336,Z3385⟩,⟨(R Z921 u3 3),(R u1 Z1647 1),(R u57 Z2499 57),Z3615⟩,⟨(R u7 Z1126 7),Z1879,(R Z2800 u114 114),Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3861,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1178,(R u70 Z1949 70),Z2835⟩,⟨⟨(R Z522 u67 67),Z4068,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1402,Z2170,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z739,(R (R Z4148 u50 50) u114 114),Z739,Z739⟩,(R u63 Z1547 63),Z2378,Z3446⟩,⟨Z973,(R (R Z1744 u66 66) u114 114),(R (R Z2644 u113 113) u123 123),Z3670⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3886,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1226 57),(R u71 Z1993 71),(R Z2884 u64 64)⟩,⟨⟨Z587,Z4086,Z587,Z587⟩,Z1422,(R u108 Z2253 108),Z3306⟩,⟨(R u1 Z798 1),Z1590,(R u63 Z2401 63),Z3522⟩,⟨Z1006,Z1789,(R u124 Z2693 124),Z3721⟩⟩,⟨⟨⟨Z431,Z4032,Z431,Z431⟩,(R (R Z1317 u89 89) u122 122),(R Z2033 u8 8),(R u57 Z2918 57)⟩,⟨⟨(R u6 Z648 6),(R (R Z4106 u50 50) u114 114),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1486,(R Z2299 u61 61),Z3337⟩,⟨(R (R Z894 u66 66) u114 114),Z1627,(R (R Z2458 u44 44) u64 64),Z3578⟩,⟨(R u70 Z1089 70),Z1837,Z2755,Z3763⟩⟩,⟨⟨⟨Z480,Z4050,Z480,Z480⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2078 57),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z697 7),Z4126,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1520,Z2341,Z3405⟩,⟨Z931,(R u1 Z1656 1),(R u57 Z2506 57),Z3620⟩,⟨Z1132,Z1890,Z2807,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3874,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1194,(R u7 Z1962 7),Z2844⟩,⟨⟨Z532,Z4072,Z532,Z532⟩,Z1406,(R Z2191 u44 44),(R Z3210 u122 122)⟩,⟨⟨Z752,Z4154,Z752,Z752⟩,(R u63 Z1553 63),(R u63 Z2385 63),Z3491⟩,⟨Z978,Z1749,Z2653,Z3689⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4018,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1269,(R u71 Z2002 71),Z2894⟩,⟨⟨(R Z601 u5 5),Z4092,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1431,(R u124 (R u108 Z2259 108) 124),Z3310⟩,⟨(R u1 Z811 1),(R Z1610 u64 64),Z2412,Z3545⟩,⟨Z1022,Z1800,Z2703,Z3735⟩⟩,⟨⟨⟨Z440,Z4036,Z440,Z440⟩,Z1322,Z2043,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z661 70),Z4111,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1491,(R Z2324 u105 105),Z3372⟩,⟨Z899,Z1633,(R u108 Z2466 108),Z3591⟩,⟨(R u70 Z1099 70),Z1848,Z2762,Z3784⟩⟩,⟨⟨⟨Z493,Z4054,Z493,Z493⟩,Z1375,Z2117,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R u7 Z704 7),Z4132,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1526,Z2346,Z3415⟩,⟨Z942,(R u65 Z1679 65),Z2606,Z3641⟩,⟨(R u71 Z1146 71),(R u6 Z1915 6),(R u63 Z2811 63),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1156 71),(R u6 Z1925 6),Z2819⟩,⟨⟨Z506,Z4059,Z506,Z506⟩,Z1381,(R Z2141 u44 44),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u71 Z721 71),Z4138,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,Z2359,Z3433⟩,⟨Z954,Z1704,Z2618,Z3653⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3879,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1207,(R u7 Z1974 7),Z2860⟩,⟨⟨(R Z552 u44 44),Z4079,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1412,Z2196,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨Z768,Z1571,(R u63 Z2392 63),Z3508⟩,⟨Z988,(R Z1769 u3 3),(R u124 Z2678 124),Z3710⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4023,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1293,Z2016,Z2908⟩,⟨⟨Z633,Z4097,Z633,Z633⟩,(R Z1453 u61 61),(R u124 (R u108 Z2268 108) 124),Z3320⟩,⟨Z845,Z1615,(R Z2433 u127 127),Z3568⟩,⟨(R u6 Z1063 6),(R Z1823 u44 44),Z2712,Z3756⟩⟩,⟨⟨⟨Z463,(R (R Z4041 u50 50) u114 114),Z463,Z463⟩,Z1344,(R Z2062 u72 72),(R u57 Z2953 57)⟩,⟨⟨(R u70 Z676 70),Z4117,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1500,Z2333,Z3380⟩,⟨Z911,Z1638,(R u108 Z2474 108),Z3610⟩,⟨(R u7 Z1116 7),Z1869,Z2783,Z3792⟩⟩⟩,⟨⟨⟨⟨Z161,Z3840,Z161,Z161⟩,Z1172,(R u70 Z1940 70),(R u63 Z2824 63)⟩,⟨⟨Z516,Z4065,Z516,Z516⟩,Z1389,(R u108 Z2156 108),Z3158⟩,⟨⟨(R u71 Z730 71),Z4143,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u63 Z1541 63),Z2371,Z3441⟩,⟨Z967,Z1724,Z2630,Z3661⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3883,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1220 57),Z1979,(R Z2880 u64 64)⟩,⟨⟨(R u108 Z566 108),(R (R Z4083 u50 50) u114 114),(R u108 Z566 108),(R u108 Z566 108)⟩,(R u124 Z1419 124),Z2214,(R u124 Z3302 124)⟩,⟨(R Z787 u72 72),(R Z1584 u127 127),(R u63 Z2396 63),Z3515⟩,⟨Z1001,Z1780,(R u124 Z2682 124),Z3716⟩⟩,⟨⟨⟨Z421,Z4027,Z421,Z421⟩,Z1307,Z2023,(R u57 Z2914 57)⟩,⟨⟨(R u6 Z642 6),Z4103,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1483,Z2280,Z3331⟩,⟨Z873,Z1621,Z2439,Z3574⟩,⟨(R u6 Z1077 6),Z1828,(R Z2726 u61 61),Z3760⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4046,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1348,(R u57 Z2072 57),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u7 Z691 7),Z4123,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,Z2337,Z3386⟩,⟨(R Z924 u3 3),(R u1 Z1649 1),(R u57 Z2502 57),Z3616⟩,⟨(R u7 Z1127 7),Z1880,(R Z2801 u114 114),Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3866,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1181,(R u70 Z1950 70),Z2836⟩,⟨⟨(R Z524 u67 67),Z4069,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1403,Z2183,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z746,(R (R Z4149 u50 50) u114 114),Z746,Z746⟩,(R u63 Z1549 63),Z2382,Z3469⟩,⟨Z975,(R (R Z1745 u66 66) u114 114),(R Z2645 u123 123),Z3671⟩⟩,⟨⟨⟨Z368,Z4015,Z368,Z368⟩,(R u57 Z1229 57),(R u71 Z1994 71),(R Z2885 u64 64)⟩,⟨⟨Z590,Z4088,Z590,Z590⟩,Z1428,(R u124 (R u108 Z2255 108) 124),(R u124 Z3307 124)⟩,⟨(R u1 Z802 1),Z1595,Z2404,Z3524⟩,⟨Z1009,(R Z1794 u67 67),(R Z2696 u114 114),Z3722⟩⟩,⟨⟨⟨Z433,Z4033,Z433,Z433⟩,(R (R Z1318 u89 89) u122 122),(R Z2034 u8 8),(R u57 Z2920 57)⟩,⟨⟨(R u6 Z650 6),Z4107,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,(R Z2301 u61 61),Z3339⟩,⟨(R (R Z896 u66 66) u114 114),Z1628,(R Z2459 u64 64),Z3579⟩,⟨(R u70 Z1091 70),(R u108 Z1839 108),Z2756,Z3767⟩⟩,⟨⟨⟨Z481,Z4051,Z481,Z481⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2080 57),(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R u7 Z700 7),Z4127,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1522,Z2342,Z3408⟩,⟨Z933,(R u1 Z1659 1),(R Z2511 u50 50),Z3632⟩,⟨(R u71 Z1139 71),(R Z1901 u69 69),(R u63 Z2808 63),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3875,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1198,(R u7 Z1965 7),(R Z2853 u127 127)⟩,⟨⟨Z533,Z4073,Z533,Z533⟩,Z1407,(R Z2192 u44 44),(R u63 Z3231 63)⟩,⟨⟨Z755,Z4156,Z755,Z755⟩,Z1555,Z2387,Z3495⟩,⟨Z979,Z1751,Z2654,Z3690⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4019,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1275,(R u71 Z2003 71),Z2898⟩,⟨⟨(R Z602 u5 5),Z4093,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1433,(R u124 (R u108 Z2261 108) 124),(R Z3314 u127 127)⟩,⟨(R u65 Z821 65),(R Z1611 u64 64),Z2419,Z3550⟩,⟨(R Z1027 u5 5),Z1802,Z2704,Z3737⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4037,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1328,Z2045,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z664 70),Z4113,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1494,Z2329,Z3373⟩,⟨Z900,Z1634,(R u108 Z2467 108),Z3593⟩,⟨(R u70 Z1100 70),Z1852,Z2767,Z3786⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4055,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1376,Z2124,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R u7 Z706 7),(R (R Z4133 u50 50) u114 114),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1529,Z2348,Z3417⟩,⟨(R Z945 u67 67),(R (R Z1687 u105 105) u113 113),Z2607,Z3642⟩,⟨(R u71 Z1148 71),(R u6 Z1918 6),Z2813,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
