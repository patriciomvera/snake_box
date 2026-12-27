import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1095567 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3408255) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1062952877965025444) (lf 119310502125705) (lf 62129454227497)) (node (node (lf 1187977) (lf 15435874311) (lf 1187977) (lf 1187977)) (lf 105015642742935) (lf 12544200349672429617172) (lf 1085498367919587536)) (node (node (lf 10404368998033204142098) (lf 131952670539816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472877) (lf 53332555816989) (lf 70926620958785)) (node (node (lf 11611185315) (lf 136353804124246) (lf 11611185315) (lf 11611185315)) (lf 1597507) (lf 106390194929469984315408416) (lf 3547567))) (node (node (node (lf 1122437) (lf 12483338298) (lf 1122437) (lf 1122437)) (lf 62125695672361) (lf 1679437) (lf 132506789388457)) (node (node (lf 46730922074131) (lf 12885426193) (lf 46730922074131) (lf 46730922074131)) (lf 12953526455) (lf 999917328870719638) (lf 1675407239156629588)) (node (node (lf 14832345243) (lf 139650191573046) (lf 14832345243) (lf 14832345243)) (lf 69823216705583) (lf 1135030266232406172) (lf 3211529)) (node (node (lf 56628540203047) (lf 126459138850916) (lf 56628540203047) (lf 56628540203047)) (lf 125907840311491) (lf 15504007363) (lf 3473749))) (node (node (node (lf 79791760605864921497911300) (lf 15436128358) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532083) (lf 14966972615) (lf 139104396091565)) (node (node (lf 100615985504407) (lf 16107315312) (lf 100615985504407) (lf 100615985504407)) (lf 136902151184537) (lf 48933972287513) (lf 139104060407996)) (node (node (lf 12819095707) (lf 119859653066816) (lf 12819095707) (lf 12819095707)) (lf 140200551866527) (lf 69825364418639) (lf 3473689)) (node (lf 31338833174537) (lf 113812943986883) (lf 1062977070778040484) (lf 3514795))) (node (node (node (lf 9961593105864873607174) (lf 12214255623) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684927125) (lf 132505178579145) (lf 1080995317645164718)) (node (node (lf 84628054252200188107194376) (lf 125354526933016) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738222026797) (lf 1117015867454455960) (lf 70927023841377)) (node (node (lf 7084274890716363292816) (lf 138551887888456) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 96718788228421268288241712) (lf 140202699579599) (lf 3359031)) (node (lf 8560118005452542083208) (lf 44535120453701) (lf 1071984270166999206) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 128107668906181) (lf 62129453998121)) (node (node (lf 1204243) (lf 16643981319) (lf 1204243) (lf 1204243)) (lf 855785096552431766) (lf 1540279456911376406) (lf 1085498367650955440)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808194401632412) (lf 53332555767837) (lf 3195139)) (node (node (lf 125905692598437) (lf 125358956118106) (lf 125905692598437) (lf 125905692598437)) (lf 14161584323) (lf 123710025179297) (lf 3342663))) (node (node (node (lf 73735) (lf 13422862408) (lf 73735) (lf 73735)) (lf 91882494649641645491191824) (lf 14832771277) (lf 136905372803273)) (node (node (lf 10537345173) (lf 688145) (lf 10537345173) (lf 10537345173)) (lf 106115288719529) (lf 66526426882133) (lf 16712007896)) (node (node (lf 12684861589) (lf 117660227125306) (lf 12684861589) (lf 12684861589)) (lf 106115691405487) (lf 69825498701915) (lf 3244301)) (node (node (lf 127005338443943) (lf 139653278580836) (lf 127005338443943) (lf 127005338443943)) (lf 1026932878448541828) (lf 1603338648727093284) (lf 3473751))) (node (node (node (lf 7379454313395251101828) (lf 16644087928) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282388643) (lf 1712209) (lf 1135039063399366828)) (node (node (lf 118209782145171) (lf 16912621692) (lf 118209782145171) (lf 118209782145171)) (lf 34638710399003) (lf 66526963769369) (lf 1720445434923302974)) (node (node (lf 14966841503) (lf 131954281152576) (lf 14966841503) (lf 14966841503)) (lf 9371810785588751548590) (lf 140202833862875) (lf 3277083)) (node (lf 89464347826477860678582308) (lf 127007486189767) (lf 1892455) (lf 3359079))) (node (node (node (lf 1302663) (lf 12886007872) (lf 1302663) (lf 1302663)) (lf 103366039732372) (lf 8855378520966094717072) (lf 1974385)) (node (node (lf 101715631349897) (lf 138548666662936) (lf 101715631349897) (lf 101715631349897)) (lf 12953559227) (lf 122610379350227) (lf 70927023808577)) (node (node (lf 319523) (lf 15033172052) (lf 319523) (lf 319523)) (lf 96718788228420168508112928) (lf 9371954918370892693662) (lf 3506487)) (node (lf 483373) (lf 99135754527527676485877828) (lf 1908841) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 1089553) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 14161191059) (lf 17046683655) (lf 14161191059) (lf 14161191059)) (lf 35737953558553) (lf 122610110881943) (lf 1728691)) (node (node (lf 981871590655615122) (lf 117659958689846) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356244511) (lf 139103322218715) (lf 3350935)) (node (node (lf 1368103) (lf 138553095848026) (lf 1368103) (lf 1368103)) (lf 1017928977795809475) (lf 8302034753247350751392) (lf 3457353))) (node (node (node (lf 1122439) (lf 14362386518) (lf 1122439) (lf 1122439)) (lf 132504104607917) (lf 15906611405) (lf 9150666052579048063176)) (node (node (lf 47830433718291) (lf 14630920282) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297241) (lf 53332287348761) (lf 136904768684216)) (node (node (lf 2214846487) (lf 126456320278586) (lf 2214846487) (lf 2214846487)) (lf 106115691372703) (lf 53332690001951) (lf 3211535)) (node (node (lf 127005875298467) (lf 139653412798566) (lf 127005875298467) (lf 127005875298467)) (lf 56629748359235) (lf 130307497681093) (lf 3391835))) (node (node (node (lf 1679505) (lf 17046741118) (lf 1679505) (lf 1679505)) (lf 12685090995) (lf 62127843418185) (lf 132507192058063)) (node (node (lf 7896026205551489900678) (lf 100065759117336) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015911276699) (lf 119311441666201) (lf 140203773386943)) (node (node (lf 35736342732825) (lf 13422461000) (lf 35736342732825) (lf 35736342732825)) (lf 9371806279240076607646) (lf 123710025162911) (lf 3375401)) (node (lf 89464347826477860678565896) (lf 127008023044291) (lf 1612345848116068390) (lf 3506535))) (node (node (node (lf 1695903) (lf 1106004) (lf 1695903) (lf 1695903)) (lf 1396149973103861798) (lf 14430134467) (lf 1657386792259289136)) (node (node (lf 7969822190145161576584) (lf 105564391079976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685107373) (lf 122060556427474) (lf 70926889590897)) (node (node (lf 15235080355) (lf 16643981396) (lf 15235080355) (lf 15235080355)) (lf 106115691389089) (lf 70925010313297) (lf 3309885)) (node (lf 3288703013) (lf 99135754527527676485861384) (lf 66528037642343) (lf 3473785)))) (node (node (node (node (lf 73733) (lf 11274616837) (lf 73733) (lf 73733)) (lf 35737416622121) (lf 745549) (lf 136904835915977)) (node (node (lf 12013756563) (lf 11275477032) (lf 12013756563) (lf 12013756563)) (lf 35737953443865) (lf 999917878962176198) (lf 991317)) (node (node (lf 6241394717) (lf 126456051843126) (lf 6241394717) (lf 6241394717)) (lf 69823350956087) (lf 139103322218701) (lf 3514795)) (node (node (lf 56628003282983) (lf 131956428636256) (lf 56628003282983) (lf 56628003282983)) (lf 46734412161093) (lf 1013430876934635680) (lf 3342673))) (node (node (node (lf 1122313) (lf 15033475168) (lf 1122313) (lf 1122313)) (lf 8855301943827497320592) (lf 6375989319) (lf 139104396091621)) (node (node (lf 47832446984211) (lf 15302008932) (lf 47832446984211) (lf 47832446984211)) (lf 12416524441) (lf 53332287332425) (lf 16980476124)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 105015911309487) (lf 69825364451415) (lf 3326231)) (node (node (lf 8486322021408760414342) (lf 138555109113976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 56630687883331) (lf 130307766132901) (lf 3408225))) (node (node (node (lf 1417373) (lf 10200743943) (lf 1417373) (lf 1417373)) (lf 12685041813) (lf 123709085573325) (lf 140203773452495)) (node (node (lf 84628054144109948558278664) (lf 10201235480) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 104466222637210) (lf 136903761928345) (lf 140203706269886)) (node (node (lf 87045020344130017658339344) (lf 125357748158536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738222010401) (lf 140202699612375) (lf 3506473)) (node (lf 128104984289445) (lf 8486466154191170060422) (lf 131407277777063) (lf 3408241))) (node (node (node (lf 139273) (lf 15033171975) (lf 139273) (lf 139273)) (lf 105015777091763) (lf 981902380672499858) (lf 132507192107241)) (node (node (lf 50029725442067) (lf 119858042454056) (lf 50029725442067) (lf 50029725442067)) (lf 139100906021021) (lf 122060489244826) (lf 70926889525313)) (node (node (lf 55528357437477) (lf 123159664394326) (lf 55528357437477) (lf 55528357437477)) (lf 869299194305118368) (lf 106390194929471084095537232) (lf 3440961)) (node (lf 15906250925) (lf 110514274869385) (lf 66527500754985) (lf 3391869))))) (node (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 128106595147913) (lf 57731139051561)) (node (node (lf 1319057) (lf 15436144742) (lf 1319057) (lf 1319057)) (lf 855785096552530086) (lf 1761367) (lf 1085498367919587504)) (node (node (lf 87421711769747) (lf 136350717116456) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472861) (lf 68725718605909) (lf 70926084087873)) (node (node (lf 125905692565667) (lf 138552827412566) (lf 125905692565667) (lf 125905692565667)) (lf 4765294659) (lf 123710025212121) (lf 3260741))) (node (node (node (lf 1220741) (lf 12885426181) (lf 1220741) (lf 1220741)) (lf 62126769446957) (lf 5436448837) (lf 136904835899593)) (node (node (lf 46731190542357) (lf 12886089792) (lf 46731190542357) (lf 46731190542357)) (lf 12416639145) (lf 1777753) (lf 2039929)) (node (node (lf 10805813397) (lf 105565599039546) (lf 10805813397) (lf 10805813397)) (lf 69823216705567) (lf 1826911) (lf 3227913)) (node (node (lf 100616656707747) (lf 131956697071716) (lf 100616656707747) (lf 100616656707747)) (lf 125907840344261) (lf 15504007331) (lf 3359063))) (node (node (node (lf 110512261243017) (lf 16107044869) (lf 110512261243017) (lf 110512261243017)) (lf 1466531) (lf 16040714439) (lf 139104127590605)) (node (node (lf 118209782161559) (lf 16643981329) (lf 118209782161559) (lf 118209782161559)) (lf 136901614182553) (lf 66526426865689) (lf 2089087)) (node (node (lf 14966579355) (lf 123158187999296) (lf 14966579355) (lf 14966579355)) (lf 140200551833775) (lf 69825364418591) (lf 3490073)) (node (lf 31339370061833) (lf 118210990497987) (lf 1044961022799544484) (lf 3539297))) (node (node (node (lf 1302673) (lf 12214919222) (lf 1302673) (lf 1302673)) (lf 103366442500260) (lf 132506252353741) (lf 1144046262788145326)) (node (node (lf 119307280507029) (lf 126454038577176) (lf 119307280507029) (lf 119307280507029)) (lf 35738222026781) (lf 1794139) (lf 70927023841345)) (node (node (lf 8264866511433774596240) (lf 139651399532616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 96718788228421268288241696) (lf 140202699579551) (lf 3408183)) (node (lf 8560118009301034123400) (lf 48933166964805) (lf 1044962122311188646) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 1105925) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 119310502109321) (lf 66527500509225)) (node (node (lf 1812127763) (lf 16644104312) (lf 1812127763) (lf 1812127763)) (lf 855784546461073558) (lf 12617996333166656798742) (lf 1085497268139327664)) (node (node (lf 120409073901723) (lf 105565330604086) (lf 120409073901723) (lf 120409073901723)) (lf 1564735) (lf 68725987057741) (lf 3219847)) (node (node (lf 15369314469) (lf 126458467762266) (lf 15369314469) (lf 15369314469)) (lf 15235326147) (lf 123709890961617) (lf 3375433))) (node (node (node (lf 188423) (lf 688133) (lf 188423) (lf 188423)) (lf 106114751783085) (lf 15906513101) (lf 136905372803241)) (node (node (lf 702645114753925252) (lf 1187924) (lf 702645114753925252) (lf 702645114753925252)) (lf 136902151184567) (lf 48934106603545) (lf 16712007864)) (node (node (lf 14832345237) (lf 119859250413626) (lf 14832345237) (lf 14832345237)) (lf 106115691405471) (lf 53332690034719) (lf 3260685)) (node (node (lf 127005875314855) (lf 131956831289446) (lf 127005875314855) (lf 127005875314855)) (lf 1026932878649892996) (lf 130307766132963) (lf 3490135))) (node (node (node (lf 9887797121271134814212) (lf 16912449541) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12282388627) (lf 53331750412361) (lf 1080994217999302828)) (node (node (lf 118209782210711) (lf 17046683665) (lf 118209782210711) (lf 118209782210711)) (lf 1414164371881811994) (lf 66526426767385) (lf 1720445434923302974)) (node (node (lf 1318945) (lf 136352327729216) (lf 1318945) (lf 1318945)) (lf 9371810785588751548574) (lf 123710025195679) (lf 3277089)) (node (lf 89464347790445215167578120) (lf 127008023060679) (lf 196819561537606) (lf 3408231))) (node (node (node (lf 1433735) (lf 13422362631) (lf 1433735) (lf 1433735)) (lf 103366442385556) (lf 8855446076609906966672) (lf 62129454063665)) (node (node (lf 6789122479188201341064) (lf 139648178307096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557187757) (lf 122610379350171) (lf 70927023743073)) (node (node (lf 11208532131) (lf 15301640276) (lf 11208532131) (lf 11208532131)) (lf 106115691421881) (lf 9371950412022486253726) (lf 3522871)) (node (lf 483375) (lf 99135164195684672269221896) (lf 62129454243941) (lf 3408249)))) (node (node (node (node (lf 1597603) (lf 1187973) (lf 1597603) (lf 1597603)) (lf 16040583343) (lf 8560262138234951729288) (lf 128108608659625)) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (lf 66524816023607) (lf 119311441649815) (lf 15168323762)) (node (node (lf 981886983952629915) (lf 119858981978166) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823350956091) (lf 123709890977949) (lf 3416479)) (node (node (lf 30239321546787) (lf 139652607492186) (lf 30239321546787) (lf 30239321546787)) (lf 1613893) (lf 1013431976714764448) (lf 3490121))) (node (node (node (lf 1237127) (lf 14630469637) (lf 1237127) (lf 1237127)) (lf 132504104607913) (lf 5436465223) (lf 9150666052579048063144)) (node (node (lf 30238650343447) (lf 15033171985) (lf 30238650343447) (lf 30238650343447)) (lf 12953526441) (lf 66526426882121) (lf 2072701)) (node (node (lf 2080595991) (lf 131953878499386) (lf 2080595991) (lf 2080595991)) (lf 140200686117047) (lf 69825498701903) (lf 3244303)) (node (node (lf 127005875364007) (lf 136355548954736) (lf 127005875364007) (lf 127005875364007)) (lf 47834058006599) (lf 130307497681061) (lf 3440987))) (node (node (node (lf 1286277) (lf 1187847) (lf 1286277) (lf 1286277)) (lf 12416606373) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 7896026205551422750854) (lf 102264782405656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855787295844221082) (lf 136903762043033) (lf 17114710238)) (node (node (lf 53328528777241) (lf 117661166649416) (lf 53328528777241) (lf 53328528777241)) (lf 1581121) (lf 140202833862863) (lf 3408169)) (node (lf 128104447402149) (lf 127008023109831) (lf 196819494158374) (lf 3539303))) (node (node (node (lf 1695919) (lf 14362001415) (lf 1695919) (lf 1695919)) (lf 1396149973103861782) (lf 14430134419) (lf 1657395039200477232)) (node (node (lf 7969822190145161560200) (lf 109962437656616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685107357) (lf 999920078253867162) (lf 70926889590881)) (node (node (lf 1017911383462019235) (lf 16912449620) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 106115557171377) (lf 53332555735073) (lf 3350935)) (node (lf 4094009381) (lf 114912455614661) (lf 62129454243913) (lf 3539321)))) (node (node (node (node (lf 172037) (lf 11275378728) (lf 172037) (lf 172037)) (lf 62125695688745) (lf 745551) (lf 136904835915945)) (node (node (lf 14161240211) (lf 12214255633) (lf 14161240211) (lf 14161240211)) (lf 66524816023593) (lf 999917878962176150) (lf 1024101)) (node (node (lf 10805813403) (lf 131953610063926) (lf 10805813403) (lf 10805813403)) (lf 34638576148527) (lf 139103322218653) (lf 3547567)) (node (node (lf 56628540153895) (lf 136354475212896) (lf 56628540153895) (lf 56628540153895)) (lf 55531042054213) (lf 15504023779) (lf 3375445))) (node (node (node (lf 40134926082057) (lf 15301640197) (lf 40134926082057) (lf 40134926082057)) (lf 8855301943827497287824) (lf 14027448519) (lf 132507057823949)) (node (node (lf 47832447049751) (lf 15435874321) (lf 47832447049751) (lf 47832447049751)) (lf 16711622825) (lf 66526963769429) (lf 16980476092)) (node (node (lf 12819112095) (lf 109964048269376) (lf 12819112095) (lf 12819112095)) (lf 105015911309471) (lf 52232909938719) (lf 3375385)) (node (node (lf 8486322024707362447494) (lf 139654620758136) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 56630687948871) (lf 128108474179749) (lf 3440993))) (node (node (node (lf 1679517) (lf 10201653272) (lf 1679517) (lf 1679517)) (lf 12685090981) (lf 123709085573321) (lf 140203773452463)) (node (node (lf 84628054252200188107210772) (lf 117657945423896) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103366643826842) (lf 1117015867454570696) (lf 140203706269886)) (node (node (lf 106113677893785) (lf 126457259802696) (lf 106113677893785) (lf 106113677893785)) (lf 35737953509409) (lf 122610245099679) (lf 3522857)) (node (lf 6789194545579406164104) (lf 8486466157489772093574) (lf 128108608413863) (lf 3441009))) (node (node (node (lf 270353) (lf 15033491552) (lf 270353) (lf 270353)) (lf 105015777091751) (lf 51132995510293) (lf 132507192107217)) (node (node (lf 50031738724379) (lf 123156577386536) (lf 50031738724379) (lf 50031738724379)) (lf 12953559213) (lf 1810525) (lf 70926889394241)) (node (node (lf 10773348923200854310916) (lf 125358687682646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 869299194305052832) (lf 106389051217826615441096736) (lf 3473729)) (node (lf 12684992677) (lf 119311039013063) (lf 57731273269289) (lf 3416479))))) (node (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 119311039013061) (lf 66528037642313)) (node (node (lf 1450129) (lf 16107044871) (lf 1450129) (lf 1450129)) (lf 855785096552530070) (lf 1540282755513507910) (lf 8892402629997261095088)) (node (node (lf 120407194837147) (lf 138549740404776) (lf 120407194837147) (lf 120407194837147)) (lf 16980091053) (lf 53332555767885) (lf 3162371)) (node (node (lf 15369281699) (lf 139652339056726) (lf 15369281699) (lf 15369281699)) (lf 581699) (lf 123710025212113) (lf 3211591))) (node (node (node (lf 1351813) (lf 12885991488) (lf 1351813) (lf 1351813)) (lf 62126769446953) (lf 6241787981) (lf 136904835899561)) (node (node (lf 10268876947) (lf 13422362641) (lf 10268876947) (lf 10268876947)) (lf 12416639129) (lf 53332287348821) (lf 13872528070709319761976)) (node (node (lf 12684894365) (lf 109963645616186) (lf 12684894365) (lf 12684894365)) (lf 69823216672799) (lf 53332690034775) (lf 3178765)) (node (node (lf 127004935774371) (lf 136354743648356) (lf 127004935774371) (lf 127004935774371)) (lf 918844288368394372) (lf 1035953273856082082) (lf 3408215))) (node (node (node (lf 6198790635083801870468) (lf 16107217008) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1466515) (lf 16040845519) (lf 139104127590573)) (node (node (lf 100615985488019) (lf 16644186232) (lf 100615985488019) (lf 100615985488019)) (lf 9150449853405433495704) (lf 66526963769417) (lf 210015311880286)) (node (node (lf 12819095703) (lf 125357211287616) (lf 12819095703) (lf 12819095703)) (lf 140200551833759) (lf 123710025195735) (lf 3522841)) (node (lf 57727649128457) (lf 127007083520195) (lf 1062975421309026468) (lf 3375461))) (node (node (node (lf 1433745) (lf 12483354682) (lf 1433745) (lf 1433745)) (lf 103366442500244) (lf 132506252353737) (lf 9372026984762097385646)) (node (node (lf 119307817394325) (lf 131951596797976) (lf 119307817394325) (lf 119307817394325)) (lf 68723839311931) (lf 6376104027) (lf 70927023808625)) (node (node (lf 8265006124671624773776) (lf 14362001492) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 96718788228421268288176160) (lf 8265145767599913156766) (lf 3424567)) (node (lf 8560118009301034107016) (lf 40136939708425) (lf 1071984270166769830) (lf 3277173)))) (node (node (node (node (lf 1597575) (lf 1106053) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 8560262142083443769540) (lf 132506789404901)) (node (node (lf 10134659219) (lf 16912449543) (lf 10134659219) (lf 10134659219)) (lf 1515577) (lf 119311441748119) (lf 1859795)) (node (node (lf 120409073868947) (lf 109963377180726) (lf 120409073868947) (lf 120409073868947)) (lf 35738356244535) (lf 68725987057693) (lf 3227907)) (node (node (lf 15369347237) (lf 131956025983066) (lf 15369347237) (lf 15369347237)) (lf 14161600707) (lf 123709890961569) (lf 3408201))) (node (node (node (lf 319495) (lf 1089620) (lf 319495) (lf 319495)) (lf 132503030849705) (lf 14832738501) (lf 132506789159081)) (node (node (lf 1237015) (lf 14362001425) (lf 1237015) (lf 1237015)) (lf 101717107875993) (lf 53332287348809) (lf 16711876792)) (node (node (lf 14832607389) (lf 123157785346106) (lf 14832607389) (lf 14832607389)) (lf 140200686117051) (lf 53332690001999) (lf 3293453)) (node (node (lf 100617059360931) (lf 136354877866086) (lf 100617059360931) (lf 100617059360931)) (lf 1630279) (lf 128108474425541) (lf 3539287))) (node (node (node (lf 1286289) (lf 16912523388) (lf 1286289) (lf 1286289)) (lf 12550824099) (lf 62128917192783) (lf 1135039063399170220)) (node (node (lf 6715326495144419672198) (lf 17046839422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105016045559963) (lf 136904298930391) (lf 1720445434923302974)) (node (node (lf 35736342749209) (lf 138551351017536) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588751483038) (lf 123710025162959) (lf 3178789)) (node (lf 89464347826474012186542088) (lf 118211393151171) (lf 196819561537574) (lf 3424615))) (node (node (node (lf 1695879) (lf 13422878792) (lf 1695879) (lf 1695879)) (lf 1499191) (lf 8855446076609772716176) (lf 1657395039200673872)) (node (node (lf 7969714099905612644488) (lf 100066832859176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557187741) (lf 121510733439131) (lf 70927023743041)) (node (node (lf 15235063971) (lf 15435874388) (lf 15235063971) (lf 15235063971)) (lf 106115691421857) (lf 1843297) (lf 3391803)) (node (lf 483363) (lf 99135754527523827993837576) (lf 57731273498697) (lf 3424633)))) (node (node (node (node (lf 873787397950718084) (lf 10200743941) (lf 873787397950718084) (lf 873787397950718084)) (lf 1071961176731410598) (lf 8560262142083443769480) (lf 136905372803303)) (node (node (lf 12013723795) (lf 10201735192) (lf 12013723795) (lf 12013723795)) (lf 31339772715033) (lf 122609976631447) (lf 1024121)) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (lf 35738356211759) (lf 139103053766861) (lf 3449251)) (node (node (lf 56627600613411) (lf 125359358771296) (lf 56627600613411) (lf 56627600613411)) (lf 46734143692867) (lf 1013431976714698912) (lf 3539273))) (node (node (node (lf 1368199) (lf 14630821978) (lf 1368199) (lf 1368199)) (lf 7084346957107568115856) (lf 6376005711) (lf 8855486620552901755048)) (node (node (lf 47830836387863) (lf 15033573472) (lf 47830836387863) (lf 47830836387863)) (lf 12953526425) (lf 48934106505241) (lf 1711438235534327868)) (node (node (lf 4228112407) (lf 136351925076026) (lf 4228112407) (lf 4228112407)) (lf 140200686117039) (lf 69825498701855) (lf 3260687)) (node (node (lf 6715398561535624495238) (lf 138554572243056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630151028807) (lf 125909316706469) (lf 3318163))) (node (node (node (lf 1417349) (lf 1105937) (lf 1417349) (lf 1417349)) (lf 12416606357) (lf 62128917192777) (lf 140203907735759)) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (lf 104466222637234) (lf 136904298930377) (lf 17114710206)) (node (node (lf 53330676293661) (lf 119860189937736) (lf 53330676293661) (lf 53330676293661)) (lf 35738356260913) (lf 140202833862815) (lf 3424553)) (node (lf 128104984289447) (lf 7896134315035445444742) (lf 128108608643271) (lf 3285391))) (node (node (node (lf 927837191354318982) (lf 14362402902) (lf 927837191354318982) (lf 927837191354318982)) (lf 1396146674501730326) (lf 14698569923) (lf 13577380161131920359472)) (node (node (lf 1269787) (lf 11274977320) (lf 1269787) (lf 1269787)) (lf 16980091067) (lf 122060556427418) (lf 70926889590849)) (node (node (lf 1351717) (lf 17046683732) (lf 1351717) (lf 1351717)) (lf 106115288670369) (lf 53332287299617) (lf 3375425)) (node (lf 11879686309) (lf 119310502125765) (lf 62129454243881) (lf 3187075)))) (node (node (node (node (lf 303109) (lf 12214255621) (lf 303109) (lf 303109)) (lf 62126769446959) (lf 745539) (lf 136905372803301)) (node (node (lf 7748434236364146507923) (lf 12215001142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023577) (lf 972895731106496662) (lf 1024085)) (node (node (lf 10537361557) (lf 136351656640566) (lf 10537361557) (lf 10537361557)) (lf 34638576148511) (lf 1008927827197264028) (lf 3383707)) (node (node (lf 56628003266595) (lf 138553498501216) (lf 56628003266595) (lf 56628003266595)) (lf 97926681115943859833552900) (lf 15369789635) (lf 3391829))) (node (node (node (lf 79790579942186610048679940) (lf 15301910628) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8855301943827363070096) (lf 14966989007) (lf 132507057823917)) (node (node (lf 84023517546408279781031942) (lf 15436226662) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711622809) (lf 53332287332377) (lf 16980345020)) (node (node (lf 14966595743) (lf 12885590080) (lf 14966595743) (lf 14966595743)) (lf 140200551866551) (lf 69825364451407) (lf 3408153)) (node (node (lf 8486322024707295297670) (lf 139654889193596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 98531217785703672605851654) (lf 130307497435301) (lf 3473761))) (node (node (node (lf 1679533) (lf 11274616839) (lf 1679533) (lf 1679533)) (lf 12685090965) (lf 132506252353743) (lf 1144046262788341966)) (node (node (lf 84628054252196339615170568) (lf 119856968712216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104466155454618) (lf 1008925627905540248) (lf 70927023841401)) (node (node (lf 123708011454621) (lf 131954818023496) (lf 123708011454621) (lf 123708011454621)) (lf 70922862469153) (lf 140202699612367) (lf 3178801)) (node (lf 8560118009301034123428) (lf 8486466157489704943750) (lf 131407143297191) (lf 3457393))) (node (node (node (lf 401425) (lf 15301640199) (lf 401425) (lf 401425)) (lf 105015777091735) (lf 6241820693) (lf 132507057856721)) (node (node (lf 50031738740763) (lf 125355600674856) (lf 50031738740763) (lf 50031738740763)) (lf 12953559197) (lf 53332555817045) (lf 70926621089889)) (node (node (lf 11342749859) (lf 126458199326806) (lf 11342749859) (lf 11342749859)) (lf 869299194036617376) (lf 106390194929471084095537184) (lf 3506497)) (node (lf 15906218149) (lf 128107132035271) (lf 66528037642341) (lf 3359103))))) (node (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (lf 385063) (lf 128107132035269) (lf 66528037642281)) (node (node (lf 1712273) (lf 16107233392) (lf 1712273) (lf 1712273)) (lf 828762948696850582) (lf 1540282755513507862) (lf 1085498367919390896)) (node (node (lf 120407060603027) (lf 139649252048936) (lf 120407060603027) (lf 120407060603027)) (lf 16980091037) (lf 68725987057749) (lf 3187075)) (node (node (lf 11611218085) (lf 123159932829786) (lf 11611218085) (lf 11611218085)) (lf 13356277955) (lf 123710025212065) (lf 3227975))) (node (node (node (lf 1613957) (lf 13422362629) (lf 1613957) (lf 1613957)) (lf 91880723694654925561987088) (lf 14027432133) (lf 128108474212521)) (node (node (lf 10537312403) (lf 13422960712) (lf 10537312403) (lf 10537312403)) (lf 16711622839) (lf 48934106603593) (lf 136904835801273)) (node (node (lf 14832378013) (lf 12482936890) (lf 14832378013) (lf 14832378013)) (lf 106115691405495) (lf 53332690034767) (lf 3195149)) (node (node (lf 100617059377319) (lf 138553766936676) (lf 100617059377319) (lf 100617059377319)) (lf 1026930679425286276) (lf 1876069) (lf 3424599))) (node (node (node (lf 7379382255801213173892) (lf 16643981317) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12550856883) (lf 1071978771065200838) (lf 1135039063399366860)) (node (node (lf 118208171532435) (lf 16912449553) (lf 118208171532435) (lf 118208171532435)) (lf 1531963) (lf 53332287234073) (lf 210015311880254)) (node (node (lf 14966579351) (lf 126456722931776) (lf 14966579351) (lf 14966579351)) (lf 7084410014100092207262) (lf 123710025195727) (lf 3244315)) (node (lf 89462576903014139050622984) (lf 118211393167559) (lf 1062977070777794724) (lf 3391845))) (node (node (node (lf 1695889) (lf 12885426183) (lf 1695889) (lf 1695889)) (lf 101167016476820) (lf 8265082710607389065360) (lf 1144045712428351662)) (node (node (lf 119307280490633) (lf 136349643374616) (lf 119307280490633) (lf 119307280490633)) (lf 11658900736126696652828) (lf 1558297154291458074) (lf 70927023808609)) (node (node (lf 8265006124671490523280) (lf 14630469716) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 96718788228421268019740704) (lf 9371954918371161129118) (lf 3473719)) (node (lf 3959791651) (lf 57729259986953) (lf 1071983720075411622) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 1187845) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 7969930299079227113608) (lf 136904835916005)) (node (node (lf 10403094675) (lf 16912539772) (lf 10403094675) (lf 10403094675)) (lf 35737953558569) (lf 122610110881991) (lf 1859763)) (node (node (lf 837756402579759250) (lf 12214501430) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356244527) (lf 123709890977997) (lf 3326211)) (node (node (lf 8412490009117514285188) (lf 136354072559706) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15235342531) (lf 1013431976714764496) (lf 3424585))) (node (node (node (lf 581639) (lf 14362001413) (lf 581639) (lf 581639)) (lf 106114751766697) (lf 15906480325) (lf 136904835670185)) (node (node (lf 30238247673875) (lf 14362484822) (lf 30238247673875) (lf 30238247673875)) (lf 136901614297257) (lf 66526963769431) (lf 136904768684216)) (node (node (lf 1302559) (lf 125356808634426) (lf 1302559) (lf 1302559)) (lf 106115691372719) (lf 69825498701911) (lf 3162383)) (node (node (lf 127005338427555) (lf 138553901154406) (lf 127005338427555) (lf 127005338427555)) (lf 47833655337027) (lf 128108474425509) (lf 3359067))) (node (node (node (lf 1417361) (lf 17046683653) (lf 1417361) (lf 1417361)) (lf 12550824083) (lf 53331750395977) (lf 140203907735783)) (node (node (lf 7895918115861830975622) (lf 92369177608216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916399648923) (lf 136903762043081) (lf 210015244501054)) (node (node (lf 53330676293663) (lf 139650862661696) (lf 53330676293663) (lf 53330676293663)) (lf 9371810785588483047582) (lf 140202833862871) (lf 3195173)) (node (lf 89464347826477860678582280) (lf 127007486173379) (lf 1612345848116068390) (lf 3457383))) (node (node (node (lf 1433759) (lf 688135) (lf 1433759) (lf 1433759)) (lf 31339772698647) (lf 14698602707) (lf 1657395039200673840)) (node (node (lf 7969822186296669536392) (lf 102265856147496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139101174472891) (lf 122610245066907) (lf 70927023611969)) (node (node (lf 12013854883) (lf 16107044948) (lf 12013854883) (lf 12013854883)) (lf 106115691389105) (lf 53332689952801) (lf 3473723)) (node (lf 401453) (lf 99135754527527676485877768) (lf 57731273498665) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 10201636888) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 8560262142083443753096) (lf 132506789404873)) (node (node (lf 14161207443) (lf 11274616849) (lf 14161207443) (lf 14161207443)) (lf 66524279136297) (lf 122609976533143) (lf 991333)) (node (node (lf 4093911069) (lf 125356540198966) (lf 4093911069) (lf 4093911069)) (lf 35738356211743) (lf 139103053766813) (lf 3482023)) (node (node (lf 30239724216359) (lf 126458870415456) (lf 30239724216359) (lf 30239724216359)) (lf 55530236715075) (lf 1013431976446263456) (lf 3244363))) (node (node (node (lf 1630343) (lf 15033171973) (lf 1630343) (lf 1630343)) (lf 8855234388183685070992) (lf 647239) (lf 9150666052579047833768)) (node (node (lf 47832447000599) (lf 15301640209) (lf 47832447000599) (lf 47832447000599)) (lf 16711688377) (lf 66526426882073) (lf 139104127525053)) (node (node (lf 6375596055) (lf 138550948364346) (lf 6375596055) (lf 6375596055)) (lf 140200686117023) (lf 52232909938767) (lf 3326223)) (node (node (lf 8486285992611741450374) (lf 139654083887216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687899719) (lf 130307766132933) (lf 3375457))) (node (node (node (lf 1679493) (lf 1187975) (lf 1679493) (lf 1679493)) (lf 12685041829) (lf 101553901350691461298487312) (lf 140203907735727)) (node (node (lf 48932092846103) (lf 109961363914776) (lf 48932092846103) (lf 48932092846103)) (lf 855787295844221082) (lf 136904298930329) (lf 17114579134)) (node (node (lf 53330676293657) (lf 123158724870216) (lf 53330676293657) (lf 53330676293657)) (lf 35738356162593) (lf 122610245099727) (lf 3457321)) (node (lf 128105521160359) (lf 8486430125394151096454) (lf 131407277777095) (lf 3375473))) (node (node (node (lf 1187857) (lf 14630838362) (lf 1187857) (lf 1187857)) (lf 11437260579666835849238) (lf 14698569875) (lf 13577380161131920359472)) (node (node (lf 50029859676187) (lf 117659019165736) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021037) (lf 120960977617050) (lf 70926889525345)) (node (node (lf 55528088969251) (lf 119861129461846) (lf 55528088969251) (lf 55528088969251)) (lf 869299194305118384) (lf 70925010214945) (lf 3408193)) (node (lf 12685025453) (lf 128106595147973) (lf 66527500755017) (lf 3219847)))) (node (node (node (node (lf 565253) (lf 12214902838) (lf 565253) (lf 565253)) (lf 35737416605737) (lf 1486237360290627650) (lf 132506789388489)) (node (node (lf 1220629) (lf 12483436602) (lf 1220629) (lf 1220629)) (lf 66524279021593) (lf 999917878962077846) (lf 827477)) (node (node (lf 12684861595) (lf 138550679928886) (lf 12684861595) (lf 12684861595)) (lf 69823216705591) (lf 1135028616763637916) (lf 3178761)) (node (node (lf 56628540137507) (lf 139653010145376) (lf 56628540137507) (lf 56628540137507)) (lf 125907571876035) (lf 15369789603) (lf 3424597))) (node (node (node (lf 79791760533807327459983364) (lf 15435874309) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1499315) (lf 16040730831) (lf 139104396091597)) (node (node (lf 100615582834835) (lf 16107044881) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184553) (lf 66526426865737) (lf 139104060407996)) (node (node (lf 10671579287) (lf 117660629778496) (lf 10671579287) (lf 10671579287)) (lf 140200551866543) (lf 69825364451359) (lf 3424537)) (node (lf 1384489) (lf 98531217821735768159698950) (lf 1062977070778040516) (lf 3490145))) (node (node (node (lf 918828892453732484) (lf 11275395112) (lf 918828892453732484) (lf 918828892453732484)) (lf 12416491669) (lf 123709085556937) (lf 1144046262788341934)) (node (node (lf 84628054252200188107210760) (lf 123155503644696) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1548349) (lf 1117015867454570648) (lf 70927023841393)) (node (node (lf 123708011454617) (lf 136352864600136) (lf 123708011454617) (lf 123708011454617)) (lf 96716463925156082222497824) (lf 140202699612319) (lf 3211569)) (node (lf 8560081976655523119240) (lf 1646665) (lf 1071984270166999238) (lf 3482023))) (node (node (node (lf 663569) (lf 15301927012) (lf 663569) (lf 663569)) (lf 101717107859607) (lf 5704818709) (lf 132507057856689)) (node (node (lf 50031738707987) (lf 126455112319016) (lf 50031738707987) (lf 50031738707987)) (lf 16980123837) (lf 68725987057755) (lf 70926621089857)) (node (node (lf 125905424130211) (lf 131955757547606) (lf 125905424130211) (lf 125905424130211)) (lf 869298094524989600) (lf 106390194929471083827036192) (lf 3522881)) (node (lf 15906349229) (lf 128107668906183) (lf 62129454227529) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p1095567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ac26788270ae2208c00f801b00321e6c39e87410aee12043ce87130f1a0fc42f48a208f37133441b882b099e209c2b88823003e006c00c873d0e8212043cd879d0e3a1c4c3fe878d0d92148c2b7852907d620cc1d6846f09411cf600f801b0032038439e87130f3a287e240874189f6141c544884a8ae3007c00d801902ae2b4407086ef0e7a1d0442787130e2e1e743c8848109fa15c441983eb08de156455741cb839620bc06b80ad003e006c00c882b143e0c2c56a884f15a620dc0ab80e114971cf4389879d090213f4525883295ab035c4178a1f0632298c40e4ad3901e202c2a7849f0d521b5c3698a030bae04ec1fe4a538d3e20ea50fc82b0d5a1aa434f883b054e0aec307881d103220fc0cd8a1f14a52b4600f801b0032055c070873d0e7e1c4c38a879d0ef212041b184fb0a0e0b7c35e884a959f0e1c1eb4aaf875a128254fc69d10952a5e15386ae94fb29f439d40d7955e035a548c10d05b92a3631d805e95130bfc35e4a5f94be1fca06bc0d71511297e0e689ff8e361d6a06bc4a301ae072e554882281af035c0e5881c8eab1fbc3aa41cb8946298a06bc82f01ae0c2c18c8a8c81af128c05680d7109e2a4454f883f105612f42608837104e1aa42a786290c5e127c4218819075a072a06bc4a30d52035c37688430c522a5a06bc0d7015a2a4455041cb803a006452f8225039627fc2e74acd85fe098a565c63b0d152b2631f8aa6958f0edc2e54ac5876e173a51eca3d0d8d29de2f585cc94df0edc24247578eae1e445374a73864e29da537c01f003a006450c82a703221aac2f48a73039a29bc4134ac3848e0cf416b4a7594ea29aa560c52f0d912abe05b881d094612dc5574abf8ac22af632c86d295770f2c2ef4ab98d8a2ade51987b694931b5452486d6956b083c03a4ab38f3e1604558c7150f752abe5318846955b0eb42e54a73803a00642f4862f14e52a3e00f80190bd22a3c1f8845510852aae2a2849a95530adc3564a9f89462a7a3e3c7fb0f8d2a9e320805e954b27743a847438f821d0a529c01b00320384529873a951b213c36b854f15192a7e41584bd098220dc413854f153d2a265448846954718a43544aa1953a1b1a54fc3cb093d2a7640187150eca09c254dc76115331ffc3ba4a9189461aa45488a97904e13044154a918322284c5484a958e2a1fb2549c7ed0fde1de2547c6150c562a3c41f4a91907e18bc547c19b10312a3641b84bd10552a2e3178a3a9513130c4154a8789f613ca542c24105b92a0e18c827095030c643634a7f8c56210a53ec71d0ffa1b2253dc2ff05420de253cc2f505ad29de123828494eb202c00b823f14320a9c10786ab10561a7c41d860f0c4a06dc007816b04c6099c18380aa94e7073440c4a7193da173a537c3ed10320edc0d5883e94db1fc44f685cc94d708fc153828494d31c5c3ab4a678c8a017a520c61b14811fe63fd87f894b7166c30785de943f007400c82710ec21c743a88a1f1032297c0e64a1f84e21d9c38b87cf143e17320eac1d514b5293e1558333050a0a2434881b3149d2996155880b002e08fc50c8a57041e06dc007816b04c6099c17e80aa94c70a9c35649fd93fa1ff252dc14b10160ff441b815710460aac199828505120df41248209036d0ff6266854f0b2e126c24f847108761aa41fe83d683ab0abc0a5880b14b620dc0ab882306660a241be81d50d55298630786ae94bf17a42fd882714bb133c3544a5b899a153c2cb849b093e10ec23886a90c5e0f5a52cc5290d91295e11f82a1050929563e485cc94a71c743b0827094a308cc1bf4a4f901e202c52785610ac601d2527c80f101612841e985dd00ea0cdc36c4a4d855e1aaa50fc5e9143d292e2ac86d69493158c32b8074948f18e43454a458602017a521c23f05460a1a50fca1f1046290615f86aa947f1fec3ce4a3d94661e2a51dc2bb0d5d287e0ab8a1e947313343544a378e3a1ff43634a3583160772519c7ff0ff9276e38e89da94631fb43f787da945f15642504a2d8fe21a92515c24b04920052514c2ab0d55289e15586ac8f27183c35447198e321e4a512c6cf14471e9c3f7880294430adc3554a1f8d52133441b47878fce1e1a50ec8470d3220aa50dc2ff06fd286611f82a7050d285e30a86a8942b0bfc35d4a138796186426785e30d1a1272508c3bb0b95283e3ff87c8941b10b402f4a0b89ae1ab2504c5c30b8210bc31e805e940f170c2e0842f0749280e2218a02940b196c22180749407084c03a4a018b9a07244ffc7c913fb1ffc3a849fb86820cfc03a49f98b3e1a4a4fbc6550da527d605d80b913d527ce13889f18b9a27be3b389ed8fbe1f3a4f5c19f034227564ea800093d3043427949e7816e09ca4f2c19b04e1278e23b84750029278628a805e8e631cc4393c04b0e171c2c39347058e0a00024efc00100961c143fa872493bb1ffc3b049db8f92172a4ecc24105d20b5a4ebc31f0d8d0f061e0839093ab018438487f70e61274e398806093a311c42398014939f06ac2f149cb8d3225b24e3c9c71396062c485829b11d927364b685f112dd272e4e382970526062c47849c9939225e42628952939312bc2598956938f0a3413149c5938a271c4b284af12d1271e25d84a912f127164b88981094a266a4e1c6970d3225aa4e0c10f0006017a4dfc023011e0474087806300bd) (ReplayFast.packedGroup 6 0x172c2fa889896a71bac5a5cab9168d2c6646688ab0a462ccc5a588bd0dd602140418b4f114e2d1c3db871d0ffa1cf436488a306160c7c58c4b4f810e02041e58619099e10525a5c6eb0d8a1ff4401871d0e2a1edc3e68b47114e2d3c34c88c516962d4626786ae969f1bac36287fd0e3a1edc59982bd056e225445184bd169b055c2be4b4b8bd218bc44c8b49833617325a3c4b9168711542bc49fd919a22ac29185830e26231435689fd0d512a763768319153a1cf259ec8030ecb1fbc3b249fd851a298c40e8aa90576227444a88a311320c6434f88b90c46229c01d8b3b13fa1b3a58ac803161b1fbc3e64ab18c1e203a389c69911550f6e03b8051009a14842a2851e80ef2ac44558b3d00ee148c3898b33115622d458a82430d5622bc252880f0bd21a3c457806710ae204c30786230c3a22f41ed88a711820edc22a84850f461c743c583e907260e445864b158d4e0fac14688ab115e22d42528895047e090415b889d113e228c59b8b4516291c4e03180671562159427588ab115e22d42528b3d00ee148c42b88130d261a6434f88c5117216742cf801516860a3415b82bd054e228c44a889d016e2cdc3898b458f561f043b44b438d56188c2d784dd014a099a5a0c00f00221692558c8ab0b062ac259ec8ab15632cf459947ed95621fb259ecb3d0d592cfe34e88c8967b22bc4558523051a298c15e82bb056e227444a8899114602dc25584870f461c743a886a910a6229c01d880f167717a4307861d117a23040cd8b35844a073a429c623101f1a7c45c471384e60c2c18682dd113d01de028804d09d2147c28e858300ee1aec34888ab009a204c34c869f118a22e4354881d0b7209a404880aa80ef13a4028804d0a3a160c28f88b1115622bc29184fb166a225459d87a50e261ec4429880f00ee0bd457f889e967712ac24380b7113a298c5994b3980c6013404d8110966f02dc2434b3591562074599c69911892cc6112866e965f05b43494b2d88ee043a3adc6ef0eb52cae157828696530aec3554b278362178a592c051009a1472591c5110d7920ce0ab883294b30c4c52c477f90120d8c38dc71b0efd2c8622a86f70ced2c7e22a866c963b1c0c58dc4550ced2c661bd82ef113d2c5e14f86a4872f0e5c1d783ec962b08fc44e8b13816e2c461868272961f090c586c24500292c2e34f88aa8ec31854355473b8ec21ffc39d4b0990a6203c03b80a10146277a384c7f70e111cc63988060960f02dc13a4b058cda276c3eb4317829e0c5c1b34b0385760792580c7cf016e1c5c3b382748e4b1c9402547078a4614a427888b08e0b1c1c3824aff83d207b427380fb01fe107420c89de95971bb4365c3130d9509fe0b5827f04cd29162318aca812b025406643038606291257ec42b084e16fa57dc653035e178257bcaf715f3146432186b895ef299c35c86bb0a36291257ac6d30dae0cdc5014a8f87a62a3a579c42d07492bc64ca84cd12f52bbe21683a895b72b6c57788f30c022562577c6090bfe23f2576c6530d112bae0418087115e22d4266859695d325ec2f5897c95cf00cc01b84a110e92b6e56d89a295bf0c04321864515bd2b9646086eb1199180e2f48025004e20a42fd8603108220f4571c59b0b852b8618086410c7e2b7e4f0805f15bb0c0c35e43018d721aec18089e095b72574301890095b32b644ad860311fd2b662f685ef11e5278628b89e095af0bfc1324ad58792177a30bc6170bc12a9e0938431154d2b4e1cf85c295a308343404ab383460a1a3c8c7df0f212a3e32885de94ff0eb42f34a75861a0644138479d863e2b023cac1fb00bd0fae15e86aa84df211c1f5828d01ae2054056801f00321aac35685e90946136426b84d31056209c41b882f0d3e20ec30e860f108620fc22a83b707e21e2c38e87c90b9e06441378a8e87d70fac423475b8a5e1cf618c86c887d7035c40a801f00320af453a879d103a136426b873d1056209c41b88230d3e20ec35586250c3a183c40c8843107e29fc22a83b70eb60fac38d8794955f14bc5608aab9446121254fc7ef0f4d207615e86ac8f3b0af425186ac8ea70af4357473d81ae205415e86ab015a136426b882b104e20dc3a9873c8eaf1ffc3d147538f3a1e8438987170ea61d5c40e4a8f9432207253fc01d003217d45294a7581ae205415e882f14cb134c3564a53844a0742528c18b0c421702527c64114970c1435d4a1d860e0c1450e4a1f8566294250ec63f00bd213e12082f505a91cde12082e904c5035e06b8a1c8e2301843888736906711542bf479b8f921ffc3c540d781ae02dc40e80ad01aa20ac53a8a9e8e831d440e645778a5e1b122b8c10d09f1072e2378aaa81af20bc06b80ad03960a3435585e90aee208c2b884cf104e20ac266883701aa007c00d80190e8212043ce87130f1a0fc422a88430c56185440c8a65052a20722bbc82b051a0a6440c86ab0c4a294a2b8c28d0d5907565598480839720bc06b80ad003e006c00c81cb099a133c41b882b104e075418585711046055c2bb80e11496213a2b8c73d0f3a1c4c3cd85708e7b007c00d8a1e8aef0c2c18c857194d620720eac4cf104e20ac26688370aee213c2b88823003e006c39e874109021e74389879b103a293c0ea479b94421d4e3c68753003e007400c85e9151e07341f8881908aa29fa2bbc4cd106e)) (q (ReplayFast.packedGroup 6 0xf841f2857b0af20d740e747418c3a19f44c48945122e20ec43e88b7134224bc47e8687051e066c50e82710d7a1d8c27d8b6687fb26fc5e6830b17a62f2c03a8563066e0d1409d81450da60ff433d8acf08e20f5c24f84d315b22f7c3a085e90c3a251448b89a111c22f7447e474197a62f7c0dd86910d1a26fc5e586ab051a2f2431c883d122e26844ac88e111fa27440cd803b0bf605cc52a81750ffe1d0256ccad917bf18ac5944ad9979a26fc03a856317a605145e58acf08e20f5c24f84d3068a0cdc1858ad90d3e24f44b6890f11b223d45eec29917b7066c4f94bc98d761a2c1828234959f158c3698145068a0cdc5e6830b17a62f2c24d84a109a60eb456783d7071e1a4c5ed86bb04ae09445e286ab0bd218ac5ee894511c223f414c8bc897bb2f645ea8bdd0d3e24f4487829907b52f7646888d5051e0f6a5edc6390cf21aac14682bb17922b645ea8bd707b62f6634f896c97af1a7c4874bd58d3e23d25e4c9171342256447e85fb07b7066c1ed4ae7979a26fc241855908de1b5c3698ae70cae2f225e9cbcd137e193c5d38a170c2a1b542b1848f0bca2ad601a8ab497a3195c5e7c33f0da92f362b089f69797133c5514bc980ea2f1e0a084f8978b18742e34bc38d3e21fa5dfc3450dad19ee33d8bbe97831a0c344863f08cd19f633e8bbf88ce10a435c4b85911601d23fac1eb0e611cbe3fa872e943b20f450e4ab1934e1a7c4b94a2b8a4a2dca407c6b90d7a20b450e47fd867a0a2a026c8ab101e1ff45cb85d50a3e2eec4558511116a129402688bd0906021c040885700ce13ec55888a7076e2efc4668a2b0a5e2e125dfcb97009a01dc03280671763198436947fd89f601dc2ea804d1776147c28888b511562e5c252806500ce198436988cd15ca14bc36287fd0ffe1edc515857d114e136444a81571436228a5cbcbbb137f26fc4554b0f844a19da558c623082e10541cf83dc8f3f1fbc3cf4a2b91822334572852f168d0136026860f1751278e1238692809b1aa4026859b175101360268bba937f2bac407404d8baa147c4558ab10a22120c026881310ae1aac34f88b9057a13744df85c30b820e7c35b8b0f0d2211dc0558268937f094c0c289e30d25175628f88af0e2623142ea84d308de28ac349885700ee26fc2508063047e0252515c8af00ee1c4c462851f137e17544558a2b0b3a203a515c46f0942134c455806310ae2ed40668a2b101d26fe4578713118a175426788ab10ae019c4df838f07ae166c40749bf8a3e22bc23780770d2613e439fc2411761175638988c50a3e22bc237807700ca018c42b849b0baa1b5c3568bbf04fa0d1c5b180650e2623142ea851f115e01dc237806710ae1b4c24c86a90bae0e3c1eb86290cc1175638988c514c6175238ac7ef0e7d175646680770a3e22bc38988c51776144445a871508de12641d6849b01060204031804f10ae014444e8a1b11460c645cb86af0bd226fc34985d50d8e22f45b8cb71100926fe04a80f3048226fc27c4b97919a2274056828d172d1c5623784990936018c42b80670d5a1aa438a88cd15ca1bbc50b862911460f5c15582c10022033238ac6a90bd21ab4146846f0932126c03188570dae1b4c185827d0bae227445e8bbf11461c0c460862b1132066c38a4bbf84fa0b045da80cc977b1a744554bbb967e22aa3c7c7ef0f1d2ee63b282728ed71e043b54bb7815a1282515c81310ae005451589f8976b024c27c4bb38316076a5d8c063009a2ebe04c810e9457204c42b8a2a975b166c5d5c23f0d252c3e4098857161e1a4a5d4cb0b11712e9e32786d2974b27b43d44ba385ea0d1a5d0cb8d0ef52e7e5b38800973b17ac2e58b9b962a1b225a1c4ad16852e6658a86c4972f09cc5cac76b0f0220243634b9389961a925c8c5af0d252e3e2948b5a971b1f7c3ee4b8b8be62b1a5c4c3b708aa0fa25c3c06500ce166c3304b8596ba1212592c2450d252bae31c8087010a1874345451f8a3e01dc0438083009a01442cb851c8a3f01dc592856d0a3e2bac5c1c71311892e062cd818b0c26170a59cc3130d8d147e455880f0e262314028804d164a147c26a88a709ae225425188b100ee019403180671436228c5c088cd0da61b5c5c1834704820bd435d86390cc2166c3498b3905b52e0e0328067054e1aac30e860f0cc12e0629c8b7d113a0a9c355861d0c1e230445e86ed16ff0edc555caab0d892df605b8291166e0c645a282729437021404182b714352dee007801308f12de613989f504e11cce399806096ef18342df4b75876e2dce24287a916e31f7c3e785ca96df182c3524b6d890e2dae3d587c1100e1b1255bcab70af91fb60ab87010afa1fb43524b698f4a2d9e3fd87b115fd2d9617a82da8f7f1f043df4b638d262d8616884f896bf055c59b857d16bb1d5c3db4b5b8d8a2d663368b578ffa2d563ff87d696a7090416b4b4f810602040618b19856203c238ec2250336295438e87d70cdd214e12082d48e2f2d043494715917a0eb41edc5cf0f9e1c5c3b3827080ef0144026807707b6153c2ac851c87b70f6c455871510a62302523c4d3112927f6269881c90a7021c0428699118a1a7c45c861d148d1c564fe8077116a23341ed88ab0a4613ec58c889d16a6229c59988cd1156148c2678b4f117a1bac36288030e2a1f3442980870102105435783ad055e) (ReplayFast.packedGroup 6 0x940118266981b090c3494c0b80da01a42b44893828e033a447cb4504e9222e445888f098a132c46f488f92ae132446b488b9336239c263895e910f051c06948838b42177a43fc2430d2605b4131487b84ca09ac121818e808f0204023487790ee23b414888ce90ef0a6414788d090eb237405b891290e30324142486d804a008c1354869806e00d42f3486584ce09940fd818e90c70c34147836090bf188c357485b82ae0a641b44857861a0a3c0cd827115360d8242ac28f0336073c01484b1166d21363708576802b211400a48359062218a408c82d10bd2036412885a9017207c42b47ff909a21523fdc83910151fde42487fe8fcf21443fd47e590521fda3eac8170fcd1f0642087e48f6320f43ea47af90361f023d5c8210f611e0e41a87ae80eb204c03a477390261eaa024c8110f0500c60108030802f005c3b9404780420122022c021008901060108046805301e4014403d80f200f201fc079008100a6014803e807b00a401e40418052010203ac80d00e9003600680748017002c03a4009801201d200ac8870029218e43a801490bf21c400a485b90d2005242bc863002921564478014901721ec00a47ff911600523fdc89300291fde43680148fcf216c00a47e5910600523eac87f00291f0642f80148f63219400a47af90ee00523d5c85700291e0e42a801480d701ac00a406980d2005201bc037002900d601a8014806300c400a477390160052036c06d002900ce019801480031dcc00047398ee61ce2030c7d500c11c3e3ea870e8f031f543c1470d8fce1c32391c7e70e451d3e3fb874e8edb1fec3d847458ff61db239ac7ff0f5d1cae3c087448e531f043d546a18fca1a82030c73500c1012e394804a8e1f1cac02540018e1e0002386c70d00012cee1478b3a93eb00ac4fa49eb805a27aa553c083154d274601b89d08137026404d4bb588ee2ed2604c4770ae12bd601b8af48f8b1bdc3e24a1d8c72287213fc24904fd301e3748a8097d30b0c5f44a9984922a625f0c2c317c129e61208a7895f7168c57d4a05806e2812114c07d0451056603d815882f700740bd40bd805602f21dfc02f077d0ef601783bc807f006401f403d803200f222bc07f08ad010600c804096a3188c5a84b4f856e1cda546c2b315190f8604383e095e7134c5a74aef804e2bca236c02715dd0256019809487bb00dc1ee43d5806e0f521ecc03707b10f5e01b83d6874f009c1d3404980620122235c08708d9119e043846688d3021c2354237810e11a2055c023015502160428236846b021411a423b810a08ea11ec085047905860418160808b00c402241678106059a023c031008d058e0418162940700dc50140cd80660332067c033019d034601980d0837700d40dd41b5806a06d2069c03301a50e9601383a48473021411c4165810605920dcc035037106f601a81bc836f00d40db43a9804e0ea21d5c0270755063e012818e979b020c5e64c058c4a1aba601c4b7166d30064b5869712e12ffe0ad837e97fb1a0c21f868a97f707e41bf4bf9946e1f5a5fbc3870bc52fd60c883ad0bc52fce15f87ee97e3046c1bc4aa78d762a9c35e472f8e5e01825f7c54f0dad1ed634a8972873b0fbc1f8838307391cb602587b50e592fb634882d696b313fc4b3475f8dbe1d7a3efc21703c91f763ee87df0f791d7e22a8b590aed1c2e3ef87dd0cd91c263848000844f089c025870b0ebd2fae17786ba97d318bc26c86b097cf18bc3554be582de0b525f1cb570cdd2f8602184d901e12f7605b88d885a7093c04982d297af067c2e64bd58ab21b6a5e9c46f0d252f3609c811b02c51fbe31286aa8f4f1fbc3d3848696ab19b43e4cb550f912e665cc85cc979318bc5a84bc38c5e1aba546c18b0e6d1c7e1d185be8e2f0184397871e8c9318f454646478c8e0174324409b81361c5a5e0c69b12e52e8e0d582828f9b1fbc3e685cc96e318045984b27863e0b2a573c9d70d8e2b66189890a953306c4145434b80b601643254349869601bc1a447a38522055c59b836315321e8a567cb5913ad29562d18b26949302dc25a8488940f2dc436349fb8f9a1fbc40186c693a30f5421d84430d09203e28c851b00bd10ce296857f086612123e7c14906991f1622a85f30cd91d061338263025202aa33eca0707c7009c2e143e18856119a1aec35d006600d4034806b14320f8c33c83e10d7519e617f8ba287c72f4c1ae8883006600d450c886317be217c0cd8bcb10da17ec36a85cd0f9e1f7c3b383e30cf21aec17f82f510d2219433dc28f07fb0c3413843e38daa0d745e58bdf137e2f3436b854f0cf601ac35582b717920f86438863917850d765e689bf14922f345e589bf07fa195c10586d30a9e2f0431583fd0416195c4df86d30a9e2f345e58bc10a460d0c19a89fb06162b9c5e9874117b226fc5e58bcd17a62b9c18589fb07fa195c105833506861b4c291854f17821d045eb89bf17962f345e98ae7061627ec1fe865704160cd41a186d30a46153c5e0874117aa0ff419a835d051a0a3c14a86ad09a623521aec19b07fa082c32b89bf0da6153c5e68bcb178219f434385e90a460d0c19a806f061609c452a87670ffe1f7c3e287b70ea21f3c2e7869f101e24f44168ac9025a0eb42f48bcb0d7a13ec095895112d20d742d4817504d609a435382bd0d22025424e435d87c6))) (q (q (ReplayFast.packedGroup 6 0x148c3b187830e8a13cc07a8b268d67015c12886bc84f312ac5be405781d620b44188003000e0014288878300ae33bc146882d0d1e009c0038005000600942e186230c1e18942f488290f821ebc25383b716e6148c29c88510dae0c2c13c83db103d015e41680070d1e015c012869f107a329435b886c81d72d8435688310006001400380eb0ffe20e441684a30d66205c67c4b5d94de2d745a34b619062000c002800701d61ffc416868f16c20f8e35383e299f31a3c1f1c3e319dd2d8641c882d094a1acc3548817902e33ba4e0c5790e171c2c3de48178b4e188c67d88288d671a4400380050006148c297852510a21e0c36b8cf916c21b5c348881300aa014c02b86b3068a270427c46b38dae1acc369821319fa0d1c03886608d670cb41998887102d03ae075805300ae1acc2904cff865a1b5a67cc6910a4614bc42886d30dae196432d8cf899fb1a4436986d70cae195467ccbc700e903ae0038005000620b40758cf18d3a1ffa40bc2b710d903ae544823f19f221444188839105a129440f852f104a2df440b86ef00a6008c0108007000a000c12082bd182e200c4038a9f0f7e121c05680eb029633c42be84fd0f0533c63488165027233c42794cfb8bd2001c0028003107a183c5ba87c099f308fc35e8241110f0bfc0298007000a000c128888719821f52679c141068d3306410881f000e0014001886d0d5a0b7c17f84a3104a0c341488cc10a4633dc41a854f19e620e267bc0b704e633d63b48729166d33ce0ab8523000e00140018559099e0d743c1882d1052005427e870318c233b665583629983207c43682ff104a0a44410830d05be1aac3568691000e001400186d30dae084c6768347107201c40a28cc1106a133c25085d707ad33060ab82910bd2001c0028003016e09cc3b3876513da1de41b18703108a2e9c3148cc10f8133b626684d5106220b441480b704e61da43948a49076e21043078cee82cf059c0b0858902761b5a443c6ad004600840018a0b19da134c44380eb19e304f40b24cef8d3e20f2676c6d30dae084c1a38145027603aa675c6ef0a5e305a674c7031685339e16f82688b9f12245d285ce99cb0edc2fd803b0b9e338e3cd83ee86af066c05b83b70bf600ec52487a90f5a29a4395876b039e037c1ab827699c318a420b4cdf871a10ec1ee4cdd87720eec4ea4cdb860a0c1c02f4a0d8d761ae4182830714191e5635d86b90b8204b43ca4cd988ca105266bc38707b93356172843699a7062c2e04cd1844a181c33a4ccf8dda2b2c5ab8b70999b04f40b04ccb916a002c00487fa99930a9c1414cc78f9219ba39bc2b50e6d331609f80cc9987002c006803295570ecc5554cc1958e20a265fc51b0d7932f65868ac698e713546394cbb80fe01f433a4cb98106021c2ea859486430c843634a678c86299a03bccb90106021c03b85989973020c0438596996f20c44578adf12ed32662cd8c98992b0a6464a4383898e0e0a65ac2210ced32ce14c815706cd32c623784d118bd32be0ca85cc99230c4c64843e9876e0fa2656c723009532ae38d87c2994332841f44ca9875e1212653c4d910bd32962e085c50c460e92645cc8b12cd328e110866e985f01fc6174ca18eae1e2a1dfc03b077d2c6606184d316310efe63683ef072a0efa39ac7350f6d327e60c84f6993b011c079415982b213c264dc47704961a4a53fc50114fd04662568455168604642bf445188a219b253fc0fb09cd1d2e0c88a7e82b3050c27b406182b201843a544258afe10942be438380760fbc1c183f09933184455d4c9788de317a191c3230642274a64ac31319270b94648c15706c52d662838b58991f002c3d74c8d80161fda285c7bf0af9113e285844e81af1874514401b8036006406b80dc9917243c46c8c8912c9022e0458486991311bc2698c5e990f1ab431184dc990b150455545d18bf61742641c0a301c1320635e86bb0c8a278263fc52f090d31f626c8c7298f7253c186892098f3134c6204c77913a225457988ae98eb133c61d4c738c461aa256ec51715b929961608a6498e3136461d421b8cde19b410d8c2e98df0034004803498db00ec1f84c6b8b3618342e04c6983362a72633c61115c53196282844e98c72514307894698c31154263857887070e0c1df4c5f8186126a62ec199032a2752227c44f0af1316e57e846698b308941b04c5781860a1262ac22510b5314e307861d189611544d54c518f7e15e23d9c7b315fd313e6278969094e255a627c4a5095a2542626c71b1011312e307862312b5312616086b0988f0c7c1394c458c7216fa621c21b0ce9310615886ac987f03fc4ef4c3d82960df261dc6190d5130e603f807b0afd22c64ca897b0a4a262242bc8b1001a00240058782886f089442b43bd8e6a2bfa000c02f086e0ef40008788986b30d461b89870a7225e261bc5290a5e25da61ac99f130a14944c9443d887a110420a4c3398460e3c24e4c3191e218044a44c2f88a611343984c2d82860442615c13d02c530a61088172984f06bc2f34c2588820e42611c03700661272610c8e511c61f1446b4c1f828e034260ec44107b9306e0388441019a127260bcad9182d3056189831f12152b663648c1515b130660a1810e982f248c39e890887c700941f14c15863e1b22609c45500760fba332c4450cca30460378568981f) (ReplayFast.packedGroup 6 0x1922407c003101d1d0600187409593000c5644adf80062b7a57bc00315ed0c0e001830295c3000c57049e180062782504c0031411017e001805e981f04b409082d8976717cc5ba4a1d83ee08e2428c11f021d20f6001885105fe01ac41e8a1d056602140fc86ba96c302ac1344a1d800620f442882ff00d61dcc54486bb03f210c4042805f0c9604ac0c5826a907b0bfc35e800305fe20f41bf8773143a214435d8a670862192c0fe826b015603945548cfa907b000c17f8773143a0adc3fb883d0d75287617f8aa7143a0dfa553c2ff024e1af2552c69f0f6128de093816290a3214450ec2b719f5277e0908110910f1ec4431c69f102121463b982ff10a208cc11886bb00062b2431c887b02561af2428c00305fe2a9c1bf484985662eca41eca670d2e1ec241cc26504d20aec0c748318a5e15e2416c1610b2910e62448439090d05e60cc85cc82ef05e40bb89de85530aa414440db816e036a414c4d50d51209626a8c3a904318ac358481f827e033a40bc5390d89204e29284848ff30f5c25047838ef61dde5c68b708c07032c145450b84120df223dc331019d0d7e29c8486838b149424340eb841608e202bcba50911009610781b68007221c00188488047338c2e54021876e173a001c0030042008c01282a704cd014e3fc8776804f0c2c363400785460a0a002cb450911000e003800500062d8455284a3181e3414412881f0042008c003800500060094133826905760af416f87af0faa015c00a8225004e0c2c186831900a61eac42888391a4e055c38187ff0dae0da440b85230a161df2013c007000a000c02b80150042008c0128267057a1f5415d87af04d20b7c55284a3181e34144128027106a1334267882d107220a430181570e0600ec22a83630ef21df438a878f0f7e038423d83f080af001c00180050042008c0128267057a1f5455282690946303c6828825103e204c02b8851063203ac3ff82f5038a20c46858cf7107214e468887830a221ae434f8a1c838b0084011802504d2000c002800701d61ffc17a8821103e3414412831904ce0af43ea82df154a303c26688390dde324451b877480af00846828825103e001c0028003038a0c2c18687ab0daa1b5c68e8056838b001c0018005004e218c41a4027800e000c00280270f820084011802504ce0af43ea82bb0f5e2a942518c0f1a0a209440f81c5107213541ab8828838b001c0018005004e1f0440f80210046009413382bb0f5e066c60782bd0faa02dc13b87650ef21da43a1826905be2a942518d05104a055c1af80df038a3422013c021004600941338aa50d4e009c571883d0d3e20b2431c35d10c534a640180b70eca09da693c02100460094677c2f504d12a966828825103e00840118007000a000c0128aa5061a1eac13482f510c5014e40f8d05104a0c640298850954b34446778c0f110e21246828825000e001400180150d5217a40108023004a099c15d87af044a0af43ea881f1a4e20a401d869f107a1e4c3e0819b04e22a940e74d278d5217a40038005000630ec68487c099df221c4248d111a4633ba692c4ab166d348e30e86a888f711ec2c04ce799ce0d8a690c8030eb5347e1128b1a9a3b050c16e4d1b867e0b52656c1f106c100f6656803c985b084c1a740539a0a209440f802100a6001c002800306160c3436b87ab0a9230b22a0c5410766121240bc817107130b661682dc9a33037439d82749a2f18a43584d15836a179a192c3251a2702cc1394d0b90420c7c2978d0a9a23001c00280031021343e133836b04d134363b582749a1712c467b4d078582282a682c007000600146828d070ffd34260cd8c0f13e5341e0108023004a0bfc1344c0f80420a346074d058042008c012869510920adc1334d03841a02125a1c5251685045e1b3811706c12aae2a08aaa9a03152436b4cfd8a4a33a267dc7f719f31a644084021800e0014001802116c31fdc443c699105921b640186c8902f001c00280030a0e204203ac55313ed015e32b865500e900860108057105a205c355402180ae21b44168007000a000c010880d05fe33c240dc4cd1551015626686ac8043015c1a98007000a000c00a882d00aa206c010862519dd015611f881f00ae21b4120805300aa0d4c184888710a22084376830d05be0a3c11283610eea28cc4eb43e38e321df202bc057105a1a3c1f148458bbe21062f186530369015e4168cf900ae205c4224057800e000c00282bd0faa20b402b8839097a0adc412815719f217a411f881f0482208418682bb0f5e0a34381822516c20d9c42087790f2618643c7883d105211541cd8c6c80af33e4003800500060af44168057002a2d84420879319dd2d8615b8825000e001400182bb0f5e089467c85e9047e207c1208821061a0af43ea828d105a066c138876714d2073c01d87e50c4633ba02bc23f00ae1a440038bcb0c2a2d8267cccf91059008602a8021004a33060f081e5041208e260dc2c30d592d865b0849b0932025403883d696c31a440038003183615441eb809509392c865c68b2080af001c002800300ae218e07587fe902f187467746b3844a218a075c69d1059015e0758831000e001400180570d661ab426b87d5102e08fc40548178d5a128c35e82df0d22001c002800304da02dc17f8825052209044108cc1061a214467b82730a72)) (q (ReplayFast.packedGroup 6 0x331244fc04d0016002400687c0913b01340058009001a203244acad506d5207e049881e86d70134004800d001621a2041c04d156901de0058c6e80cb25cc4de8c7f1305018e1588ca6809f0bbc35e404d9706020c4558b3306d62c2c45c804f114e23144578063194e0132031c8af057a013644a8bbb161622e4455804d113a228c03b88b500ca018c57588c10e0621b446686bd05be0bd433c889f0dae0c3429187a290db02dc297886d18fd231658588b9009e229c45ec62314b9228e02788a7161622e403b88b51ac2231445584a5097a22bc44a82bd16a122661128b8d0cdd0dae5c18b0b1172013c453862306b70a9c3554251801e06143a0404f97762c2c45c804f15d62e0a033c35b0afd01461268692809f013c5de88c91706013435c404f9706013402780510c9a2c2c45c80670b6e1aac35e8067161622e42db83df06d609422eac52909fe15e2110c66d032b28c4352406797060dac58588b900ce16fc110804f00a219342e181950baa1af412d86aa8ee7134c3a9471380760a640e8419580ce0f7c03b8483170602066ad86a880cf2c2c45c8077116a0dac2f48081115e12b438988c5009a1874312860f113222f41db81950b8a061403384850e7f1ea44f68ac680cf01dc45a806500c6019c291852510ae1dcc39f419580ee22d44608455009e01443268ac714362c3445187db03292bce123833d0505288e5118ac0810302044608b0b117218745c14395847e030c152828684432c2c45c8639177502062f48b0b11721c4c462862501021f6c44c8077116a11540418077116a06563818b0e81031c4c46288ab161622e43128899010208841478194844322ac44c848318ee0a640cac8a314362cfa040c5e90e26231458588b90c4a183c241878f0eca1d5438a8077116a22ac25c88bd11321154040889d18ee08fc1538af3007631b41cc8395167605d40c281d1039a35241108195015a2c2406e4b3b847e1d04523800f1a91020658588b90c4a2264040889500762cec041c8a314362eea040cb0b1172189444c860f117a066c0418081057a134c07880ad04e935be23784f09adb18745104d6b8c122c7a6b4c2e50d65359e15c82669607062c581416f82de06d2686cd0d0fa535965c68b0e9ac70bd435f4d6180ee22d425d88aa945f11bc5174d5f83460a0a286c29b0d49089e28682268c2f193c30b4d5d8e4200a26acc23f1991348623789e298ff129463f4cbd851e17bc0cd85cd0fa61dac5414bf997f22dc23b9c47708ea1dca65cc6ef0a521cf2436c3190dde2a7c4364ba9953e348203bc07711552e5e65e8802941b08745064b8786661b5a572c0ad14d5294e1a782dc816b02d42a1848693d311dc4f449cf80760a64529407780ee2cfa39fc36b09e61cfc349451f8632279a043c613139d01de5c180870106147c2ca852300ee128c26684d5115e229c35e8ae5117a29bc3d489ed17520edc57588c10be6172a572c36b161622e430786ab04a3096c12885c30cfa0e24349451f8a22147a523c267011a1d024dfc4fd10ad1c1e1c783d68b630a2c0eb828486d70dac5c144b3821a0b6a1eec4b316e90dae58588b90b360dac4538623010e02042ce80671972133c1ee84110b620134572436b961622e45cb8b870e0e23341b585230da50dae38388cd172e23046ac88b508aa2c2c45c859b117a17cc5c38cb9094601344df8d5d11921ae436a86bd0b5619b435587db0fc20dac58687bf11462b1c2bf88af02ae291a6aec45509461f143f087bf0af2141c4554707972e23046ac88b508aa2c2c45c859b117a17cc02689bf0e0e2d6a6accb0b1172166c45e8b97118217cc6ac8cb89ab70fac26e4d59894601340438083099a1654457852316e9355e39e8d5582ae2ada6a9c38b07511c1e34687069aa3043427b4cb9809a1aa45d485ab15cb1ae45dd49bf977a232438988c5009a1ae40438083009e01444df88c10c96166c2d588bd0d5232e457288b5099a135426b8595115e229c44a85231a7132e64df88c1009e01445de88c90e26231402686b90c96166c45e85ab0d521aac5c386bd0da61b54291836b11461c0c45a84d509ae32e445388951a7317cc69c49bf977a232438989bf118932e6457854f1971353e5f281b481e703cc078808d01a5335e20a8cd7082d35363158a4c9a972d244844d49850e00941424d4384ce098c0948d429a8f090413182f185e20bcc02f4d458486167c13382630b82170c094842f1a8707fc02f4d41849a093c4054d3f85760af40224d3d89ba01142084d3b946219ba69cc4b516e934de2cf85c49a6b11dc23a880a9a6710c4096805e9a6334bc28d880f15920bdc35d4d2f8d7a1ae417c8ac89a5b0cdc36b4d2b8cb60cd436a4d27913a002c004800d101534762ce859f1015344637a894d0dd226f237ac6dd0dea253a685c5e10bbe0f140d88036812f025c4494d09912a002c00680090fa920c62298505106134160aa85090af933de3488283050e05140674cdf882e337c2094ce393ca25f2048c26701221d02506c2230e61000e0018a0c99b7000c66d4cc38006330a533c00314cd1e5600187949903000c640430180060c02637c00318dd01ae001806a9817000c6054069800601a2019c003006501b6001806c806b000c01a4c238006308a01bc003006d21a600188689867000c61946498006) (ReplayFast.packedGroup 6 0x14bc4ca4b0b9c0e2c2a6fec5a300a105f61268073067a15740eb817d1c1a167c2dd860f0c4a37f2706c55d03ae382e7038ab09c131be437b89429c0f1a6c34e896a9c0b381470388d9096225a2703c4a50956237a702c97912ca12f446d4e039346380634f896e9bff1a744b241d789ea0b3435f417d82fa16ec2cf855d067a09340398abd03ae189c6fec1bb02e5075e2dd859f049a18dc27a82cd03ad37ee4dc8df98d3225ca6fbc90d123624643e289148bb716ec2cf824d00260e94213844707b2176c0b9417d8aba05f416684f482fb157455e86330c62101c204858f02f9356e6ad89b513721bf44ce4b0b9bee26e20bec17d049a2c2c34681d784c6075c0b94df78d2e269a202c4051beb109c1d24df38d2a32326f8c9eb04e137be34d87b09bdb0bc46324deb828a04fc16e4de986360c744e94cbf83160acc1354af7997e2bda6f3c68d0b36127424d84410e0d15362a8854d03e7002c0f94cef848233ba37ac6f512961b8c4dd4da580be0bec6d244af8a4a12bc2424de58d26090c12280369bc71a3c1334dcb8b3606946e54de18b36177c2f386130369377e23980c7094137762cd861302fe19f20cac605053608940ca4155830e09aa01ec15502ae00f20cac6ff098a065458e4c3f8b36184c2f040fb81f630fa62cc6ff053631626c8c59b1b21376e12382dc982723a44da8c131339376601a828a9baf09240344dd58cae1b526e9c343068a00326e8c5530da503161a280c50515373e1e880369b9b130c25f88d68c070d1430140878b36021a6e5c6130bc53726065833105151e1e3c3804a8de31bc44db4dc784161a1a10fc69f12e907ce004800d0fcd07460f9821f03a1320e0a88c829b8b032423984a09b870cc4041823f05420cbc59982869b83052c06f4dbf929e1bfc4db4dbd8c921a125d1c23f05462e8a1e9c3d107a6002401b4dbb824a05826dcc00d0012002c41a4da3847e0a8c6d142fd85fa058a6dbc4c90c0e2f346cb4db5847e0a8c58445918b2236ce09580aa8b2302ac02d81230b2136c6184805b024a04b42c8c2370b2136be3a08dad815601640c74a5f853e00ec52f86a49b5707d40424da988760f526d3c18504cd06ce0d9834305052f3654986a48223369c1bd8377024e0b0416c82d5179a04e412785110221369e21881f9181e017a6d2c0a904c9368e0d5828685f70bf417d805e9b4311d423b87c09b3f0fac40e84d90c693676151823f1a8505de4c088e7131e26cc4a58935123a266c18685250e0605da666c599199a163a6cdccf7034600d26ccc6190d55365e3818225196518fe35e86b90c7e336a6cac5e70bc218441ea4d938cb61b52176c1b1034618da175c2ed05d6017a6c8c611112932b617c82f700bd07ce0f98cac9b1f0a3c0c98a829b1b0bdc16a4d33933613f44c7404d809a34ca69fc04d1a7d350e0268d429a8f01346a34d3d809a34f2698c04d1a6134be0268d2e9a8b01346a24003809a000a66dc04d19b5330e0268cc294cf01345334795809a1e52640c04d19010c060268300801701340054009809a0022006c04d001919260268648901f01344074ac9809a2b2256fc04d15bd2bde0268af695eb013457a4303809a0c0a570c04d15c1278602689e0940b01345024a09809a2822022c04d00890106026804094070134501405f809a017a6c5c2db05aa05044ef4d89809a01dc004800d001600dc2f24d878a4a29ba6c2c59d0b3e1fda6c1c04d19b61aec6c0c1fd04d13236026800d19192e16026855d0abe2e126bfc5230dad35f6026818b19a6170c2178d429af724540cd89969af30c641394d778be6281a2c9c5930b2e10a411b42f1809a0bc26bac1ff03fa09aa206c04d0c32104420684d9008935ce24c84a109a20332647c04d001a323a6b8c04d19b618e438f4d6988de13e451784f11ac3048459f4d5b9ab61bc437989989ab7266c37b89b29a231a6448e4ceb86320c7c4a68b4f126d112e1da844b07dd220e34785e31106339610881b4994332842444ce18496003c50c82a7011a21925cdc4ad14dd1b363668b150b9929de5cd8a7699bb1bb439e4cd1844619ba3d5c04d0016002400687aa998b0c341498b78992b34444dc4ba58fa21ca4256852f14dd17460cd85d090430afc410448b876e12d45c58ba50915324e064828a992305fc6144c778cb61b6a59fc13f167d31be30885e098cb042416d4c5d899a1262619cba50b99309e026862908ca135468b858f05820afc0228ce1082a0e1c2364bbd894a14942bc4bbb828a0d1a5c1c4f909e204840874b5980b2148259fc093021d28c602686d714621b4a2f6c5ed0bd62572599c04d0012330a2f7c5cb0bde17ac480450396b225a42818986961713e42788121085a1482584c1a7050503be5f0804302ca048c0774aeb894a17ac1db839b08aa32845374ad58426198255ac04d0016003400487fe946305145014a1b842201de026807686af12d41ab487186a633aa28fc2910a3d1fb626487ec8f471bac2bb465f849621c232ec65d00e6197a1dfc4c1077d05de25887a2803b00740bb4357851e0d5a466c02f19b917de0168c5c87bb17dc1ee48c9896a3392462c6ef192923063778c9091731bec649406180f601823f6c29d0fd922d637c8d68915f1bfc668438589723192000c385000122ae3468c32914f168c61348a38126)))) (q (q (q (ReplayFast.packedGroup 6 0x300c5854ce39222338c47b4e87932e3a1648a8b4911f53a0e17d8268961738cc278855d001a00245858ab49c87080402f4e159c2a390c37c894e9d03038c5314e7f92c6129c4c24e7d92ea25444b7896512da35de1db8d769c6b258c4c28b751361026604c817d1c6a2ac23dac6990f6938d62d68e33069a39345d583489bf31fac71a8df89ccb029c04e4e358d2a1faa1f1c1d706920c2c2a283951cc21a1c5cb828d05460f8c4a6899d137224144748db713692e5e11f8a47050d0f8e1a4830b072617a413e82a307c610241fb849c87c71384445849d075a1a541f148159c9a13c23f5c9bb12be26044d68b970d8d006e00d881487c7252c4af899b120626cc473803b1b2e0f8c1f640999c662ac42dd85ad02fa38d4291855d0da2156435c80831cca179c3f5861d0c46300c34984f701322b1460c805b023e32946e9826b1cf70af473cce471cef1a746ad4e73924624a44848925126223bc1ab88d29ab72594487895112da2364245896e980711d423b87ff16171a7440847eb9c6a2ac42d686d11c66157404185591cca179c2a48e610d72148c0be8e730d2613dc04c80f5158a306408f85ad138a16ec18585e917560d1c105806b0d0e0e7c1358d5b161618dc14682b90d4a391c3f587f10fd21d145c689ed0eae37dc73b89291806234a73bc2cb05ca39d649f893b128e2e2c4a44e7388ea11dc67d4e718d3a249a737c69d12e938d60be8e3509e211d423b8e4d00d20d1a736c073068d38d655885bb068a13c4348847709ea2b1471a810e9193066c4644e6b847e099a6f9cdf3156939a62ab800d0012308a733c0c9079a00da732c3f71cc5313662686ca9cc70e1c1ea40938126033a704ce0912921bec4cc4e61880e109c2334e5f9846302a68ac61b1a29397600480149cb712e44bc4e598066352256bc23f15ad395e2ae8e5589e2394e23a847700d930066008e518d3e1a644d246f18de226ec36f89b2958b023c5624e4f936a2534381899c96172c2c4dc4e4d88ea11dc035437186e2166270fce1f137a26d4375899c9c97082c10982fb084e1a1a184c05b00ba0c22724c9bd136a1bb44a64e4792c226bc4c189b511d2122c48f46f18dba1bc2245c0b70915123e24783d4993f08944a24c4d989a23120bec17d193e2ac42cf85bb1c8e002c085814909e9391e126820f02e5391619f83410015390e36f8e149c8323f44d089171c7f1b1c71bcb15169135ee487893d12d625b465e88f4993f004c0078d7b0d1a16b41d4805b193e13c26bdc17d1c6e2ac42dd86231af638fc0a4808302e61a4427b811f0d7e384271fc4f5020a020c0b9869109e138e64768d9711a138de00983a7074a167c2dd805b1af735ec719c149028213d26bdc00f0106043c27b869102e52b1608e810e939327244af8981095a266a4e5c98513622b144b146f397161f243e245db9af623ea140c46f093105f671985bb0b3e05f403980710026003c71b8351069a092437985db194a0aac02d810f09ea148c2ab854702e6064414086b90c461894023861d0bd2098c7128e1f1c72128c71089cb0d3a388e5cc896c9397388c4c245db82fa38cc03880731c6e0d441a685bb0b3e176c4e583a31c220c0c35f4e3d85f60a8413149cb84920bb617681728de709242dd859f036205ca2edc07102fa01cc71b835104920d3471985bb0b3e004c00785e90c3e183457083a500b6043c27a85230a8e05cc0c886f3137a26bc2ed8b988de7272c2ed89bb0de6267a4e5c9cb1c771a544dd4e3986da03c41284e379c6616ec0be8071001e157471684f1021e1a4408e8e35823e09a2719c17d00e601c4009800f07520e9c02d8409021e38b41a8834d144e384a716c55d09e9325671689bc8deb25ec4d08ac712b10dbe1b786868bb7176c71a89b88bb71b74373899c83af1bd464a417d82fa004c0eb86290c3a0e9a0ebc17d0026075c2cf861f0b76188430683a500ba109c71b85da93972e644e54b2f937618b634c89748bb705f40eb85db0026187c1d2805b0b76093400784f5059a38c22edc61f0aba19546b785da83af05f4126807300260ea41d3805b00ba109c3168b2f03ae111427782db05d238ca71bc44500e609340b981bb064e38ca597c4f709e20b342ae824d001e2cbc7184e358dc2266a719c2350d0d272e4e589ac9c6301cc038826304d202ac39b82a5069d38be0cd8b989c4b258471289b49c5b1a6c4d44e2b937a260c297899c9c1b38344bd45d9932e14bc4be427b936e25fc297899882fb384c0be8ab10c4616ec2ec85570a8e1ae413d4e1d9362251c4cb897d11fe238c3d18e17989a365a13dc5230c461894307859f00e617a413d8e1d094638a470b89611c4b26f44c1899d135e2e945c54e178bd2188c3078e291c2e3892714ce2712fd38962cf824d00e637fc71281729c4f26ac7038b729c4b18943078623061617a40c881bb064e388471186c9100e1efc5cc860f128e265c4b68c4b0a0e33a2711c99f12c625d44d8850716b938864db8b991355381e4d583b712b909ee1268173037609ec59d4ab19c0e1ae45584e1f9c2e26dc37089989c2f1b7c70b4e1d80e601c46208e1b969e0d3a70cc99f12ea12944c24e178dee267a70ac9b70dc62522709c6b91c2337ec707c69516171a744b845d99ade16ec2cf817d049a176c32e85d902e5075e0eb8b0a9c1b) (ReplayFast.packedGroup 6 0x24bc727c69f124d38267048e4e989f313c4a98e5b12c9330e66189ae9d9f09a413182bd01553b3634884f702b22eba759c50d1d9927c60cd89f10cf539263488e489ba719ec75987668cf7066c33d4bd59ba62f5422183d6971326bc4c189b5133a2e244b04ecd8d3223d2765c46f0a8a13c2764c31318b13a6e2038b151d353b1e4968b3912853b1611f8c5716753b0e492831312753a7e03b8b3305112a4e49a8e9f15253b0623b81ac98f731ec49c4ebd926a3af43f54ebf926e24b428389269d7b0c4c4a54ebb92620c4c4a3413f828e04fc27a46e58a963aec27a45778aee2ce449b86e512593aee09c8594855300cc01a82a89d7314bc4944eb7847e0a8c1314eb5932e2b1c4ab4c5592fa2cdc47141ad8d220a2c03b81ad006912de46c88f518aa24f2254c4a9130225c425588e6895312a44b284b711b10fa64868915122211541f44bf1823e2fc2759c9ed0ba13ac64948911127e0c346714eaf921a29bc48c43e9921a0fa448c41ad8d2206b41454e83814e3a0a756cc391165375e6eb890e993f327c47e48699ca225c21b5c36b114e21a2755c08d0065375e186893c9987141c4cb42ad925e275c48b41a78496375a049ccc3034e0a0c14582ad01253aa64918319121115de4a7893f0aee250a0a1c4f1028613da753c983135e29bc4b04ea5861a247a751c285050600cc0d68b32958b0c7c487414382862b12661c009198601dc1454ea19336239c25e89709d3f0c7c48e4e9d926e0c7c48f4e9b926e275c48f4e99925e0c4c4a24e97926e0c4c4a64e958012043a749c30d128938ee3638b150d8e20145c6867513562574563897e804b009471d838b08ea1bc2730c547088d38fe09583709bf313e409085209ba71564140437184820dc2585c9e105ee0b6a549c9bb120626b471f891c909b3844424c9e105ee320240ac2f105b51bc612086928dcb213449443519536365a1a4c26304d6075e12280aa804b21242dd85ad004a10b440a84e9029238ec58581d706a21b942a385130b06003402f820b0402298c17d83488dcb05242b48bab15250d46274854506a22eac749436f86de16144cc86ed1285161637586ef12910dbe4cf89b70e06253a1a8c521025604b45d5826b056e0d220ebcb0b109238ec1cf8815029200942dd842d1ba60dbc0eb85110ad201cc56f834c83af0c2c2f481d70de237e20ebc30b0bd2075c0a48a9306a215a4109820b0b0a1a1a1b7c8491c7620540a480250b7610b42ab800d04160dbc6db89e087c71ba4372894886df00944248e3b085a20542a28521025a04ac0a48557001a082c1098e610106374c585839f09d216ec13583e305660dbc31b4dd39616212471d8387004a20542dd85ad085a374c0a484e9175a0d24549835105f615a410582011cf7144c02f4dd38292155c041800d0426179a585c8491c760e7c1c388150292009429185bb0b5a10b42ac85490da215746e98083001a39842f38b0b00061484095812d04d639ec7084e9395be0d22724c243048a308a40ac0251c76004423a881509f1385670a8e489d23135c6204e8f9cfa1a744b08983135e26d46bb89bc9d171b1c4ba4e6f84d2098c15280aa83af37cc0eb8df89cd304ac0968268952701c45494e57854639aa725c961130626bc5c589b49c870bec65f4e3d84261b4a71dc8490b7616b4012842d194a38c60018e109be708fc71e44a9898612a446d4dc793da2d226dbccdb040135466878699133626cc381894a9a1f25bc4b48703127933ee14e8db6998f0a947354b0b8426371a558cab1133a1bbc4a64ab18dc61b844a14a9380e60d42464c009156a002c6f74849804a10b47058cdb0d7520560908141021d0dc6178826882fb11bc734409995263162012c6b902fa2ac42dd8099102a38cc2d685e906e2187430786250dba212470d8025048e1a4c23a80331431212636e833d065a395c44e8d27001a2ad444f8c8f002a2d2411286f9198d0dc60be8ab10b76026440a8e3306e21b7467d8475001a13dc166810905a238c240ac20b1c9a1b7427b806b059a04241d08e428dbb11dc6a843719c660cfc1b8855d170a00340048cf886e30cfc71989e91cae37ca04cc6b91616026455885bb02fa17a474583710c3a183c3128623102a148c71983511c9a0c2c15b8e8d05f60e8403582451a1e029431685451cf118b670f83f70d92200c4028b0d171a101c6fb869d12da2d2447a4407923e26bc5a4890487ef39bc4de43dd8942126426988a286e305f4558809916163a2c40a8e3306a201cc726820f042616ec71d83dd0c5a102420383a307ee0bec2b483711d1918b6726820b041e16ec31b82b310923a3402082fb074201ac12280a51a1d0fde2dd840907ee0e7c611849d048a023468743dd8a462c2c7198e8b06a201cc0be8e4d0426026455885bb061617a430f86211c963a3415a836f089239842a28df90dba18b44c189af07ba258236ec95f135a240c48e89811192239a316c6dd0c593a361358ac509ed38ee29185ad0616183430886130bce1bc41c3848f07aa125c0e58dfb1c761b244028b8d0d2a257c48189b31ad6266a40ace33102a0d426a5c9311a9623ba745c099065e2ac42dd817d1c22183c31281b70556286459d8e811cd53a26331836a9cff39fc4ba46f18de226f44dc86e51369399e24d8e6705012c2e04c817d066a)) (q (ReplayFast.packedGroup 6 0x942f484f902422cfc087805f0a4201c40378139036e08042c986a706f207dc1be42019c2a08ec10082df14323b6474d8e8f0d3a3054493412d98ba126429086a7025604b41354e6f99b639ba762cc1518f5301e49c8923180e2422746c8f712fa2d244884e778d2213b416e4e2380d619826c6ce110042278401282411b1932964b4845512a121362dd85ad02b20084216884d194a004423a84f90242388617882411d9d213642680209c2723d40cd890e981f01c4037866089d300dc019849e82b300842168e3102b206e6307861907550566010842d1c62340c0ac80250372340460783ab0c5e13a2607c1b9004a00840ac8e311a0210b4681862509d3000c2908e0900b2049c0968c18837300842168e311a06056401283e909d20eac1d4862f037113a67188159004210b468183e9004a16b42dd8625037232921f4ce1f06020dba0dcc0130a22160c2898cc31c2a017c32e81b882b338c401084eb085a00942f483e90a8a156427486230c5e18646a981591c160c045e9823f0c5b3bb433241598c5a05644f0462d981e1482274c3e90ab215147188e13004213ac2748523085a13ec01285e9075616b42dd860f0c4a18b44f0830102b22eac71086658cca26c2710c8530d8a200c4038765161a1efc6258e87168e27c647a896d121e066c7114853920226ac48d819b1c4118b6312860f0bd21484095812d181e2eac13582b70c590fa600183e88f371a7c4d14599924a24b44938b5d12610fa67058021085a009471883e91a021484096812b1c2613a429183930bd216b42dd860f0c462eac627879b0b3209aa1f4c00307d119964a78907127227c449043e99c16384c71880210a4610b4012860f0c46214c3328c1107d20e92429ce310c4618943078e13004213a4291842d004a17a42c185130a8e152c1d2805f001a004c71a865d0d8a200c5868e4b10a606e45318e8f0d3a375c6a541b98456289c0dc821490a718944294e139c6200842168d038c3a18a41d54c4b924a23cc4ad890d0cf624ea5f8c55d0abe364c00642cf93c213ac0ac4237829e274a0acc2f705b10086010801108ea0e2c0ac823709e1056635f84f702b21a4c1678850846f3bf40108e13004a312c11b8bf11c1530661bd8d030da92fc62af847509ee00444288d010ab2148c1c583930bd216ec1cf860f189e1e6c5d58e8d0b330af473b423798963bf429180211c260094782807300de08dc2b48e0b08ea17a42dd839f0c1e18941d085990c5a0a9c762462d87ee387c3628803161a352c60a862c8b330adc17d8e8c846f382c782838b08ea004c008839f074201cc11b86250c1e166432e84f71832016411e8215175606e22ccc4f718322fc408d86a70b313c162918cc31daa3c0c1f4c3e91c153c0e2ab855b00190fa600986250c1e06dc70f8d5907d13b5622286629987151c2a5800c9897008423a8e0b04823b521f4c38b070e004c68a83f70d8a200c40387bf1c1617a45868e8707260e7c62783e91356312c4b68cc3168d3c0612082e905a9214e1c580130c1e0e844f1865d0372017c10a81f710a53bf635c8efc97e32fc460c4eff956226f44cf86fb129d0e9e12083a69dfb3be47094efb8d36251277cc61d1c1513164a884c512d12c1e4878b0711b13a4e749892e9b7f26cc376894a87c70f8c6df4e7f9cfe26ec4a586ef133539fe73f86e90dce250a73fc99f0e02253a25fc4bf12ad38d673f8e34974b1bdc00a46f592f625644d486f5174a2652757cba5158d2f8e5f186c49c83110422285e69c3b09346144b89936226ac6018e1c8f372e243cd8e4a985301ac03680691d11300e4a3831912312f566ff89828e6f3abc4884409922e251418c8e40804311b41208025004210b41d3c2f105a900862368d63004210241d387370c1e384239bc46d048200940108409074e16b45e986dd074a016c2dd87371ac63be426d84dd0c3a189435382670d26038c6018a6b17aa30a40b94ef9804210241d385bb08da1b741208e130d4e135c3a0402188da358c0108e0a9def042c16e4ef589de0b72779ccbd121d3bc6085813f8a9613d2010c46d004a358c12085e90b5a16ec709861d0c1e18943118ca5169e109c09f802114c61a4c5eac3f71c1211bc7128e8f16c21a7418c893c8043358c1208bd50d26313c6018173032230a453580ad1de226bc4c1802112c13bc6627869d1bfe25b40108950985306ec61482dd09de1b6a777c69d12d932861db8ca0827f358c76583d91a0219747308b4f1c2a1b7412083f71d1e04fc5b0831919d63b8634e893c827f29ac153813f1d452d86487869d123d1cde12082e90e6e2d82236cecd1dc211b435c4eed9af61a7c775ce991c813ba647d8943086e2452773c21f135130460398c10919301ac036806911913b964d789a7120a253465e891e9dc73aac6a44ee19d9a382a76fc917063e390276ec30904c53b367668e310c463b6e57786b887d32c342e585cd07d2381c4bf43e9961a1e3c1f48ed303360edc47b4ed9927226c44db8907129e10dc4904ed79d3626f276ac5ad0d253b3671885bb0b5a0094652805d00b6188c57785bb1daa3b34312861d0b7616b415b8267028611dc055881d01ca0df4042820902e6393276ac05b06123b34767826908ee050a735c23f054e39ac349816d10c93b4e5a488f29da3251c18689189cb7) (ReplayFast.packedGroup 6 0x13c46b084f89ad335a456a86d69e1f11544d6898116aa2b1a786c335066e2d62785c93311de2cc44914f0993563c1e4a4891b0cf6240272bc18b1cad3bf628886d3181e3bf423b8f059646214427a4efd8a2213c2711c47708ea394c7114e6d80e239b208fc1fb023e017a776c89d061a349a775c443072201b26b4c4431ad13b8e34785af04c5369636b82131b493b2e1dc89f48b633a7c060823f0b613b2602d843116593a5674a89ac9d8f0edc6e94ebd981201a26dfcc010c3e04b40128e110c722cfc35c86bb13ee278428a851703ee07ec23385c50d0e1a3432b86d7178e36fa75cc13b068d04c67098271121d018609880609d2b19ec48e4079917601e44524e7b801600343d84ded9bda25626cdc94d133a247c4c18d9b11d137b64d08a6f12f53736498892914de24926e2c96d12ca2b1c4a84dbf9d2a13e26d2c3451569366e0ab80da82bb1524289815d0b29363613480a90589357e1a08e45001a00244084ac395860b123bfc8030eca147a264c77f0d8d130e26484c312d1352e4f0822f06ed3446086806c83b70acc17f851513c2061c11781db1be6098c12181bd041e0dda665c2b305fe278428b8349830e0d22658ceb91d8d317e237823f18be0e5462b85570ab6020a647c47508ee366a603c123024a099222fc50f08be163a597c69b13052cb62788b2d09e92c9e3b58276959b003466542eb85d60ca41bd41db8566061c0ed4a93968227e6127869293931b74408407f80fe01ec2c048c18492357a03cc07f00f222b41db83ee911709046f6805e8fd70a64460479980f601f41b347978012323a228ccdb0d7d107e2918943121623542978cb1127d0ffe06483ff1b8900960128c00827304e408dc11b02c10f8e05680de8757373446c84cb12a1050e2e689aa809736741848eb6804b2cbc708802515be39fc59f83e31b7d0096708802508a2050c1d58935009626b401285e912960c4c59c8803100a2c345c685cd032208fc20f862703161fac72b846f0f3227e4521859d1d55107e4a589b30bd22cc44814143804a0eac708812d047e114420f82a30316099c75b830719b6299c28a85c50d1a050a228c23f05420bfc13185b9031a278435f441f883e202438d804b0756384464082df0d3223d44b789271d9224f220fc025047e38443628523083e299c2dc8517060e09a408e84f4883f38446408cdb0267145435c402580960eac708812d0bd204cc4d689b3126a2a4c48e831f0c4e275c4af87eb100620145868b8d004a2f5c22883b1076a107c5338acf0a2e1154765899a883f062c444884709c617146c280890e1a1e5c20f41338756384409685e91116189c0998a67060e3202212cca50cd904ce0c585c50d1e04cc1598acc8267062c2e2859f0b3a109440188010eca2c343a28c8105be1a644b685cb0b9a1a644938951121e24f4454882b10222c9c1d883b5052635e4044813313d5222e1d585e90d32249c48788f512da38dc4eb8d11121d212649989d7123510965738c06875738444248a6705f23202025ce11167e18e44248ae10c3e18842f4804b0d3225b41d5888b0bd2188430f8ae1084a2cfc31c812d1b4a1a941468aad031a3632316c6c516723b1c297893e884b23bc4918e7b0a190eae6a58ae710062c3470985cc8097384459f863910922b8430f8621025a17a44238889118626b449a890312be252c4cd8ebd06261b1c401880710121d543b28b0d0f7e1c6c33d80250b9a32bc48e83b1032208fc4458ecd0c5a0e541d5828d0a46239c044803b1182055c38681d105c61094025488b911627226d2c7f10fd227b45198b390d8a250c291852f0c5a24fa6a5cd4b162a301a59fc6391b49222e251846f0f32222c59f8de70b3a167c0648e5e955b08fc2e282670b3a167c771462d88de1e64556862c9db302a41354c9789420ffe1ff849a967f1514445c4a308de325c24d888b09e213e42898b3e8f3311bc5d544579b422c943e044238e221e641f683ef0846115a766c23f08de2eac2ce859f0b5e3b8c6f14e7b8fd228cc3f889ed124a24c42e58ac70d8a0eb4494852308de18b45d5412d8b6e04b2718c24105b5205612088149bf325844a8850712ad37862ae89f685ef0bdc4f04da58a221ae2424ce1110921ae26c6c9e10d71350619d83390015085612682dd042a042c00544b3849e12ca681c47509e10f061e0806c991b0ad46d24b5980123232426c69105b91fe61238d408fef143c73d475d801a2ccc3fc462d9b8a0fa2114c72f0eba08a2262c05d16b112fe26284bb097d11b65a4891487d3043c25043ab9b0a1a4c2e28475030a1fda0dcc24705a905662b88036821f16742cf8032804b172c4d64021804210b409681b9021e056401286d6847711d40068201821613e2087cc01004238440968d8d08da0e1c28b847502b213e4008810f00de01c4009860d175a198c6f0412d82b2009436b820104760c040ac8021085a04b41d583a908ea18bc68184f90a22145c01285e907d2213459f8a6b0c5936de77589a8909b0084216812d075211d46a986f0847704b460042019c1604b6010812d109a3b340ac84751c62145c27c842d1a060c043128011021e01bc11d89e10b7636da096c84d1d9a11d40ac8021085a00940968d011bf104b6010842d02b216ec4268ecd08ea0e1c1cf8e311a0604b431280130022))) (q (q (ReplayFast.packedGroup 6 0x4c454d88c4988325cc4ba88f512ca2364793893c981b1a7c48b415d9c563a9a0a1c1431e2a0572318c9970e06251a22fc47709f1050e0a1815d0c6238dc22f85151806336c60681db1d6e282a606c15d0c62050c71b845f1806367c20f8a0b054e2cea22fc6d70d720d2c22f4c038a2a278466d81fd0d75050e0ae8f1502852cb60648d48955b188c56f861d06de18942f482511c4e19945568c0311fe265c4a38c53044a38ea556c36f181a200c3628ae719610946312812d054e08fc6df847708ea396411f818504a2369c55680a914cd0cc64f085170a2a0abc181822f1a960dfc19881628c5b1364620434992ea25a4377893c8287057431885e90dca18b40a1862f06921e9c10fce3703b6087a0a1c1430f4d18b631687a792da1bd634f89a08dcb144459186b919b610ac3728ec8843f1bd41b7821e83b70aec1808a891996076c4f0881d01ce35d210fc21f0d9a24a44928eaf12591b3670b8ae6869318c415d815d1ade3c7c28a851713c2134c66d83488c5b18c40a182bb0c5e057471b85e91de61b3431687a70a223a4464784f08f4f1bd41b7821f0f4e2cb459c8e1790062c34700c69f1b892cb64948927124a24b42978aea8f4f24ec49f8eaf128518b60ae8e370c5a268a366c23f02ba11bc5e984f11682145428b89e1030e39ba316c15d1c6e380222fce331659050e318815d1c6e18d40a18e03083e117c1b78f110d99117e26a8b2308be336a20fce3706020adc56e82ff151227846cf81d783fa35d40eb8262828718c40ae8e370c6a3bcc796862d06de107c0a1462d82ba38dc7888634883f38dc77986350bd23c2c70b80d5083e3b9c2f48b391006201454f8b0d171a17340c88a19015a18b447a88fb18fe23da316c5e91661107e136894f127e24f44a1841f0c5a129479a8803015a1e9a70bce171e1724a449c88ef125a248c2978ee5844a2f8a70bcce11dca3c2c4d48e99132a238470b8b389e17087c1898bf899c32514664c69f1279050e318815d1de608fc71b86350bd224cc4db89491672200c58681430b9606441d68a1919c233240a28f0b08de133c24c4f0b9b3e033a779c23f054e0c0454484311a8607f44f046cd8d9a24e476ec92f11de242465e89228d9b3b342f486cd1dba3b9647a869f11f93b76733869f1de625d2766c995133e23ec48a8cbd1285399e4d48e0d122e066c72ec28f15391b364a7893f121623c460a852f03361b3271bca4f13c218fa6dfc625054e070c5d5415d82ba338e77789ae99ab3a344f78ce2992b24f437c8cd49917135c0af82c10b2601c40794c0d961a36fc7464bfb8b3e3032505c6d70da639b456a42ad855a26a22c8cc951b6e1a6c77241c38b5e16ac556415d8c623c4c2f48e0b025a188c312859102ba26d44b98961120a35a44c18e4b094e0edc3e887d3161a1ca43b587db091202b4505891f1e2e066c5248aa911d21b5c26b830b133a09c422a8023038619c25d7c121175d282e153823f170e35240c28d371dba350a0aec5910c62382c0968f13141635a46458d010da62b54607843f1cda3c640ae82b715520bec02f8b2d1dc606342c68bfb0b89322e31886231e26322a379c6f312a1388e66a89269723002c72e4a0b8b2218c470586250c463c4c153823f1d9a322c50586d3167609447118b9099173ca479b869d0de725a437989648b2318c470586251e2617a479d8c8b137a164474d8e1f103638522c8cc8b1e2626d43188e0b0c4a2414311896112e63cec09685e9054e08fc6448f1d11d209442d7818d007613046a480c90ffe16444ce84551e79322e79d846f0c62382c31286231e2617a464583f71c6e206c62e8e15075a172c4f68b0d100a1f6c5738f0a9c6f387c4248e710d3a36c64878ca5159d2126480891b1c6e2122645c6311e76382c31286231e260a9c11f8c891e3a09440c68d490192322c2c8cc89047e0a9c237881b099a399c6d8859104c9322e3188e0b0c463cdc2f48f130c62382c3118625054e3cec794823f191209446a480c900663c742d7826d090604b4271869d12d223d46458ca50076131c79ec023075a11bc1c84f3b8c62382c31286231e263cec4b9898312c2392c71284a7076e1f443948489015a3cf448f8f171492341c4744f3d854e08fc6a48e9104a13cee3188e0b0c463c4c2f48f3b07ee3ca436f8e7c9e770fdc79b8f290dbe08fc34e8e8f124e259418583131e6a0edc664893d015a064455484a30b9d3ce61288d488ebf0fdc713875f1e6f1a744a8475f8d3a25a43af89649e6b28645358191061627ec2e64e27989e25fc13d8e269e670adc798c24304a139f634e8ac51cf93cbe5868ac712c93c761538f1c87370e6c4b14f2d89aa298a795c34514362ccc50c4f298d3a25ba73dc0091cf533564b788f5121e335449e4f278a5e3132593ca49016e0a5459387ac896b129c25a88d89e4b057c26b80f101e605141bc4f2382d600d2557c3b7155d3c8611f8dc31d453c7e2378d6109353c766448b3a9e3724f44938951121e374c47a4ac5958a249a78cc07100b6143c5964dbf8eca2c346df4f17926e2584482894d1d8e247a789cef90c6136fe5638c4a8c6724f44a8890f1d8e23d2318ce110c6236fc78a86328c6318c43138c008c63384478986311e2b32040998cda9ad335a436941338c8604ca789c62118013c462378c971ac3) (ReplayFast.packedGroup 6 0x32160058810960b17ac5824c4d855e293426e86ac949b18bc52641fb8c3a07ec3544beb8c522a1a5cdc42b08d12ac60318c9494bf18ac34146fb927a1bec4b440198e0600622bbcab10aed0cc628883308b6336d42d846b788de332a2d6c00f14bd070e2d681c282fb093c35b407b8ab605f201ec07b0079182e37e8cfa8997182c265411182222faa57cc61f1ae120c637588308497091474140c58496031257bc24b1925293e527880f0c7d0c0e57b8af906052abe13980bb017237c200cc0191c2d086e65d821a90ab2e6c42a45778d8615da256c4ad155d16c615c85b08dc31b846264b5d89722d72596c3bb1909119e288846694bf092c59641c38b36070a150c2a11e4108a60268d4a80fb01f411446b78d1e387201ec0190079132e2658a5e82231adc0884d6b8dd635aa6c1c05d1b0520c625288309d8b084c7954ec186523c021e0ce5307810e9e02e83a69d07016c7414ddd88ea3b025dec0131bb9220e00988828bab1b842ea487189fa2ef2163c2c710e1317e1528c5e94df129c53743e98d1a0fa2637c59b18dd32462cf8c909b0f12b46c34da7858e3b12518c545146133de2a486d295af0a8456b448f8882123a2a6c54f0a9912561218da6812f125404b404d83fe01320cec7270e4a274c0ce870498ab14c40a7857c833b06742e641a18342173261cc30b0dad1b364ac85ed0d991766702836f1d8a2ff436385d91232200c54f8c5497fb381457388030eca3c6c6db8ae7100e1efc4018a9f0eca2ff446a8f1d12152ff63b28cf7153e2c343b2852f18fe30e4242826f07762ff45898c0c9e531a3423a867c9e4f0af45bc8ca712a13c7e4d886650bea241a78ecb13016e31fc4a14f1b92ca24f446c8b13121d3bbe0718d489daf1a7c4974ecb8d3e2512733c69f1329389e34f88e09b6f1a7c4bd4cf79c4e24525fec8e311a223842f58ecb0b992f766aa8b38880b134c357411f823e050c372835b023e3c540a183eb0809282e34f89a8880b047c5ee8a0b02862ca420f836f080a2ff435484cf15b61a7c6db4849936e21244d54bfd880a2e243cac69f128a23f473389a2880b35ec4ba41fb990218e43ca86b90b3a27840fd81f7178a101434544678a2a145c4f08ac90d7607dc3458bfd08cd282e0a186ab17ba0adc1538a0a97bb38dc08f4795826618e43ca48c597ba259208fc143023e28e478d82b71e360aec153811f02861aa426788c51c1235a467b89af1e263b5a67bc8c51c123c6c15d82a70d3a33da462c11f02861aa42678f1b05760a9c4628eff1dde26bc78cc9611dae17ec4824eef82863c6c153811f0d52231415d82bd051a3bbc133cf190d3a099a462c6d30dae378432b88c49e37050c3554f198d3a25a2789cf130bf617cc4804f1392ba17d44794f0b923e19ec4824e7d8d3a0d92264c9150cf623ea1b2c92712d224f446c897505ca0c4c59c81570992202414c871b11ea0d943efc18b0fbd0f5e1eb8a2e964f25b44b2897511b2243c562895111ea384c1db8b269a8b17d45a44cd5830a35125bcc5f31e5d047e0a18a21023d20a621685be837725f44bf88f70bea335208fce0b0286047c5bc8937135e260c4a681bb137a20a470a8b3910061d945868e73123e0a9c35784d51c9539ce589867b11d2323c4824829929a260c4d7882906b609e44b08041123e23a43a983571209323e26b8c8e96f3050c1ad8e0b023e06ec5bc8e150d3a0fdc73e896d1c4639be26a8a8a96f3050c414835b04f201043a98e7316070d6c02087530d3a25b431989648ea7062c15d8d4503ca078411681bc84f3135c3a941bb82863404369835b0426282c0dd83468237165408d84f4823f382c08f8937135e25cc4ce8983129a12945818eff137a38ac74b86cb155e200c4b08765153e12141dc83bb16f209e448f4b79823e267458189af130626f477f8973094a3a5c55789611cde382a13cc8c7111a212c13c8b7911d20a346534b03823e382c0a18f0b1c122c0c4d789b512c217cc4ce845516aa392a581ce09136a26744b98983094a253449b8e6f123e3c4401cc30d02ae02dc1488b130ed21d943a1877901be365c1b38039120a085c5814f1198fa23a2785c6d30cae19546d281bb1569047e08f8eee9de73bfc627896912ca24f44ba895106262aba70bcb0f1c2d047e34e811e9c2f088c01e411f823e050c1ad8e169d931bcc4b74e71830a19f270bc143124e22e44b28951076e3c6c16186aa823f050c70b869d023e2a1e26c8752823f3bfc4ba896512d2249c49e83131582201c3df852f1c0a22e446c82a7047e332c0ab811f150e15f270bce711c16385c737c2a7047e329c08f8ccb09f1396661785809c2f382c70b869d192938ee46a830d11a1389e58988de992b25bc64a88b90586329a45ccdd7121e24f446c82911171385e70581430da61aa432b865509b21b5c70b87ab068a06ea70bc14306b61b5c18581430d560a3434e88b883771b5c369865717be06ec5e3868d0d2211dc23a8069030a05ca45cc96912ca24f448788d911722a6c5894a3188de133424d8a3118b9312626b8c4896270a445894dbf816e35d60cd85ce99ef388c4b648c588de133c5e3875c86132f044b54267918a249a08fccb104ca099c184811e999708fc23b847519ee3c8c3a04cb1811e04740554c8f85861aba462c97312ea375c47a88d9127a)) (q (ReplayFast.packedGroup 6 0x22643d441bd83ca078410481bc80cb0064600404b82ae0a44589873b01b5010e70780198032010c4b681db0071010e0ed82fd03b609fc10f8e1f023e148c021804b133a26f44da86c510062a7c03280ad14d62864185819114ee07744d3404b8d3a076c184804b1441010e0ed827f043e387c08f8523083e260c4b9899d1096231c4de89b5123e3a7425286c5095a2cb44018961153e2c340328b37090a02ec05c88e9077227ac02185cd0bea241220fcdff04fe087c0ed8e0b0d3a076c70f896912ea25bc4878a210f3a188c4018b7912a10bf64288926843f076c10f427f83b6047c291855d0abe09fc17e41db95be076c20f42fd8b220adc3558aa905fa16642d8c69d130516662f484a31c161fbc311869d123e2414753896103361ea41db8a708b230adc1998d5915623a7a17ecaa9056e04f44b9896f066a1b5410686f306fa0ddc26c82fc84ff2b8410fcd6d1c1507761ad804b8bd2188c3af8e24803300644b6869d135e3c5437a40398d3a26ba00cc11f0a4600644948927125a248c025803912661c0c0ee8c1112721f3c53580ad16d631fa0eec11f0aba157c58287aa809700e44998909124624a408f85231c9e24bc0258f151d7d012e4968703124e12942cc8b5f18fa234a01cc9271c6e214200cc11f0a46012c3e6801918220dbc3e7803903ba261449f8d590d9606444018b0d0b9a17a41ad41dd823e006460887cf03ba356453581b7001e09fc740889283bb1f3400c811f18221f3c0ee836f0a460abc6ac8a6b032202b410f899f12860c4c3658a771006265454f8c050946121a10fc0ad06de148c25284870f522a7c4f688030d8a2b644b185f3139507761b78949133226dc5358313158202b4094c803153e31fa01cc04b0f9a00641b7811f0a4600e40948985127e25fc48886c510061d9433d88f703ba2ba42ec8043043d04a602580190f9a047c29181290b22267c4a18915133223ec2ed8e5c8b2304a408f804b0f9a00646d3836f0a4612942c885b11e3e1b142568b2d1006201c4048765153e2c343df871b189631fc2428ead04de0ee43ca8c7d0d991e564788d4512151b3643b8aaf1c7116c64db8f07167a1b122c8c12900961f3400c87948253012c3e68019007204a40eec2bb023e3044556818b19aa06f40ee8a1d0472098c0fc868f19a504a608f804b0f9a006401c836f0f3604a410f85f30d9a258a094c04317fa282a01cc7cd00320dbc08f85231782310415e804309b21ac42f486230b2100663e6811f0a4615742af8039003216c46dc81290f630d0c6da45b18a4615742af80191e2a04a42d88e6682533c5411f82a71b3e2cec35b8c030d2639ac35e8b41025202aa2d8c35b149a31343cd85b106861ec200cc0191e2a2ece733879b0e063b2a00cc01915d73c546db401980323c547334ad985762f9a00ccf150032367c76584a514471a7c42ac8e10e2e245a00cc2bb0d5617a43178019129224ec57589448033129434f89590032268a38bcb37168a2c4a01cc11f0abe15743e6852300721a744c1899d156a26d425283431b6a35645358905032202b42fa8c33090d00e6704869d13062674463888d129a2ad44da891f094a080c38b890500722ecc4b04039933a260c25289b50c5e2a2c26c8e0b007223a238bc5f5044a19ec14787670ed21d9453489ed0e521de45088855062e1c5a3e6c11f0f9a38dc60887cf1dfe2b6453580ad0d3a260c4ce89bd1d2e288c0324ad99dfe148c5e08c4100861a744de894d123e241456c8b3d0cf531066d38eff0d3a260c4ce89bd095a25825e0ce050d3a260c4de894d123e2df447447cd9c6e047c2af855d0f9a1a7c5e08bdf010218744a2897b11fa245c76389589783047c2ae855f0f9a2f7c2918beb1c0a1a744c1894d120a247c4748cf50cf51f3631986fb966601dc50c4633868637521b2cf171305012e08f8523127a18cc608834912ea1b2c401804b1c6e25bc5bc89510f9e0d944b58aad0df60a9c11f80631ab229ac66a81b70316291a37dc7651e4e3c6a1b2cc110f9e25bc49e897506260d242918a7706ca06446ac4365927a25d4189896f0a460d2453b85a70d96200c5bc89510bb2010c709404b927a25d408f852306921b2c4018973009625bc1848b7912a2188c1ad8f271171012e08f8bc112d618744b9834912d21bec15386af1de6329c62083650316102c0258bc48df725cc49e89750a460d2436588030eca22e4487867b11ea010c779463392d2047c2ae855f027a18cc4b98e371a1e25bc78a896b0f9a1bec582c3431ab22ac610886d48df724f448786fb0f9218bc47a47cd92ca254465283b716091f262f58b710f922d2237dcdd7127a0fac35588d91e360aec3b288f50ef2365a319c11f0abe157409e86330d3625ac4b7893d05ca1bec4b486f3156232541a18db51ab223d425b81910bea1f343bc463392ca37545ef834311722fac3194bc3857e2f0a67dcb8b12a132165268f1a904313542328821008a335a371c1f30dc6227252fc22d14bd0f8634483e10d05214634e89368f630024006800b19962bac3d8409b89ee026c4284be18582136468b43ef85560ccc74f413d80120034642404389b2010c317843d0ad2051c09e8be0803329bc54f87bb0f521e445c683b715d611545ae88b70a0a0fbc2bf80191639332e004800d00161f92649c2c30fdd) (ReplayFast.packedGroup 6 0x396269846f1912030c69085570e0e127201cc0e503f625ec01c81db165d0cae1bf832b146d07ee072803915be2f52072c03901ca142a088c111009d039601c8d6d00720adc351801904820ba41328b4f031a2a340fd8aa9065a30640728aac83f700e415b86a3003209041748265151a2b7c70f8e31196216c44b6896912de23d40fd89750bea018c2978e13173116c601c8adf0d4600645468b4f030a0adc12082e904ca38c40868cb10d3a387c4d78973133a212c4de8e2b118e26d448287ff094a2dfc5968b6d0bea0e0450e89f5173112ce16084dc807300e44b285b100722bac4b24039807212cc71b8e0a896700e435180191c16090417a86bb0d7a0d2c60184b28d6326c44a789b712421f244834457801e145c4f081811d9d098613082da881324f44b5896f12ea2fe447a41e18d3e039a0accecd132d039e4d089a3135223f42fa840881033bfc36240398d46006478a80e7007218743ce8bd1010237840ac859d0b3e115c00481e088af157c75e41e18b3e1674678415988c2222c068c63b0e3d00e678a815908ae034401c81e081a3056478a8e09031603444b6893d12de243c38e88f483c31a3435180191e2a38240f085b50d620af412e46b18b3a1a3435180191bc6351c35780a509ba15c41d18c1d0b8e10ac69e45b585761fba0f0c59f0b3a00c401a84ad05760782068c4570d1a05640738f151c12062c25680d10d6112b62cf859d1a3a00543d7880d0e3a1f02068c4a50d460064120810d0ae238c4291855f04c2027405680d1090e31f43d489ed0d3a392a22bc1590d46006478a8e0904822abc349847702ba06140ee80398c4607ec70486b100721a744da86cd12c107762e085c3085e388402c864c82bb11dc23a80151a6a1ebc22b871d10190566351801901ce090419e8a6b02b22a4408741598d460064073833d14d602b41538af303221ff478a8e0904822abc4f181dd0d6e335403185e902b205740fdc96d12de1bcc4b94159932e05644a1415d807205644a486cd127505662e687d1161a1ca43ed84891c0e0edc59888f281cf1a8c00c8f1503f6057430e85b501ce38140ac84ad0d1a09742cf859d1a3a1f9c3ea87ff0ff6203429788110a0e2d7a12ec2410ae2043460f8e3104ba0272256c461095a0614504805b111512b623084ad1115118602c818d14110566073815d0c3a1a8c00c8f1519aa224c256868d0b3a1abc26e8b03074611840c58d3d183a0562256c63b0b7e1d6c256489384820bc41328cb11c611d6e31d889281cf05742da861d0d46006415e89cb19aa18ec073896d12d224f44ba890f0eb6200c58684ad0b8e062c63e8e1312a20edc2e944ad874210b44e440e79e2a039c34e89bc81cf057435180190c3a0af42da8f1503f609043578c7d0946039c25686b18d3a2672256c52f163600e429784ad11e22c1449d44ad863212b43584b1b923223b44868b058bf62dd2073c61d03161d4c0738d66912716fc1d0842d0dba33c22dac61d0d46006412082a719aa1abc0ee868d0b3a224c26e8b03031616d40228d49103e043c718857105e2307423084109607351c574c63b07462f12449c61d054e33540ee859d0d1a0904574818b11263522574c9cb0c7618741538cd5198e2f14052842d181613c20eec2a704822abc4f18c9b1a9211d4019415d83f63c540ee8b03160a2e24574815d12d224f44b788f50a5e17d47724ae9929e26dc49089070e3b17d438e415d96062c140ae8943122a0c6443b8ae8960b0aec556415d8a5e1b144018a9f16060572556cc870d5505762978e0516c2057459b8aad11a92c0e15e8ca71c4a1a74764896c95d3267c2ed88df156334a436349cb857a272a557c625057635f2556c4a50a5e2d7c34e88e8939709041788d4704ca0634054805e82bb1294283894d1c56272c4018a9f1a4a3c440ae44b389663b3a538c5f316351ff662780631c0915ce1b385730ce51fe603b800d1666349c3fc87fc862b32ac2c041fb9dfe07ec1b7421d862a08741b3446788ce34ba526c2470505287648f806312c1272e4de8e2b0e7922661dc85ca912702fc08741998332274a42fc55f06821b5a428c5f516611f3e3378ba106d11f366408133826632b23cecbd11bc2166409e855f0dad1d7e0a9857c846f1c9c11b857e8e77091c59546cd88aa2e2c2f98b5485ef1ae417b86ba8bb30cfc1a0889c8b330cfc6af450b83b6382a20fc2b7144e08fc6e182830b12142c74f409b8136249c72d8f1510a10d961478a828137026c78a8ce3083e047c2a4852306ca38543628803153e2c342cc82a7061217643588a6f0b611ac634e89608bb3259467d896e8b330d9408f8523083e152470a86c510061d942cc85b11b4e385436288030eca1a745b08e8f129a188c739459992e63c6c71184d70b23189451d4365823e151c30e827906b6164458180410ea60d922c8c4d508ca1ac469f8cd6883f047c2a483f68613135442f409b8f4e047c2a485230612382c71b85110d721af41a58cdb08563b9c04d841f1b6d026e28886bd023e152c1538e910d6e026a20fcda70d9e200c54f8a6f0d3e256426a881d19990c2608f85490a4624f44b2897512d60c4c7058e3712de1bb43628b9d199e200c1db88f50eca25445f48c84837b2b7c70840659e2a3002021c18b19aa06f200cc019008626e478a806484ff))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24320fdc46f04821a4c19682a70b5a2cec0b681fb0b3a39ac658826087bb16742cf8810858717ec5a442af85ee34bc28b8ac8818700e4033862b01860a062678a3a84a3032c59941a388de0f7427c40c38186019c31584671c1501ee15781e100f60abc0f08280818700e40d180c282b305644a884bd11ad056625c84c711b1030e0338039018618ac04a80410ea503c6283894c818711bc12382af1a4216742cf81fb021a197c35b855709f1019e061825100ce03c41618159080624e463d89b1129e26dc490890711d60d4433d440380ce094416180f10186047c291836f182e200c40487650e361e6c20185908587019c12880c3080a019c078804504a200e4061811f0aae148c1b78c171006201440388090eca2c345c687bf0e361e6c2c882c3099e2d44311828d0f4e30540988795082a0eb450385d30bea233c2ed84bd02ae15fc3358366882b1054209842708d11e9e42989228587030c03380f106de047c2918251182e202438d82c30b23265c4a38ebb11fe365c47142c381860944033836f0e763c5474d869d1c4503c6033825101861014161803909a6019c12880c3023e148c1b78c1710061d942c882bd0d5e03c43cdcf09126503c660b88090e36200c3b2846f01e2100e76e84030d3e1d72201cac512d6384c53b40f1928e3aec47f891912620a3c1128c4706ce02b40a5849d080603c23aec945122e19ec47e459198fa0b0e033825101860b0c202cf1f136d0b0e12880c300ce0dbc08f8523182e200c3b28c4b100a2e34586873b10922c7c74340678072019c0d1c4cf15150256161840480cf0944061811f0a460dbc0338095094608540d18ee685b3399c4b44215808203320b8c93d11b20a4448740cd8c4a0aec021409580ce094401c80c3023e156c291846f0b2208541d6849d019a02545a08bd280cf030c08f82510a460dbc01c846f09a60b0c2028c050bd23b9c36282d910061e9c5868171075a1274056875d00ce399a3aec96f1b62249a033c36f1d961e6c3628803100e1efc4028b8d0eca3b5c623869f12b212e422a806714e10b5e2678a6284a30b5c12880c3023e00e453184d30922382c11f82a71e71094601c846f05ae1d7426787fb047e0a9c59d825117a616b4735816d1b59214e42888ee8ff7133c62f475d8072030c08f855b0aae1d7424883e387c628623aec2d7054e094431a86ae84a30a9c12886ae85af00e4061811f0ab6155c16b846b8922290c1f1c08314d50b5e15786ac81cb0ac420240c386de00e423780c301ca128c26984cf07ee382c16b83e304821a4c25685710a461b144018805100e2c345c687bf0e76101c6fb879d1d0e0fdc39d84071bee214c61086b108d51cee78989ab11fe18244ad46b190a6101c28388928ae300e423785708bdf1a744a643e3818616d470542d7848e00e407284cf09a6128c2378d210b3a167c3ae80c901de0a9c6a440ef855e1fba072c0c31c16298c061836f007211bc35486ad0bd2188c312828d07ee039429186c5100620144048b0d171a1c6c2038e871bee1e7418c824117f620743498c210b3a16bc6f381571d56339a072c03908de126c27c881d1145030e1b7803908de3c5454980c31dce03bc01c84cf09a6128c0728523034503be1b78f15007211bc54980c3099e3b9c3d384d30946197412389e301de2b6c16b83e30a46155c2488b9903220a2c6a083390bdb3c0c2d243e3807211bc3d3869f07c50b5e123840906160bd47358cb105ad0f8e56d8945132a268c47e88e112b200ec0ab829908aa347c01187db075a1c541f184a08347068c664869f12d225bc46c846b994a055c4e441a3928a26544d188e112b2055c22a89c881cb00e4267846f152635bc28a80e5195a0eb40d140e585b203946648bd90bda0f1e18c8a0685b3303448740e5934225144d1891712b20c642f980e48347134c1ee84a1019a051416c40ef88de278c15781e1034603bc140c5570ab6124403b873a8347133c2498707071e1cec0d1806c81df0abc0f0846f099e12840658b3309e2111c28a846a81873c541b7803908de030c07786f30a46156c066849d075a085407386b10d8a200c4028b0d171a17bc3fd8946842b0dbc77386c510062c3451d81718bd2172c3d340ef81863c5432e803908de091c4f180ef042a01ec19c8171092e00e42ab804508de278c4e582f71736103c2178d5282e322ac0b8828a847b2b6c4ca89a312b223f43628b571a3d085623789e3048e0a041c78c2302e2272c1e38d41042a0b540fb823c939718d435440ef807211bc4f18f1506de0abc35785e903c201ec14083ad071e308c460830b01de25b4503897481df0dbc0778a0a80f7155c2ad800b00f507861238339161103be2378281075a0e3c61188c106161a7c072ca071341030e78a836f007207844b6893d12d625bc4ba85eb0186243c6bd831905863a2c20288050c5e2e3421240c3865a322406180e50562156c07741e19e2a00e460d832d03c11fee4d58b7111fd07861b781e08ebb0dbc3fd80150fce2034036806b00d21f543f2875d02ae115429189c9957215fa449cb471da6256a3cec9471c5e23c23adc5bf0d7e0e84656471d8a2e278453381890b811bce237849b114613e235bc24f01920ce419d8077050d16c60618ab2865b091c64480c30562315c2ab8d411a9107ee0198035050d) (ReplayFast.packedGroup 6 0x2a140848649074e017c2318ad11489043e01c81890065032e0198039012e187464782148187025c01980390186032c039845d069e30240c4810f0a1e144c0c187f6821f165409c816109e604945f640cb807200cc06180971a62043c0c481f5019627a40ff82c3030a340c03541ff85e20bcc231882c83eb22746dc8ccb113e349c68483570f2d062630e8278821f00e430e8c8f00820aa41168a45021e144c08484f4821f08b430e864900be297c0c48a1b03bd030e30e803900e201bc3548ef10cce144c2c586490d01025e019861d00723a4407786a90946030c29185470a96160c1158339021e025c6ee410f8dba043a061c03900663a4430e80c303fe117408d850f0a261fdc324868b03ea2f14504838b074907fe01c80331a62030c30e86a9094603bc74886690ada091c185833903e6227c66587970bf636e41db81ff0dc6281a123cc09021e033c6ee422b9b72332c44f8b050f2d07fe4c189af118e22344b08ab5120a23a41db82030bf600ec2e5802316e61f4421a85430e32108a019c0390066047c04d85470a96107c28580390136047c2a5852315be099c02080cd1c8e1a745934033807200cc2a3854b03fe091c2c3850f0a221fdc11582a9956a0a8634e813c845708ac175424783fe013c705803903fe00cc2a3854b048e099c760854b0a8e148c6618009001636e4665889f1a4e3424245801484cf3124160815f09ae03cc31280468247048c1bf426185823c92123ca27064e0aac2c4837d149a082474f41ff807207fc019850f09d62052119c4d71836272a0ffc1ff1c1608be17a86bc84532574376893a83ff04cc019852303fe39e40ff803902663854019854b0a8e08bc36e8228845f11d423b80971bba0c2c6a082328453091c349859d00a2098408741ff807206b626b881c826704cc35e40338072019c70580390066032e3fb85130a1e30240c140338072032c5f9873b008e27a40198327191613c479981ac8067032c5f9865d006613c401c89e9008e322c39d81ad09ea32c415b8494835b11d46d08d3510221f9441a87af0faa0edc2538dbe806727a412382ab021e00cc6f58a728307063471040cb8072019c705803900ce385411480390196019c70a8c091cee0144087822f0b3a1bc2065c03900ce385411484f10cba032c01c806700661a443468aaf07ee38542c88ee11c2a2d8418c8e8e806711d41ec869113d200e427a8109006606b4730845900be0e940c182d503fe34da0d6c6911d4606b4158881e806711d4729803284c30c2c119c7e5002a1f0441a8d770fcd08be3f280150f8220d440687e710160edc2f983c6821f014412389e30b3a043c6ec4033806606b2096c5c303fa16fa065c03900ce382c01c80671c2a032c096822986163a3a096c0c302163024256884d0de1032e08586251de21fdc0c48f2909f1030e085833b1bb5019e2888b2305ee013c17c8cad085616542c78ef109ae058201cc03900ce156408f85590da61b5c42f833d1406068a03dc33f0dad019e03380cb1c15019e03380390186019c03d8ae1025a382a0f0cedf125d04b60338d6d00f7019c285807b0072047c291806715be04b411482bf180a134c10a412d80ce00e403d811f0ab6155c23782ab17e616b415083e30b3a124424b86af025a0e42061c2b716a101ee01c807b019622f4705407b80ce078401c846f00f6090417482b71d821a4c43f85ec80f7019c03d80c3019607842918d6d0453387c39d83f70d8a200c4028807161a2e343df8e87080e37dc35889f083f720ec43e88b70e610786065803908de382c02881e10b3a30240b641e188de1bc20edc4310c9905b601b80330941032e0ed80668187019c01c80c3151a382a061c2bf06020bbc0278a6513c208a4117832a80f700e40fd803900ce0aac53980cb064e197c526824718ae11bc03d81e1118201dc15483cd09f213c408483310a4210a421884470cba08cc315868a80cf030c08f852300ce00e471b826102da382c30e877304ce265c4a389b111fe238c49886e1135d099e77f8403051a099c4de832d167a305a201c0450c3a3bfc5a88e7d1e310fa649684c912850cb649b8f0b129905b613080671c6e00e43158a3b02da0aec26780410086382a130c0671c6e00e4061811f0ab6155c1308e0b047e0a9c30e8cd50d5e12446a442618c5611ac51d416d8c560252061c067018618a401c84cf08de0abc357816d04821a4c1308e0a858709046328ece84c30af412084cf08de2fec2ce86f31cbe043416d82f104b62ba2028c59f00a105b601c80c3099e019c3148a968187019c15783f700ce0abc1968039018607ec23782410d263bfc2c883e902da148c3628803100e2c343df8efb058609820b6c03908de2a4c0fd82410d260abc6b786f3098a100c2d2816d0e82222c35384310852119e3458681041a08d2201c38f03450986130895887d316442ce859f07d2148c3628803100e2c343df8403128e242c49d88f10bf61e72201c4030587141c233896d11ea0b0c4874507932e23ec2fd8e8488cf056428384670afa055c47182c311a10fa62cf859d007215c401b83e888071f9420185230ae116464d7894d120a258448f85fb16920c644fd44699aaa1b22233c8ed1aae233a201c9571bf2243446b81591aad0cb601c8067055e134c15e8ef90d5d09864ad88f3197a)) (q (ReplayFast.packedGroup 6 0x1a7455a410d8072013c088810d0267026c09e4111867e31da033c0670016043601c8abd009d042e4b484b712dd019e027803900ce16842cd881100d601b404d40678346019c0848c770019019e32c83cf0bbd013e01c804f0b3604cc086868f05b600e4027859b05ea382a027c03900ce013c30a8a2080a312cc355404f80a2013c0a4810b13b2019a027c06700a200e409c8111009e0c9c19484eb1d123b540be84411a2a043a09cc03903ba014401c810f02121bc408dc6911de9019e028803900ce1854087811b049a2bec005810b027105be0c0821e823700e403386150195043e22084450bbd019e033805100721bc4348847508de13bc087811b0273052416e411b80160b7408482130c320f54453410f8de211dc23a8c290071030e10682090bc1019e028803900e6390422084450bbe186c033869313c605ba033c07300e21a4472984ef0362294a028c05100ce00e4061859b1c15030e02880390186046c30a865108ba1a2434081f90fee16542c784f509ae043c09c416d960e2592061c0510072046c30a816d049a2bec005810b0d52030c16d82dd0276165428782f0823701440b680671c160144009800f00ce046c01c416d80a2019c01c81dd0072032e09f86f080a300e406582af00a230240fa40518072032c30a805102da2bec0c18071023e06c40b58e1a830700e4065861502da004c15780510212042c100846f03060f5470580d109ea061471f85208307093430a85e302d60b6c1798a091c1506064b9899d094a260a0b6c0390196185409f816d0ca2177c27c83cf1a2105b60658051007218541008108819700e40658183019600e40b681890302077401c811f02d62d3a0c4c16d049a1a4c0c0804f09da05f20c0c05102da00e41268bd3019601cc038830b069e06c408f861b0c1e1864773836f08123b2c34f818082fb093458540cb819630240c440cb819600e40be81dd8c1e382a0bec05102da004c06580390212080423786a903c605f42f083d507ea05ac5718e0a82db00e40b6847508ee30a20b6cb6300a104fe23a84770345042604b808314061782065c0390196166c09f40cb80a200e40658109002609345e981e303ba18641ea836b021605b20eec0510072078c2f08083021607720f1c2130cc5077601c8051021209340b6c2db195a145427a410981962d8c23a8c28819711dc4fc40518072014430a8c09019611bc0b68a8f1bfa0772065c051055e302401c861503ea078c03880730ca2047c44a85df079e10ec036824d034a2f9416e810901961a241b986aa8197185406589d10c92382a10fce2b133a260c4a6891f175212120fac5a10b46166c46441e3807218540ee824d15f63bdc00541dd855e302401c8615034611d4278823b09f2194c08485e10a42082421884290d09068e01a80370bc5062601c859b026505b62d085a302d9060e2d085a3181201b2028c84f00a2382a0c0ce0d047905f62f185df0422198a0afc5e1035e3bdc6c4415d8d5e10040f1413f981204ce2d185a1110d025e2f18a1b0bbd014601c859b012e11bc69080510d26093c6e781a2812f00e404b8c090b36090434984750237183c2cd81dd030a30a2074c59b07aa03a433e40978072183c2cd809700e201cc08f811b0792364421f813f02ba10344f483a3026632b45f2413f8b361c740d28e54823701cc2cd811b027e057628a8cad1cee278c6a7413f93d213c423a8f231e51047e2f084430bc5046e2cd8bbd0e3a395204bc039012e183c2cd811b13c204b473b839f02fa1a4a08dc4f50212299c2df86bf074632b204bc0390c1e025c08d80390c1e166c28a89e11cee278c349812d074a398c441411b8b3627a427a810914ce17042df875b1cc603a679185e2812f00e4307859b177a1c744f48d0307aa00d42f14039806600e42a4811f1a020d043698a0319fe019c04b84d50d521ab4311862f0c52046c22d858f0b2e191c289802102c203a4207411b86820cfc72285d90ff2003473d8009113e2ad43cb80150df21f2204dc69f1cf5025e01c80330a92047c0338e0b006600e42a4811f1a020d0419e833f19fe1b4c51881ad008203340fa843f0236025c28785130fee11dc0c1409789f20434168813f0d2500ce01c80330a8a047c2378c5d04821a4c1c780390a8a047c120846f18ba35bc28785130fee13e4178810d1d9e060401b4033807200cc04b809b056e0c242854097807200cc04b815d17c218a4410854718e6309a0aec039012e00cc26a8bc304822d3c17482b71d8236ac1bf826502be062204bc039006613545518039043e08ac04b815d1c2a08b434d80e682bb144411740978456087c01c8033012e3854311803918fa0c240ae847704b9057601c8097048212b4349815d030a0772116ce15135e26f44da894d120a247c5408b151a8908ae01c8f2d0065087e01c8e6f006508563b385f51b8d07fe49f890b1a4a235209fc59d0b3e01b2099c3c1073e01b2092c24f1521025e2888132806700e40198097043e026a04bc0390066025c12082e9056e09940928327027e062665882da827f3124130862b008d049617489d906f2057c658410f84621fdc2ca83750d55025e01980391a62025c70540cb846a07dc16a40c38b1604fa04bc0390066187404b80c30a8e152c065810f03ea0494616820b148a1a0c31e888a824b) (ReplayFast.packedGroup 6 0x2dc45d08d96800b2594493890f118a001478d42f18e521222177c59b0c1a177a167c94712b6347c47f428b8986236425d88de850b0fa44cb425588de2f1a117c0651c21046e55e811b0dad050e56f8c00827b25bc36b89f702370d1409e411199a20684617866c821b18246b2402f847e00ba060c1ab187d00be0608284805700bc015848910e5041e3978705017210e206dc59b0c262fdc5c040d38f9a3002065ca0d06cd02ee06d88d8812709545ac40118022026c01c80198cb61b4a008ce110136004419a86d68023032c05d809b00322604237806f00e6043406580bb126a252c48e830d0136034c4d98019130211bc03788690222050c4d680110126358427c8a2f09360eb41fa84d111ce0a446f28d85020e299c2e3818b120617d41ed401188de01cc0088d6107ad0046037801117050446237806f18ee196c2cd820f0bce046c6f240938022024a065c09b01a6032a086c22f0686286c57b8b828197026c065810d022235a20d7c92d122a0c344a14111821a11bc065806f0136046c6b08a2f1802166c6f2410d80320432065c0bb1c21024e1e18d72803338440498483019602ec34c8018812725c4049893d15be270a049c09b0126034e32b86d2812702ec49380cb12d2024c296896d10de22a44158971090627144e681110686034c487411192e22734493809b12da21bc454882b09062714037807301a6243c117823f14360a2c14182a5176a033a069c2930d4a1fc43f489ed13ba226466240bb84820bd468d409392e2044404980cb12da25c424189c504060d4c71b89cd01760d0c5b98db507760ee40698eb2812725c40498111835e24f2049c0cb12da120c4e2897101360cfc08889cd16e60ee41dd806f00e60d4c60080d304820bd45a986a51d66024c4e341118cae1b62065c48300de01cc04d8c770222196c107811b019508b63cc8a0d0e4e0b841b0411b802211d45c140cb9802166c6ca409b8aba157c065813d045a00240058037023600e404d82618c1e166c04b411b8196046a12ac6990279046e2af855d027a1a645c240bb92ca2734493893d115220ac4878dd705261a943f489dd04e209cc0cf80b9017623344ed40cb8196046c69580388237032c2ac811b04aa00640de8e1084ab06bc06541bd866a0bbc16786bc835f06f44e1411b9a56032e2ae80cb0cae046c01c8dd50c2a083c1058125942e17941f083fb15d9046e0658e371c2103b649388b912e5032e06581091c0615642ae80cb0072042408d80ed00ce148c0928c711c0a095476b8261035e0bc44bd860111ed0bc6158860110a90ac6467871711d90986065811b0bd22ca212ac5e912d618040d9cb2911e906be618894481db03b456d411b8196042470180cb0072156408d81a98352313a08dc0cb007215642ae80670236049429181af18e23b5c6db8a231d9506be092820301da3b5c6db8ecb0d3e20ec45b887d132a256447e8c9f122e0c3458e828f0fb61f8c3b28a9f0e3609cc1388ca9090a0c5c05c81930766275208dc0cb00ce00e42ae85590a46249c084811a835331c470241098072157c2ae860f0b3604246c9411b82360496153823f0365046e49e8969121e375c08d895118e22364462817117721de46cb8ad911e9046e4b283df08aa03b447a8b0f0fc21f8c3df871b19d21acc27d82df0d7a382a076c61b0351032e065855901da006419f811b1802090434981251b09043634c896481e7341422a838514e20ed413040ed93863c5470840d3915220ac4e287f10fd227b43ab85cd0322121c05689f5121e08fc15840cb821a0bc449a89b3129625c472885591302266c32d89c50abe1574291859b035e136c065895f1c9a11545d68693123a0c3438b88e701da240c0238225051e034c0a5857f19560d9a076c6130351034e12280d301da095407942f185e21a6432d855f0aba25bc30285fd12a206bc4b542f1821a15644e2865b0abe15742ac85230d3230044b2893d124e166c0d780cb1c9a2eb44878dd705261a943f489dd0eae09c43a5848484c309842bf41af8b3631bc30881af012e39341e28de485d732944b742e9932e25a44ab8a6f12f10b764d1899511c223f464f885b12890b560268d8085a318442cd812c8587303c0a086da81b7055c14880da857f166c34941df87f2077a158c34305150aa605f8285854a0a12133c74f13a509860a78a0c848f0ae46be40218b6e00820d4c65b0352178412385e484bb39ec34b8b58849f267448f8983120a24dc474822516262a6c659424d9c76234a11dc2090da61b542af8347041e08ec08442478b420f5211ec99512b23184470423b8bca168424742318686364a117c3430db508b62ae855f001908ae77687aa843f0d1c3688bc6841b1b4c36a855f068d08262ae8abc84030edc100415f8c2a057a100c5d103360a5458041ff8abe34b20fac3d5012d078e6d78864831324a449389091a4a234a0c0c1ff127900d601b803500d6198c2f2417d84e2246a033c04f10be019a0afc64f1b11032e009800b07aa196c4534067809e019c01c80cb0c1e15740be40cb809e019c2ae803902be032a0aec2bb02b9057e2d1824d0016391432d815e819700e40c0859b0195060e38180148303013c033855d007205f6099810d8cb62f3a033c04f00720444604810d00cd05966038164821b00e4307810c8273))) (q (q (ReplayFast.packedGroup 6 0x20604088030e2a2a7c0c0869d121e02ec4b2416f9dfe247c6758e2b14fa366a076c26906e20b7c076820f10121c6c34e816e824b2f2c33e41098b36185403781850b86004c35483f50cf9014e70289bd133e24844c288eb0212014a081c8db12f22d3449f406f8b3601bc30a8b2906b608bc1c686ab070e2b8c068c2530d25030e6d3827080df166c30a81a3048a2abc037835b0d5208bc06184d507ea311406840c39b520f5406181b5023d034630a859b03460914557835b045e0eb4355828d0d52128c1f5806f08c2288426e80d100be0fd41e483fb15c6096c0618009036a040c30b812504aa02b40a282d307ee2d842bb88030eca311c17e41259dfe11dc71881248187030c576422f8b362104177416f91d224144a687eb126d0496076816f137a253c4cf8921130a0494475416f8d3a05ba063c2ef0ca20982037c6150b36068c547823b00de025c0048a1b0796030c51c83e080df11cc30a859b151e09145578461144201bc0638235045e093c12a8c9918b636f211dc6150b36068c23985e10bc6194c1e980c7049e0954324823a84ab09140818e64849f1544266849a8477166c30a83cb151e091455784611442316c233422f818e17740da8ddf029229aa10fc979043e24541538760843f0bbc327899f0c2a166c5ef88fb1442250c2f181910ca609b418c828f036a061466a8c6b057a18e446f8eff1561086648a85291225083e5738ea90d8d083605b84b10389082e1d883b513a90826280875e83ff34cc4b841f592d6262427e899483bb140c4c8899d09fa25ca0edc15912ae130446f41bd885a14720d2c3c5073e10420c1c05f14ce1c7a0bfc68f0d220e420aac565002215a20a1c18b18010506218851c804b0044012413f85f6055402f412d84320c3c659403d8f4228fc3c887b907e200f42c0404b8d761ae428c8cda807f24844a788eb0522055c05b856d1196224471b89b706de04b402789391626012c38b87630ed21d9404f852d0a621f1c3a187290ef2037c244821d1b2e0d8c399890705be1c8c15d803f04d60f9c1f28175031616a44d4412d8616213c63d41258ada120c4c98c3509fe2d7a084c94f0ada120c03389750752264c61a84fd16be3bfc1b781058c72000a069c3ad149101ee6e784a080cb01946fd401992ea0e6c4d4401181a601ec00885490da600e4104801900ce1b940828da50d3a046a069c07b0022152401c82090032019c0ff8af501a6002400582610d22290468382b703c50416008807b1a02152401c801900ce33cc37281dd1c161e4c2cd84f509aa13e428787f708ea0e9409640f1831a1702074c00d1721026e3098cd280f701ec04d80e91bc226ca074c07b0cd2384410480110a9203c477e407b813601ec5ac80e91c21034e0088549043d026e70880110a92026c0698efd167e3002078c0110a921b5c2888e2d059a2c8a04dc0e90022144403d85490412026c0048f0481d300442a486d70a2238ca04dc0110a92082436b86990b3101ee70780110a92006403d809b01d2195c67b40e98022152477e89b4813701ec0088549003219a477e8e1080f700442a4807a810738f45f740118022020c04d8039041203a4078855f03fe2e9c70440f1801200340058acd02be2e9455a40e99a56364c32d820f0416382430a812481373844041c0110106026c0748039041208c40af8009001a002c56680150e060fbc44e409b8abe2efa041c0e90072082404181ff1a560024006800b1079020e07480390412026c0788615142e2e9c327823b0abe083436a808304162bb41fd85e481e303a401c809b01e21b5c369865b068e33cc71989e10a2e117c60183051d9e1a4427c40f1802203a401c809b0abe03c41a381091766343a078c55f002208246c98bf1113a00240058183159903a60a180111c6e354204dc0670f9a026c67f855d0abe06f412e409b80ce00441578d5080a71a740764011813608bc01c8ba700ce09542cd801108de1a4c27884f9020a2eba008c22f00720954307809b174e166c00880e900a6326c685865903b604141a2813f03623562029c0e9045e00e412a859b0c1e019c0a0809b174e004417b81db03fe0414348813f02fe014c0d2893d01e2250a0d2c1a50d3a31f40764053845e00e4008825501d20bdc0ed81ff02820b4411780390282026c5d382550c1e03a400882f703b60414348859b027e05fc03380530d3a06964da8c71049d014e4b98927121e25bc47a82e5116a014c35a417f8b3606940bf817283b7166c3078895140a0982074c09b045e00e45d382f7045e00e412a859b0c1e00440fa810508ea11dc0744105845e00e40a082550c1e166c04d84f109f213140ed81051052017a17bc209007107d600681f485e7186c594424f926e3a9412742d18bde24f212ac1411c15087e0048b8282830504117809b0dae087c348847508ee01a471989e1060a115a10fc09b045e1b5c0a0834503fe1b4c0338011043d05060a0822f0072026c55e8011026709840994141845e00e404d86d3157a1b5c50285d704aa050435484f908ea0f541fa82f305a2278427a42f3845e019c1d6809b15ea1b5c01c86d3140a09541a285d70d52128c0a084f9157a11d41ea8c71000a0c2c5d38e6705ee242c48d891711a22b6417988ec85ef1aac146869f15b2268c4bd88e1128a23f41a889e685e7) (ReplayFast.packedGroup 6 0x2c006805d04c2332c01a889f1b7214bc04980370062005c36285e91006105454f84d90df6342459b8d26806b186401a4017827236e40f9852f0d8a200c58681391b722264297800b001200340498049002e1b145968803153e121c2e689f504ef1bec4054261827236e40058009001a017400a8133113e17cc1308eaf03e509860058009001a017400a8133113e04e46dc801110ae361c12ac7a913da2e2a09cc00b0012003401b8811027208ae1308aa482730a240058009001a204409c822b0f5d04e609c84cd159a002c0068009102200e442b84fd113e09542698d09099e332c02e801501260b1c44e82a104ed0a2635581390016002400686a702660a2459487ae82670024005800d006e04ca144c2b7113a095409c84cd159a134c68484cf1996002c00680091022017400a8093113e00e44df82c684ef20f43ff425580160034004805d002a04e42668acd0dee1ffc3818253907a2272115c6251549057e19982888273002c0068009166601dc35680e905760a34136800b001a00243cb82a10ffe2aa444e800b0012003402e8015044a00dc599849f0272153c5668703184611bc42b881109fa148c04989fd1a12055c2be87c30e36365c1b4830b04560b7c53c89df0d7904e600680090016308c23780371666127c2b381391036227209cc00d0012002c599807701d21aa40f980090016003402e8015006e2ccc24f852319ba200c58685e9027239ec3078625113e2d243cb4139801a0024005886280bb04e437d8d271b72002c0068009006e00c402e8ccb04a60554160889d17be1e5c1478acd1022095426c8d09016e21b40f9801102be215c44f820d03361eb43b58c3904ed095602e8aa3199504e602e8254818f14945af405d801a002c0048811154a002c006800910220f7c01b80c70582187401886fb0ea604e430e863905ee0e94213805d08cd0bde2e386ab04b61aea160c00d0016002441e8ab5144218746f7425389aa094a074ca191015024e049800b001a002440880e91b7212942558acd035a3422129c62919b103a604984a3001a002c00482530d5a03a456682f7097a0054684870305822272074c093001a128c004800b04a61aa4274854d01d2332c31480150dda0be2074c0090016128c00684e90a9a024c12986ad0d52130468482c1113a1bb417d80e884a70034004800b0126094c07482f714720bee30e8aa485ef024c56684b904ab2f2c66542538126094c12a8acd097a0bda12ac4a30126095417ccaa911390956049825304aa332c26082f7857a342212ac00d09460024005809309d215342918b3300ee284c44f86c5100a2e34354862f10a21e5a129c4a30d5a024a127ccf916b108f62f486a882a73bfc4ce81dd049d03e677f825281ef1a644e686390f69028e33484e301461c0c37b8945134e03665448a1506960502051cc7512b2115417988fd13fa238427e81590cd22b6c051878d0f721f64636823d0b0232d462183990a56149c0a981fa814731d44ac845502de0bcc47e89fd11c222dc41d84fd02b219a456d85c909061db405e85230a56149c05180d90b02055c4a28cff125e03dc3c787db196a310c20c81fa81ef31b41df83990f0a07a439340d98f761ef43c78b8d18da0efc65a83990f0d028e29189fd11c231d44ac82f311fa00ec27e815902a6028c2c087bb0e2a1b4c0708abf1afe0a547628916817b00ec22a84fd18c2139c3dd87bd0832106c38a878f171a0efc3c287890e7232d4393815301f2028c07b80e101b20a5405e416f89fa27f463a82f30d3e25644d488e111fa1bac2948c610f7a2e346b54165847e0adc6ac8a5703620952092c76102de0a9c092413b857a08fc58c8c5702760592172c59b14b6094667285e28493062c2de8045082d068e04383d10356184c2cd811f01822bdc0d182491532324412842db85fe18e435d42d9885a39a428e42d385b60b6416984ab11ea25b4634896e85a7238c16988ce85b723dc4be8c6912fd0b665be82b111c60b4e63488e482c324844c2897511d6253c49c84ab0e2d01c666b8071087a163c2cb812702c10b466288806859b24344688915098e23b416384fd121d0b1e112845502ae16043de8b8d14e10abe29c8b7e84a7094c474425d9286245446f8b131259094e4a68253123d0956432808d03c5094e4de8e2b0efe1cf210fc5a1070e21120b7c4fb0c7e0422092c1250212285c25180531c6e18543b980ed1442338416c816f02ae094c1a4890f12ea087c4b3425384a61bbc505425384a61a7c4c4425382ae1a7c48b821f1351093e474894d123e25cc4de899102ae12f410fc529156e32e2092c053024a382c1208d2f05ea1aec564812105b5049607680530c2a28840928c711c0a042471b8c3502de087c4bc8943122a1c5c496421f82de30d4702821f0476083c670423b92f61a7c4b2421f9252249c4848939124624ac37784fd16bd083e38b890f02ae1c5c49089130dde0b1c27e8ab682df389c46c4125824a0af43b0412581da137450b410980a6382a076c0530177293c705408198f6369c754406f93121a7c4b340538c2a166c0378013030a1aa402984d50cf9014e08482ef0c9e18540378cd5054e166c009818518d6049435484a30c7218ec50482bd051a090c73485c3155e288410f8eff00a603b404f8cb102de020429184f5186d)) (q (ReplayFast.packedGroup 6 0xbea198c93d11ea089441588a9121e384c6eb867b051e10dc3b3876505c20b8c53487790e4e073c6cb8d5c8657188c0c142298aaa00220e9c7291b0e25a20c3cac7162a205a028c0510606267a028cadf132614942b6848302ce258c5f9890700a226c42fd8e3480a3183c028879282cf188c510415d857e051e239847100d105160c88b3482871214244852510e900fe4c280350ada058401f8c3481d71d84638862f047e368c5d181ab148e05140c3834d01d6084c0ae85e4819f26a44d18b4b12b102360a189688033186c315862505760064037c4d7094601cc037880f0a360c140eb8a4a80e7268c4ac89a111c2245c1db8b8b016e015a037c4830072135c03786b915121af41a58cdb02ce10ac2ca85230d3e356a037c69f090625d40378d5a8033186c01c84d70ada189415d84a304da08fc0188073148e074c00c822912b101ce30d84830c4a00c401c85e9094629ac1858ee700de1b3c4018a9f161a38046f640198906076411f861b007218942f4803505762e5c6ac8a19030e0c2c0568145101e0d340678073011a15ac13281470b2a1124195801900df14e4037401993620064650432b890638d451284868453186c3158483006a128c4ab895d12b62554486896309ae14e40ec82291d8629dc0af8191058302b450c41d9847e0aec17f8ad704c607640e9837705822862018c62b0bd20aec19485530aaa1ec401843298096135c5c386d30dae3b1421f834b02ce1654026806d8a3201b2193c95d0e0624ea18bc34b0d750c3e55f82fd06820cfc00442fd957e1b5c6c9856300110bee3818455002d0b564ba896912ce0bac2ea428b8b362b8c2e0842f1a85011e30480470c1e06fc5868e8702c7134c3538f310c1e08fc0e185ad1676352403485bb091a124c1c8413b980e058a023caa90c1e265c3048b0d0eaa250c112846d1286183c1ef81bf008e04ec15388df0e2605d459d414786da36ea087c4a905fa0bec0fe810f08e611c40348691180218447988dcb14aa0b1470882ff15121aec6d982d5101d043e17d84a905fa128c24e8499028e043c60041fd85163a82087c59b0c22043a0c7c1fd031d043e087809681231a4404842fd89520f2c17dc3ab11ce25c4260895e85f326a44ca85291311050e1758578827f290417f813f197e300209fc13f148202a45338c00827f0bfc159814305fe0acc17c8cbf151210c409f8127143e0d2a17ccdb31511050e12282631482050a160c08d08f50a86250849b07961382036c34b03ae192a035c68f04860914614406980d201b40358008850f194c328800884c303a447084ab12f5094e498894712322c4c47141b5854e0adc07441a7854a315a0d1c63914a103060b581b4810f03040d181ab010e280c0a2828707a2069a127c563047b1584004422b810628820f9ceb90b2504e629c8b72826718245348791166a2fd41f640e992f6251442a892e812739b436a84450dad017e1208b6480b3238c4d589971066256a01ac05900ce00d202cc2f50d761af421880850482003c02c805f1c62023c6c1405980b204ac41c403585ea00d2042c2f50d761af453381211c61020e15b8a1505fe2aa4544808300ba0c0c26a863481070bfc50a82b71b3e01de53385b91db1017602e83790dae049c615405d866e0cd451b837f03f20212024c3eb1442238c6cb8946806f011c47f895b0fc61c6c3f087bf142a251c1128037136200444c586bb0d720b7c27d885b19fa238c4fe897c806f1f5c519895b0f4625f401b8039131500de3f087bf08aa28544a387d7146615b465c852912322b2c09d893111c6358c27d801782ae131c2c040158a9e020a006c5f91661002e30980168013002c0068009002a093a00bc59b0bc500560058009001a017400a8017006e07cc36f87ff0dda094a01bc0370266227c0058009001a017400a8b29006217d43cb40378bd200c60088133002e002c004800d00ba005459983e30062227437c87ff0cc21b541a38679006b09046c586bc80632ccc1f18d27027236e4099889f002e002c004800d00ba00540498aa9107a2ad437b8acd1a0e13546848811199602dc01883b71aea1e5a00bc017159a00d426a8ccb09ae3424005800d0012204409c8db9006e2ccc1f18d2700621e5c100822b113d00c659983e300160024006803105e603345524035801a002c00480350f5e0aec3564035801600240068b3300ee03a409c8db9006a02dc40e8d08806b08f444f819b006a2274147800b0012003402e80150bea012211ec035113a002c004800d00ba005411281391b72005c5668093047a098414781ad1876342466580b700760a843f0866e85431d0c39480df090e052c291859285131ddc3b34277816e2c4c38b87690a461d0c6e0859284c30034005800904ed00d601a8aa882bf0d7c29c8b6a809334342e64035801600340048037102201240f9822b0069012651086a7027236e4005800d0012005c56684d51996135c684805d002a2ccc03b815f1a4e04cc44f83b704aa292201ac1391b72005c56684d51996024c44f8039055e215a00bc05d001600340048037006215b41308ccb006a227c30c8415002e288444e4017802e004442b800b001a00241308ccb102213f426c8d09027236e42928093166601dc5af80e8806b172400b81390ada055402e8bb0802f04e42b681f30012) (ReplayFast.packedGroup 6 0x200c3b28027127a01f44b8407580ce200c3b2802712e201bc705860f00ea259449e807d87d60d6c46c851f121d01d64b8806f1c16183c0338805171a01d426684cf12d225446b581b280eb25c40378e0b0c1e1dcc0338805171a200c3b28027127a1bb451d8a9711ea243c0b88b31063209cc5418609015a064419d4067804e24f4376897100de2ce436286c7124e0c64033890f12ce14e4294896512d2133401a8e0b0c1e2a5a013c97100de01d4013896512e219a403e897500de20ac454886f1c1625ac01a82b705fe29045108aa9124e366447a85e90946254404389691646135c4b388d90a7200ec04686cf10061e3c54f83970a82121c05a80b103da07ac4ea408d8616059456240878f462d5c6b5402792e219a403e897500de021c7058035103627f45208c75124e25a447a8951194a2b6c3758d6b159e1f5c4878a33004e0592043c48312e219a403e897506a601bc2e488a910de183c51c89690dd6030c4b982b70ee62d4446c804102b2254465280d7009e249c04685350a6603643ed87d70f1e28cc4eb832116c21c44043878911ea18241c140d98dd635ac33987df11e90236652895112d21bac334882b11521b144028807171a1efc6b58673011a113c0f581ef044d035e4ba89690dd619a44b382d50a522ae2061c66900fa25d44b8806f0c1e28e44b486eb15be290463a896711ea254465285290c122d6a03ec97100de01b403ac60f144101b60088e0b01b206b415b82ff151201b450a406f92e200e44b6896700de01d403e80c312d2035c09a89751552133c26c81d90666073209ac0c312d225b403788f500ea25bc2fa803912ce1bac2948b991c260b5c4b6807500de23d44b780c312d21bac2fa803912ce14a43628805171a328c5cc8e1312ca1bac29486c510062c3450888990832201c3df8a9f105622a44378a270c5a128c46c815f041202d4058819c81af25c44b6806f00ea25bc03e82b711ea17d435586ad0c6a035c2e68dc502c6384a06bc97100ea01bc4b6803912ce25bc03e80c312d2329415b86ab0c6a169c35684a312a223d42fa882b0fa22c3438c87290fb610646c387c512ca299446c803b073a1e0435040c3856e030c26a86ac8187030c4ba803912ce206c4b2853900ea25bc4b689511a72341c46c40c392da01bc47a807512de17d468388d90456382c15b8aa910360c2425180d712ca25443e88201076e1ca45b0848906662b9203ec97100ea25bc03788f512da24f4061890f1c26351414787d3161a1dac3ed807d04e225d4185813517de06b40b64135927a25b468781e2818725c403a893d018604ec687896912da01bc47a896f0bea074c63c88d903c61f6c3f18b0d0e3617346cb81910269078e428896e83a704ec4b4806f11ea01d44b7822512da17d401c896712ca14940e6830b14c60d6c2518b73076e2544316862311b225ac3c18cb2839b1b5c36a8c0f088a055209dc07512de01bc09d86f912e6012e74882a706b6012c7968b3b0b7218d20b5cbef099a153c1a286ad0da609f4501849e827725b403788f500ea25bc2fa88510fb62c3406b8a62818701bc47a807512de24f44b689750dda030c3ed8850818701d44b7893d12ea1bb403788f5044a25b42fa8b0d0b9a064406140d789aa13346e240c392da01bc47a807512de17d46ac866f06161f5c5198e8a80fb23d44878e1306c901d603a807d1a46382a03ec07514c601bc4b6807d00ea00e44b3881d149e07644b4407d80ea01bc47a896d0d5a1aa414685e90c3a382c1ae82a7006a0adc4878e13124e2d244f780c280eb01bc01c896700ea134c266896900fa0cfc1ae89750a5204ec4f688050d8a07341a480d7055616b411f8b3b02d6078a09dc075099a25a401c896700fa0cfc1ae89750a5201bc47a823312a2134c46c803b12da17ec25185cd032207344018715027624f414c81570582037a09dc33f14520aac2d6823f15ae0bfc6e48db30d8204ec33f837e839b25d436781358616356203ec06f11ea25b411989510bf6243c5a4806f11ea01d426988d9121e0a544b68e130466254401d84cd12d217ec251866910de1f443e9871913fe1dac22581cf039a279413a820503e20c2c09a807d061a2a0c493897517a204e612786d680eb08cc4a8806f11ea00e44b3896d12ca0edc03a890f0402174446c87d109ae074a03ac03912ce128c4b2806f11ea25b411989510bf60edc09c897500ea28ac4b4433f9c160cf630e835a80eb19a403a86330012155409e423380de00e44b3896d09aa1364267862912d20d6c0ecc8d9067a23d2037cbdf03b216d470582bb12da00e456c86ad00de0364687823280df01bc26689648467128c4a8896b12de17ac4b3896905d60364366866d046624f20ecc5b51c1625ac01c896712da35344b785eb06b6298c56c84a312a207644ba803112d20bac06c893d1a1e1b34336823392ca1f8426987bf11b20bec0ab84e50afd07662da8e0b1a9a2b64531835b12da25ac4b785eb067e1bb4375893d12d208cc26681d8867f25444b6896f0072259c0c38965099a25a41758b8e867b384c4878295121e23644b2816d168a083219dca1312a10ce64b4861918ea06a4638835b1442259446c890f127a149438b40eb92ea24f4493831318e223646cb88f5057603ac5e48f1a866f347c5ab8b38812b186c04a433599da)))) (q (q (q (ReplayFast.packedGroup 6 0x23d4303802f0fd21d5c1d68dcf12ca231424440e584860914034823f056a056c054826b0b72220c6e783c509b63272017c8f50d4600bc15a8c8d0152090c11f824504d6243c03485b9052e220c3528dcf1389036e00287b50016285449e4097874201a2017c6a3021e2c5c46c400b803a25bc002806f12d21a8c600800b11ea00bc308819512a100be002800b11ea00744b7802f12ea00444b3806f12d21a8c600859b012e178c30386fd032a2cc44a887db153e019a04bc01d12de002c47a8225000a0a6c303802f12ea0d4c03789690dfa1a8c600859b0f6a064404b892701b61704571864314ce065466d8951073e029c034824319aa06c46c640a7848a029c13440db803a25bc00588f5044a001414d860700de25a437e86a31802166c0ba818503921d4453489dd0fe20ff4352890f138a051c5d540978d46090415f809702ea06140e4814714d22714516409784820bd42cd85c119de0a2c53380a9023a2b0a005c0050d4630042cd87b50c26062c00589270482017c67782471961002e00286a3180200741a9802f12ea1ed42cd8613004e002c0c8809b0c86062c6ce890f0526299c08a8b810022259c0378969105622a443783fd0ed21ca404b85df070e019c33e40978cb2177420c809703d607a420d812f0e61002e0c58b810c26166c0058c3f01b6196c33e823903bd00be00e896f000a01bc4b486fd0d4630043da86c3010a3c54493896706262964401880510122a545c6871b01ca23d4309802e81cb1bf4303829b044a22bc352857506cd01be00286a318021ed403780d9860a0c1c40780d394ce1ae2037c0050d4630043da806b8d761af4322880e805f00143da86a31802166c04d813f127a190c0c58d9d121e0a4c00e896f0dfe25d418c8aa10d8e064440187651af200bc06d806a805f062c2cd824702e6057446240278c8a03c200ec0050d4630042cd87b50c1a18e40d18461003a203c36082ff19b62bf4233401d800a25a400e893d0e021ed43518c010b36068c47a829b0c1a18e42e081750b7e009c0378951097e2dbc3f48a3301a60bbc2f1864f050e06444ba84cb0d8e2364185802e81a700143da86a3180218e41c38eda80df00143518c010b361ed431c8af90d75019e1d683cb00cd009e002801d0d4630042cd860d0f6a18e42e08185034616fc230822f043e009c2334067895e2592013c3f31be9007600286a318020b6c3da400592e201bc002896f021225c4037800512de03b44b8806f000a25bc01a8927142e18541f58e37024a259c1ae833909b9001603789710cd2009c49e806712ea007437c8d0f12e6034c01a800481a708c408d80758aa608a2002c669004e00746878971124e01d426b84a300de019c4ba801512ca20944a8890f000a3c6c0b883af0ed21d0c39480d281af07a407d40d392e2019c4ba801112ce009c49e801d00ea128c3348d0f09ae2364037801512ca1c5c20c853b118a20944a8882b115221bc17988f50076037c0f681eb03d20544083872480eb25c40378669004e019c4ba801d1a1e24f437c8973002a259441289510d521ab430d828d11ea06b403a8a6311b212d432c890f007609da00ac82517de13342a78015061e2afc0b581f2811b07a4617401d803a009c49e8971011a1aa40d684cd16520d6c47a80d31c1625ac01a82891e36249a069c97100de00740468b2911ea06b446c86a909aa254401d86090d560a341ad84cd0946009c49e859b01a6249c0028f1b075a1d9c2f18a690289034e037859b12e2023400e806712ea1aa42668965035a23641ad890f165223d426a89510c120044013893d0de22dec13f80d305c9023600e806712ea00444b38027127a01bc4b88969011a249c01a824112e6382c0ee859b155e23d411280d70ee631c44b2895119fa182459087bc81af25c40468927006a382c120806f0b362abc0338975057e00440ee8969003a259c013893d0cd2236402280c312ca38142928b5f06b6243a061c59b028e11c473884cf19320f2c32c8414811b007403389750022259c013806f12e20234061833912a1030e49e896901861dec5c68b29016223d2061c8d906b624f46eb8d970365023600e83eb12e101d64b8806712ea1b5436981490a4600d44938027127a06b46e8854f11b200244b28343096a1c5c487401d92e217a4037860f12d6009c49e861b11ea382c01a892703d6089403389750c3225440088967115221bc5b887db0fc21f8c3aa87650f7e1c6c20c841d083607a403a8969035a236414c803b139e2cd40ba819100fa243c6eb8273015e045c00e407d854e2e5a03ac9510022259c41588a910de15b422a807512ca313c5a185250a0208da03ac2fd13fa0c2c6cb88d880cf009c49e806f12e21bb40338805171a01d4307861b12d62dc447a407580ea019c404871b100a2e344018765004e24f437689710d8601bc03e8a3912d202344b5803501d6254465285ff0cd902364b8806f00fa28e44b48067100e1efc013893d011a025446c80c305022542061c1570dda0f7c263845505f62ef42bf84fb028e148c29484f112cd02364b8806f00fa28e44b4806710121c6c4028b8d10061d94013893d0dda23d4046890f06320a3c6bc8aa1015a064450989510163182468f408d81ca23d451c8969127a1bb446c84b71b2e0b7c18583130372249a03ec96500ce) (ReplayFast.packedGroup 6 0xc2c09c402593de2792005c14d01fa038423e84e6800f18e4003861d00060bda003c639000a1a640828007135a166c5bb400780160b6c0c68639000e16bc06d40078b92001434c800b030a062c481810505b6252c527899b1112211c46186390b7e17a4012861f131e07fc4af86bb010a0b7c49a802f1d2a24743b1830d000e1d1407f82ca805f12e45d58147130200762928b74801718e4001863918d60b6c52780050d322f142e385c5133626b42f480250c42187c2cf8d85131e07fc481895f001626ec73f8529030e2e644c08191033624741ca80c909c2379a005c089120626b416d894b149e266c4448847118618e435c86bb010a292c66d89350852001c48e8633036e08d406286870caa0022003c67b1ba61d9c3b289ed0f66068429581ed0415001600286a30f6a3004003868f001625bc31c86bb0006095c2e2400b800a1ed43518c01001a001c121824500d208fc487868f001625b42f8802f127a0a4c00e818b00de189c569406f92d21bf433484bf05d6088200ec005000e08fc487802f127a0a4c12089271bae002c4b685f1003900be00287b50d46300400689690dfa002c4b685f1000e08fc4878241124e20ac43782ff15121aec5338115025632fc47a82971a8a1f4c586876b0fb607a4098831d0435001e00580050d4630043da80070bd200944b3806f12d200bc4ba85290dce036417a82ff124e24f43658803152a03b44b786210c3e23d425f850c81db002c00286a3000e00944b387b501b20bd4493802f12ea0bfc49e831305be01bc4b485290dce1b2c4008745059603fc07e88090e36200c58685e912da300441588a910de31642e585cd11ea081c0b486270416254206cc0050d46001c60080670f69026653f841903d2106c035c72706461cb43b882e7059603f43fa402f800e00143518c010f6a00bc033c6bb0d7a299c2dc8e68805f001403789690f6a0bfc49e8701000e17a4005896d0d4630040178951097e019c334862111ea0a6c5b787f113da173456381911c2625943198603047a04f2033c00500de00bc25f89690f6a0bfc49e870100161a8c00385e912de18dc1758067121e0a4c1104067800a1a8c600818b005e254403789690f6a0bfc49e8701060e299c0058007004a17a44b682a300ce23645cb829d032229b45c940678546395c0c580a507ba2eac2e2838908f216c4034402f800a01bc4b487b505fe24f43808cdb08421a8c600830714ce0bd449382df000e17a4005896d07be189c30f83a311ea25bc14d8225066200bc15281c30b8a05d403381911401019e152829b0d460e5414189c506160264352402f927a23d414d89690e021a8c0fe8bcd0215003606c806a800f00143518c010f6a00343218cdb00d6001a00ece1313e5001e00287b50d4630040038085124d001e00e893d000a1a8c60087b5001a18e44b786ff0c86336c005896d01ee299c017830b1bae019c07288d9000e0a741aa8d3b0d49039605480ec80cf07f40d389c4805f25a400e893d000a1a8c60087b5001a18e44b786ff0c86336c533800b12da00bc47a829b10a2182c3ed88d90eca02a40768130805f25a400e893d000a1a8c60087b5001a18e44b786ff14ce04543218cdb001603dc4b6882b10de062c6ce8d43121e271c15c88d903fa1a943f887e9171a27b44ee8d130221003600286a3180200342df800500061ed2006c01d001600143518c010f6a019c06d89cd000a1ed43518c01003a019c06d800d061600bc6eb884f124d036e35d86b919b610b421485c70316119a017c0050f6a019c00e802f12ea03943518c0107ba036c18583450686003400486bb0d72195466d84290d01036e4b4893d000a1ed415488d90d721b5c27d85230fd9001e49e896f0dfe1a8c46c81fd053a1a943f887f313da1c6c2e6810b0322001a006c01d00ce00bc4ba801112ce00143da800d01ea0b7c66d842101b60bd449340db859607a406d40f5800a1aec3da40ed854a0992006c01d127a00144b786ff0d463004005896d0f6a1dbc5c680ed0316003447a40ed8006171a075c2d90d7d036e0f6882b115221bc06d402f800a1ed401780e5901e1ae2017c005127a1ba434687b5105622a4437802f1ac6114435f892708420b7c1898b3910021d1416581ed03d203d406d84f712cd036e20e80fa805f25a449e80050dd21ed441588a910de13ec4f089670a521b14400876d09ce03d402f802e80cf001452587b4803b00143da82ff003a1aea017caff124d007600287b50d46300418180050f6a1a8c60086450c86323446c800b12da18e44b780f714ce25a40fe86fd01d6062c2de88f5053e1a943f887e9141e01142e583ad171a19b4224841105d5002e00286a318021ed434a801d12de01bc4b486fd001624f417f80db027e190c533864511ea181c01787f1171a0394646804501da1094083806700d2061473486bc80cf166c4b789690dfa04fc47a860705fe190c5338645005e1fc45c686a3084a01143f48757049616f4078806700ca259a078c0f10821041e2cd839f078a0694078c4131736137c21f8aba81db299c2dc80eb9cd22a22072c0050d463004005893d0f6a036c09f859b0d22090c11f824500d2039444185b70721039600286a3180201bc005893d0f6a0bfc06d813f14ce0394087823f121e0914121801d12de25a437e86430c8a)) (q (ReplayFast.packedGroup 6 0x2a7446880b502ae10cc06540578c1e0a3443b8a6103162e040f2840b09b9014e00d801d000e00d40068e05007e014429786c30cd20dbc0408ac110062a7c242818903021d9401c8253041e0edc46888d715b2014a028c6c3010219a41b78b9504b900fe00e800d1c0a006c361803515be30d401f88df122a24b418f8a25166d00fe3618c3506a6381400380050d3a1a6437586c5100620044038a9f0e8a1db43df802b18fe06244188ead04de21d453f8871089a07a4035401d80361b0c0068035000e001434e8873115a20bc4bc892912221bac00e835315be32dc61a802d8d8a20043a2876d0131007601a892900360c7c003800d12f21bac46d8e050d86001449f801d00721b1c61a8977100e13f43df8102803b00d4494831f0c1e0a440ab86eb0d8e2a8440481910e36365c1b388f7042e0aec51a401b801a00d40038669000a006c439882f130a25e4494801112ee16d427e88f7003a244401683eb14421aac35488db1c0a137449f828d02ae1c0c186822506ce1de43be87650f7e3ac458883fd020616042cd8137032e009c1958115011900b648885b511ee183c04181cd127e0c2c14781ba803b006c4c285b511ee004403d8977006a24a40068979105e22b443980070cd20a9c11f835b14c617a430786230106019c4be81cd1a9213744a9893f05be336c18580bf08aa1c0c112842100d219d41c087db0fb22c343a28caf01ae0b2a00dc01d0c1e0d6c00e860f001a00d478a83eb1442006c61a81608037166c30780270f2600341f584dd06560c1c355828d14420bcc0d48f15006a001c35e84fb00f60b941d6805102861eb4395801b0ed61e943b6803f06161b5c2918057005a093202bc8611136242457f8912805b02dc13a802d00ae22844918aff1281015e3818b5e80a3237c12e89150ed202dc178403f807e050c3d680510ed61c0c02b407b96f62fea028c7a50f521eb454f876d171a1cac3b5871b0f76006c03f805100af23544f3890a80a308946cb867306ce216446988dd0ade2bfa01fc8ef11e223e429282b0803b003401a80070cd2007401f81cd0b6a08ac0498ad50da605240aa403f806a267c70c8051080a324c01f401d81de001c334801d0456014200ec00d0ffa08fc1538039006a001c334835b0bd2188c0e1807b039a2eac033830b16f60b7c1838d4914ce02b435c84fb0176015c06188f9018a007202bc9971d6a0edc02b40c588aa030c4c583b7004607042e740c38cd207143d48a9f13da1eec67e8e748177209c452886b124a255c4aa852516d2071200ec0bb1282251c00e89428177089405d83b704aa122205dc6311316265c1b08cab168501ee61a8e3480df11fc06e405390ee0b4a017c6ed1671001e002869f0d3a001c4d189b5005e00344cc402f800a1a7400389b50d3e268c34c89b30ada00bc037898d0a4a014c4fe897e80df148c008803304f6166c307846f004e2784278405380a6148c2b680350a5214944db897f0da616d402ec6d70426011402e82a701262eec330859b0c1e030c5fd8b2500f501761098f310d56051c3078c0f018a0d1a029c56d056e0bfc56f898d0a5226dc54487ef00ba2852017c007000a1a744da8699136600d4499869f134600bc47284bd00a617a430786230c4a26ac01c8901131a13f405d806f010626dc71486ad02c6246c0cd831f052a2d244f7817c80df00bc002869f000e268c34c89b30d3a26d4029860f0072263427e80bb1e62188c31289ab0ada00d449986ad09ba051c03780c583862eaa037c885117e210c03740bb8c4a183c4d580351266221445f8843056e0a9c0374053800a001c34e89b50d3226cc01a8933110a22fc4218053135600e44c684fd0d560adc15382bb00df3c1c3b287b280a70014003869913661aac002869f000e268c2cd8699136600bc037804112ba239425e856d0d3a26d401a8933051a0adc15382bb1292246c4808717007625fc02980c317f62c946e782e480a725240ab84bd0ada1a744da8699136600d449989b706de014c365847d10061c540704071856e3662037c007000a1a644d9869d136a00bc47284bd006a24cc354835b1442133c48d89490e2e25fa029c58517ba2522017c005000e1a644d982bd0ada1a7c4d189fd194e313c4bf895d07d617a43078b751355001e002869f0d32001c4d28e0b1c6e02ec4ca802f0c522f2c11d88b100a62a1c4704053894a1a7c34c89a5006a03540da86aa805f001434f8e0b0d32269471b80bb03ea265401a8959097200bc5ef805306ba134c4d482f911c201bc51082b705fe1aec17f8ac90c8219fc091887a80df251474c86ef08d1014e002869f0d322694705802f017626544ac84b91c6e08ec26e88b1057a0fac3b085e916ea2682017c0050d3e02ec4ca89591c161a644d28a63142e268448b8035125e38dc4c48bdf1552207447e89450eba23843b28201100625ec65c835d1351001e002869d0d32001c4dc80530c3a00bc0378bcb0612119426a8279056e34fc038406f800a1a7434c89b90c3a28840378b61000a1a744ce802f0d3226e40298039132226bc4a68beb17be2f2c4748877120a260c0cd80b7111e0832037c0050d3a1a6419e89b8805f001434e89610d3226e402989af0072187419f8b6107d623a402080cd120a17ec1008295130628e46b681531b8e1d9c19689e517a2) (ReplayFast.packedGroup 6 0x4c3b988e9000e19a451c899d1c12077422a82fb021a1ef2011c0131441006e0df87730cd20b9474e83ad147a304a009c009000a1a744b080070bd2183c31289af120a004c474801b00460adc40d86ad133a058c22a8b610336351414a803b09821f443e987430e3227fc3b58c6d039e09c423f8217061630f40704023800a1a740048625120a183c4d785e9129a007c3a88a0f001217a4002869d0c1e26bc3128905129a007c3ac874311d20a6401d84c1118e212c01182a7047e16b479880691a920e0405680dd01be172c050814d0b9a0ed42fb4023800a1a740048905000e35145b0401f800a1a7447482990076001c4e78b3502ea06440cd807d16c1006e00280090d3a258400988e909821894482860f135e001c334898304020edc5b082a7047e3cc46a480ad09121ea44f68e4a8027001434e80090c1e26bc2f4896113fa260c25383b70e7e001434e80391322204c0d6899c8013006c00989fd0011004e1ad801b14421dcc00986aa803b062c660401385760a3400d8009147200d400386691e2a1aa425184cf0026166c39d8047003a007c291802b0c621c0c19388d51216208c43388a1124623c44a0879508aa00ec0cd87cb0fa6008c3b6876b076a29fc0f4841904e21c9c6f4402b800e19a401a82bb0d52133c39d8a39008e128c1468051005624c44a38ed100b232ac024402b800e0014015803f00990146002885d112e206447788f1119e23e40ab84fd004f15f4012cb670f71004e00d80090d52133c005814701a2004a00ec0070cd20dbc002873b008e199401384fd0039004e00d80090d52133c005814709463c5415d828d147200d400386690b8219f42e1864307260e1c66d82e50e76011c35e84fb004e3c7c00f852300261c0c19388d51046219c450892311e2250422a83bd0f1631b2009c0070cd21cec0238005004a004c0158ed11261009648c8913059a242a009c0070cd21cec00280130ece1da44f687bf1125007e01a805d0da5004e00386690e76312c1398455015a128429189c08017004c2cf8e70801300242cf8243030a019c1838a6700061712004c60f0072189431185e9006a001c334800500120a3415b82a7001a076c012836f0c62011c381832711aa242c49188f112821e54005845506361f4418587191afe1064636847f003d011e14289ef1d0d0096002862303b6183c01c86250bd2001c012802b008e217444b881911e223b447d88cf11f223cc27e8455002e1eec3b28b0d04e600de2e58bd7034202cc057820a80570c2c04081af0dae148c026802b061a24ac27e8036809b24ec4a0879508aa13f462887d0808f17a4003803f0016242a01fcbdb00570b3448940258c4a183c4cb893111c6314c4a3898b11fe3b440ab8d9709fa0c52005c007000a1a7c63188f1004a1e52004c01b00aa006c0a3860f0072189431185e9090600d4003800503b600ac2ce85ab0b5e070c7718de300d23aac50a82df19b6027c04484210d7213ec0138f1f01261c1c25085230ac60024101800b0c62007c41b88b310f224b44ab88fb130e011c3d9401f8cd21c0c19388d51216208c43388a1124623c44a0879508aa00ec14a819b0f96008c68c876d076a02cc53f81e90e61002e00281db007200d4003800b107e220445d89971262262c00f8b0d0f65002e0038035000a076c01b8ee9006a001c002800b0fa21f4c3df876b168e312a01bc92d1246234c47782c71249007e41f88bb1232238c4ad898b11fe224c39a80bc801700e401a8007001600dc167400b80163b4c486400b8b9617340038005168e0ec41da87bb0f721ef43cf87150eda2e342408cbb003e0f9401f88ef11e223b446788f910ee002c4f5403f81622d244854027800e19a4361836f0102009a015c01b028e1a4c122802b00d1009e00380050d8e200c40288070eca2c345c687bf050a312c1678b47004e2d2410c402b848a00fc01582591b661af2015c26b00560c1c069403f8b72095c35d402b84d6336c02683a10b89009e003800511f223cc2948b4a803b24ac4a08955066e23e200dc00d003a006c013862309ba298a013c35b0039006e00e835b003a018c00d86c3001a001c334802706de1ff411f82a7000a17a43078625007230d401f84951a9202b43628803100a201c3c78a9f161a2e343df807905d200ac2438e75059e20bc4a980f30b9500fe006801b003a009c031860f0c4a00e43618c350bd2001c334836f0d8a298c401880501c62a7c5868b8d14320ba40c885cd059d009e11f82a705fe28a456b8a2717e6098c3078623030a3bbc26e401d803a0af401382ff144201dc35d4027804e007463e801b0d860034003866906de24fc4a1893b000a14bc361803501022b0440387bf000e2d1c27e8f151281009e00d86c3006a020400680070cd20dbc002802700721b1c61a8803100e1d9454f87bf007e188c3128c4f0e6e0ba46e68c4b168e13f447c867b131500fe006801b0d86001c334836f006a02043638805171a200c5868a9f0eca00e461a801d007e31f41748c93000e19a439d8c4b059e2dd4746403f857a128c3574027803a183c1f5401d80361b0c0068035000e19a400286991c0a007401f836f010201442978ac11006201c4048a9f0f7e1c6c0158c7f030212144188d051d5a09bc1d680530b36183c52d85e3004e0644108823900ae))) (q (q (ReplayFast.packedGroup 6 0x382c01a80190c3231c461d8c7506b6128c70680e880330024002869f000e00547058035125e004c4a289a9005e20043b688b710fa20ec01c898905f207d457f40158012001434f8013128a003c4ac8e0b006a24bc003866900222b6400a801903ea007c00d82df0d7a050435d401f8c3231c461d8c7506b6128c45880e8803725144ca870311fa19a44d08d9f086e238416e8917097a055c3be8a630f7e133c458857c80332b6447e8035125e3cb441289171342085433d4015860e0c5a009c0050d3e0024003866900da26a400480050d3e382c007895900e2268401a800715b2288455485e909aa133c4ca823b0dd6004c0f080ad1e69003e00480050d3e382c01a892f000e19a41ef80150476129c00d802b128a0adc17f802313521bac01f8995131214e45108aa91a0e006447088fd0c6a007c48b823f15ae0594131832f1b560dfc553858d01561b04007818e80470024002869f0056008c4a2402b8012001434f800700361bb44d48703132a06b470580150476129c1ef8669005601cc1ad8a630062012a015c009000a1a7c003801b0dda26a47058703132a00cc29186d30dae00444c48015047614dc29d81ad11c2129c01a892f05e62af447e8ec500760a6448b8b130ed21d0c0f48419190607ac0fd401b800a002400a823b094e0f7c00386690d3e006c4d48011008e265445881f508aa2d742bc86f50f7a0bcc5c688fd15b600ac5878944808f0024002869f003626a40038669008e01b44a240478012001434f801b1352382c01985230da606b4470801504760f7c01a892f000e011c4d083b70be6172c3e88b0d0e521f6c5248851122e23f41ad803114c5011e36b866905e62af447e8adb1d8a2cc448b87db0eca2c4a019c009035a382c00280150476129c1ef8035000e19a434f81b50d5a1aac00c863500da098411880750651006e1ef80091c1600d40038669000a1a7c361801b009a262401980470dca0bcc2918048808f002470580050d3e013401a801b1d32251400380150476129c555892f116e21f441d89951c1a11545608047100620044028807101214142848a9f0e8a2e343df871b195215fc0a78a0d009e0d642b9404f8596022c08087470e921c340f3870e809b001434f80090036005411d84a707be14e415789a1000a1a7c00480070cd20bcc024cadb193e2f8c003401b800a002400a823b094e1a7c7058035125e001c33482b705fe00fc4c48539055e26845208aa911fa006c26b88e1003e057c48b80ad047e059450c8263065e06c46d5818f06fe1634360401b800a1a7c47e8353000e08ec2538aab07be21f44ca84dd01aa006a01fc2ff0d8600cc5918a41132a021c47e401587be002470580070cd2001434f80151352012415b881b05fe29944ca86eb007e05bc4c4830115ba1af40eb89e080930024002869f002a26a42418e0b006a001c4a28e990dda01244ca8af11472298c35689fd0bd2245c14682bb11c223f464f804d0a461b944c4853f0a7a0ab401d86ed116e21f440188090eaa1d9438d89cf039e363c0e8817b032e099a026c0050d3e00247058049132a27f4470848315e21ab415d88fd00760a345318917147217a400380151352251437680351d3224bc45b887d0d962a744018809032e064c3aa87650e36273c588832503a205ec056874d03961cbc20d89888093001c00480050d3e00544d489450dda382c01a83df125e19a422a84b9007e01242828509009a1b2c4028807171a1efc2bf815711c21dcc04a85e9193e2c72026c0091c16001c002869f128a1bb401a8e99116e21f441d85330a6a28343638805171a19ca024c0050d3e00247058035002a26a44a280070dda19a41ef803f1d321b1c4028807171a1efc05882fb11fa0254470404785a21b2a01fc56d00720be40fa80ce802b0024002869f000e00444fe88e10056251400a89a10be600fc48b816b132a07d422a87030e160bea01fc009000a1a7c0038e0b005600544d0894513fa23840088989006a19a41368e93012600fc4ca8bef0a9e2b54369403f800a13f401f40158022262433480150146265201fc291000e17cc00480050d3e382c01a892f116e21f441d870302ae0bec3dd87c30eca2c3438d8b1104e2087405980af033e082c2e5402b8012008e003866900d9007e05b8295166e2d14623401382521e8a004c01318fa004c3118a5d0012004c311801f00460d6c00386691c12001434e899d129a23a44c184ab16c203e4008899103ba031a011cc730025007e0b38013803e0bcc009401b88aa182425387a3100620144038a9f171a1efc2438c430afe04640304013800a1a740048905003e166c4b0801b1306129c009800b000e0d6c35583eb14422d84172828d11d225341d680b7149200ec3d487ad02661cac037401f800a1a74004801b1306004c4b089af06b62d841f588e90082080406689048037004c00480050d3a258400386690ee60104011894d0036007c48282bb0316010c0f2801d03ee3ada00fc007000a1a744d785f300721dcc474801f0eb228e43df899d03ba0bea00dc023000a002434e896100261dcc47484c10082002c00386690b3600fc48286090056004402783f71c2a1aac15382e500360f4426685450cfa072c0c688a30fee13d201fc59b0576062c04d81e503f20072015c0050d3a0024011894d12c2) (ReplayFast.packedGroup 6 0x340018001047e09a413182a5010a24d40fe88e7013e3c540ff894b13361de43be879f0f7e120417d839312be004463389ac802300246008001000a1a64708801114ce029c6c285c30bd204544a5800d1336000c11f8263054a239c0ab81fd000e3adc4818225051a19a478a81ff131e3544444884710a2003c3e787db0fc214ac1708b0d0f7e05e472c40118012001434c8c011c220004001823f04d2098c1528cb11d6e003400386691e2a263c4cd85c50b8e1a342cd859f0b3a18dc755805f126a003c2918525192e2602007c0070012001434c894b001a266c473815703fa19a46008e111e2a07fc4c78d510031000e0048c011c22001434c800d1e2a000448e800f14ce000c00b826904c603ac2e285c70b3636144d6808f014a017c47382c5002224d200bca670d1e17140de86be800700247088c01001e299c0008cdb00061a3c1218245012e1712001c0050d32002470882f5126a0b7c600800f14ce24744a5800d000e19a46a88001002e166c6c289ad000610dc2e389030022006c4734017800a1a640048017130224744a58e1105ea24d41868cdb08420b7c0038c01001a00043348f1503fe003c5338d51133617142e0869307260e8c2f4814712be007c473802312060a3c359877902e61d9453a4023800a002434c800d133612e400384550cd230047088f1503fe252c6a88001037e359c04f84810f4200f45c682230ced007e0ab82910669006e0528d66802f00240028699123a252c70882f5126a336c16f8c01001e299c0038669001a3c546a88001090605dc00b859b1b0a26b405284371ace240a00bc0091802001434c80070cd238440068f15000207fc4cd898f0a4a24d46a88889108e230c2e283a312be00945a3400f801238440008307001e33bc08e8e308023002460080050d3217a4313801112bd005615c8ed88023001434c800d0012001c6008e111e2a07fc4a5899b1112211c461829105f61eec3b28b0d006e2c42007c009000a1a647088011126a003c6008001060e003400386691e2a07fc4c7894b1aa2266c35e8e6902561a4413582b911ce07f40ab801b0126266c29185251afe1b4c4c0821315aa2eec1504011800a1a6400489351802384448e800d1e2a07fc4c7894b1336222442388c3137632e42948b9e801f00240028699123a252c481828f0002384418380a7001a001c3348c011e2a07fc4c78d511336003c4af860908aa02c401187db0fc226043b28b0d0f7e2d245a38017135a148c47380a919de09a449a869104862c446e78bb6801f00240028699120630040008e11060e029c6c2891d001e260400a82c51e6202440088068803700240028699001a266c00cc889108e230c0134015860e134405482690d223924008c3c3073e0e42007c009000a1a6460080011c220c1c0538d851296003400386691aa2266c4448847118612942928b5f11ce02a46778269126a090c034839f0b8617a41de87d71661000600480050d3200344cd8889108e230c7088c01000e19a40ba818b031a240c0078935002a00444c781ff003226044e28525003617242cd801f123a00ac6a8894b16be0c34147802312be18440c18115005227743ab83fd04e612140c980b9000100a6147830d044a1edc3a8877510e231542268453045a1c844e98029032e071a015c59b03160bfc6958a890d7636ac0608a670b72047c0938f0d06f5007e0048e11003e28540028699001208fc600801b0b3600344cd80150022263c00c89810a4a27140ff800f126a062c481818d1c22001c3348d5112960894011895f0c22060c18380e511ce055c2be87b90f861db438d84e710b60b24659402399fa1f74058401f800a1a64004823f003600344cd80150022263c00c89810a4a27140ff800f126a222442388c31c22300400386690c86299c66d80e5077a239c26f87b7003e257c22a8c610af6052c6a8833314f5007e0c580450b7a16e42cd80f104920f245cd401b8012001434c800d13360054008898f0032260429289c51c2230040c58903000e26b400d85f516ea08fc4af8023003e299c2d985b90b7a03945d5804509be337a011c0050d32002400c8981135a00344cd80150022263c2928c010316240c00385f5138a2dcc1dc83bb003608fc0ff800f126a061444488471186384433482ff04b635444a58d49015a07143d287a9153e1db44f687bb09ce32bc2e68c5501fe1c240cc401f80121aec70840198012384400a8011001e30040028699030a062c0038669028e006400d823f175636142d985ad0192096c12f86bf013a048408985630585006e0028699001230040c58903000e26b42fa800d002a00440ff898f1c22003c49a899b1112211c461891d16921f2c3e9876d0ed63a544a582ff0d76299c0f484190836045439381eb15fe14ac4e94019801230040c2814703160afc5d6824500d2373c44185bb02fd005600480050d3226ec00789350d3a00541a9801300ca263a00ac0050d3200244dd800d1336222442388c31c223004003894b005e3c54400898f03fe1db42948afe8027001c00480050d3200344cd86eb126a222442388c30d3a14a4016400f801230040428e10801b0024708800d180100260038009000a1a7c0098945002a26a4376800f12b219a400c8f2d09aa209454580e680330024002869f002a26a4009800f12b2)) (q (ReplayFast.packedGroup 4 0x300434e800b0b82171c347806501d5002e0028699000e00246008e11001a266c000800300160bfc53380a71b0a170c1cf806904860046734800f80123844544800280170bfc4af800b08aa12e4008864314ce029c6c280690b860e1c1c98df3001e0064481400f85fe0054020800e803324740df8609003226b46a287d1161a1c643ed8c6d0ce2239c10b82b517fd006612885de802317042e3859d15de1afa007c2ff05663adc13180430d1e04fc2e04003800200240028699001a266c7088c01000e19a46a8894b1e2a263c0ff800300220b7c182830719b6299c00d88e70032240c151800f0b8e00741d18040801f0024002869918023844001823f000e003400086691e2a07fc008830714ce0bd466d801b133635444a5898f05be239c00c8903054602445cb81ab148e24d42f48627001e257c270852309363c3a00dc23f198e02946c285c50b820e8c1d082ed00d1006611284bd02ae216c3be87bf05f615f44af85230a4a0e8c4c085c50b8e1a341ff8d848023001434c8009000608fc00680070cd230047088f1503fe252c6a88001133622244238eb704d2098c481809f051a0a9411288e703fa055c04289350032365c1b4812d06220b841718c2f03aa16041c987bd00222e344d686770bd22b8a00cc0050d3200240038c011c22) (q (ReplayFast.packedGroup 2 0x5c07540058022090412282430d221a3c007800b0012300400a85b71c22191453380050d32000c17f80070cd22784093812b131e390c00989bb00323c3460c401980d2309477586d28027000c1a98012802300240008e11180200540088a66802b00247088a150005002e0048e11000a000c17f8001001a) (ReplayFast.packedGroup 1 0xb0012384400182ff000230040028643000e17143478066800f00246008e11000a190c02d800b00060bfc000800d0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095567 : (runProg 6 (evenMask 217) (s1095567,get4 s1095567 0) p1095567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h54 h55 h58 h90 h106 h123 h125 h128 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1095567 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3882,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1105 u85 85),Z1834,Z2660⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3967,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1365,(R Z2139 u41 41),(R Z2906 u128 128)⟩,⟨⟨(R Z602 u5 5),Z4044,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1522,Z2333,Z3283⟩,⟨⟨(R u90 Z876 90),Z4129,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1640,Z2461,Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3912,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1176,Z1905,Z2686⟩,⟨⟨Z425,Z3989,Z425,Z425⟩,(R u90 Z1402 90),(R Z2222 u123 123),(R u58 (R Z2972 u26 26) 58)⟩,⟨⟨(R u70 Z668 70),Z4076,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1549,(R Z2381 u106 106),Z3352⟩,⟨⟨Z916,Z4147,Z916,Z916⟩,Z1725,(R u121 Z2528 121),Z3712⟩⟩,⟨⟨⟨Z164,Z3928,Z164,Z164⟩,(R u121 (R u90 Z1249 90) 121),(R u71 Z2002 71),Z2794⟩,⟨⟨Z506,Z4008,Z506,Z506⟩,Z1420,Z2238,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z726 71),Z4093,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1576,Z2399,Z3436⟩,⟨Z959,Z1773,(R Z2589 u122 122),Z3763⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3949,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u90 Z1312 90),Z2049,(R Z2855 u117 117)⟩,⟨⟨Z553,Z4025,Z553,Z553⟩,Z1483,(R Z2275 u106 106),Z3267⟩,⟨⟨Z786,Z4111,Z786,Z786⟩,Z1609,Z2425,Z3572⟩,⟨Z1001,Z1800,(R Z2642 u123 123),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1142 71),Z1839,Z2666⟩,⟨⟨Z368,Z3973,Z368,Z368⟩,(R Z1373 u123 123),(R (R Z2194 u41 41) u59 59),(R Z2910 u128 128)⟩,⟨⟨Z616,Z4063,Z616,Z616⟩,Z1531,Z2342,Z3319⟩,⟨⟨Z884,Z4133,Z884,Z884⟩,(R u65 Z1675 65),Z2468,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3916,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1187,(R u70 Z1946 70),Z2690⟩,⟨⟨(R u90 Z459 90),(R Z3993 u106 106),(R u90 Z459 90),(R u90 Z459 90)⟩,Z1406,Z2226,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u70 Z676 70),Z4080,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1562,Z2385,Z3375⟩,⟨⟨Z931,Z4152,Z931,Z931⟩,(R Z1744 u106 106),(R (R Z2564 u49 49) u54 54),Z3721⟩⟩,⟨⟨⟨Z190,Z3934,Z190,Z190⟩,(R u121 Z1257 121),Z2011,(R Z2801 u117 117)⟩,⟨⟨Z516,Z4012,Z516,Z516⟩,Z1431,Z2242,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u71 Z732 71),Z4098,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1582,Z2411,Z3446⟩,⟨Z973,Z1778,Z2594,Z3784⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3954,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R u90 Z1320 90) u122 122),Z2060,Z2859⟩,⟨⟨Z570,Z4030,Z570,Z570⟩,(R u90 Z1508 90),Z2303,Z3271⟩,⟨⟨(R u21 (R u1 Z804 1) 21),(R Z4115 u106 106),(R u21 (R u1 Z804 1) 21),(R u21 (R u1 Z804 1) 21)⟩,Z1613,Z2433,Z3578⟩,⟨(R u53 (R u21 Z1013 21) 53),Z1820,Z2647,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1155 71),Z1848,Z2676⟩,⟨⟨(R u65 Z403 65),Z3977,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1381,Z2203,(R u121 Z2944 121)⟩,⟨⟨(R Z628 u69 69),Z4067,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1537,Z2358,Z3328⟩,⟨⟨Z898,Z4138,Z898,Z898⟩,(R Z1687 u101 101),Z2483,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3920,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1204,(R u70 Z1951 70),Z2694⟩,⟨⟨Z478,Z3998,Z478,Z478⟩,Z1411,Z2230,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u7 Z691 7),Z4084,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1566,Z2389,Z3384⟩,⟨⟨Z939,Z4157,Z939,Z939⟩,Z1749,Z2573,Z3735⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3938,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u90 Z1296 90),Z2023,Z2838⟩,⟨⟨Z525,Z4017,Z525,Z525⟩,Z1466,Z2258,Z3257⟩,⟨⟨Z751,(R Z4102 u106 106),Z751,Z751⟩,Z1586,Z2415,Z3508⟩,⟨Z977,Z1786,(R (R Z2619 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3958 u106 106),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1344 u25 25) u59 59),(R u121 Z2104 121),(R (R Z2882 u54 54) u55 55)⟩,⟨⟨Z578,Z4035,Z578,Z578⟩,(R u90 Z1512 90),(R (R Z2323 u101 101) u125 125),Z3275⟩,⟨⟨(R u65 Z834 65),(R Z4120 u106 106),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1619,Z2449,Z3603⟩,⟨(R u6 Z1069 6),Z1825,Z2652,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3905,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1168,(R u53 (R u37 Z1860 37) 53),Z2681⟩,⟨⟨(R u65 Z411 65),Z3982,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1392,(R Z2217 u123 123),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u6 Z648 6),Z4071,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1541,Z2369,Z3337⟩,⟨⟨Z905,Z4143,Z905,Z905⟩,Z1704,(R Z2487 u128 128),Z3696⟩⟩,⟨⟨⟨Z141,Z3924,Z141,Z141⟩,Z1213,(R u7 Z1976 7),Z2790⟩,⟨⟨Z490,Z4002,Z490,Z490⟩,(R u90 Z1415 90),Z2234,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z714 71),Z4089,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1571,Z2394,Z3430⟩,⟨⟨Z948,Z4165,Z948,Z948⟩,Z1760,Z2580,Z3759⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3943,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u90 Z1301 90),Z2039,Z2849⟩,⟨⟨Z549,(R Z4021 u106 106),Z549,Z549⟩,(R (R Z1478 u85 85) u125 125),Z2269,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z760,Z4106,Z760,Z760⟩,Z1599,Z2420,Z3514⟩,⟨Z990,Z1796,Z2627,Z3827⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3963,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1349,(R Z2112 u106 106),Z2886⟩,⟨⟨Z587,Z4039,Z587,Z587⟩,Z1517,(R (R Z2328 u101 101) u125 125),Z3279⟩,⟨⟨Z858,Z4124,Z858,Z858⟩,(R Z1636 u128 128),Z2456,Z3616⟩,⟨(R u70 Z1099 70),Z1829,Z2656,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1110,Z1835,Z2663⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3968,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1370 u123 123),Z2170,(R Z2907 u128 128)⟩,⟨⟨Z607,Z4045,Z607,Z607⟩,Z1523,Z2335,Z3284⟩,⟨⟨Z878,Z4130,Z878,Z878⟩,(R u1 Z1644 1),Z2462,Z3637⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3913,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1178,(R u6 Z1918 6),Z2687⟩,⟨⟨Z434,Z3990,Z434,Z434⟩,(R u90 Z1403 90),Z2223,Z3052⟩,⟨⟨(R u70 Z670 70),Z4077,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1550,Z2382,Z3353⟩,⟨⟨Z926,Z4149,Z926,Z926⟩,Z1731,(R u121 Z2529 121),Z3716⟩⟩,⟨⟨⟨Z187,Z3931,Z187,Z187⟩,(R u121 (R u90 Z1251 90) 121),(R u71 Z2003 71),Z2796⟩,⟨⟨Z510,Z4009,Z510,Z510⟩,Z1421,Z2239,Z3211⟩,⟨⟨(R u71 Z727 71),Z4094,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1578,Z2401,Z3437⟩,⟨Z968,Z1774,(R Z2591 u122 122),Z3764⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3950,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R u90 Z1317 90) u122 122),Z2051,(R Z2856 u117 117)⟩,⟨⟨Z557,Z4026,Z557,Z557⟩,Z1484,Z2276,Z3268⟩,⟨⟨Z787,Z4112,Z787,Z787⟩,Z1610,Z2427,Z3574⟩,⟨Z1002,Z1801,(R Z2644 u123 123),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1144 71),Z1840,Z2667⟩,⟨⟨(R u1 Z379 1),Z3974,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1374 u123 123),(R Z2195 u59 59),(R Z2911 u128 128)⟩,⟨⟨Z622,Z4064,Z622,Z622⟩,Z1534,Z2343,Z3320⟩,⟨⟨(R u90 Z886 90),Z4134,(R u90 Z886 90),(R u90 Z886 90)⟩,(R u65 Z1676 65),Z2472,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3917 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1191,(R u70 Z1947 70),Z2691⟩,⟨⟨(R Z469 u106 106),(R Z3994 u106 106),(R Z469 u106 106),(R Z469 u106 106)⟩,Z1408,Z2227,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u70 Z677 70),Z4081,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1563,Z2386,Z3376⟩,⟨⟨Z933,Z4154,Z933,Z933⟩,(R Z1745 u106 106),Z2568,Z3722⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3935,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1258 121),Z2016,(R Z2802 u117 117)⟩,⟨⟨Z519,Z4013,Z519,Z519⟩,(R (R Z1451 u25 25) u61 61),Z2243,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨Z739,Z4099,Z739,Z739⟩,Z1583,Z2412,Z3472⟩,⟨Z974,Z1780,(R (R (R Z2615 u49 49) u55 55) u59 59),Z3786⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3955,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R u90 Z1321 90) u122 122),Z2061,Z2878⟩,⟨⟨Z574,Z4031,Z574,Z574⟩,Z1509,Z2306,Z3272⟩,⟨⟨(R u65 Z821 65),(R Z4116 u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1614,Z2434,Z3579⟩,⟨(R u53 (R u21 Z1019 21) 53),Z1821,Z2648,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3902,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1156 71),Z1849,Z2677⟩,⟨⟨(R u65 Z405 65),Z3978,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1382,Z2205,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z630 u69 69),Z4068,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1538,Z2359,Z3331⟩,⟨⟨Z900,Z4139,Z900,Z900⟩,Z1693,(R Z2484 u128 128),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3921,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1207,(R u7 Z1965 7),Z2695⟩,⟨⟨Z480,Z3999,Z480,Z480⟩,(R u90 Z1412 90),Z2231,Z3158⟩,⟨⟨(R u7 Z697 7),Z4086,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1567,Z2390,Z3385⟩,⟨⟨Z942,Z4162,Z942,Z942⟩,Z1751,Z2574,Z3737⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3940,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u90 Z1297 90),Z2025,Z2839⟩,⟨⟨Z526,Z4018,Z526,Z526⟩,(R Z1475 u85 85),Z2259,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z752,Z4103,Z752,Z752⟩,Z1587,Z2416,Z3509⟩,⟨Z981,Z1789,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3959,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1345 u25 25) u59 59),(R u121 Z2106 121),(R (R Z2883 u54 54) u55 55)⟩,⟨⟨Z579,Z4036,Z579,Z579⟩,(R u90 Z1513 90),(R Z2325 u125 125),Z3276⟩,⟨⟨(R Z840 u85 85),(R Z4121 u106 106),(R Z840 u85 85),(R Z840 u85 85)⟩,Z1624,Z2450,Z3613⟩,⟨(R u6 Z1074 6),Z1826,Z2653,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3906,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1170,(R u53 (R u37 Z1866 37) 53),Z2682⟩,⟨⟨(R u65 Z412 65),Z3985,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1393,(R Z2219 u123 123),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u70 Z661 70),Z4073,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1545,Z2371,Z3339⟩,⟨⟨Z907,Z4144,Z907,Z907⟩,Z1707,(R u121 Z2516 121),Z3707⟩⟩,⟨⟨⟨Z161,Z3925,Z161,Z161⟩,Z1214,(R u71 Z1991 71),Z2791⟩,⟨⟨Z493,Z4003,Z493,Z493⟩,(R u90 Z1416 90),Z2235,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z720 71),Z4090,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1572,Z2395,Z3432⟩,⟨⟨Z949,Z4166,Z949,Z949⟩,Z1763,Z2583,Z3760⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3944,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u90 Z1306 90),Z2042,Z2850⟩,⟨⟨Z550,Z4022,Z550,Z550⟩,(R (R Z1479 u85 85) u125 125),(R Z2270 u106 106),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z777,Z4107,Z777,Z777⟩,Z1604,Z2421,Z3515⟩,⟨Z998,Z1797,Z2630,Z3828⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3964,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1353,Z2135,Z2888⟩,⟨⟨Z590,Z4040,Z590,Z590⟩,(R u90 Z1518 90),Z2329,Z3280⟩,⟨⟨(R Z870 u26 26),Z4125,(R Z870 u26 26),(R Z870 u26 26)⟩,(R Z1637 u128 128),Z2457,Z3617⟩,⟨(R u70 Z1100 70),Z1830,Z2657,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1118 7),Z1836,Z2664⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3971,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1371 u123 123),(R (R Z2191 u41 41) u59 59),Z2908⟩,⟨⟨Z610,Z4046,Z610,Z610⟩,(R u90 Z1525 90),Z2340,Z3317⟩,⟨⟨(R u90 Z880 90),Z4131,(R u90 Z880 90),(R u90 Z880 90)⟩,(R u37 (R u1 Z1653 1) 37),Z2463,Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3914,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1181,(R u6 Z1920 6),Z2688⟩,⟨⟨(R u90 Z450 90),Z3991,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u90 Z1404 90),Z2224,(R Z3077 u59 59)⟩,⟨⟨(R u70 Z673 70),Z4078,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1553,Z2383,Z3372⟩,⟨⟨Z928,Z4150,Z928,Z928⟩,(R Z1741 u106 106),(R Z2537 u117 117),Z3718⟩⟩,⟨⟨⟨Z188,Z3932,Z188,Z188⟩,(R u121 (R u90 Z1252 90) 121),(R u71 Z2004 71),Z2797⟩,⟨⟨Z512,Z4010,Z512,Z512⟩,Z1426,Z2240,(R (R (R Z3232 u55 55) u59 59) u61 61)⟩,⟨⟨(R u71 Z729 71),Z4095,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1579,Z2409,Z3439⟩,⟨Z970,Z1775,(R Z2592 u122 122),Z3775⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3952,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R u90 Z1318 90) u122 122),Z2054,Z2857⟩,⟨⟨Z566,Z4028,Z566,Z566⟩,Z1485,(R u37 Z2278 37),Z3269⟩,⟨⟨Z789,(R Z4113 u106 106),Z789,Z789⟩,Z1611,Z2430,Z3575⟩,⟨Z1003,Z1803,(R Z2645 u123 123),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3898,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1146 71),Z1846,Z2674⟩,⟨⟨(R u65 Z396 65),Z3975,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1375,Z2200,(R u121 Z2942 121)⟩,⟨⟨Z625,Z4065,Z625,Z625⟩,Z1535,Z2345,Z3321⟩,⟨⟨(R u90 Z889 90),Z4136,(R u90 Z889 90),(R u90 Z889 90)⟩,(R u65 Z1681 65),Z2474,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3918 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1196,(R u70 Z1949 70),Z2692⟩,⟨⟨Z474,Z3995,Z474,Z474⟩,Z1409,Z2228,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u70 Z679 70),Z4082,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1564,Z2387,Z3378⟩,⟨⟨Z935,Z4155,Z935,Z935⟩,Z1746,Z2570,Z3724⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3936,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1260 121),Z2019,(R Z2803 u117 117)⟩,⟨⟨Z521,Z4014,Z521,Z521⟩,Z1457,Z2255,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨Z745,Z4100,Z745,Z745⟩,Z1584,Z2413,Z3488⟩,⟨Z975,Z1783,(R (R (R Z2616 u49 49) u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3956,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1322,Z2063,(R (R Z2880 u54 54) u55 55)⟩,⟨⟨Z575,Z4033,Z575,Z575⟩,Z1510,Z2309,Z3273⟩,⟨⟨(R u65 Z828 65),(R Z4117 u106 106),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1616,Z2435,Z3591⟩,⟨(R u53 (R u21 Z1022 21) 53),Z1823,Z2650,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3903,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1158 u85 85),Z1850,Z2678⟩,⟨⟨(R u65 Z408 65),Z3980,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1383,Z2209,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z633,Z4069,Z633,Z633⟩,Z1539,Z2363,Z3333⟩,⟨⟨Z902,Z4140,Z902,Z902⟩,Z1695,(R Z2485 u128 128),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3922,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1210,(R u7 Z1967 7),Z2696⟩,⟨⟨Z481,Z4000,Z481,Z481⟩,(R u90 Z1413 90),Z2232,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨(R u7 Z703 7),Z4087,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1569,Z2392,Z3386⟩,⟨⟨Z945,Z4163,Z945,Z945⟩,Z1752,Z2577,Z3756⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3941,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u90 Z1298 90),Z2028,Z2840⟩,⟨⟨Z527,Z4019,Z527,Z527⟩,(R (R Z1476 u85 85) u125 125),Z2266,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z755,Z4104,Z755,Z755⟩,Z1589,Z2418,Z3510⟩,⟨Z984,Z1794,Z2623,Z3823⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3960,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1346 u25 25) u59 59),(R u121 Z2107 121),(R Z2884 u55 55)⟩,⟨⟨Z580,(R Z4037 u106 106),Z580,Z580⟩,(R u90 Z1514 90),(R (R Z2326 u101 101) u125 125),Z3277⟩,⟨⟨Z845,(R Z4122 u106 106),Z845,Z845⟩,Z1630,Z2453,Z3614⟩,⟨(R u70 Z1095 70),Z1827,Z2654,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3909,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1172,(R u53 (R u37 Z1869 37) 53),Z2684⟩,⟨⟨Z417,Z3986,Z417,Z417⟩,Z1394,(R Z2220 u123 123),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u70 Z664 70),Z4074,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1546,(R Z2377 u106 106),Z3341⟩,⟨⟨Z911,Z4145,Z911,Z911⟩,Z1718,(R u121 Z2522 121),Z3708⟩⟩,⟨⟨⟨Z162,Z3926,Z162,Z162⟩,Z1215,(R u71 Z1993 71),Z2792⟩,⟨⟨Z500,Z4004,Z500,Z500⟩,(R u90 Z1417 90),Z2236,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z721 71),(R Z4091 u106 106),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1573,Z2396,Z3433⟩,⟨⟨Z950,Z4167,Z950,Z950⟩,Z1769,Z2586,Z3761⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3945,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u90 Z1307 90),Z2045,(R Z2853 u117 117)⟩,⟨⟨Z551,Z4023,Z551,Z551⟩,(R (R Z1480 u85 85) u125 125),(R Z2271 u106 106),Z3265⟩,⟨⟨Z781,Z4109,Z781,Z781⟩,Z1607,Z2422,Z3545⟩,⟨Z999,Z1798,Z2639,Z3829⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3965,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1354,(R u58 Z2136 58),Z2897⟩,⟨⟨Z596,Z4041,Z596,Z596⟩,(R u90 Z1519 90),Z2330,Z3281⟩,⟨⟨(R u90 Z873 90),Z4126,(R u90 Z873 90),(R u90 Z873 90)⟩,(R Z1638 u128 128),Z2458,Z3618⟩,⟨(R u70 Z1102 70),Z1831,Z2658,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u7 Z1122 7) 21),Z1837,Z2665⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3972,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1372 u123 123),(R (R Z2193 u41 41) u59 59),(R Z2909 u128 128)⟩,⟨⟨Z613,Z4047,Z613,Z613⟩,(R u90 Z1526 90),Z2341,Z3318⟩,⟨⟨(R u90 Z882 90),Z4132,(R u90 Z882 90),(R u90 Z882 90)⟩,(R u65 Z1670 65),Z2465,Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3915,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1184,(R u70 Z1944 70),Z2689⟩,⟨⟨(R u90 Z453 90),Z3992,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u90 Z1405 90),Z2225,Z3098⟩,⟨⟨(R u70 Z674 70),(R Z4079 u106 106),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1561,Z2384,Z3373⟩,⟨⟨Z929,Z4151,Z929,Z929⟩,(R Z1743 u106 106),Z2541,Z3719⟩⟩,⟨⟨⟨Z189,Z3933,Z189,Z189⟩,(R u121 Z1255 121),(R Z2005 u101 101),(R Z2800 u117 117)⟩,⟨⟨Z513,Z4011,Z513,Z513⟩,Z1428,Z2241,(R (R (R Z3233 u55 55) u59 59) u61 61)⟩,⟨⟨(R u71 Z730 71),Z4096,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1581,Z2410,Z3445⟩,⟨Z972,Z1777,(R Z2593 u122 122),Z3776⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3953,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R u90 Z1319 90) u122 122),Z2059,(R Z2858 u117 117)⟩,⟨⟨Z568,Z4029,Z568,Z568⟩,(R Z1507 u26 26),(R (R Z2299 u41 41) u61 61),Z3270⟩,⟨⟨Z791,(R Z4114 u106 106),Z791,Z791⟩,Z1612,Z2432,Z3577⟩,⟨(R u21 Z1009 21),Z1809,(R Z2646 u123 123),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1153 71),Z1847,Z2675⟩,⟨⟨(R u65 Z399 65),Z3976,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1380,Z2201,(R u121 Z2943 121)⟩,⟨⟨(R Z627 u69 69),(R Z4066 u106 106),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1536,Z2357,Z3327⟩,⟨⟨Z894,Z4137,Z894,Z894⟩,(R u65 Z1682 65),(R Z2482 u128 128),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3919,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1200,(R u70 Z1950 70),Z2693⟩,⟨⟨Z477,Z3996,Z477,Z477⟩,Z1410,Z2229,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z686,Z4083,Z686,Z686⟩,Z1565,Z2388,Z3382⟩,⟨⟨Z937,Z4156,Z937,Z937⟩,Z1748,Z2571,Z3733⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3937,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1261 121),Z2022,Z2837⟩,⟨⟨Z522,Z4015,Z522,Z522⟩,Z1460,Z2257,(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨⟨Z749,Z4101,Z749,Z749⟩,Z1585,Z2414,Z3489⟩,⟨Z976,Z1784,(R (R Z2618 u49 49) u59 59),Z3789⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3957 u106 106),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1330,(R u121 Z2102 121),(R (R Z2881 u54 54) u55 55)⟩,⟨⟨Z577,Z4034,Z577,Z577⟩,Z1511,Z2315,Z3274⟩,⟨⟨(R u65 Z832 65),(R Z4119 u106 106),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1618,Z2444,Z3594⟩,⟨(R u21 (R u6 Z1060 6) 21),Z1824,Z2651,Z3861⟩⟩⟩,⟨⟨⟨⟨Z35,Z3904,Z35,Z35⟩,Z1163,Z1851,Z2679⟩,⟨⟨(R u65 Z409 65),Z3981,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1384,Z2214,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u6 Z647 6),Z4070,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1540,Z2365,Z3335⟩,⟨⟨Z903,Z4141,Z903,Z903⟩,Z1696,(R Z2486 u128 128),Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3923,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1212,(R u37 (R u7 Z1971 7) 37),Z2698⟩,⟨⟨Z484,Z4001,Z484,Z484⟩,(R u90 Z1414 90),Z2233,Z3204⟩,⟨⟨(R u7 Z704 7),Z4088,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1570,Z2393,Z3390⟩,⟨⟨Z947,Z4164,Z947,Z947⟩,Z1754,Z2579,Z3758⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3942,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u90 Z1300 90),Z2035,Z2841⟩,⟨⟨Z537,Z4020,Z537,Z537⟩,(R Z1477 u125 125),Z2268,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z758,Z4105,Z758,Z758⟩,Z1595,Z2419,Z3512⟩,⟨Z986,Z1795,Z2626,Z3826⟩⟩,⟨⟨⟨Z315,Z3962,Z315,Z315⟩,(R Z1347 u59 59),(R u121 Z2109 121),(R Z2885 u54 54)⟩,⟨⟨Z584,Z4038,Z584,Z584⟩,Z1516,(R (R Z2327 u101 101) u125 125),Z3278⟩,⟨⟨Z849,Z4123,Z849,Z849⟩,(R Z1635 u128 128),Z2455,Z3615⟩,⟨(R u70 Z1097 70),Z1828,Z2655,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3910,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1174,(R u37 (R Z1874 u5 5) 37),Z2685⟩,⟨⟨Z421,Z3988,Z421,Z421⟩,Z1395,(R Z2221 u123 123),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u70 Z667 70),Z4075,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1547,(R Z2380 u106 106),Z3351⟩,⟨⟨Z913,Z4146,Z913,Z913⟩,Z1722,(R u121 Z2523 121),Z3710⟩⟩,⟨⟨⟨Z163,Z3927,Z163,Z163⟩,(R u121 (R u90 Z1246 90) 121),(R u71 Z1994 71),Z2793⟩,⟨⟨Z503,Z4007,Z503,Z503⟩,Z1419,Z2237,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4092,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1575,Z2398,Z3434⟩,⟨Z951,Z1772,(R Z2588 u122 122),Z3762⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3946,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u90 Z1309 90),Z2048,(R Z2854 u117 117)⟩,⟨⟨Z552,Z4024,Z552,Z552⟩,Z1481,(R Z2272 u106 106),Z3266⟩,⟨⟨Z784,Z4110,Z784,Z784⟩,Z1608,Z2424,Z3546⟩,⟨Z1000,Z1799,(R Z2641 u123 123),Z3830⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3966,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1356,(R u58 Z2137 58),Z2898⟩,⟨⟨Z599,Z4042,Z599,Z599⟩,(R u90 Z1520 90),Z2332,Z3282⟩,⟨⟨Z875,Z4128,Z875,Z875⟩,(R Z1639 u128 128),Z2460,Z3619⟩,⟨(R u70 Z1103 70),Z1833,Z2659,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095567 ok1095567)
