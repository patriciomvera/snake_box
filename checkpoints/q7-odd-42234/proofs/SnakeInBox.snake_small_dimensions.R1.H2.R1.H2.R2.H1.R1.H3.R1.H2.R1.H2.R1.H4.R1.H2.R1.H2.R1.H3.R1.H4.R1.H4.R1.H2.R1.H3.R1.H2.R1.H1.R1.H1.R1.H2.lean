import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1759724 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136355146301546) (lf 286725) (lf 286725)) (lf 139101174472891) (lf 129757741613220) (lf 3342685)) (node (lf 117108525703317) (lf 125908377182403) (lf 132507057873069) (lf 16107044869)) (node (lf 774711505958748292) (lf 16040714439) (lf 2039929) (lf 131951596797976)) (node (lf 62126769446953) (lf 8265118743802991411352) (lf 141303956250849) (lf 123158187999296))) (node (node (lf 1220741) (lf 106115691405495) (lf 1908841) (lf 3457393)) (node (lf 6789122479188201341064) (lf 8486466154191170060422) (lf 62129856929895) (lf 14227767303)) (node (lf 127005338427555) (lf 1745091) (lf 140754468700348) (lf 131952670539816)) (node (lf 101167352037526) (lf 139103322218701) (lf 3178761) (lf 136352864600136))) (node (node (lf 9887797121271134814212) (lf 7084410014100092207262) (lf 128108608659657) (lf 3506559)) (node (lf 14832378013) (lf 8560226109437932765320) (lf 140203773485231) (lf 426001)) (node (lf 58827831894059) (lf 999917878962077846) (lf 70927023841401) (lf 16643981364)) (node (lf 66524279119913) (lf 140202833862871) (lf 3227943) (lf 126458199326806))) (node (node (lf 1695903) (lf 106115557171377) (lf 136904835670185) (lf 12885991488)) (node (lf 1318945) (lf 14832771277) (lf 9445818464107210014928) (lf 16644186232)) (node (lf 12684992677) (lf 66526963769417) (lf 70926621089857) (lf 105565599039546)) (node (lf 105016045559963) (lf 106390194929471083827036192) (lf 3440961) (lf 128657893703776)))) (node (node (node (node (lf 1597573) (lf 138554572243056) (lf 1597573) (lf 1597573)) (lf 139101174472861) (lf 1612349146718330950) (lf 3473761)) (node (lf 47830836387863) (lf 8412670170696942895236) (lf 139104127639725) (lf 16912449541)) (node (lf 56628003282983) (lf 53331750412361) (lf 141303956054201) (lf 11274715176)) (node (lf 8855301943827497320592) (lf 121510733373595) (lf 9482770506747171700960) (lf 131954281152576))) (node (node (lf 319495) (lf 106115691372719) (lf 62129454243913) (lf 3424633)) (node (lf 7969822190145161560200) (lf 99135754527527676485877828) (lf 69826438324327) (lf 1785991)) (node (lf 8486322024707362447494) (lf 1761427) (lf 1720445434923434078) (lf 12214255668)) (node (lf 35737953558581) (lf 8265136760400524181660) (lf 3293453) (lf 14631469140))) (node (node (lf 1417373) (lf 9371810785588483047582) (lf 136904835915977) (lf 139269)) (node (lf 4228128799) (lf 120410416455883) (lf 9372026984762366017710) (lf 13422362641)) (node (lf 102816082649251) (lf 66526426882133) (lf 70927023808625) (lf 105565330604086)) (node (lf 136902151184567) (lf 140202699612375) (lf 3457321) (lf 138552827412566))) (node (node (lf 139273) (lf 9445602263833815416992) (lf 131407411765419) (lf 14228168788)) (node (lf 53330676293657) (lf 15906611405) (lf 9445818464106941382832) (lf 92369177608216)) (node (lf 16040468655) (lf 136904298930391) (lf 141304359002337) (lf 14631256122)) (node (lf 104466222637210) (lf 8302034753247350751392) (lf 3547567) (lf 139653010145376)))) (node (node (node (node (lf 1335443) (lf 139654889193596) (lf 1335443) (lf 1335443)) (lf 35738356244535) (lf 131407277777095) (lf 3359079)) (node (lf 7895918115861830975622) (lf 56630687899719) (lf 139104396091597) (lf 1187847)) (node (lf 88859811120685952352403462) (lf 62128917192781) (lf 140754200232120) (lf 109962437656616)) (node (lf 1396149973103861798) (lf 68725987057749) (lf 3195139) (lf 116561655005256))) (node (node (lf 1368199) (lf 140200686117023) (lf 62129454227529) (lf 3187075)) (node (lf 837756402579759250) (lf 119310502125765) (lf 140203907735783) (lf 15704580202)) (node (lf 89464347826474012186542088) (lf 12544200349672429617172) (lf 1720444884026638398) (lf 14227767348)) (node (lf 35737953558569) (lf 69825498701911) (lf 3244303) (lf 128657088397396))) (node (node (lf 9961593105864873607174) (lf 35738356162593) (lf 132506789388489) (lf 11274616837)) (node (lf 14966595743) (lf 981897982156300482) (lf 1974385) (lf 14362484822)) (node (lf 1053944579064430763) (lf 53332287348761) (lf 70927023611969) (lf 14631223350)) (node (lf 136902151184537) (lf 140202699579551) (lf 3359031) (lf 15436824678))) (node (node (lf 1319057) (lf 13624729795) (lf 130857655943338) (lf 1785989)) (node (lf 8265006124671624741008) (lf 14027448523) (lf 991317) (lf 105563317338136)) (node (lf 12819226791) (lf 136904298930389) (lf 141304358969537) (lf 131953878499386)) (node (lf 1548349) (lf 9445746396616225063072) (lf 3457353) (lf 138553766936676)))) (node (node (node (lf 172037) (lf 69823350956079) (lf 130857454854310) (lf 3539303)) (node (lf 84628054252200188107210772) (lf 127007486189767) (lf 8855504637150434525356) (lf 1105972)) (node (lf 100617059377319) (lf 8855378520966094717072) (lf 141304224522429) (lf 123156577386536)) (node (lf 105015777091751) (lf 139103053766869) (lf 3482023) (lf 125357748158536))) (node (node (lf 79791760533807327459983364) (lf 140200551866543) (lf 66528037642281) (lf 3383707)) (node (lf 12684861595) (lf 128107132035269) (lf 140203773485287) (lf 17046683655)) (node (lf 101716705222821) (lf 1540282755513507910) (lf 140754603065534) (lf 15301640244)) (node (lf 35737953542185) (lf 123710025195735) (lf 3473689) (lf 139652204838996))) (node (node (lf 1302663) (lf 96718788228420168508112928) (lf 128108474212521) (lf 12214255621)) (node (lf 12819095703) (lf 13758980293) (lf 111225898279995991998988336) (lf 15302008932)) (node (lf 15906218155) (lf 53332287332425) (lf 70926889525345) (lf 128655075131446)) (node (lf 1531963) (lf 1843297) (lf 3522871) (lf 16913219708))) (node (node (lf 10403111059) (lf 55531042054213) (lf 62129722712141) (lf 15301910628)) (node (lf 11476983971) (lf 13893198023) (lf 1024053) (lf 14630977560)) (node (lf 62125695688745) (lf 136904298930377) (lf 141304224751809) (lf 109964048269376)) (node (lf 68723570860085) (lf 128108474179749) (lf 3424599) (lf 136354877866086))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138554169589866) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 139100906021037) (lf 1062977070777794724) (lf 3318163)) (node (lf 954848892909928580) (lf 125907840344261) (lf 139104127639781) (lf 16107217008)) (node (lf 1026915284316102788) (lf 16040845519) (lf 13872528070709319761976) (lf 136349643374616)) (node (lf 132504104607917) (lf 122610379350171) (lf 141303956250817) (lf 125357211287616))) (node (node (lf 1351813) (lf 106115691405487) (lf 62129454243941) (lf 3482023)) (node (lf 7969714099905612644488) (lf 8486466157489704943750) (lf 69826572574827) (lf 14228185172)) (node (lf 127005875298467) (lf 1745043) (lf 139104060407996) (lf 136350717116456)) (node (lf 855785096552431766) (lf 139103322218653) (lf 3227913) (lf 138551887888456))) (node (node (lf 1286289) (lf 9371810785588751548590) (lf 128108608659625) (lf 3539327)) (node (lf 12684861589) (lf 8560262138234951729288) (lf 140203773452495) (lf 1187892)) (node (lf 102815948431523) (lf 1777753) (lf 70927023841393) (lf 16912449588)) (node (lf 66524279119897) (lf 140202833862863) (lf 3375401) (lf 128657222615126))) (node (node (lf 1695919) (lf 106115557171361) (lf 9150666052579047833768) (lf 13422362629)) (node (lf 53330676293663) (lf 15906513101) (lf 9445818464107210014896) (lf 16912621692)) (node (lf 15906218149) (lf 53332287234073) (lf 70926084087873) (lf 109963645616186)) (node (lf 103916399583387) (lf 106390194929469984315408416) (lf 3473729) (lf 131956428636256)))) (node (node (node (node (lf 1204359) (lf 139654083887216) (lf 1204359) (lf 1204359)) (lf 864795044787617948) (lf 1612349146718330918) (lf 3490145)) (node (lf 47832447000599) (lf 8412670172895966150788) (lf 139104396091621) (lf 16912523388)) (node (lf 56628540153895) (lf 62128917192783) (lf 136904835801273) (lf 100066832859176)) (node (lf 3557072917) (lf 14967070875) (lf 9482770506746634698944) (lf 136352327729216))) (node (node (lf 581639) (lf 106115691372703) (lf 62129454243881) (lf 3449251)) (node (lf 120409073885339) (lf 99135754527523827993837576) (lf 69826438291535) (lf 15033491552)) (node (lf 1384489) (lf 1794243) (lf 1720445434923434046) (lf 12482723892)) (node (lf 31339772813353) (lf 9298167940976408625308) (lf 3326221) (lf 123159530176596))) (node (node (lf 1679517) (lf 9371806279240076607646) (lf 136904835915945) (lf 1187845)) (node (lf 2080595991) (lf 129207314784459) (lf 8855513644349823500462) (lf 13422960712)) (node (lf 129205167055019) (lf 48934106603545) (lf 70927023808609) (lf 109963377180726)) (node (lf 136901614297257) (lf 140202699612367) (lf 3506473) (lf 139652339056726))) (node (node (lf 270353) (lf 13356277955) (lf 130857723322570) (lf 14362001413)) (node (lf 87045020344130017658339344) (lf 1695823) (lf 9445818463007429755056) (lf 10200973336)) (node (lf 11745452199) (lf 136903762043081) (lf 141304359002305) (lf 123157785346106)) (node (lf 855787295844155546) (lf 9445746397716005191840) (lf 3375433) (lf 126459138850916)))) (node (node (node (lf 1597603) (lf 69823350956091) (lf 131407277777063) (lf 3424615)) (node (lf 7896026202252887867526) (lf 56630687883331) (lf 139104396091565) (lf 1187975)) (node (lf 96218610196643) (lf 62128917192777) (lf 136904768684216) (lf 116559507521576)) (node (lf 1396149973103861782) (lf 68725987057741) (lf 3219847) (lf 117661166649416))) (node (node (lf 1630343) (lf 105015911309487) (lf 62129454227497) (lf 3219847)) (node (lf 6241394717) (lf 128106595147973) (lf 132507192058063) (lf 16107233392)) (node (lf 89464347826477860678582280) (lf 14564368581) (lf 141304358756543) (lf 14362001460)) (node (lf 35737953558553) (lf 53332690001951) (lf 3375385) (lf 131955623329876))) (node (node (lf 1302673) (lf 96718788228421268288241712) (lf 132506789388457) (lf 11275378728)) (node (lf 10671579287) (lf 1053955576194228418) (lf 62129454063665) (lf 1785873)) (node (lf 11879686315) (lf 66526426882121) (lf 70926889590897) (lf 123157516910646)) (node (lf 136901614182553) (lf 8265145767599913156766) (lf 3424567) (lf 15705260138))) (node (node (lf 1450129) (lf 1630403) (lf 1941613) (lf 15033171973)) (node (lf 1335331) (lf 14027448519) (lf 991285) (lf 109961363914776)) (node (lf 16040452263) (lf 123709622493337) (lf 141304358772929) (lf 136351925076026)) (node (lf 35738222026805) (lf 1876069) (lf 3490121) (lf 139653278580836)))) (node (node (node (lf 303109) (lf 69823350956063) (lf 127558852591782) (lf 3309933)) (node (lf 84628054252196339615170568) (lf 127008023060679) (lf 9298240007368015970476) (lf 12214919222)) (node (lf 127005338443943) (lf 8855446076609906966672) (lf 139104127525053) (lf 125355600674856)) (node (lf 105015642742935) (lf 139103053766861) (lf 3514795) (lf 126457259802696))) (node (node (lf 110512261243017) (lf 140200551866527) (lf 62129453998121) (lf 3408255)) (node (lf 14832345243) (lf 128107668906181) (lf 131407411994831) (lf 17046757502)) (node (lf 8560081976655523119240) (lf 1540282755513507862) (lf 140754602934462) (lf 15435874356)) (node (lf 35737953542169) (lf 123710025195727) (lf 3490073) (lf 14631485526))) (node (node (lf 1433735) (lf 106115691421881) (lf 136905372803273) (lf 12214902838)) (node (lf 14966579351) (lf 14832738507) (lf 111225898279995991730552880) (lf 15436226662)) (node (lf 11879686309) (lf 66526963769429) (lf 70926889525313) (lf 131953610063926)) (node (lf 1414164371881812010) (lf 53332287299617) (lf 3391803) (lf 17047437438))) (node (node (lf 29139004497941) (lf 117111478853827) (lf 110016824868412175078228012) (lf 15435874309)) (node (lf 93469629776035) (lf 14966972619) (lf 827477) (lf 123155503644696)) (node (lf 62126769446959) (lf 136904298930329) (lf 141304224686305) (lf 116561118134336)) (node (lf 35738221977645) (lf 129757943210180) (lf 3473751) (lf 138553901154406))))) (node (node (node (node (node (lf 1204357) (lf 139653681234026) (lf 1204357) (lf 1204357)) (lf 139100906021021) (lf 1892455) (lf 3375457)) (node (lf 1237015) (lf 125908377215173) (lf 130307900350669) (lf 16643981317)) (node (lf 1368103) (lf 8781650092566125297862) (lf 141303956185305) (lf 138548666662936)) (node (lf 7084346957107568115856) (lf 14832853195) (lf 141303956119745) (lf 126456722931776))) (node (node (lf 1613957) (lf 106115691405471) (lf 57731273498665) (lf 3252619)) (node (lf 7969822186296669536392) (lf 1646665) (lf 69826572574823) (lf 14362402902)) (node (lf 6715398561535624495238) (lf 1794263) (lf 1153060608667254972) (lf 138549740404776)) (node (lf 104465886920854) (lf 139103053717709) (lf 3195149) (lf 139651399532616))) (node (node (lf 1417361) (lf 9371810785588751548574) (lf 136905372803303) (lf 57349)) (node (lf 14832607389) (lf 8560262142083443769480) (lf 140203773452463) (lf 12215001142)) (node (lf 129204227498147) (lf 53332287348821) (lf 70927023841377) (lf 17046683700)) (node (lf 35737953443865) (lf 140202833862815) (lf 3408169) (lf 131955757547606))) (node (node (lf 927837191354318982) (lf 9445602264933595480224) (lf 1925227) (lf 13422862408)) (node (lf 35736342732825) (lf 14832738501) (lf 8892402629997261095088) (lf 17046683665)) (node (lf 15906349229) (lf 66526963769369) (lf 141304359002361) (lf 116560715481146)) (node (lf 105015911211163) (lf 123709890961617) (lf 3506497) (lf 136354475212896)))) (node (node (node (node (lf 1335431) (lf 138555109113976) (lf 1335431) (lf 1335431)) (lf 1135012671898615964) (lf 1612345848116068390) (lf 3514795)) (node (lf 47832446984211) (lf 1630279) (lf 132507057823949) (lf 17046683653)) (node (lf 56628540137507) (lf 53331750395977) (lf 140754200363224) (lf 102265856147496)) (node (lf 11363464596172608667668) (lf 999920078253801626) (lf 9482770504547611443392) (lf 138551351017536))) (node (node (lf 1122439) (lf 140200686117047) (lf 66527500755017) (lf 3473785)) (node (lf 120409073901723) (lf 99135754527527676485877768) (lf 132507192090855) (lf 15301927012)) (node (lf 26940786663433) (lf 1794195) (lf 1720445434923302974) (lf 12885426228)) (node (lf 31339772813337) (lf 1826911) (lf 3162383) (lf 125358553464916))) (node (node (lf 1679533) (lf 1581121) (lf 128108608430249) (lf 1187973)) (node (lf 10805829787) (lf 129207314800843) (lf 9372026984762365821102) (lf 14227767313)) (node (lf 129205167022243) (lf 53332287348809) (lf 70927023743073) (lf 116560447045686)) (node (lf 136901614297241) (lf 140202699612319) (lf 3522857) (lf 15034171488))) (node (node (lf 663569) (lf 13624713411) (lf 130857723322538) (lf 14362386518)) (node (lf 7084274890716363292816) (lf 5436465223) (lf 1024121) (lf 100065759117336)) (node (lf 12819226795) (lf 136903762043033) (lf 141304358969585) (lf 126456320278586)) (node (lf 103366643761306) (lf 9445746397716005126304) (lf 3408201) (lf 128658162139236)))) (node (node (node (lf 873787397950718084) (lf 35738356211743) (lf 128108608413863) (lf 3457383)) (node (lf 7896026205551422750854) (lf 56630687948871) (lf 139104127590605) (lf 11275395112)) (node (lf 100616656707747) (lf 132506252353741) (lf 1153058409375531192) (lf 117659019165736)) (node (lf 1396146674501730326) (lf 12839492372788570325020) (lf 3416479) (lf 14631370824))) (node (node (lf 40134926082057) (lf 105015911309471) (lf 57731139051561) (lf 3416479)) (node (lf 10805813403) (lf 119310502125705) (lf 132507192058031) (lf 16644104312)) (node (lf 89464347826477860678565896) (lf 990910679573102740) (lf 140203773386943) (lf 1785908)) (node (lf 31339772715033) (lf 69825364418639) (lf 3408153) (lf 136353669906516))) (node (node (lf 1433745) (lf 96718788228421268288241696) (lf 136904835899593) (lf 425989)) (node (lf 12819095707) (lf 7315497029) (lf 111225898279995991999184976) (lf 1786001)) (node (lf 11611234469) (lf 48934106505241) (lf 70926889590881) (lf 125356540198966)) (node (lf 864792845495894168) (lf 9371954918371161129118) (lf 3473719) (lf 16107913328))) (node (node (lf 1712273) (lf 1663171) (lf 62129722712165) (lf 15033475168)) (node (lf 11208532131) (lf 14966989007) (lf 1024101) (lf 116558433779736)) (node (lf 16040583343) (lf 136903762026697) (lf 141304224751857) (lf 138550948364346)) (node (lf 35738222026797) (lf 130307766132933) (lf 3391829) (lf 128658296356966)))) (node (node (node (lf 565253) (lf 69823216705591) (lf 1071984270166769830) (lf 3375473)) (node (lf 84628054252200188107210760) (lf 127007486173379) (lf 9298240007367613317292) (lf 12886007872)) (node (lf 127005875314855) (lf 1761493) (lf 140754468831452) (lf 126455112319016)) (node (lf 104465954168998) (lf 139103053766813) (lf 3547567) (lf 128656283091016))) (node (node (lf 6198790635083801870468) (lf 140200551833775) (lf 132506789404901) (lf 3441023)) (node (lf 10805813397) (lf 128106595131529) (lf 131407411994799) (lf 10201735192)) (node (lf 8560118005452542083208) (lf 1540279456911376406) (lf 140203706269886) (lf 15704342580)) (node (lf 66524816023605) (lf 140202833862875) (lf 3522841) (lf 123159664394326))) (node (node (lf 1695879) (lf 141300197744829) (lf 136905372803241) (lf 12482723845)) (node (lf 14966841503) (lf 15906480331) (lf 141303419363561) (lf 15704662122)) (node (lf 12685025453) (lf 53332287332377) (lf 70926889394241) (lf 138550679928886)) (node (lf 1414164371881811994) (lf 106390194929471084095537232) (lf 3350935) (lf 125359358771296))) (node (node (lf 46731190542357) (lf 125907571876035) (lf 139104396091627) (lf 15436128358)) (node (lf 125905424130211) (lf 16040714443) (lf 827445) (lf 126454038577176)) (node (lf 62125695672361) (lf 136903761928345) (lf 141304224686273) (lf 117660629778496)) (node (lf 35738221977629) (lf 129757943210148) (lf 3490135) (lf 139653412798566))))) (node (node (node (node (node (lf 1335429) (lf 136355548954736) (lf 1335429) (lf 1335429)) (lf 139101174472877) (lf 61029808136231) (lf 3440993)) (node (lf 47830433718291) (lf 7822338331541218279556) (lf 139104127639757) (lf 16644087928)) (node (lf 56627600613411) (lf 1712209) (lf 141303956185273) (lf 139648178307096)) (node (lf 8855234388183685070992) (lf 14832853147) (lf 141303419248833) (lf 128655746220096))) (node (node (lf 73735) (lf 140200686117051) (lf 66528037642343) (lf 3375481)) (node (lf 7969822190145161576584) (lf 57729259986953) (lf 69826572574799) (lf 1785863)) (node (lf 8486285992611741450374) (lf 1761475) (lf 2089087) (lf 139649252048936)) (node (lf 1515577) (lf 139103053717661) (lf 3244301) (lf 117661971955796))) (node (node (lf 1679505) (lf 9371810785588751483038) (lf 132506789404873) (lf 1105925)) (node (lf 1302559) (lf 8560262142083443753096) (lf 9372026984762366017742) (lf 12886089792)) (node (lf 129205167038635) (lf 48934106603593) (lf 70927023841345) (lf 102266795671606)) (node (lf 66524816023593) (lf 122610245099727) (lf 3424553) (lf 136353804124246))) (node (node (lf 1187857) (lf 9445602264933327044768) (lf 131407546245323) (lf 14227767301)) (node (lf 53330676293661) (lf 15906480325) (lf 9445818464107209818288) (lf 17046839422)) (node (lf 1433647) (lf 136903762043093) (lf 141304359002353) (lf 117660227125306)) (node (lf 104466222637226) (lf 9445746397716005191888) (lf 3522881) (lf 138553498501216)))) (node (node (node (node (lf 1597575) (lf 139654620758136) (lf 1597575) (lf 1597575)) (lf 1564735) (lf 13208364209916567142438) (lf 3539297)) (node (lf 47832447049751) (lf 47834058006599) (lf 132507057823917) (lf 17046741118)) (node (lf 56628540203047) (lf 62127843418185) (lf 140754200363192) (lf 105564391079976)) (node (lf 1499191) (lf 1810525) (lf 9482761497348356702400) (lf 139650862661696))) (node (node (lf 1237127) (lf 140200686117039) (lf 57731273269289) (lf 3539321)) (node (lf 120409073868947) (lf 99135754527527676485861384) (lf 140203907735787) (lf 15436144742)) (node (lf 89462576903014139050622984) (lf 6241820693) (lf 14093889002892771967038) (lf 13422362676)) (node (lf 66524279136309) (lf 53332690001999) (lf 3211535) (lf 126458065109076))) (node (node (lf 918828892453732484) (lf 35738356260913) (lf 136905372803301) (lf 10200743941)) (node (lf 12819112095) (lf 129207314768067) (lf 9372026984762097385646) (lf 14228267092)) (node (lf 837765199746654370) (lf 66526963769431) (lf 70927023743041) (lf 117659958689846)) (node (lf 136902151184553) (lf 140202699579599) (lf 3391797) (lf 15302606948))) (node (node (lf 1187977) (lf 1614019) (lf 129758144315562) (lf 1785861)) (node (lf 8265006124671624773776) (lf 7449862223) (lf 991333) (lf 102264782405656)) (node (lf 16040452267) (lf 123709622493385) (lf 141304358969569) (lf 128655343566906)) (node (lf 104466155389082) (lf 9445746397715736690848) (lf 3424585) (lf 131956697071716)))) (node (node (node (lf 73733) (lf 69823350956087) (lf 130857454854342) (lf 3506535)) (node (lf 1253401) (lf 127007083520195) (lf 139104127590573) (lf 425991)) (node (lf 127004935774371) (lf 8265082710607389065360) (lf 141304224653533) (lf 14631108648)) (node (lf 11437260579666835849238) (lf 139103322218715) (lf 3449251) (lf 123158724870216))) (node (node (lf 79790579942186610048679940) (lf 140200551866551) (lf 66528037642313) (lf 3359103)) (node (lf 10537361557) (lf 119311039013061) (lf 140203907735759) (lf 16912539772)) (node (lf 101716168335525) (lf 1761367) (lf 140754603065566) (lf 15033172020)) (node (lf 66524279136297) (lf 69825364418591) (lf 3424537) (lf 138552693194836))) (node (node (lf 1695889) (lf 96718788228421268019740704) (lf 136904835899561) (lf 1089588)) (node (lf 14966579355) (lf 14027432139) (lf 111225898279995991999184944) (lf 15033573472)) (node (lf 12684992683) (lf 66526426882073) (lf 70926889590849) (lf 126456051843126)) (node (lf 1116998273120665752) (lf 9371954918370892693662) (lf 3506487) (lf 16644784248))) (node (node (lf 10403094675) (lf 1613893) (lf 68727060930667) (lf 15301640197)) (node (lf 11476967587) (lf 16040730831) (lf 1024085) (lf 117657945423896)) (node (lf 35737416622121) (lf 136903762026649) (lf 141304224751841) (lf 139650460008506)) (node (lf 68723839311931) (lf 130307766132901) (lf 3359063) (lf 131956831289446)))) (node (node (node (lf 1122437) (lf 69823216705583) (lf 130857387475110) (lf 3441009)) (node (lf 84628054252200188107194376) (lf 7896134315035445444742) (lf 1957999) (lf 13422878792)) (node (lf 100617059360931) (lf 1794261) (lf 140754468831420) (lf 128654135607336)) (node (lf 104465954168982) (lf 139103322218709) (lf 3383707) (lf 131954818023496))) (node (node (lf 7379454313395251101828) (lf 140200551833759) (lf 136904835916005) (lf 3473791)) (node (lf 12684894365) (lf 8560262142083443769540) (lf 140203773485263) (lf 11275477032)) (node (lf 8560118009301034123400) (lf 12617996333166656798742) (lf 2105473) (lf 16107044916)) (node (lf 31339638497305) (lf 123710025195679) (lf 3211553) (lf 125358687682646))) (node (node (lf 1433759) (lf 106115691389089) (lf 132506789159081) (lf 12885426181)) (node (lf 8191210140627843104918) (lf 14027432133) (lf 132507192074449) (lf 16107315312)) (node (lf 15906250925) (lf 48933972287513) (lf 70926621089889) (lf 139650191573046)) (node (lf 105016045559979) (lf 106390194929471084095537184) (lf 3375425) (lf 126458870415456))) (node (node (lf 46732801155093) (lf 125907840311491) (lf 132507057873101) (lf 15704563818)) (node (lf 125905692598437) (lf 14966972615) (lf 696373) (lf 128653061865496)) (node (lf 62126769446957) (lf 9150593986187843240136) (lf 141304224555201) (lf 14631305280)) (node (lf 68723839311925) (lf 127558718357668) (lf 3539287) (lf 131957099724906))))))
set_option maxRecDepth 524288 in
private def p1759724 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x167e25a81210831166e16d82d08b3314dc29d82310c2916561728286886b0b941454431886a10c438884330f3110c621d84310e3510d621a87ee8adb06fc24a84970ad9124e36f854d0dcd12460df8493092215b626c804f040f082429041bf8a3a147c10384d8813f06fc01a809e886b1e7c21a872089b30e7441143db8532105a09ac105032104be0b0804e80371a1400d8135025d087e4228408825f069c000864f025e144209ac01b0d0a04d432a84fd09f219dc34484570af219440dc865e826b069c000864f0a2604be1bb864680371a14000864f0caa04bc27f84fd0cce19dc1bb85110002193c1bb81cd03a2074c32c865f0ca20c74335850d0842115421f801b0cc619ec2e182910216167c308840c826312bc2b6401b8036005c2108130825f1a1432a80010c9e13fc27e84f90cce19dc34483770aea15942bb85790d021a34339865f063a19ac1d8812f0a26115422b843f0cc6194433d834d0522087c19c82290b8504be1d8853f0036005c0e681d30a0e19643288357042e060431b863d0b3e165c2e185df0c3a17e409a821f025e095c21d867b020a198c41c8419050a0f6c24f83fb08e613621abc3b10663085c29642ed87622244155c83b0671093e31585f8845318e42fb413190e604c210fc01b002e10ac0fcc181026905de14884088003213c00081a702ee19540df8651113a143a0c6c31307c105de32a81bb0c8a197a00ec6110c7217aa000c01700320d5c042887901161964044821f000205dc32f81c9031a027c32a801d0ce60dc4114401d8392143c21080e11126197400e801709fe13f4333867706ea113c22b843f0cc61a0433d831305220abc2f585ed0b3e165430885cf081a04140fc418d803a005c2dc85990be2195428784ff09fa1084333867706ea0dc42278663110619ca0bbc17701d219cc1b8864682ef007400c8017013e16d42ca85f50caa221412781f10d1214841c783311136199a000c659000205dc074867301c2195400e801b0032005c288850d10aa072c21086630ca20aac09a85c50b9616542cd85cf0bea17cc0c682af03fe0c1c34483f1071e0e7c198866685570604340844f106d000632c800102ef212c32f4001802e006404f85b90b3217c42e48659003a006c288850d10aa072c21086630ca20bb41558131026a05dc1488000843f087c4298672849f07fc442421f8cb2087c2848649049e005c00c809f0b6e165c2f085b30b3e18dc0cf853f041e0954448868d0aca08dc34481f70cb9087e10f864981d2093e32f85790c91087e00b8019013e16e42cc85c90b6e165c30385b30b3e18dc29f8659049e197c2b8858303921a34340851311260ec432e852d07c214a4433821f06261294000886f0cc5093e00b8019013e16e42cc85c90b6e165c30385b30b3e18dc29f86590036195444281ff0d1215d42b286810d1a0ec429683e10a52083c10c824f061612940cf800110e12286255852886af0d5c43c489f815e07ba246c48d009d17362ce85cc90f321e433545c78c56171a44ec457106d226e1cc866e91330a141fd488189222202322c5790c8921164228616912f1294211840a912b0a4419c48938442067a448c3b10a590d5e1a1835706a20d5434286730cc6214c42a488f879e223626185369117044430248858036006400b809f031a22142da488982e20192443c4450a1921be00d80170842118443748558a1a115442a48858c6a173a441c2af06261a02440c493009d16ee30685ba90ff18f42cb85d3032121f62e886390bbd18a62cb862890f718a431585e090f30c943374877842e064243ac3c10a7521ce210801b002e042c09a867b03021114340484f909e1a122d8c5b10a5921c60e5812f0ca121be098865090db16642e4486b892e013a434c44b039e143a433c53f0b0614a42538680896312c429c4865887e105a431c36910c31614286485f887e144a42ec36b0a19216e1b4858090b3081c02748578af2144242ac67709fa1952429c5770c931954322c4f90d1117062a484a50a0614ac2d8c627022318e431b40018c9200043228051022216c431285c090a3072428746478caa08a627f866683f31954325801b003206340f881f303f213f432f86890cee072411485790a1e018c134844f0a3e125c0c342298c96191c0e481a3045608a4032484f89e61952426c56b0a39212e0e4851090930a141634847887e1432422c2ab1087166c2f948418906147a41fc3750a190bbe14a833905de102241ec531107717e4315863c85370a6c20d483986720a3420d483789fa19da176c01d002e0bb241ac4450b03160428642ed85560bb415748338536112420d45918c72184216dc2db0b2120c61ff83fd05ce0a1a30ac3010c2920be262830100c920b60a684709057045c225841a8c2b05d4032456d8ada14da2c8c2dd0a39043e3118614821b043408780038b22000a414c08b0325209e0858190904b10041fd84570201208e1cd804e9043081440b45af88da11c40b282dd009d16962d785938082164c2d2481f8942102a40ec6390ba1206e2b285389033184420448178912121c0274633843a14aa2c8c0510b2218cc2d748158b5e01421b0c11d08350d3e1a787bd06c21e4a1a7c34f06a61e5a1adc81506b61e9c1a787aa86b70d6c1a487bc902b1ed43e383450fc9204e27784f10f59) (q (ReplayFast.packedGroup 6 0x1aee36a88c28d6f060433646b583a214420e0c1cd0a1d06f628e85210412205a0dbc1b7038e06f438441b78e1e070439641af835e06dc0e08728835f1c240d7870a8d671f6c3e683b10f751ac617a82ff05891abe0fb82528b4305342d0430b86220c2c2d246ad81160cfa355c16f02e603ea354c121083d11fe23f846a8cfb018c17d84710cfa053a352c7010dfa185437946a3842608743a4469f862600d4156469d80be0f5a34dc05d00b20f5a34cc0db012900f6037803c8d2b1a5438581b30dd11a560e281b10dd91a4e37c808b0ea11a3e02580b08d1700cc018841e8ceb03dc33a46878dd6073439446838892144a33fc4550a2519f6235815908e119e607481c504b119d60aa81008cdb08440d8810b0322170643e8252804f06c40858133004e0d4433d4427884e1702324c5450c91005634180148cd319b435246658cd21a8a330c6610d39196e32d869a8ca71a2c354464d8cea1a7a31ac6870d31189634786948c1b19fc34945fd8cca18d22f4c6570c49177633e860c8bb719e42fe40658ca617a201fc6710bb900b632685da803f007c016403d803e00fa01cc01f0079009e0348026806f01a401b4027804e00e201bc027006d003e0078064801b0034032400b8016019200ac6b300291a9635280148d471a8c00a469d8d3a005234dc69b00291aa635b80148d3f1aac00a46998d6a005234ac6bb00291a4e35880148c6b1a7c00a46258d320052306c6af002917f635680148bd31a5400a45dd8d5200522edc6930029016e02d801480b3016400a403380660052018c031002900b6016801480bb017400a402f805e0052020c5dd0081168e31285a28b7b18d42ed45ab8bd216f22d3c60d0bf901062d580408b33169c020410d80520432272c03309c915f60198598892315f424846158ab2231a03dc1bb00f514560e985148b2b074c4734435806620ba075c06b01d500e600b8038806f005c01b431b8af223b2012c0250b290c660128434854700cc151429f80660a7a150c03305410a260128288807f00b401f431780ea0c5a0c3c0750635020e03a831880430084041407380e6061a0c2c073030903b603880ec81e301c4078403d805a00f2143c0330c2902460178090812700bc0494129806204a2092c03102490256017809483130094143410380e60622011c023020503be03880ee824f00c4093428b804a0a2a080c023020122ee16c88ba8b8700942e148ff88ae144a47ec0e90376095247dc0c5075623e6026820c91ef18dc29548f5859a11aa479c4e305ee13aa25dc2cd097611aa478c1ad105123be01d80a88c47073c46c448581fe0ff2240c48508d60b641fd447f88fe12040274603828e079a2d4c0410c0616a2310c3e10c42188c30448ed8402147a28ac46106fa1452475c4750f6123a607c81e691cf00ec1be80a691cb022c37a483b907619ea471c4f90f6d23861be851291bf12a429448dd829a079a46dc45d0a1d236622b850e8c23230439843d587aa18422d7c4610a2516b614183fa8b4307bc0f380b90b5d014602885ad0b41123e241846c891b123c24648d7823a0672219c4330ced2356319852b04261d22469c123034922160258049093109160458885119d090e122805f0485234631c8632919f022c1aa833c916322c429544e5853e0bcc18084e4919b0e9c1d2804e87430e841d1804e9197012c026820a9193037412348c786261284214847709a920c6418802507fd23160d8821103212226018888891871aa40324403889e100a460c4ff117f13f43d648bd847e0f4429d46318d6a019213ac38d04ea0b4a2d6c6310b5922ee13682d291731f5c1ba8794916f1fc427e8742916b1b8427786d89093159429b427b8db61084214827b0d9518ae1ba88488b6f18ac2db48b1916218fa459c6d510b20e6434245ef8c5617ba2ecc5e90bb122c60878408915f12e429b48ad86721024455c10f0bf509ee03a806f0d26015c16282c704f60a8a422c34d108922a621f84189093115403a806f1091229e31f84db114b188c31048a3891601d40398575089e13aa44ec2130a55226e252829111270aac294488b811606cc33d8217110b20640c941c383861b0a441c08b0da121e644583de8c171834305487389e21b3a438c4f30d8521be074867b10ce0f7a133c57100e601c411681c904cd219e1148604879321641e4868500ae014c1cc839f07a518e626a86378c6e0f5631c861c87930f241ea88598dc6215627c86c287ab1a1402b805307320e7c1ea4613894210222cbc6130b2e18f429448538216102a427c359108b0c4c1ee43318a9e085c43f83308ba718ac2e948378c7a208e3158612903317f430685d68d13060409946858d861a0627f86ce8cf7022c19d46778302135a339c3bd07d919ae25185288cc70cb405843578aa20d5a32fc1cb03411976091841a8cb30e5c290418d81d206322b3c5670a39179e32182550b3b16742f3465189521022324c3b10a51191e18984d48c8b12a420545f9811617de10881928ba311142ba850e8b67174431c85b281cb159428e407b81ca01ec04c45a58b4a01422fac291062617ce205801d055117c631c8818842b038c10a82568bdb13f436145cf87321b522e5c1f304a91726082840a8b8b0e5c36a43c987921b522e1c26d05b20a2a2dcc20910b116d617182df07f5) (ReplayFast.packedGroup 6 0x1afc02b805500a60fdc4598671008a04040088675062601c403780430bd60ab401a86bd00ce185c2d3833d010a1aec18f80210142142c051406780ea1b5c1a68291062617ac156861d0c261b74236849f102a136a00cc29100ea1b5c189834d0d22019c325854d076212942f886050c3a17ac05983e109b6135415682a902f206040be82d5006a04b42c9840f0032043c064863f0a5d265e1d8866a932b17b436c848310b124b611b819c922b17b436c848b10b123de02a805300ae0c9435d48b588762452439c21712f11b3e2b886b4806f014401b4685822a0672338c0750dae14fc2ac851d0dc5171641b852e8b4b008c07d4549868a24b2212c1b1084a042c20586190bb221da23ec4a311ee10ca1e4c47d0a3901d603a8858876f05ec2d24373887e143a1b7c24901f207ba0fcc089076e0cea0e1c035038a07e203ac0750aee264203ac3c90d0a1b8403a81c30d7a0dcc4394075916a1a1437086710dce1b3c03a80710b8a0fb41d683c90686122c24186df0dba1524335863d0c520dba45ac68511690d8622183608d0b0f241b886848ce3171402a805300ae19c2367c5c50a3910de10b882886df13c428186cf086e0dbc36549938ad214824c8c8710dc10d4e1a98900931f043c31f864890f303a443c46478852191a4c3c429130d19c633886ba88bb11744c6c1cb0a1d262e0a6846e93130e0401c82c0930f0d54480465b865a0cac32d498585d20314027498392fe0e8c1d088811303080c28f497f8a421474102888092fb08c429d497b8ad6131411785388aaf15042ab878e852f106420b8297024600ca4bcc1a9032125de0ce81a101b202424bac72f0e7e1ccc2148291115a209e250873c8cdb1c2439d87290e7e1cb439587370302158c3364673904e1f02338c5690ce516960bf85a4800b0014338486b800a21aa0dec005037904be002812e85eb001417a492f800a24ba0dfc005037d246600289188b3700142cd45a1800a168202dc00500b51a6e002869a88ff001423f4059800a0162017c005005d0176002805c806300140184033800a00ca345c0050d15233600288cc891b001424643a1800a0e82440c005110115b6002856c8b7300142dc4491800a124226cc00509b120960028824809f00140274817800a205a410c005104119ce03a80710ce525664ac85da92e71284480497185b20b424b7c15d020525b605c80b092d715ec28e415582aa053a422c8450cc925a61d883451115259e27785da92cb15a428e4963811602624b0c3790e1d0abe2c282ae92bf12e429c495d81a602424adc0e90131256627e85e88caf15e42874005800a195a4abc81d104d255640c833c910f15d444349538ba618f41ab49518302253e18984da8b33166401b45cb829608e40f7403f835208442e54009894614aa003c5110a1a115c0ea40058012001c00284ff007d026e04d85b30329224e092841e807f199418f803e90cf17640ca44a78ad214da1dac3b5094d213e1de853a908b13c431a46138522184a307c89510ce213a2ffc449053d17ee11385710a7516ae307825484a3034407741978ac6211200ec01d055904ce085808b052210bc01a88cf0bf617fc43685ab0bb204cc04e8251032d000e1498295000504be28f851d07fa031409746d584d60a8a1f8c1e902ae07ba17ac39f0a3a14840b282f5009e0b8c1f383f104c6034407642f5817e030c17a44d787aa135a075c58301d51b2622c803b058519c6006800f005d0abe1b8884a80db0e5c36a867080d301b403482af0d9119c633883a0894f129c1478892929b16ac2ff494b864a1f5217ac577073e0cd41f883eb05ea0b7c28682b90105247e1bc891e860f0c1c1f7486b892a21aa1e4c94b00e201d41e483f0929701c403a83ee929307140748256820f041c20549398906110449c846c928f110444c45a385220aa22ccc5a30b31183e2ce860e9287250c154467f86fa19fa4a2c3fd080211540c4430b80da0c2a4a1c2290bd51a0e1be86829283084c476c1f311d924fe109852c927b100449dc67508dd24e633a83fc926f084c47ec1f311f911e61a680b38626211405983e0861f0c3c23c84d4926b120c2914815825a103a361c1f701d209522dfc6c30016003c00685e887270e443d4430d801a18d2184c393061903ae2278850803316fc40a80eb06120f82000c019002e000404d48a1876a0aac45049338e7e129439d49318e7a128c39f492f8a42147c24b84d8925b0ec419d487f90fe14aa495c0f9029d06fe48e8817037d24a61be891e924f1e3c108875e924b0db43a4436b86d61c3a491c4a50f0924863f784a30fd9247e22a850c923b0e74103491b86fa1c3a48cc00f001600c248bc035055d245618984a309a9244e1b3850c87bb04240838002861b0c341ee491187fe0fec0b181008b6b16d418b42538302094a487c1810cf1166e241859b119a1472486c10b0c89242e3ff83130f39166e24b851f02c2055c200846d08de0a0417e859a921310fc22788e706261fda1d4c4830a3a147c1fd82e5018a0ea2483c01301ea20c2482c9050f560d1c3cb4905868a0d343c849038b3a190a480c291115923b60c081b904a5239e21f84550f35231e10e819291870c0414f482f86ee1d260e685108d6b0ddc35a470f88921432374c06d00d60f820dec1bd074e0e9440b85b90a3d))) (q (q (ReplayFast.packedGroup 6 0x222644484f9101a13c43db48898e86220e27687408abf0fe4009818905b20b7c1c6830503ca0a8420a80fa8aa7154c404880d0abe1f9a367c8c10d9d13be277880c8d9f1b3c3a04881863e0a2c14482df05660c12277c4ef0fe121c6102804e90d70efc06783e890b30adc16f818890ab04340c8482d89fe199223fc04f059611fa413c31f0fb5166605488ff0079155e2ab878b0a8e203a2b0c4b90a79094e22180fd1061039e07380e90b31071e2b081c704a5082610486be887308f411f800e86cb0f0c253426583fe09520afc2670835056627787f2827f13ec3dc413d86ca10e40ac870a820704fc09e815b0205056643d850281770ba42bc80bb04ca0304027815903cd02ee174815f009e02ec0f44179895205e2410c32b065a177240ec1cd039600e2301c2030c050e7e1cf8992822b25dc08a8030902f1afc1fa80c3066920560ab81508e17158c38545978952165c32241bd8af206f2385c18112911b9e20c88c308351b8e1cf89648dc3131429c46df8246045423146dd875a0bfc294841f09521f0236dc44100ad1b6629186d7840a080c02746d18a42147410286be893b20b4236867102ca0b7424e46c58af61b12367c4ef0e711b2e27a84f90e71006600c89848d8f00644c446c58032260a361c01912fd001600c80048d7f006443541bd803206f2097c019025d0bd600c82f48d7b0064497459b8032166a2d0c0190b4111fe00c847e801b0064006400b8032002a007c019001d1a4600c88cc891b00642464681803222022b6c0190ad915f600c857c8b7300642dc44918032124226cc01909b110d600c84348073006401c428780320a1a027c019009d19f600c88168ce30064410441d80320114005800f001a00cc20e430d8032003c186463180320f2c1e686308c9714e413381a48c73202c10b87888c57085c0c94613894a10a445843eb87d60fbc1708082857f006422482c1057e0df401c45558032081410181e1009e1364165838c84f700640d0841b04f610622a9c6130aa615543f146138fca156440345f782e604922f6c4fb0f6d173e1a688948b8b14bc41b840a8b6712942e28896889b153c0a7c2170a5d037e237846b02de053a049c09301bd06fe00c8579037d103627b8730867f185c2d3834d0762225217cc10b085e1032168c29106aa02cc455833e84e30be413882d08537113414d459381fa1aaa2c8c4c50a79138e254873c874308fc11e85be862b006427184e103060c541d085b90a4913560e988ee8993020c1f344c7835217da249c1a903721c2a1d5c049075504b60d98211025910de00c800b000910b63d7842389fe1cea1fbc73f104e1cea1c9c3930f990b5e17882d7030d06760708594823304640ce43dd80fe06ec4ad40f181de03c405e803b0149049e0e581ef01f2049a1edc23d066d0d4e1e7833d897e14da19bc4c10a7109e61a28423052209e4189894311290b560ba84ca813306a41a2808b00fe03a441485b301310a0600c800d001e002c329427b81b20a1a133c173008b0064022402b86aa00aa0cac1b3086d05f62a689968267131c03184c8805706c409940038056000a014c02907b905e6216835282ab12844c3412d8aba1b0a07bc551126d0326181867c816710a43094079895214aa03ac16b125501be07b815480af0f6c029405580f22572029c0190016003c006868a808f00644444045801a2462021c1cd0cfd006602b805500a616fc2f686d900321b2c43886e10c561a02016c2010a41006642c85ed0db200644518990803317b436c80b3008e011402182a500ea21642e7851d0b1a006421f83fd063a00b200cc0b3008e1b9c03a86d70dbe0c4c00c82770db610a4252831d0da20d34033c291055217c42f54047808a2154371899111660392022c991008e0064152806f132a015402b8045008e126c0648565099a1b7423980750dae1b7c1898019054a17b436c8281063a0ccc368829f00ce219413d40c98bda1b6400c83f50a1a0ccc059c019054a011c037c26f0311010e00c82a50bda1b6403a86d700aa011402b80471322010c0378189016611cc48a899507ea1b7c24d86dd099a0c4c2bc89130da20a7c033886508521b6a059c9911166215437180718af21472037c26f0031010e00c826f0032011c1528189132215c402183330a19010e4c882670d8a006402382a5031217b436c85710c461afc36786bd036a01d436b836304ee1084227843f0dbe1b6c189810b122e17ac40e8195063a220a00cc01911ee1b4200cc2a500320cdc02186db0bda1b641ff899100de011402383fb122a265424d8057122201c4139829e80e317b436c805500ae106c4328137099a159446c406f80ae004c07a829f0835019e36f80750dae1b9c24984a30c72265a016c05706460c8414f802d01ea106a021c405003217b436c80750dae01540228057008e0fec2398915132a1b7c36e849b09960c4c21484a10c26208c30f84d50a7e157c2b184930dc21b1c459850f0a72096c290401990e21b8421088f70da217b436c844f0dbe115c35f843f0db60064373829100ea1b5c1a68055008a015c02380430802265436e849b0996128442483ad1159010e21085ed0db2113c36f8457087e1b6c14883f70cea010c2c886130dba11b424f8408808701d436b834d0bda1b6421f86db0522108422786df08ae) (ReplayFast.packedGroup 6 0x726006804702da03ea0cdc23f047a003205bc0b70161066639d87330e6e1d1439f872f067e01220acc34f0f421f1c1a687e4827b233427c888280370c7c00d407389fa1fba024c73b0e661cf4059872e8037006c03180610026108422383f900920b24166894503120aec15e844108b211440398269048d01ce192807312ca222205ec71d0eda1e14476873a814f13dc40640738022083c1ad88890a461474426853f0482205407d81050336066405280730f661ed409e845e814b029405380bd004101ce039813d08be054627f8740827b18b4317810f0b3a043440f87870e7a1c7c476876e821b1f7c3b687850e7623f437e407389fe1cfa024c44707f2006c03180610026004409e824b048e08b402489450392012c02680b1071a0eb41e383bb060611ac0a880fb020a066c038804b08aa115c01e844f0022108408685590d4a00840ac80a5068601ca0acc6f700e701cc27b87b10b2e1eba039c60f0f95012600d844700c2018c09e824b048e0fe4107815900920c0c2358073050609a644481b78b72148a039c01303121b7c0db4049845a018c030801300220c941c680b10096012405c80b503120aec15c845907d201cc291835b0b12103c13485b3034e11fc4068427101111fe1ad8915084e245a116c3f900c6004c25d8441024606240dbc0fb009a05420acc0610036018c09e8247088e0fe40098011041e1084228843d09220624025804d01620e341d683c707760c0c1ad847f081e05440ac852d01f618f4082824f0b66165c3ce88950f8504f622383f90036018c03080130022083c21083cb03ca02c4192804b009202e405a8523128a062415d82bd05660ae4220845908a20fa41828553093e12fc0a880fb020a04a40cd8199045a029c25b880d10121f9c392878d0e0a06dc09e44b786b6245c22f862d021e102c21644478036018c030801300220a2c2e1828900960aec05881e50496091c223884b0af21fc2223c01b00c601842e1801100260a2c02580b103ca091c444825d8a46097428e41e587960e3200dc31f003505660ac85ed101905662a0854b0fcd008e36588b68037006c009802308b6113c14440238036004c1078421004611441fc8453087a062416c898b02b207941d683c707760d6c22384910a4614740ef853f01f6041420785b10b66117c2cb880088bf06dc2814447881e16cc48c880d0f461f240bc8802881f203c27887b883cb006c0118159002611440c482d9131610f422983f900c6083c21088ab064a0e342af81e5093e03ec0948221020a111c2ab810f081e16ca223c80f09da20420acc451079612dc192855e8047006c00984210516170c144804d05be262c223845f0c2a13bc011830300c624dc1d681df01f604140948221030a139c29f8159102620042cb87f88aaf18fc46685570a5518561e584b7110105660ac880e8bdb15143f245b38ff213c43d7401b863e006a086c7a3021a20222a1c8b30f7d13d63ef83b10f810bae40587c507621f8a00dc92b1146004c008820f04ee108427a845507f210fc22b818911de00f402582d9075a0f1c1dd898b00360c6c291851d04a200840ef853f0a0a141c05480fb0dee0414034819705d61294297863d1046103e322840f0f3a142e14887c285d716cc3e541978ffa1e143ef87c10e3a1fd437e817d12061c2a00dc3ad08aa115c01e843f002210842f686990686142c034801b0f46043640887c910061f9c3fd80a1867e02ca00dc42108aa10fc0348543003501a637f87c48037115422b803d087e140417580630022083c21088b1032e008437f860f0a5a18f431f86410bde093c41188a50c1601a419d8339010a006c0d080a10c2a0384047808d0ef20a44149810d0c8a1e723bcc43f0fbe24241f046ff90161fdc3ff85c5095222b20cbc457087e11541078421020a04a411086a50c1e14b431e8641049e182c19c81970522165c3ce4197887e1e143ef87af11ce0e440cb460f8fd21e943dc87fd0722183a352c80b0fee165c3ff45ed8d4a15642f646a58f4620243e488030ff6055438245ed8dee083c45885b30a5a18f431f8643049e22942ce833b067217142f682210c2a022c37d86a50dfd17b621682910f2e1de4388870b0de517163fb82910f3d16ce3d2880b100a1ff40aa870689eb24ac4518013041e108414585c30512013416f898b0566112423088f7075a13d42f685230a3a008c0ef853f01f604144a185c50b661fb42cb87ea8b6716cc21645c58fee1ffc25485c492871fcc27e8744926f148c3f845598a86202c2a287e28a87150c2ac469980c6018449b82490d32074401080a4926f08842c587488ab315643f4492b863e228c49583bb11862222497c4f909fe1eda495c8ab11112466276891789ee1ed248ac7b309e2201a47bc98b02660c12477c32507f2228c00981890abe0b644c5838d0266079420980fa919b203427987429187148c28e82010b1913be45584ee91670ec43ee44ef89ea13ba451c063002608dc1e588ab114622cc22a83f9087e115c094831f01f606240f282d9071922ce18f83cb11561fc627a85ed8bda1fc227ac4f509ee1eb237bc6f711661bd41a887aa91670d141a586fa8def1ef43d3835d0ded22c627b87a69157078416486d883c30e340f0852291470c7c444489789e21cc230ac74b0eb61d643ab86150ea5)) (q (ReplayFast.packedGroup 6 0x189c22f85b30f421f1c40783c7100104461d6811104520cec3e186dd0f95047e1ad821e812b00f4192831f06b60cb401082a1071a0c14056811f01de0254051821f836e087c4074159863e12ec012898b064a148c00d82770842230c1cc81ef01f60e2c082853d093e06dc0ac4503804a0a0c36c813c899f05340f741af8eaa1e0c10b81ae822700340898242823f003408f8242877f02b41df838c8733078c0a4839903ca133a1a7c32507f20d3c281424384860032281c0530a06139a267c3cd001901c64c5805d08d61164267402582a2009403883190a3a148c2bc88cb063e0a2a09fc13f0fe51246031869c80e701cc39f40718046009618f828102a211541fc8945004a012c02680710416148a154c5ef1046124415486510c8a156c2e287c48ab7208c2f785410ab6042c14887148af71c2442987288abf1c24396850b0e51156e3ce824b0e210bae482879305d61e9a2acc56f109d151628585450ba9142e08588c4886f24fc285852883471cac49f872c808b011421b81a28aaf13e439d452d865a14b22a9c9270eed034e06d80d3071903361df838d019a0fb2285c9230f110aa63fa879d1216142c154452d834a01142968030873314f41cc838c8a971e7c380875b0b8a233a2a3c6f50e26243c3bd415982b21e843f287f90f8e17d440345418e961d4c3a783130a81151608782f8896f1d9c3a7877d042212da2a0c74b0b461d5a296c11f0349140e355817089eb0b2439544a989521d32277c31f0d9d014e02986a90d1512a6108877a88b311ac0b7846e88a3017c267439985fa22ea0a2c14508dd0c661cc8318888f111c25284a30fe9111e3fb84a90ffd10961dd8304881f051c237440d82da051c236846f059a133a1a4c7450e7e1cec39784470e65054618f815086830c4c03342b38af215b212ec25d05661f8c2a78780856715342a8878884bb1fa440585630f1d077e3dc81c789fe1d1200dc32b063e006a024c0490e7d02de0ba8536803702dc1fc801b05ca25140a8c151036f13cc44b41798f661eac2b1877a82a305443da40b7803602dc1cc802281bf037c3f385510f19037e2a385450f0102de00d801f86560c6200dc01f003602dc2128935040608140ef804f05b211ba064c45b0892133a00dc31f003e05e40b6801b036e0374064800f01be115406e825c836f007c0bc801b041e108419580df05760acc22c828308aa11441968665005e019431a8015068219a42078349126a14740db81f10a7e198422f887b038d0786196805881bf12ec06f818882f3006c00f831f0b8608b40bc82690b86003c14580df809a037a0bcc17508d5007e00d80b7081a007c0b882810a3a148c10182050402013c16c828304fe0cb40f08031005e0eb429982490342141c0bc44ed906e01e226bc1810ab6128423b84d684bb003c005884482f30c94196863500ba05e421e84e682f31894334860d0bfa05e42ee401f803e0974140c31f03ad087e40087a10ff21c8c3e3870309520a4401a821e816302c414044e7899a014a234c4690f71138e498874489770b641368188884b006c18f8424896f1d3c339871489231f8c3ef87e10ea6092c38c401f881a006c00f8171048d11fe27c873288d31e941a387ca888f0a443094427900a1e9440587cb12e61ff2000c0010c9d007e18f801b003e14cc28e842586560cb4207c65309ee1992206c061117608b20ebc0b10f6e02d627f8742816313e4206401f8036007c195832d02e20164120407780c6090200fc0b707f2006c11f832b065a00c400f802f081e06841c680770162012c05a8189128a0aec22c80a303ad02de18f80b6881f22ec136805c87d3138c39d434f8566072215cc4f90e7d0726135829e816f006c2e180b70fe2078428e8533039215dc1a741c9816e170c3f881c900360fa415c82010a450ae60f0851d0a6608b42c683bb05710fa605b85c30fe2078428e8533003615ec1a7c32b069d0f1e2548900869f0c94196869a861b112c44942eb86b21ef215cc00f0016259c186424b8216207a05bc5c3045a006c0e487f1016e091c03886ce816f170c1168269049602dc1c6426986560cb402e424b801e002c347828a8393006c0b840b78a66147203bc077016d05c6195832d00b5029e2ac8811101215343f3401b863e006c00980a703920fe41158171001a02b406e838d11760b2c0a6818908da110422884ce82e305c4121c14901f508ae11c823b00190726053801b00260a2c2e18289009a072406e800d008e052436784610b4907260f087f0835f1c6c3f587ed0eaa01e441b890c82531ec43a6877b0f5a1ecc3d7871309461092053c01b04960ae415982bb084209a41fc844108b20a0c22a8451039222ec0b6800d10d603740b6800d01b2083c1a0835b0252133c23680f90456090c0db8553081e08c431e8629014e06bc28140a7814e1ed2115c35b01b2083c11581a10b1a069c28e8553081e08c431e86430c52167428188070e461dcc3c5880d03021aba118c52d0a560bac25284f4825305b4006819b046204a407d84690a6e163c29181f10cda13cc19fc4ff0f690b2627f876482db05d40b6846c84d3006c009828b0b8608b4025801101620e34134832507ae1fc4291851d0afe232a134c01101620e34299851d0fe1092e009828903120fe416c81c9839208b606e80d50719) (ReplayFast.packedGroup 6 0x21c0658141000508d60eb82810a1a143c28e852102ca0cac192825b110a126416d82e705c608d403082a3119607440e786c6868f075c140831787360e7404a86bf025d0b0627d87f284b7075c1408095048315d427741e589d623cc18b419b8eca1dac3b387610eee1bbc4b48746803f075c2b282410336075c2b2853b1092090411f82870502143c40e81c10a1a140c192834705aa0e0417b82c1003e1af41ad81e5045b146c097401f90920bf400f822c8483075c1408565109214ec0ba825b037e090406a843907360e7433e812f01290e861d0873e86331d343d587a70ef61cc437a88fd10fa23c212dc1d7050215942868503064a143c29d8849068e0fe416a856d039e07442be825b05ee00e41c0852105820cac18c450383ae0a042b2809509df0d6c245812e89bb23943d34079842603a403c442f89ba10bc214872089bb1e7c215871085bb0b741fd43e9894a10a41f444d586fa1352255c7af070a1e9a244c4bb12750b4e16981b30dd5116625d806f88b201bc23740f78f561e9c3bd87b90e621bd410980f7120622420cdc19b0a6d0c2e18583e288fb074c33f446990fa118e0d985f885a706a40d686f085970ba417084ea85030c7c140815108c6025422782cb03cb15941ad86bd0a76212428e832b09061afc16982d501720792165c151012a118c14085650d7a001426c851b0595119e27f87ae88731594424851d08ce0e321d0c72d0ac61cda0cdc53b047e05d425f83a10872066c005882c845b159429d851d110a08b2231c151050202542318577072e19641ad851d09061afc178c0b9017e09d41c682f107d9118e1408151012a0c94159844f04ba115c22a842100ca10b40ef84a508a61d9c38687630ed61d8414883130302117e2f8861d09b5114e175845108a6116e39984ff0f4d114e44d82910762184c109878088a311443c840cd8cb20e5c48e85b905b60b8c066823488a313fc397442786fa1d22116c22d0469109623a847c882b06c419844138aae1fea207c5c112f11036030845087f314ec29b807705a90fd622384a11009007600e840887d3208c0bb87a68553002c15443c78c3206d4045886687770dec3a443ab81ea00c2176c29105d90e661f4874485af1dd43d187250f1a0b5c3ae43858ef61e443a682d70e250dfe241851c86b712541cd851c828b13641c2848902890d3e06f877a85a70bf416943478ad20e5c2538341065a196429d896d05aa0bf41c6407780c201da1a0c06100be132a182c57312f90b7e25f88f485af0a442a242cb82c2100215ec0ef03221d3215dc46d00de1002154c00d001e176a150c23d0a710a2e11c85a100b50a2611d822b001e002c33241958c7a174c0ca40798bce01e213bc67d073a19c4290425185ae061c17b846a843308641854243864a0456195832d022908d6331838c84670b2c4c5422989560a54204421f843e180c438421f83d2079c0558147009d080626c852283c7122c1cb896a835f021c001400587ea0012072c161081a039449a4197840613620acc235046600320abc04d075504f63d287e9129e202a002c31f000a025208fc6a30aa500161fc831f000a0b9408f815082670e1c1f841298f560c4c3c8411f86562512077c71302161d32072c40f07120fc206fc4ff0e59034e27f87368153055c23740a592ea1cea04ac8c10e6213ec39c400586560012038c3030999019e06f88110fd215743c740658e7e13fc3d9402588d2109a011c8a70a51006e05681ee802b0bfc181841e800b009418f832d002a170c002898b12b1001600a831f05160014144846108b60af415d804b0b8604cc1968325004a006c210806500460c6c28e853f0a0e15dc03880d300cd01c601080ef01520244033c19f00ce250a034c4fd0e79019e09484fb035d008e00a802280cb001400a80e50045005618f800502660cb41928025003609dc210844f08ae115425d8067131611ac0388665006217f401788210cd20054032849f0ab20d1c0d282910c9a196c189810b0be5019e002831f07f2251416f804b064a04cc22a82a10976115c227832d004a006c13b842105020c6c28e853f0aca1414283857705d604f4034879d0fea1f0c40287e11216111c033406983320bac010803d012a02b4069838d014a067c1d6815900d2047c33582a90c79025617580ef0b3202440cf8159088e047c154863d00f214a404a83ad11ee090c082881f0c2e210c2a0821709fe1dea08fc7f7023e065a0acc7fd0e4e1e943e5875f0f1e00ac383413d864a0c7c175832d0bfa208433480150c1a19342508340826710fc2248288800b0014277411180b6017402c84e6800b044400240958c721d6a002c025063e001415d84bb064a0dfc42c83f9012a04f208fc785042e1d5a04ac32505420efc196831f0d8a259404a4005800a044609e831f065a21140128523063e11040c482df097610f41fc832d0036262c08888c3077e0d3c1dd838d03c603ec20a8413084904461cc81ef01f60e2c209853c800b04f418f850303120b7c19282a109760fe41968025000a1b144b283bf012b118c0388133084a044c4224005863e0cb44228325063e0d6c01285230402147429f832d0a060624025802105be12ec1fc801b04ee10844c581590ace114c26e803d012a0eb41c5825103de052407c811f0146021406980050222)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc2e540cb815a133c19581e0818713040a580df059e11c205ec239051102860cf81270349011604a804500930acc0eb40458e561cb400083bd0e8a084c1d6809503ae0e5c2bb81e301860114298863d1046247c02440458e8a0e641e48932804f009c07b8740804f009c0eb82b30129009e07b873b01ee1cac07b8165008a1ccc000802702f209741d6873f01421d1439b872d0e12084c0d18453012a190c021859d0e161baa050c179004e000412e84911192072c1d687450e6e068c31e824f0a9202140cf40898c7a093c2a4404581ee1ccc07b800102ca05e401380a104ba0eb43a287370e5a24cc39f8729046a0d14445872f0dd6032c05e402782f20004028873307420eb41e583cd0aca009c32a86c10e6e1cb439f85bf068a0f6c1fb873d12ea011421387090dd610ac0c088ad052a0a4c04a86bd03e219e42f0824f10460cec40f8089010e00a2013c3a10e661cdc1a286c10d2e1cb439f85bf0e52059c0138709021e1bac28a82bd0e5e09e439c410f8cf6206423140458546072c29981190089014627b8742804f10ac0c0850b036217542eb85d310da043c2d385e105de009c10a805082f3075c120809482cb1cc407bc005067d030e1cb857706fd02fe3f984831009001623382c9046200141de83ad125e03dc2bb83970a3a14840b2820b017e030c14584ff0ef61e9c3dc87b304261294298863d0c86174c411859d04a61c4c0bc8791045f10a40bb417989aa0a8c086400588ce05e400241f3845e0cda0bcc92f01ef0acc46040d18016003c12d400585920a0411884ff0009032e1be803b08c21ac41eb80db01a21652002c3ad0ef61ecc0bc80050f72084c21b80f70c7a190c1f4859d0f22032c476837d039a16bc389400589f21edc3d3877b075a15940f988c1125204a43c8829108520af4389838503020704002845f093e128429c87b1047a120c15d42bd83a6236212dc00d0cc907ce2b2877b03e61eac37b86f504b603a415e87130a8e13f421585e30bca1eb4452860b07be0e3c28e8473090619dc25087b0857b072c15183810a210a8e230898c850313fc140428b84822302140c4f90f6e22fc120c44f0481096e254831884ab0b8c0c3423180020cfa035c5770461005e0358016817702ec18d42538a9e2502125c42b049502e626880b8811f0c7c2cd408d8326023c0468854804f173c01342518352103a11ac34d05d908c61b882f481cf0a544504017802e039a0fac14d093902ee28d80ba83bb153445a41db865614b20ccc51b102d05ee009825282830d741ee413d8b0e0c5208fc59b0751037e260828a819b0f1418240b9880a0fd2050c1d9023d020e12682d280fb09b44b8401982ca006201bc48307f9007e1d888de8003096c0eb8001050200dc192801e806f06fc2bb83970cb21474465867d017202fc286838d07da0de41668082803f075c000801f05020254012c48307f611641fe401f8282007c0eb8001037e096c12e8281012a120c1fe8037004a019433a846d093e010c05e403789060fec1418251037e097427a803701ee13fc499403789060fec141812f07fa09f40df8037065a0eac4bb881d0396142433a82c5091e0c0436a403781ee235431e81db08b500960e988e080030c9412d801f000214fc0eb85790aee01f404b80df039a0a04289834306fa00940cc80370eda03343fb403780fa037c0e681d70502144c1be80010aee096c00f853f0af2025c1a1802500ca114c3b587670ede02843b140258f961ff435c86e5100a1e3c3f4880b0f4a1284214829101660c4c012801d10460ebc1d9861f027a06040bd8036833b0cac41840df89ea037c216411589fe1cca06fc0010a7e075c2bc807d003e096c0ef811f088e235431e86430b3a01940658095017a13fc23e83488197174c3bd87310e9a032c1f484c7007e1e44042819c80fb0c9427a825b000214fc0eb85790aee0504032801f01ee01f40ee80df0462190c2ce811481bf084c06f4115822a072c27f87370e5a1c2c384411589fe1cdc396870b022a1c220eec4ff0dd5050600f81de80fb075c000857704b6007c03e81410eed01f622d801f04b6075c00085770a7e15e408f807d046218f42e9810d03b7093c27f819b8e6e1bac394808b0a9101f637b87cb0f721a3435c87070f1e1fa4405875f01d2118c0d985d70ba616ec2d3860b0bc2258c33d825504ae0cbc03e83b303ea05ec18541418dee1dac3b387710dde1d1c3b783b1107605f2086c7a70ef61bd4231874c81f713ec3c140f38dee1eac3d3877b0dea1ec41d8887902f903362298466817b13d408f88d50c7a190c2e9859d017a032c27f855e81971dec3988493057901e61b685128003007c12d81d70502000c00088510382143c12e81a703960c5c28e8521065a0c940f881651196082c05c81df00ca09d40308063048e02440d28079020a1db43b587670e1a1dbc1d8842b0b2d01e607b84ff01a61cec375872d00f21cf2001c3970cb214740b280cd11960bc41054001803e096c0eb8281068e1474290832503e2143c2868343046a0acc1ad86bf017209d40318269102a000449481d3033213fc2558764800303cc12e81a703aa066c07e811f01ee03ec22d810501a6071c22388d5076218f431d86410c8616dc2e9824f0b7a182c2ce80010322152419c81dd03b61ba408686ed0eb2) (ReplayFast.packedGroup 6 0x11140b9858302be167c00680ad03d2214428781d104c6024a0b9c167000211140af859f0036003425680ad07e207a4106804b018a09d20afc32d000211140abc32b022b00c4019841a803f007c064c08703ad02c6195800102e200cc3458115019202c2016c5790059020e04181088283060412840e78946184407d81030212039a081c543020504ce20d841702e6133208ac15f00a502c614f8053097a02c200dc419024203e400d841c8227107c02980f90035032e0ef8051022902fe3d387ab0f721d34028c3b100a1007e00f809480a30aac02840458836099c20b401f864a000421f801f0b16143c0228029017e0a6449482691056048c0ea40bf800210fc05f4045800210fc00f858b0a1e0cb4099892902260754196843f008a0a5c02f80cb0999044e00f8001065a04cc21f811302ae23ec0a0819b07fa0fec07e827d0221050619680cb11ba02c4195805a8227000421f814103b602b408980b082830cb4065832b0162073c02d4133800210fc19580df853e0784418401f800210fc00f806100c600a405f82990db60bdc06f82bf050609a436b88e881bf045c13440bf865a0cac1d5819c80531064180841a803f000421f801f017e00a421f813303b602ac35f83fb01be148a014c0bd090600dc0a085190cea00a423740bf817e05040ed80ad0226139a0a0c483126a0fec06fc2830dad007e000843f003e04cc0a080de826704cc26c40df865a076c05586bf07fa0fec06f81c903c30eac20d41db871a09d416c82dc8283120c01b848907f5007e000843f02f60cb4195829f0062106a002c4fb0551000600f80050772030c0004005803e14040a080048227017c031817101fa044a0a0c095003e05040eb41cf8b2616820a0c397028106ee08584a510fd01a603487ec80ab01540f74153830a054c0ae81e68123004c4884045865a02440ed4005800a01120d7c577017905062bb81410a41058e1ff816307f5030e06181d680571f243fd87a30e0a1c94015875c834b074c47f40c38aee0e5c32c80c3005a081436b82e305b60fb41f383bf06f603b20cfc1bf03ad066e174849a832f073c2c188da810f15e4043418789d613840b4818482f3075c0b3c57501861b0c1ce868082cb15d422e414f829e1e441ae86f2829f0d641b186f482971d740a3c4f90e5101e60e98078802f005c1f04127839a01e208cc42f0fee1c7421d879a8213085c43f41078396236200fc325003d040e21887dd0fde1fb43cc871b0cd618dc4a840f389da1942078c1a903621c22073c4fd0e5103960d4819281bf0fec291827f0dad02fe1ce84d90d7e121205ec2770185007e00f80948177089c2b88087817600b2024c5bf09fe034200fc049003d019e3bd87ad0f661ee43d884250e2501061c8886e803f007c22d4029871207aa013c429129d007e0208423012a1404013801f03ae127c120814b00ce202c22384830051019e0a58241093e0fcc25084a5017202fc014c02908d611b425d8147029a2092014c4830296115401b83fb0506039436b8200803f01040698501004e025405e80290c7a0254280802700ce039c3a283b10c92007c29787430e7a083c241832d043e0cac11985e880cf019c120825c810b13e4404403b862600ea028c3b1029d00ee1db84da8053093c020809500a2134406f80e70e6e1d141a283b10a92173c19c80850e5e0a3422a802908561c2401d819b0396090a014c24f0e6e0ec42e7872f0caa1b04268882301e21c2401486eb008615ea014c823068a093c1d8833905260a542a4808703f200a420540f1849e1cdc1d885cf0e5e11541a28339051a15240428823007603cc0cd403b83a600ec1be85950d920b14078828300c2061a077c2910d3d0146020809501ce1cfc120805081cf13fc02040df812a140405e8026815f0f34046c23b0a75010604a8501004e1ebc3988127011a178430f863d008212943dc814b11c501063bd87ab024e158c06f87130856060433b84db02520104021874d015e1ee41d8844c815f052c05740418f561dec2b187130302136c18886770e620fcc2a380bd03f607f40ff80410f71037e3d580df01cd02362808027012a1ebc093808d094a039e05e87b8811b174c2808027012a1ebc09384d10e621dec3d580bd0f720fa43c8845501de10ac38980df0c82190c305859d011a0d0c37b81d3008600ec3a681a910ee18ac08280850206165402f80f0811b0ec412785d30ac61a843668667020e0ce407386f50526010c046874c820f158c0dd80e907c2134c12c825703f607f410d821881bf0ec42b180de81df025428080270f5e049c05e87b907d21e443d583b11046093c2e9877b0e621b3433381190e26041c07780430dea1bdc205840903f20cec08481ae81df1c4c0dc874d01de21da08cc0950a02009c3d78127017a1ee41f487910f560ec4411824f0ef6059437a86f708160cec33d8105010a0462079c5c90cbd01063bd87ab0ac61b3433385a90082186c300847b072a119407941658f72208c2e987af0e621b3433380430e9a08a42048293011902f60a581d6815f1edc23984770f6202bc16f80bd019603420a5c5650d7a05061ad86d6824f1ecc12081d68233197c3a640f7868a05044a6833a811b085c0d4808c81bf1134297874d041e072c195819f0d0a0cb401740c38a3a065c28f40af8186)) (q (ReplayFast.packedGroup 6 0x14fc04a800d82861d94398877b04262274321859d04a6003423e8712804b01f4012809481fb254431b889c804b10fc0a1802480f3112c03c404d809a01f205ec4870a3a0b6c17280fc816316ac0854091878a012203ec0010f5101360eb804d0096121c04a843f09020fec05883fd025a127c25c82d904fe009429f85790f72262c237877b00b219d43988329017a1b9c3a6810503520422037c3fb07fa01bc33a807d05fa11b2014c02908361b9c0e4809082b315dc1dd40118022197414b83010999055e194832700b1054e082868882a3074442b414d838e209c3dc405b80b61ea20a5c4ff0f5105164478144828f006c3d441458a761b841e880488287006c0a187a88217158c189810a8287006c02d405d88c2217202dc4ff0e69016602c805d00b601220a0c37b106904fe00287d481cf039c1f3413b81ea0492099c3d1079e0122066c0cd0ade07cc097c04907860cf2036c06d0d7e0e8c1028520825b120c28e83fb02430b94097411d86d200b208dc23f0091045e27e87ce807b15dc26f803c822b01dc29c83030a75044e37382730835044600287d0821703a41b183e2820723ac3d640fd890624f207dc443083503e6085887e81c30384183404980920c7c35d40ef90ca17dc20d40e7818203b2054c1cb11fd006600c80c508020b9413680a9009d009e0c08429062600d407483e30c0e18242e385ef114a1a241568407004d03962528429131e05da06fc0050efd0366138846a81ab0cac1968115022e1b9a069c19506ad034634987ba803f007c31e40cb8efe085c3a840c986e200b2061c11d053502fe0a7879706be1bea036c51f0a3a080c03640bd889600c205ac0db015d02c602786bf0b5902be1e9800507ad02b61c987d8814f0bdc18183ee80c702ac1fd806302d2029c27040ab87f623cc27580a7856e16d2038c4f90e69019611b853a808b131429b4005863e075c18f8151000200142b288490a76223425c804501aa02ac21f86bd06b608b40ed404580e20c7c0a88001000a159444680ad008a0192038c31f02a20004002884909721594446853b086a104419280d50a1a0cac14f82b10156029c26c81da80771e9c3b2874d09ba2554086403380e2214a007c43d082d00363d5877b0e6223f437a400b861e00ea002c31f07960f3405680d1001e002c0068033015e00040028045887e0112057c0ad079a0f2c18f80d109e218c2056c15101560c7c00084c5087e1064090817081570c7c04a40a78882058a00bc0170559003e1e583cd001d028e234812c81270a44189845e80e30f544a84069832621f4132406788aa20fa02bc351085603ba029c29105f2042c1e3404790622444080804d031100c608e81cb04f6235a016c5770a19000e2bb80028037000400a801b00c20f3411d80ad015e17ec2b085590aca00c40f4401b802a00b4000801b087e0f2c03282390dc215943f8401b802a00b41e580010036011c005823900a6227a00dc00d0456131400d4047802a00b41e58001008e0454022800f086a09ac20c811b1221011e00a802d079605c4032402d802a000402b832d005a10fc03380470019019e000843f0002005402b826900cb0014068405784721642016c001005a005400684c30052015c07a819d005a00340008015008f130c42487f0805b00540008115005a00bc2c8800e805b130c14e8416803f174c072401582f2007c01680dd01920052016c015033e005400f800103ae021c016822104460e0c2738071008e0bfc186805e802b05e400a405f85fe0c0c20b4015803e000400a832d00ce004c192838b00ca017c06e84cf099a006c2ff811280cf00040eb832d003e0cac1928111035e1a6a032c00d029207bc017817508920a7c354405382d605bc20c4015803e000400a806300c209a41c5812306dd00f61f2850c803f030c00f403191f609d402588f8803f05e400f81d680430744341401f807a007c0168387008d007e00f803d000200c4192802100c60184107825d0492048c014844b087e11240298067058213ec4904053827e097403380fb09f6040a023c39b09b21b5c0a181ec807b09a4010c021000200f421f87f0807b007c01e80130042000401782250b160c942868047017a04cc20c829f056203d41ff87f0808f000401780ad044a017c0ac820f029a07b44b781f10b16000428781a70a1a0d0c19280a7008e07d424f8053051a0d3c05f80b501a6032c0a34053814e106c41581050126029c295863d0ba606440a540478a1e1434009801101be24a40ea882b022e03f415a813a807b000401e832b065a044201ec02106560cb41928059016100be0228047050e1062010c01f041e0004196802f002605641928031017a02ac225843f089200f414f8053083e089405680d9019e041407c825d03da019c10286d700420e6c1c682db0a0a028c034834f00ca1a5407381c68157007c000802f006202f420c8047015a02aa05ec175099902ae000801f005e00c407c81ed0dae0e6c0ed80948127202c3c787450ebe050439340318aaa05140a6852303da02ac33e402f865a055c1958171005e04440188059037e02f412485070341007e192801f02ce0cb400084450126018403184b30052015c20b829d05e6017408b80f911d207bc05581530b0613a4130850e82a711140a984e5091a1fc2049c32d0002) (ReplayFast.packedGroup 6 0xec18f87d4810b24b411b856f0a7614e41e283c304cd01ce09f880a805b252c3e28073005a0d0c15c88090aee1f8c1a683450f3e1ecc39f84fd0fde02064a382850a2e1afc0408334805b1cfc039802d0af20212016c4fd0fde000421f878900e614fc09f880b12960ddc42f81cd0eb602ac3f1802d010902ae42f81a70f8a02ac082895310ed02ae21f88a90836127c146805080e701cc417800080e7252c055801100e502ae35a8000814b10fc0e08011908e0af421f892906ee00444838028805f03740174097863e0002022c53b111a011411d8048812b1b4434884971301024649486f880db15dc03640338ac600ca045c4050e5a1c243a289330113085c07c408380e21f6203ec0a705ee039a006c00d00f3033c1f5400d87d60034076406b863a0002031c01506e201ac2884015802a0002027c77f04261da200ac31f002a1f3c18f84fd0e69012e0028047822e1cd201ec53901ba14da00ac575089e122c00a850f0a3a147c062815d04c2013c17282e1080604e40c340218242147200dc37100010056245844f0aea13ac286851d0a3e0f9416580c503ca013c15b8161080500361f5804b01821322000c00d09fe13c40008740801f03a40d980b08003000404a400386a60f6c45e80488003003427f8001064a1cd2000c1d7001e003427f80210dd6000438480030e6e00f402380190a7e15e42b28745002a190c0d1801b0e69011e00684ff00fa003427f80030e6e1cf401080010e121ccc37581d7001e1d140be8643002b167439a87450a9a0054159872b0e5a06041098948807b1ccc39a83b1000a1d12001c00d09fe01f40eb80010aee0064036800d09fe000c00684ff0e660084375834b00021c240eb857700da1cac3a280470e52003c26884e3007a10fc22a80a4807b003427f874503ae15dc036872b00021c2401086eb001e1344428850f0a1a1cb40d383790a9e00f41098451069218f421d80350052171c0a94047811606d433d8819118d000600684ff0e660084375834b03ae003c26884570002041c0968729008e01b439580790e8a138c10e806300070eb4001873480f3003427f81d70002011c036872b020e1ca422b812d0e660084375834b001e134401b88d90c460de40d3872d022a11440878211075a0914424853b051a0b5407d8137106209bc1ff4047801a13fc39980210dd6000408387290116075c22b812d0e7a003c39b804700fa1d12023c08902f9000600684ff0e66008437581d70af215dc2b2872d0e6e1d144b4872900460002010c079001a13fc010870903a6115c34180d50e69008e22b80308043025c00684ff0e66075c007812b00421ca4343815900861cdc1758451062610ec04187450a9a0ec444d873b087e00a432b81230e5a011c488818104d6105c24f80228107020c0064019817a0062010c00d09fe00843a2808389fe01f600287348043003427f8001001a13fc39980210256075c007843f0052041403e837b0e6e0ec420a872d03a2195a03ec43f03ae003c00684ff10be00b40d381d10e6e1cb41d883308043075c007800d09fe11541be807d0e8a01e40108683005a1cb40d38737068a0d5c1d8863d0662093c082883880fb15944944079801a13fc000c0010e6901d621d80fc80c720f433d404d81ba02ba01ec54f1139003e00684ff001e1cfa01dc0010fa9003e04a81d7001a13fc278874104821cd2006c1b703ae1ed403e800d0f6611142ba88870ba2003c0cb8851012a122c1fd83fd007602ac031818304c204ec08085250836004c17282b1031100ee222848b07fa15d44288197027a216c4b084b5027600a2007c7b500fa00343d98143110e0d0c2e88445009a216c0a0809509160ff40078165026e00ec14680fa801f111424583fd07f605042ba896110b617440ea80290246011c080826b02c2056c0078525007a13aa026c07d001a1ecc3da85d1110e15d42228095091602ac03183fd02b604e40c2402587860242006c00d00ea1ee2008c9110a1e075448d80ef008e0a740e4400d82161dec03e87b5004a1ec4251854f009a18fc452800d087e112c3d6810308661c4a006c0950f6a01f4006810b0ef6153c01287b10946004403c810d0f220a6c061810501061d32086c2a502f6055a008c7b503ae01f4006811d0f560134321859d0c7e2294085877b0a9e00943d884a30e2600443a68217036221fc08288330f22038e21d89508023049c389811d0f561dec2a7852709a21bd42a3870b03e2083c109876503ce055c193867502920044418400d83ae0134321859d0c7a174c085877b0f6a0254398800d0aee00b4036837b0eca043412981070e250036085877b012a038c3da80250f62128c2a7800c81c71e9c3d583b100fa0254398804d0c82182c31f88a50c7a093c2e9810b0ef6153c3da80250f62128c33386cd0d421e441758129076a11e419c83e1051a038c20d800b020a10ec389836110e61d32026c10b0ef6153c3da80250f62128c44e804c821702540eb87b505661ea203ec07d0f69042629d8539068203fe18180ae804b00940eb4075800a1ea2026c1470ec900de2b7850c804b009402680950033120c420851d018a013c0b08019128900962b285750f721ecc0128109093e12943d784490832025449c8037090603fc0a1807508d904262bb85750f6600942bc85650f72))) (q (q (ReplayFast.packedGroup 6 0x12bc06d80d70faa0284215818100de024c01b401780ca04c4047400f8026030c3e880070f9a00243bf80190fb215743a880170116018c1a984c1095e1e54099808d0faa14ec18e80ef041e02b40fb800f0051004e21f8013115d005e3dd80070f9a00243bf80190fb215743e88017026214dc29d87d5097e012411d80ef03ee028c014c6b70df20af438b401781861f443dd80070f9a00243bf80190fb215741d68021093e12bc3ea80290f2a0d3421482910626024c2f8818102fe18142f58309002d00a63dd87cd00121dfc03389290f521be437b8040804314e4026846a802700bc4af40098106029c39a802900261f54227850f03a21be4126807700121f4431187170f2a000402989130f75004e00980ab00021ad431187170df200243e880210ea21e540008053063a1eea010c2af0001004e28084d10f9a004c3ec8735001200a403580e4801305343118501087e0dcc4238851034e07441a1873500421f34041807d025a153405580088053019c0a540218e6a1d4437c843f0e2e01cc08188630f2a01fc0688029006a041404d40138fae027c01d400980fa1e5418987170ea206ac21d87d7001205344bd84fd0f9e10fc423805d009604940108013092a0ccc0c4405d887e00a420d81330af900263eb83d9001203bc3a88015000a1f4c03e8633015e18f423a85d30f9e0004463843f017a244c06840098fae005403e87cd01760c6c39a814d08e61534043820f04421d4405b87d3001218f431f85d3114a01743ca80e703ba21a438b405d8fae01f407c86f9035a23c43dd805d06d6033a05bc1bd00b5023e1ed8537016e14ea00cc08f0031030627987d6817b15e435a40b7816e12fc05840b9803a0002016c02d000a00ca05bc40d048d027e2bc8209013d029e2b580a68077000428f803b0a41029e00080a70d7e0e9c103409f8002147c04f851c815f15344684049815e012405b853a80b3005400080c9007200740ea8059063a048c08940b1847a046a053c0010ad6213428f809f874a16e203cc7d1112a1e5200cc11f08ae0062005c09f00f2002a04fc0970d4d022e29c853702da04ca042c54d0a5101f63ea80150fad01a60d48068804315940104079812e1b4a017c05f005d01de3bf80eb0ea101ce2c2896080c7115442e40618aee023c00c402b893e00ac06c8416806f11543ca402580720072002c02b000a001c0a64005806e0014035849f004a01843ec8037000a01c2030c0051092206c06e80af05fe21940234055868622e437c877f0ac60632025c3ff01ea244201ec913000100de0a6802b812e1f5425187d2804b111c0128037000a00aa01bc0b90ff900ae3e884a10fa500962238072803b0a1422a8375058e0b0c17980fc801b1cb4293873f0a9e1cb439d872901e2022a003c06b009615bc00383bb00360404016851103a200dc22a8457108e0014006801d004a00f43e88421000200ac16b84f90e5e01e4384403d8ade001c00d851103a2037a015c6e303320e7a012c56f000e006c28881d1000a1dfc2b7804b00da006c4238413009601b400e800d00360404003802d006e115c22a8421004a1cbc38480790e850096025806d000a035200ec01d0215003600e800d0f850076025856f000e0eec00d851103a200dc22a8101017a02c4061811502da0182006c04b0ade001c1dd874f0e66006c01b84570e2a211c3e0851103a2040401681a709f2092c3e4861900da176425b40078ade006c003800d0096033442383c1018a00dc22a8101075a001408687ba801b03342b7801b0096144442381010a6e14ec16a825f014d001e025801b006e11542b78101000e02f405880c1018601dc0b680250019001e035856f0036012c42380050fa200143bf804b003600dc22b80050e2e001c23f8110800f012c00d803708aa00143ca810b0096006c01b845708aa10842b788470202001c0778055010a01b424f802b02ee01e430b85a7021d001e085804b003600dc210810103b2045c08e801d0ade006c02588470202001c375874302aa00f41d6807d0a7500760858291000a15bc00d804b020200dc210845508ae045c08e80b30c32173430b85bb094213fc3d480630e0a03b40aa803506aa062c1d6801d01c2027a08ec01b0096040409f411789f21cfc03cc4d701650186012804900c201e203ec01b0ade0b541a08077077601f2088c7c900c60002042c5390a6e08e4012403d86ca00f4150804880ab15bc11b808500ca14e443a81cd078a00941e1816f00a9043e2a587c4821b001408887d50df203443e982d10f29015602a864a80ff1be403f87a8821700143e9404d85f60132081c37110c1020608183770101040e1ba870e818303040584101889e160207ec25511310226252854f0111018e2b7806281f30df40a840ef812e1da2044c1b90111002e2b1800a80a31544028400f8ac6003a013c563004d01062ae804081c7158c071405986420c8c02c40ed901203b43924027838a009a076c1c30f4501f62b4807d094d039e3ed87d50fa21f343ca84a50c8d03963ea87db0fa21e5407287ba81ab13e43ec40cf8e2e06ec3e840bf829e02fc3d5408d8266023402440c58ae2212a061c0970906020a015c02b0f1903061ed823f025d02f62b780b1047608e409740b18ade14ec29c84c1004902ae033800080770e9c35f402d805a) (ReplayFast.packedGroup 5 0x1e00185770f761cd43e680150a0201f429f84a5000e1c5c0c080890856024c3a887950002010c01240078a0201f425287bb0a4e000c2bb86b30f9a001c3a880a9001218f40424009801222e40a54009904608ba003c50100fa12942028527000615dc35987bb0f9a034c22686f90c7a069423e824f068601e2001c50100121dfc001814d0016063c10b8007001a1f44041807d0a9e1294035852b01a2007c39a400d800e1be40058003029a00243bf8847001a1eec069801b0f99003621f803c800f002400680070fa1003615e8009000605340058083080a1dfc38b818f0a0201f400a80890019002e001814d00121dfc280875100e21f6403e854f01561e5403587bb0016003c0ac80a50d66226c3e8400f8ea2041c03887d90012003c3e8843f00b20dca007c003029a01ac3dd8751020e1c5c28080710fb201f40558795087600243bf854f0522129400780ef009e01d407987cd00c21f4a007c6f90ea2041c03887d901561e54280807d0e2e00243bf806d012a1b443e680bf071e009a005c34306aa1d2437c40038026000a003c84706da0292001c06b000e1f34004877f001e004437c80e9001614dc29d81750006132c10787d50ac61eec00b8751022a034439a806901321f6404a87a8802f003c3e880110df2002c29d820f0faa001c3e680090efe041c38b80390e1617842f7805701721e52008c0030fa61f4400287d5000e1f34004877f057a24a438b81190f2a038c016861f0ea2208c49280b30f75003e005853b0012211c44680b1001e0db4008400f801614ec44680b10ea201140778373034e211c10780070f9a1f5437c800f0f760d9c02d400f80121dfc07485631052174c2f0803f0e69002e007843f005e12c400180050faa005c3a8800f108e0d0c1b981a7087e00bc1d687d3000e1f34004877f0a0219bc29c814501fe1eec05280c70d261be4074873501ee1ea445c80550c0e18242db824f114a01ec04e86ad054e0a3c0054017801e10fc02f802f108e001c0838735028a02d446989110666052a007c3ad001e004c3a880030fa2001c3e680090efe1f54002806b0212083c00b8717036210ac4ab80330bbe1e543858090802f01ac3dd87d500061f4c00387cd00121dfc2808457057a143437c80d10e6a03dc16888b90f51003e1d6800f00270054041400f820e1c5c00180070f9a00243bf87d5000a158c0078063124a1e5437c831301c603a41b18620801f041c38b80090efe1f540c087d10856001c3e68563000600143dd80930f2a019c02d4003800e1f34004877f00321f642ae80130fa2030c007810700060f6c38b87bb002e008407f8535093e)) (q (ReplayFast.packedGroup 2 0x127c0028481090600aa000c0070fa2149c00185770d661eec39a87cd0a0201f40008009034a0d0c011824d0ea2032c0d4844d00a218f414685d3026a03ea004c43f000615dc3e686f901a600c43a84001800e1f4429380030aee1acc3e680150a0201f429f87170a5218fc45280e30f2a000400e80810071) (ReplayFast.packedGroup 1 0x12e1cd40608047000600043bf85790105000639a8003000205342b280d480031cd406a806b002a001c3e8843f0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1759724 : (runProg 6 (evenMask 217) (s1759724,get4 s1759724 0) p1759724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h45 h58 h90 h105 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1759724 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4159,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1511,(R (R Z2592 u113 113) u122 122),Z3749⟩,⟨Z460,Z1727,Z2783,Z3931⟩,⟨(R Z892 u90 90),(R u71 Z2003 71),Z3052,Z4028⟩,⟨Z1181,Z2271,Z3307,Z4094⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1561,Z2647,Z3829⟩,⟨Z574,Z1796,Z2807,Z3957⟩,⟨Z937,(R u121 (R u105 Z2098 105) 121),(R (R Z3207 u122 122) u125 125),Z4044⟩,⟨(R (R Z1372 u89 89) u123 123),Z2369,Z3351,Z4110⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1581,Z2676,Z3885⟩,⟨(R u70 Z674 70),Z1848,Z2847,(R Z3983 u90 90)⟩,⟨Z1019,(R Z2221 u123 123),Z3265,(R Z4060 u90 90)⟩,⟨Z1390,Z2414,Z3501,Z4126⟩⟩,⟨⟨(R u71 Z312 71),Z1624,Z2693,Z3914⟩,⟨Z739,(R u70 Z1946 70),Z2906,Z4010⟩,⟨(R u70 Z1100 70),Z2240,Z3282,Z4077⟩,⟨Z1457,Z2460,Z3616,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4163,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1523,(R (R Z2615 u49 49) u59 59),Z3761⟩,⟨Z481,Z1743,Z2788,Z3935⟩,⟨Z905,Z2016,Z3097,(R Z4032 u90 90)⟩,⟨Z1213,Z2311,Z3311,Z4098⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1565,Z2653,Z3860⟩,⟨Z579,Z1820,Z2817,(R Z3962 u45 45)⟩,⟨Z949,(R u121 (R u105 Z2106 105) 121),(R (R Z3232 u59 59) u61 61),(R Z4048 u90 90)⟩,⟨Z1376,Z2377,Z3378,(R Z4114 u45 45)⟩⟩,⟨⟨(R u70 Z277 70),Z1585,Z2681,Z3899⟩,⟨(R u7 Z694 7),Z1880,Z2854,Z3991⟩,⟨Z1041,Z2226,Z3269,Z4064⟩,⟨Z1408,Z2420,Z3512,Z4130⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1639,Z2742,Z3918⟩,⟨Z758,(R u70 Z1951 70),Z2910,Z4015⟩,⟨(R u71 Z1146 71),Z2255,Z3293,(R Z4081 u45 45)⟩,⟨(R (R Z1477 u89 89) u125 125),Z2483,Z3620,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4167,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1535,Z2626,Z3784⟩,⟨Z522,Z1754,Z2793,Z3940⟩,⟨Z924,Z2025,(R (R Z3101 u122 122) u123 123),Z4036⟩,⟨(R (R Z1344 u25 25) u59 59),Z2341,Z3319,Z4102⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1570,Z2659,Z3866⟩,⟨(R Z627 u69 69),Z1827,Z2837,Z3970⟩,⟨Z975,(R Z2139 u41 41),(R (R Z3237 u59 59) u61 61),(R Z4052 u90 90)⟩,⟨Z1380,Z2388,Z3385,Z4118⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1595,Z2685,Z3905⟩,⟨(R u71 Z721 71),(R Z1900 u69 69),Z2859,Z3996⟩,⟨(R Z1054 u69 69),Z2230,Z3274,(R Z4068 u45 45)⟩,⟨Z1420,Z2427,Z3572,(R Z4134 u45 45)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u65 Z1679 65),(R (R Z2752 u113 113) u125 125),(R Z3922 u45 45)⟩,⟨Z790,(R u71 Z1988 71),(R u58 (R u57 Z2949 57) 58),Z4019⟩,⟨(R u71 Z1153 71),Z2261,Z3297,Z4086⟩,⟨Z1481,Z2487,Z3656,Z4151⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1543,(R (R Z2642 u113 113) u123 123),Z3792⟩,⟨Z550,Z1778,Z2802,(R Z3948 u90 90)⟩,⟨Z929,Z2060,Z3200,Z4040⟩,⟨Z1353,Z2361,Z3335,Z4106⟩⟩,⟨⟨Z163,Z1575,Z2665,Z3881⟩,⟨(R u70 Z667 70),Z1837,Z2843,Z3977⟩,⟨Z988,(R (R Z2191 u41 41) u59 59),(R (R Z3259 u123 123) u125 125),(R Z4056 u90 90)⟩,⟨Z1386,Z2409,Z3436,Z4122⟩⟩,⟨⟨(R u71 Z308 71),Z1613,Z2689,Z3909⟩,⟨(R u71 Z729 71),(R u70 Z1938 70),Z2883,Z4002⟩,⟨(R u70 Z1093 70),Z2234,Z3278,Z4072⟩,⟨Z1428,Z2435,Z3579,(R Z4138 u45 45)⟩⟩,⟨⟨(R u65 Z405 65),Z1707,Z2756,Z3926⟩,⟨(R u65 Z830 65),(R u71 Z1997 71),(R u58 (R u57 Z2953 57) 58),(R Z4023 u45 45)⟩,⟨Z1170,Z2266,Z3303,Z4090⟩,⟨Z1488,Z2583,Z3719,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4160,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1516,(R Z2593 u122 122),Z3756⟩,⟨(R Z472 u90 90),Z1731,Z2784,Z3932⟩,⟨(R Z897 u90 90),(R u71 Z2004 71),(R Z3077 u59 59),Z4029⟩,⟨Z1204,Z2306,Z3308,Z4095⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1562,Z2648,Z3830⟩,⟨Z575,Z1798,Z2808,Z3958⟩,⟨Z939,(R u121 (R u105 Z2100 105) 121),(R (R Z3209 u122 122) u125 125),Z4045⟩,⟨(R Z1373 u123 123),Z2371,Z3353,Z4111⟩⟩,⟨⟨(R u70 Z271 70),Z1582,Z2677,Z3886⟩,⟨(R u70 Z676 70),Z1849,Z2849,(R Z3984 u90 90)⟩,⟨Z1035,Z2223,Z3266,(R Z4061 u90 90)⟩,⟨Z1391,Z2416,Z3508,Z4127⟩⟩,⟨⟨(R u71 Z313 71),Z1625,Z2698,Z3915⟩,⟨Z749,(R u70 Z1947 70),Z2907,Z4012⟩,⟨(R u70 Z1102 70),Z2241,Z3284,Z4078⟩,⟨Z1462,Z2461,Z3617,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1528 u90 90),(R (R Z2616 u49 49) u59 59),Z3762⟩,⟨Z484,Z1744,Z2790,Z3936⟩,⟨Z907,Z2019,Z3098,Z4033⟩,⟨(R u58 Z1289 58),(R u105 Z2315 105),Z3314,Z4099⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1566,Z2654,Z3861⟩,⟨Z616,Z1823,Z2823,Z3964⟩,⟨Z951,(R u121 (R u105 Z2107 105) 121),(R (R Z3233 u59 59) u61 61),(R Z4049 u90 90)⟩,⟨Z1377,Z2381,Z3380,Z4115⟩⟩,⟨⟨(R u70 Z278 70),Z1586,Z2682,Z3900⟩,⟨(R u7 Z697 7),Z1886,Z2855,Z3992⟩,⟨Z1045,Z2227,Z3270,Z4065⟩,⟨Z1410,Z2422,Z3514,Z4131⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u65 Z1670 65),(R (R Z2747 u113 113) u125 125),Z3919⟩,⟨Z760,Z1958,Z2911,(R Z4016 u90 90)⟩,⟨(R u71 Z1148 71),Z2257,Z3294,Z4082⟩,⟨(R Z1478 u125 125),Z2484,Z3652,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1538,Z2627,Z3787⟩,⟨Z524,Z1760,Z2794,Z3942⟩,⟨Z925,Z2028,(R (R Z3102 u122 122) u123 123),Z4037⟩,⟨(R (R Z1345 u25 25) u59 59),Z2343,Z3320,Z4103⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1571,Z2660,Z3868⟩,⟨(R u6 Z648 6),Z1828,Z2838,Z3972⟩,⟨Z976,(R u105 Z2145 105),Z3247,(R Z4053 u90 90)⟩,⟨Z1381,Z2389,Z3432,Z4119⟩⟩,⟨⟨(R u71 Z301 71),Z1609,Z2686,Z3906⟩,⟨(R u71 Z723 71),(R Z1901 u69 69),Z2878,(R Z3997 u45 45)⟩,⟨(R u70 Z1086 70),Z2231,Z3275,Z4069⟩,⟨Z1421,Z2430,Z3575,(R Z4135 u45 45)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u105 (R u65 Z1681 65) 105),Z2753,Z3923⟩,⟨Z792,(R u71 Z1991 71),(R u58 (R u57 Z2950 57) 58),Z4020⟩,⟨(R u71 Z1155 71),Z2262,Z3300,Z4087⟩,⟨Z1482,Z2541,Z3658,Z4152⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1544,(R (R Z2644 u113 113) u123 123),Z3816⟩,⟨Z551,Z1780,Z2803,Z3950⟩,⟨Z931,Z2061,Z3204,Z4041⟩,⟨Z1365,Z2363,Z3337,Z4107⟩⟩,⟨⟨Z187,Z1576,Z2666,Z3882⟩,⟨(R u70 Z668 70),Z1839,Z2844,Z3978⟩,⟨Z1000,(R (R Z2193 u41 41) u59 59),(R (R Z3260 u123 123) u125 125),(R Z4057 u90 90)⟩,⟨Z1387,Z2410,Z3437,(R Z4123 u45 45)⟩⟩,⟨⟨(R u71 Z309 71),Z1614,Z2690,Z3910⟩,⟨(R u71 Z730 71),(R u70 Z1940 70),Z2884,Z4004⟩,⟨(R u70 Z1095 70),Z2235,Z3279,Z4073⟩,⟨(R (R Z1450 u25 25) u61 61),Z2453,Z3591,(R Z4139 u45 45)⟩⟩,⟨⟨Z433,Z1721,Z2778,Z3927⟩,⟨(R (R Z840 u89 89) u113 113),(R u71 Z1999 71),(R u58 (R u57 Z2954 57) 58),Z4024⟩,⟨Z1172,Z2268,Z3304,Z4091⟩,⟨Z1492,(R (R Z2588 u113 113) u122 122),Z3721,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4161,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1517,Z2594,Z3758⟩,⟨Z474,Z1733,Z2785,Z3933⟩,⟨Z898,Z2005,Z3095,Z4030⟩,⟨Z1210,(R u105 Z2307 105),Z3309,Z4096⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1563,Z2651,Z3854⟩,⟨Z577,Z1799,Z2811,Z3960⟩,⟨Z945,(R u121 (R u105 Z2102 105) 121),(R Z3210 u122 122),Z4046⟩,⟨(R (R Z1374 u89 89) u123 123),Z2372,Z3373,Z4112⟩⟩,⟨⟨(R u70 Z272 70),Z1583,Z2678,Z3895⟩,⟨(R u70 Z679 70),Z1850,Z2850,Z3986⟩,⟨Z1037,Z2224,Z3267,(R Z4062 u90 90)⟩,⟨Z1392,Z2418,Z3509,Z4128⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1637,Z2700,Z3916⟩,⟨Z751,(R u70 Z1949 70),Z2908,Z4013⟩,⟨(R u70 Z1103 70),Z2242,Z3291,Z4079⟩,⟨Z1468,Z2472,Z3618,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4165,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1533 u90 90),(R (R Z2618 u49 49) u59 59),Z3763⟩,⟨Z490,Z1746,Z2791,Z3937⟩,⟨Z913,Z2022,(R (R Z3099 u122 122) u123 123),Z4034⟩,⟨(R Z1290 u25 25),(R Z2326 u125 125),Z3315,Z4100⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1567,Z2655,Z3862⟩,⟨Z622,Z1824,Z2833,Z3966⟩,⟨Z957,(R u121 (R u105 Z2109 105) 121),(R (R Z3234 u59 59) u61 61),(R Z4050 u90 90)⟩,⟨Z1378,Z2382,Z3382,Z4116⟩⟩,⟨⟨(R u70 Z279 70),Z1587,Z2683,Z3902⟩,⟨(R u71 Z714 71),Z1892,Z2856,Z3993⟩,⟨Z1048,Z2228,Z3272,Z4066⟩,⟨Z1411,Z2424,Z3515,(R Z4132 u45 45)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u65 Z1673 65),(R (R Z2748 u113 113) u125 125),Z3920⟩,⟨Z786,(R u7 Z1965 7),(R u58 (R u57 Z2947 57) 58),Z4017⟩,⟨(R u71 Z1150 71),Z2259,Z3295,Z4084⟩,⟨(R (R Z1479 u89 89) u125 125),Z2485,Z3653,Z4148⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1540,Z2630,Z3789⟩,⟨Z526,Z1763,Z2796,Z3946⟩,⟨Z926,Z2051,(R Z3104 u122 122),Z4038⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z2354 u45 45),Z3331,(R Z4104 u45 45)⟩⟩,⟨⟨Z161,Z1572,Z2663,Z3875⟩,⟨(R u70 Z661 70),Z1834,Z2839,Z3974⟩,⟨Z977,(R Z2169 u122 122),Z3257,(R (R Z4054 u45 45) u90 90)⟩,⟨Z1383,Z2399,Z3433,Z4120⟩⟩,⟨⟨(R u71 Z302 71),Z1610,Z2687,(R Z3907 u90 90)⟩,⟨(R u71 Z726 71),(R u6 Z1924 6),Z2880,(R Z3998 u45 45)⟩,⟨(R u70 Z1089 70),Z2232,Z3276,Z4070⟩,⟨(R Z1422 u90 90),Z2432,Z3577,(R Z4136 u45 45)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u105 (R u65 Z1684 65) 105),Z2754,Z3924⟩,⟨(R u65 Z821 65),(R u71 Z1993 71),(R u58 (R u57 Z2951 57) 58),Z4021⟩,⟨(R u71 Z1156 71),Z2263,Z3301,Z4088⟩,⟨Z1483,Z2579,Z3708,Z4153⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1547,(R Z2645 u123 123),Z3826⟩,⟨Z552,Z1784,Z2805,Z3954⟩,⟨Z933,(R u121 (R u105 Z2093 105) 121),(R (R Z3205 u122 122) u125 125),Z4042⟩,⟨(R (R Z1370 u89 89) u123 123),Z2365,Z3339,Z4108⟩⟩,⟨⟨Z188,Z1578,Z2674,Z3883⟩,⟨(R u70 Z670 70),Z1841,Z2845,Z3980⟩,⟨Z1001,(R (R Z2194 u41 41) u59 59),(R (R Z3263 u123 123) u125 125),(R Z4058 u90 90)⟩,⟨Z1388,Z2411,Z3439,Z4124⟩⟩,⟨⟨(R u71 Z310 71),Z1617,Z2691,Z3911⟩,⟨(R u71 Z732 71),(R u70 Z1941 70),Z2890,Z4006⟩,⟨(R u70 Z1097 70),Z2236,Z3280,Z4075⟩,⟨(R (R Z1451 u25 25) u61 61),Z2456,Z3613,Z4140⟩⟩,⟨⟨Z434,Z1722,Z2781,Z3928⟩,⟨Z875,(R u71 Z2000 71),(R u58 (R u57 Z2955 57) 58),Z4026⟩,⟨Z1176,Z2269,Z3305,Z4092⟩,⟨Z1493,(R (R Z2589 u113 113) u122 122),Z3722,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4162,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1522,Z2613,Z3760⟩,⟨Z478,Z1741,Z2787,Z3934⟩,⟨Z902,Z2011,Z3096,Z4031⟩,⟨Z1212,(R u105 Z2309 105),Z3310,Z4097⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1564,Z2652,Z3858⟩,⟨Z578,Z1809,Z2814,(R Z3961 u45 45)⟩,⟨Z947,(R u121 (R u105 Z2104 105) 121),Z3211,Z4047⟩,⟨Z1375,Z2374,Z3375,Z4113⟩⟩,⟨⟨(R u70 Z273 70),Z1584,Z2679,Z3896⟩,⟨Z686,Z1851,Z2853,Z3990⟩,⟨Z1039,Z2225,Z3268,Z4063⟩,⟨Z1393,Z2419,Z3510,Z4129⟩⟩,⟨⟨Z315,Z1638,Z2729,Z3917⟩,⟨Z755,(R u70 Z1950 70),Z2909,Z4014⟩,⟨Z1110,Z2252,Z3292,Z4080⟩,⟨(R (R Z1476 u89 89) u125 125),Z2482,Z3619,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4166,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1534,(R Z2619 u59 59),Z3764⟩,⟨Z493,Z1751,Z2792,Z3938⟩,⟨Z916,Z2023,(R (R Z3100 u122 122) u123 123),Z4035⟩,⟨Z1322,Z2329,Z3316,Z4101⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1569,Z2657,Z3864⟩,⟨Z625,Z1825,Z2834,Z3968⟩,⟨Z972,(R u58 Z2136 58),(R Z3236 u59 59),(R Z4051 u90 90)⟩,⟨Z1379,Z2387,Z3384,Z4117⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1589,Z2684,Z3903⟩,⟨(R u71 Z720 71),Z1895,Z2857,Z3994⟩,⟨(R Z1051 u69 69),Z2229,Z3273,Z4067⟩,⟨Z1419,Z2425,Z3564,(R Z4133 u45 45)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u105 (R u65 Z1675 65) 105),(R (R Z2751 u113 113) u125 125),(R Z3921 u45 45)⟩,⟨Z789,(R u7 Z1978 7),(R u58 (R u57 Z2948 57) 58),Z4018⟩,⟨(R u71 Z1152 71),Z2260,Z3296,Z4085⟩,⟨(R (R Z1480 u89 89) u125 125),Z2486,Z3654,Z4149⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1541,(R (R Z2641 u113 113) u123 123),Z3791⟩,⟨Z527,Z1775,Z2797,(R Z3947 u90 90)⟩,⟨Z928,Z2059,Z3198,(R Z4039 u45 45)⟩,⟨(R Z1347 u59 59),Z2358,Z3333,Z4105⟩⟩,⟨⟨Z162,Z1573,Z2664,Z3880⟩,⟨(R u70 Z664 70),Z1836,Z2840,Z3976⟩,⟨Z979,Z2170,(R (R Z3258 u123 123) u125 125),(R Z4055 u90 90)⟩,⟨Z1384,Z2401,Z3434,Z4121⟩⟩,⟨⟨(R u71 Z303 71),Z1612,Z2688,(R Z3908 u90 90)⟩,⟨(R u71 Z727 71),(R u70 Z1935 70),Z2881,Z4000⟩,⟨(R u70 Z1091 70),Z2233,Z3277,Z4071⟩,⟨(R Z1427 u90 90),Z2433,Z3578,(R Z4137 u45 45)⟩⟩,⟨⟨(R u65 Z399 65),Z1693,Z2755,Z3925⟩,⟨(R u65 Z824 65),(R u71 Z1994 71),(R u58 (R u57 Z2952 57) 58),Z4022⟩,⟨Z1168,Z2265,Z3302,Z4089⟩,⟨Z1485,Z2580,Z3716,Z4154⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1549,(R (R Z2646 u113 113) u123 123),Z3828⟩,⟨Z553,Z1794,Z2806,Z3956⟩,⟨Z935,(R u121 (R u105 Z2096 105) 121),(R (R Z3206 u122 122) u125 125),Z4043⟩,⟨(R (R Z1371 u89 89) u123 123),Z2367,Z3341,Z4109⟩⟩,⟨⟨Z190,Z1579,Z2675,Z3884⟩,⟨(R u70 Z673 70),Z1846,Z2846,Z3982⟩,⟨Z1002,(R Z2195 u59 59),Z3264,(R Z4059 u90 90)⟩,⟨Z1389,Z2412,Z3470,Z4125⟩⟩,⟨⟨(R u71 Z311 71),Z1619,Z2692,Z3913⟩,⟨Z735,(R u70 Z1944 70),Z2891,Z4008⟩,⟨(R u70 Z1099 70),Z2238,Z3281,Z4076⟩,⟨Z1456,Z2458,Z3614,Z4141⟩⟩,⟨⟨Z437,Z1725,Z2782,Z3930⟩,⟨Z884,(R u71 Z2002 71),(R u58 (R u57 Z2956 57) 58),Z4027⟩,⟨Z1178,Z2270,Z3306,(R Z4093 u45 45)⟩,⟨Z1494,(R (R Z2591 u113 113) u122 122),Z3724,Z4158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1759724 ok1759724)
