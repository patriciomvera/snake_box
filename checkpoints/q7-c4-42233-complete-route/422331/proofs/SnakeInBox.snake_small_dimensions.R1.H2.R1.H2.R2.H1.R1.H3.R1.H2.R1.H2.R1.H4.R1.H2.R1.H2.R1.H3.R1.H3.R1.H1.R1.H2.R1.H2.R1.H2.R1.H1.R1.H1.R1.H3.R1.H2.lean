import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277089) (lf 286725) (lf 286725)) (node (lf 4094042157) (lf 138550545711156) (lf 4094042157) (lf 4094042157)) (lf 1080978823360118928) (lf 61030076604459)) (node (node (lf 270353) (lf 3359067) (lf 270353) (lf 270353)) (node (lf 1396146674166186006) (lf 139654083887216) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 14564384921) (lf 61030076833871)) (node (node (lf 101715631349911) (lf 10200743941) (lf 101715631349911) (lf 101715631349911)) (lf 1040447) (lf 53332690001999) (lf 17114783959)) (node (node (lf 6509830173) (lf 1187880) (lf 6509830173) (lf 6509830173)) (lf 1663051) (lf 7181459523) (lf 141304359002361))) (node (node (node (lf 303109) (lf 3211569) (lf 303109) (lf 303109)) (node (lf 7449468971) (lf 15301640264) (lf 7449468971) (lf 7449468971)) (lf 14698569875) (lf 9224444023324234301610)) (node (node (lf 10134659219) (lf 3424613) (lf 10134659219) (lf 10134659219)) (lf 8120639541) (lf 12765570287955625001034) (lf 140203907735727)) (node (node (lf 120409073885339) (lf 15301640197) (lf 120409073885339) (lf 120409073885339)) (lf 1441185969646010400) (lf 123710025195679) (lf 16980599003)) (node (node (lf 15235080355) (lf 15436226662) (lf 15235080355) (lf 15235080355)) (lf 1679437) (lf 7315693605) (lf 3162371))) (node (node (node (lf 368657) (lf 3440955) (lf 368657) (lf 368657)) (node (lf 3288719401) (lf 123159932829786) (lf 3288719401) (lf 3288719401)) (lf 120960776175764) (lf 110016382146554406048989228)) (node (node (lf 10537345173) (lf 3391859) (lf 10537345173) (lf 10537345173)) (lf 11584834534455803985946) (lf 1810525) (lf 13577312605488510795824)) (node (node (lf 6241361941) (lf 10201653272) (lf 6241361941) (lf 6241361941)) (lf 15235375299) (lf 9371954918371161129118) (lf 14020088509751603462204)) (node (node (lf 127005338427555) (lf 119856968712216) (lf 127005338427555) (lf 127005338427555)) (lf 15906611405) (lf 1108016365720846502) (lf 3195149))) (node (node (node (lf 385055) (lf 3195211) (lf 385055) (lf 385055)) (node (lf 1482805) (lf 128658162139236) (lf 1482805) (lf 1482805)) (lf 9076798002144061472918) (lf 139104127590573)) (node (node (lf 711652314142883974) (lf 3416479) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723570860085) (lf 14832853149) (lf 2023651)) (node (node (lf 4228112407) (lf 15301927012) (lf 4228112407) (lf 4228112407)) (lf 47834057990211) (lf 141302345490641) (lf 141304358985951)) (node (node (lf 102816082665643) (lf 15435874344) (lf 102816082665643) (lf 102816082665643)) (lf 14966972615) (lf 7584129097) (lf 3293461)))) (node (node (node (node (lf 548899) (lf 3162407) (lf 548899) (lf 548899)) (node (lf 7315365933) (lf 119859250413626) (lf 7315365933) (lf 7315365933)) (lf 5839151123) (lf 13355929156955920744490)) (node (node (lf 1319057) (lf 3195229) (lf 1319057) (lf 1319057)) (lf 466997) (lf 16711950553) (lf 69826438291535)) (node (node (lf 7969822190145161576584) (lf 12080021509) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228341791) (lf 69825498701855) (lf 1693419988130136120)) (node (node (lf 123705863938201) (lf 12483436602) (lf 123705863938201) (lf 123705863938201)) (lf 58829979639883) (lf 15772459235) (lf 141304358969569))) (node (node (node (lf 1613957) (lf 3391797) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169894) (lf 16643981384) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14832787653) (lf 62129722712165)) (node (node (lf 945840594210685075) (lf 3457387) (lf 945840594210685075) (lf 945840594210685075)) (lf 3825541145) (lf 12765570287405265141786) (lf 140203773485263)) (node (node (lf 120409073868947) (lf 15704342533) (lf 120409073868947) (lf 120409073868947)) (lf 5570601027) (lf 140202833862863) (lf 17114816699)) (node (node (lf 55528894275619) (lf 16107315312) (lf 55528894275619) (lf 55528894275619)) (lf 7315529805) (lf 15839568098) (lf 3227907))) (node (node (node (lf 630829) (lf 3375425) (lf 630829) (lf 630829)) (node (lf 7583703081) (lf 131956025983066) (lf 7583703081) (lf 7583703081)) (lf 12617996333166656897094) (lf 132507057873069)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 104466155389082) (lf 68725718605901) (lf 1153054011731837104)) (node (node (lf 14832345243) (lf 12080701492) (lf 14832345243) (lf 14832345243)) (lf 55530236715075) (lf 53332690051161) (lf 141304224653533)) (node (node (lf 2751782949) (lf 128653061865496) (lf 2751782949) (lf 2751782949)) (lf 5302214727) (lf 9076870067985174806694) (lf 3326221))) (node (node (node (lf 1302673) (lf 3178833) (lf 1302673) (lf 1302673)) (node (lf 93091568007182266614972436) (lf 139653278580836) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 66526963769431) (lf 9298240007368015970476)) (node (node (lf 18143619768341) (lf 3539325) (lf 18143619768341) (lf 18143619768341)) (lf 8389107765) (lf 16980386013) (lf 1859795)) (node (node (lf 10805829783) (lf 15704580202) (lf 10805829783) (lf 10805829783)) (lf 127007486173379) (lf 9445746397716005191840) (lf 141304358756543)) (node (node (lf 102816082649251) (lf 16912449576) (lf 102816082649251) (lf 102816082649251)) (lf 1712209) (lf 6778593321) (lf 3277079)))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 129754184655018) (lf 128655343566906) (lf 129754184655018) (lf 129754184655018)) (lf 1761491) (lf 130307900334251)) (node (node (lf 1543675923) (lf 3342687) (lf 1543675923) (lf 1543675923)) (lf 466985) (lf 1117015867454570648) (lf 132507192090855)) (node (node (lf 50031738724379) (lf 589829) (lf 50031738724379) (lf 50031738724379)) (lf 8523341871) (lf 69825364451407) (lf 141303956054201)) (node (node (lf 2617548835) (lf 14362484822) (lf 2617548835) (lf 2617548835)) (lf 129206375243971) (lf 15504007363) (lf 141304224686305))) (node (node (node (lf 581639) (lf 3522869) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 123159664394326) (lf 16040468655) (lf 16040468655)) (lf 14832836757) (lf 59930565189677)) (node (node (lf 10182728842672787832836) (lf 3285391) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12416614552) (lf 121510733439131) (lf 8855513644349823500462)) (node (node (lf 1286173) (lf 16643981317) (lf 1286173) (lf 1286173)) (lf 97322144410151951708749891) (lf 122610245099679) (lf 9372081034554964132026)) (node (node (lf 88255274378863047984037892) (lf 16912621692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13758980293) (lf 1892455) (lf 3350935))) (node (node (node (lf 1679505) (lf 3522881) (lf 1679505) (lf 1679505)) (node (lf 434227) (lf 125359358771296) (lf 434227) (lf 434227)) (lf 12617996333166656798742) (lf 139104127639757)) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (lf 137451504222362) (lf 12839366271999406604316) (lf 1153054011597390000)) (node (node (lf 1302559) (lf 1105992) (lf 1302559) (lf 1302559)) (lf 15369543875) (lf 53332555735073) (lf 139105000063196)) (node (node (lf 3288670245) (lf 139648178307096) (lf 3288670245) (lf 3288670245)) (lf 7449862223) (lf 6913040425) (lf 3260687))) (node (node (node (lf 1433735) (lf 3162451) (lf 1433735) (lf 1433735)) (node (lf 12349513876) (lf 138553901154406) (lf 12349513876) (lf 12349513876)) (lf 66526426882073) (lf 62129856929895)) (node (node (lf 48930482233367) (lf 3441023) (lf 48930482233367) (lf 48930482233367)) (lf 68723570810909) (lf 16980353229) (lf 8121131061)) (node (node (lf 14966579355) (lf 16644104312) (lf 14966579355) (lf 14966579355)) (lf 1035941177349128326) (lf 1859683) (lf 140204310257855)) (node (node (lf 837765199746654370) (lf 117659824472116) (lf 837765199746654370) (lf 837765199746654370)) (lf 53331750395977) (lf 8120770601) (lf 3490073)))) (node (node (node (node (lf 873787397950718084) (lf 3309867) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (lf 14698602707) (lf 129207851638955)) (node (node (lf 1812127763) (lf 3490145) (lf 1812127763) (lf 1812127763)) (lf 8120639529) (lf 51133398212635) (lf 140203907735783)) (node (node (lf 10404368998033204142098) (lf 14630469637) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015844126878) (lf 105784551419033653416149022) (lf 136905708208312)) (node (node (lf 3422871587) (lf 15033573472) (lf 3422871587) (lf 3422871587)) (lf 129207314768067) (lf 8634112179769926238370) (lf 1157564759124410592))) (node (node (node (lf 1630343) (lf 3506487) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 131955757547606) (lf 12819226791) (lf 12819226791)) (lf 990910679371776148) (lf 68727060930637)) (node (node (lf 10268876947) (lf 3457393) (lf 10268876947) (lf 10268876947)) (lf 33539064422427) (lf 9224371956933029675162) (lf 1974385)) (node (node (lf 6241361947) (lf 17046683653) (lf 6241361947) (lf 6241361947)) (lf 15235326147) (lf 140202699579551) (lf 1711436585663037532)) (node (node (lf 6912548903) (lf 98966247473176) (lf 6912548903) (lf 6912548903)) (lf 14832771277) (lf 56631493189671) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 3342663) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 483379) (lf 136354475212896) (lf 483379) (lf 483379)) (lf 9076798002144061571270) (lf 132507057823917)) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4094124061) (lf 139103322218715) (lf 811059)) (node (node (lf 6375612447) (lf 14630838362) (lf 6375612447) (lf 6375612447)) (lf 43435608825923) (lf 12986944728738332016672) (lf 210015244632158)) (node (node (lf 58827831894059) (lf 14362001448) (lf 58827831894059) (lf 58827831894059)) (lf 14966989007) (lf 8121016393) (lf 3178773))) (node (node (node (lf 1695919) (lf 3424599) (lf 1695919) (lf 1695919)) (node (lf 4228177943) (lf 138554169589866) (lf 4228177943) (lf 4228177943)) (lf 66526426767385) (lf 69826572574823)) (node (node (lf 84628054252200188107210760) (lf 57349) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4228341791) (lf 53332690034775) (lf 17114800375)) (node (node (lf 1318945) (lf 17046757502) (lf 1318945) (lf 1318945)) (lf 4899528713) (lf 6778806307) (lf 9445881521099733975230)) (node (node (lf 3288703019) (lf 126455917625396) (lf 3288703019) (lf 3288703019)) (lf 101553901350691461298487312) (lf 59930565173291) (lf 3244315))))) (node (node (node (node (node (lf 155655) (lf 3178789) (lf 155655) (lf 155655)) (node (lf 7315267629) (lf 139650057355316) (lf 7315267629) (lf 7315267629)) (lf 1728595) (lf 13355938164705535475786)) (node (node (lf 401425) (lf 3391835) (lf 401425) (lf 401425)) (node (lf 1396149973103722518) (lf 138555109113976) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 136904298930391) (lf 61030076833839)) (node (node (lf 6789122479188201341064) (lf 10201636888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8523341871) (lf 69825498701911) (lf 16577781975)) (node (node (lf 6509830169) (lf 12080021521) (lf 6509830169) (lf 6509830169)) (lf 50032947060803) (lf 7181459491) (lf 141304359002353))) (node (node (node (lf 565253) (lf 3244337) (lf 565253) (lf 565253)) (node (lf 4228243495) (lf 15435874376) (lf 4228243495) (lf 4228243495)) (lf 14832836819) (lf 9224435015574619766954)) (node (node (lf 10403094675) (lf 3424615) (lf 10403094675) (lf 10403094675)) (lf 31339638497305) (lf 12765570287955625000986) (lf 140203773485287)) (node (node (lf 102815008776339) (lf 15301910628) (lf 102815008776339) (lf 102815008776339)) (lf 1441185969645944864) (lf 123710025162959) (lf 16980598971)) (node (node (lf 15235113123) (lf 15704342545) (lf 15235113123) (lf 15235113123)) (lf 5436448843) (lf 107598678076771388835266596) (lf 3187075))) (node (node (node (lf 630801) (lf 3506491) (lf 630801) (lf 630801)) (node (lf 7583703087) (lf 125358956118106) (lf 7583703087) (lf 7583703087)) (lf 1761367) (lf 132507057873125)) (node (node (lf 12147957909) (lf 3424627) (lf 12147957909) (lf 12147957909)) (lf 11584825526706189451290) (lf 53332555817037) (lf 141303419363565)) (node (node (lf 6241624093) (lf 327687) (lf 6241624093) (lf 6241624093)) (lf 8338874188302428700867) (lf 9371954918370892693662) (lf 14020088509751603462204)) (node (node (lf 95668720124038) (lf 123155503644696) (lf 95668720124038) (lf 95668720124038)) (lf 8707854109071898132676) (lf 1071983720075411622) (lf 3244301))) (node (node (node (lf 647199) (lf 3457357) (lf 647199) (lf 647199)) (node (lf 93089501971846011145191444) (lf 131956697071716) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 9076798001593970114710) (lf 9298240007368016167116)) (node (node (lf 963857191877664902) (lf 3441021) (lf 963857191877664902) (lf 963857191877664902)) (lf 68723570860077) (lf 139103053766861) (lf 2023635)) (node (node (lf 6375858207) (lf 15435874311) (lf 6375858207) (lf 6375858207)) (lf 56630687883331) (lf 141302345474265) (lf 141304358953151)) (node (node (lf 102815948431523) (lf 15704342568) (lf 102815948431523) (lf 102815948431523)) (lf 16040714439) (lf 7584129065) (lf 3162391)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11879686315) (lf 123157785346106) (lf 11879686315) (lf 11879686315)) (lf 6107586627) (lf 13355938164155175485482)) (node (node (lf 1450129) (lf 3277149) (lf 1450129) (lf 1450129)) (lf 3825639465) (lf 15101272217) (lf 69826438291503)) (node (node (lf 7969822190145161560200) (lf 12080685108) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8523341883) (lf 52232909938767) (lf 141303956299993)) (node (node (lf 725166411895472272) (lf 589841) (lf 725166411895472272) (lf 725166411895472272)) (lf 58829979607107) (lf 15369789635) (lf 141304358904033))) (node (node (node (lf 73735) (lf 3424565) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 16912449608) (lf 11879702699) (lf 11879702699)) (lf 14832787605) (lf 68727060930667)) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (lf 8120639529) (lf 122610379350219) (lf 140203773485231)) (node (node (lf 837756402579759250) (lf 15704563818) (lf 837756402579759250) (lf 837756402579759250)) (lf 5033746499) (lf 140202833862815) (lf 16846250203)) (node (node (lf 29140078370853) (lf 16643981329) (lf 29140078370853) (lf 29140078370853)) (lf 7315628109) (lf 15369781444) (lf 3260675))) (node (node (node (lf 9887797121271134814212) (lf 3408193) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 91882494582086001678942224) (lf 136354072559706) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 103366625961301253300994070) (lf 139104127639781)) (node (node (lf 1677910035) (lf 3375481) (lf 1677910035) (lf 1677910035)) (lf 137451705688234) (lf 68725718605853) (lf 1085498367919390896)) (node (node (lf 10805813397) (lf 12482723847) (lf 10805813397) (lf 10805813397)) (lf 55530505183301) (lf 53332690051153) (lf 1153060609606910172)) (node (node (lf 26940786663433) (lf 131951596797976) (lf 26940786663433) (lf 26940786663433)) (lf 7449731147) (lf 7584145509) (lf 3162383))) (node (node (node (lf 1433745) (lf 3211601) (lf 1433745) (lf 1433745)) (node (lf 93091568025196665124454420) (lf 128658296356966) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 53332287348761) (lf 9298226494919463764140)) (node (node (lf 31337759301653) (lf 3359103) (lf 31337759301653) (lf 31337759301653)) (lf 8389107757) (lf 15101304989) (lf 137455464104146)) (node (node (lf 14966595743) (lf 16107044871) (lf 14966595743) (lf 14966595743)) (lf 127008023044291) (lf 9445746397716005126304) (lf 140204578824415)) (node (node (lf 129204361715875) (lf 17046683688) (lf 129204361715875) (lf 129204361715875)) (lf 53331750412365) (lf 8121098313) (lf 3375385)))) (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (lf 1794259) (lf 130307900137643)) (node (node (lf 1812111379) (lf 3375457) (lf 1812111379) (lf 1812111379)) (lf 466969) (lf 1794139) (lf 140203907735787)) (node (node (lf 50031738740763) (lf 1089608) (lf 50031738740763) (lf 50031738740763)) (lf 8523341855) (lf 69825364451359) (lf 140754200477912)) (node (node (lf 2885984291) (lf 14630469649) (lf 2885984291) (lf 2885984291)) (lf 129207314784459) (lf 15504007331) (lf 141303956250849))) (node (node (node (lf 1122439) (lf 3359031) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 125358687682646) (lf 11745452199) (lf 11745452199)) (lf 14564237461) (lf 68726792478797)) (node (node (lf 10182836931262867980292) (lf 3309935) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16644513972) (lf 121510733373595) (lf 9372026984762365821102)) (node (node (lf 2214830107) (lf 16644087928) (lf 2214830107) (lf 2214830107)) (lf 13356277955) (lf 140202699612367) (lf 2072701)) (node (node (lf 1368103) (lf 17046683665) (lf 1368103) (lf 1368103)) (lf 14832738507) (lf 6913024039) (lf 3416479))) (node (node (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)) (node (lf 3959857203) (lf 126458870415456) (lf 3959857203) (lf 3959857203)) (lf 12617996332616565440534) (lf 139104127639725)) (node (node (lf 5838675991) (lf 3473785) (lf 5838675991) (lf 5838675991)) (lf 1126004372998013082) (lf 12839492372788972978204) (lf 958563)) (node (node (lf 2214846491) (lf 14362001415) (lf 2214846491) (lf 2214846491)) (lf 15369609413) (lf 12986944728738600517712) (lf 140754468831452)) (node (node (lf 89462576903014139050622984) (lf 12080021544) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 100949364644900102929465414) (lf 8121098343) (lf 3293455))) (node (node (node (lf 1695879) (lf 3227987) (lf 1695879) (lf 1695879)) (node (lf 12349513876) (lf 139653412798566) (lf 12349513876) (lf 12349513876)) (lf 66526963769417) (lf 69826572574827)) (node (node (lf 48932092846101) (lf 3473791) (lf 48932092846101) (lf 48932092846101)) (lf 1564735) (lf 16980353181) (lf 8389566565)) (node (node (lf 12819095703) (lf 16912449543) (lf 12819095703) (lf 12819095703)) (lf 1035945575395639430) (lf 6913040483) (lf 140203773386943)) (node (node (lf 1053937981860438178) (lf 119858847760436) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 62128917192781) (lf 1925227) (lf 3522841)))) (node (node (node (node (lf 1089541) (lf 3440943) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 14362001480) (lf 7449485359) (lf 7449485359)) (lf 14430134467) (lf 9224444023324234498250)) (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (lf 8120639513) (lf 52232909905947) (lf 132507192058063)) (node (node (lf 120407194837147) (lf 14630821978) (lf 120407194837147) (lf 120407194837147)) (lf 139650795946142) (lf 123710025195735) (lf 140754200232120)) (node (node (lf 6644097059) (lf 15301640209) (lf 6644097059) (lf 6644097059)) (lf 981897982156300482) (lf 1876069) (lf 1157564759124345056))) (node (node (node (lf 40134926082057) (lf 3522871) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040452263) (lf 136353804124246) (lf 16040452263) (lf 16040452263)) (lf 120960776290452) (lf 68727060930605)) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (lf 32439015923739) (lf 9224371956933029609626) (lf 7584211053)) (node (node (lf 2214830101) (lf 17046741118) (lf 2214830101) (lf 2214830101)) (lf 13624729795) (lf 9371954918371161194702) (lf 1711436585663037500)) (node (node (lf 6912532515) (lf 102264782405656) (lf 6912532515) (lf 6912532515)) (lf 15906513101) (lf 13208364209366475784230) (lf 3547567))) (node (node (node (lf 253969) (lf 3375433) (lf 253969) (lf 253969)) (node (lf 417827) (lf 138553498501216) (lf 417827) (lf 417827)) (lf 8191327264458147414166) (lf 139104396091597)) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (lf 8389107771) (lf 123709890977949) (lf 679987)) (node (node (lf 2080595991) (lf 15033171975) (lf 2080595991) (lf 2080595991)) (lf 47833655337027) (lf 12986944727638820388896) (lf 210015244632126)) (node (node (lf 58827831861283) (lf 14630469672) (lf 58827831861283) (lf 58827831861283)) (lf 13893198023) (lf 8121016361) (lf 3195157))) (node (node (node (lf 927837191354318982) (lf 3490135) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11437260579666500304918) (lf 139653681234026) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 12691900403601495359512) (lf 69826572574799)) (node (node (lf 84628054252200188107194376) (lf 139269) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 8523341883) (lf 53332690034767) (lf 16712130791)) (node (node (lf 2214846489) (lf 10200743953) (lf 2214846489) (lf 2214846489)) (lf 5973352521) (lf 7181492323) (lf 9445881521099197104318)) (node (node (lf 3020251173) (lf 128654940913716) (lf 3020251173) (lf 3020251173)) (lf 132506252353743) (lf 59930564976683) (lf 3277083))))) (node (node (node (node (node (lf 548871) (lf 3227941) (lf 548871) (lf 548871)) (node (lf 4094009381) (lf 12482838586) (lf 4094009381) (lf 4094009381)) (lf 6107619411) (lf 13355938164705535475754)) (node (node (lf 663569) (lf 3440987) (lf 663569) (lf 663569)) (node (lf 1396149972701069334) (lf 139654620758136) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 123709622509721) (lf 69826438324303)) (node (node (lf 7969714099905612644488) (lf 327685) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8523341855) (lf 53332690001951) (lf 1144050661371723990)) (node (node (lf 87046200935750735069642768) (lf 12080783412) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 58829979623499) (lf 106993846205060452603936802) (lf 141304359002337))) (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (node (lf 7449468967) (lf 15704342600) (lf 7449468967) (lf 7449468967)) (lf 14564352197) (lf 9224444022773874507946)) (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (lf 66524279119913) (lf 12765570287955624935450) (lf 131407411994831)) (node (node (lf 120407194820755) (lf 15435874309) (lf 120407194820755) (lf 120407194820755)) (lf 1441185969377509408) (lf 140202833862871) (lf 17114816747)) (node (node (lf 124256223805603) (lf 15704662122) (lf 124256223805603) (lf 124256223805603)) (lf 6241755211) (lf 130307497681093) (lf 3195139))) (node (node (node (lf 630789) (lf 3522875) (lf 630789) (lf 630789)) (node (lf 3288703017) (lf 126458467762266) (lf 3288703017) (lf 3288703017)) (lf 48934106587159) (lf 139104396091627)) (node (node (lf 12147990677) (lf 3506547) (lf 12147990677) (lf 12147990677)) (lf 11584834533905444192282) (lf 68725987057755) (lf 141303419347153)) (node (node (lf 10805813403) (lf 1105960) (lf 10805813403) (lf 10805813403)) (lf 1613893) (lf 9371950412022486253726) (lf 141304224768237)) (node (node (lf 126455515504774) (lf 125354526933016) (lf 126455515504774) (lf 126455515504774)) (lf 6376005711) (lf 1108012517094375590) (lf 3260685))) (node (node (node (lf 647215) (lf 3490125) (lf 647215) (lf 647215)) (node (lf 93091568025198314593337380) (lf 136354743648356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1777753) (lf 9298240007368016167084)) (node (node (lf 963857191810515078) (lf 3473789) (lf 963857191810515078) (lf 963857191810515078)) (lf 4094074925) (lf 139103053766813) (lf 2056419)) (node (node (lf 86441664369572614550798358) (lf 15436144742) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 56630687948871) (lf 9445746397716005191888) (lf 141304358887647)) (node (node (lf 129204227498147) (lf 16107044904) (lf 129204227498147) (lf 129204227498147)) (lf 16040845519) (lf 8121000009) (lf 3211543)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 15906218155) (lf 125356808634426) (lf 15906218155) (lf 15906218155)) (lf 6107586579) (lf 131407546245323)) (node (node (lf 1712273) (lf 3342685) (lf 1712273) (lf 1712273)) (lf 3825639449) (lf 16711884953) (lf 110620845065368920025317422)) (node (node (lf 1269787) (lf 12482723845) (lf 1269787) (lf 1269787)) (lf 69823216705583) (lf 69825364451415) (lf 141303956299961)) (node (node (lf 1008894837821505680) (lf 1187912) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 12175328513094859710530) (lf 15369789603) (lf 141304224751857))) (node (node (node (lf 188423) (lf 3473717) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 17046683720) (lf 11879702695) (lf 11879702695)) (lf 14161584277) (lf 68726792478821)) (node (node (lf 29138736029715) (lf 3309933) (lf 29138736029715) (lf 29138736029715)) (lf 8120639513) (lf 138003676373211) (lf 140203773452495)) (node (node (lf 981871590655615122) (lf 16107044869) (lf 981871590655615122) (lf 981871590655615122)) (lf 6644359235) (lf 122610245099727) (lf 16846250171)) (node (node (lf 55528894308389) (lf 16644186232) (lf 55528894308389) (lf 55528894308389)) (lf 100344827939109294114947140) (lf 129757741859012) (lf 3293443))) (node (node (node (lf 1286289) (lf 3440961) (lf 1286289) (lf 1286289)) (node (lf 97318457409680) (lf 138553095848026) (lf 97318457409680) (lf 97318457409680)) (lf 12617996333166656897046) (lf 130307900350669)) (node (node (lf 47830433718291) (lf 3408249) (lf 47830433718291) (lf 47830433718291)) (lf 137451705688218) (lf 68725987057741) (lf 9445818464107209818288)) (node (node (lf 14832378013) (lf 12483354682) (lf 14832378013) (lf 14832378013)) (lf 11953940561512599404548) (lf 53332690051105) (lf 140754468946156)) (node (node (lf 3288670247) (lf 136349643374616) (lf 3288670247) (lf 3288670247)) (lf 6375989319) (lf 8121016421) (lf 3211535))) (node (node (node (lf 1695889) (lf 3244369) (lf 1695889) (lf 1695889)) (node (lf 93091568025198314593222676) (lf 131956831289446) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 66526426882121) (lf 9298240007367613317292)) (node (node (lf 48929945346069) (lf 3383707) (lf 48929945346069) (lf 48929945346069)) (lf 8389107741) (lf 139103322218701) (lf 8389599349)) (node (node (lf 10671579287) (lf 16107233392) (lf 10671579287) (lf 10671579287)) (lf 127008023109831) (lf 9445746397715736690848) (lf 140204310388959)) (node (node (lf 129205167055019) (lf 102266661453876) (lf 129205167055019) (lf 129205167055019)) (lf 53331750412361) (lf 8121098281) (lf 3408153)))) (node (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 136351925076026) (lf 3288719403) (lf 3288719403)) (lf 1728707) (lf 131407411962059)) (node (node (lf 3422724115) (lf 3408225) (lf 3422724115) (lf 3422724115)) (lf 991289) (lf 52233044189211) (lf 132507192090831)) (node (node (lf 50031738707987) (lf 14362001413) (lf 50031738707987) (lf 50031738707987)) (lf 140200551866543) (lf 69825364418639) (lf 140754200477880)) (node (node (lf 6644080675) (lf 14630920282) (lf 6644080675) (lf 6644080675)) (lf 120410416439491) (lf 15772442819) (lf 9482770506747171700960))) (node (node (node (lf 1237127) (lf 3408183) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 126458199326806) (lf 12819226795) (lf 12819226795)) (lf 14832672917) (lf 68726792478765)) (node (node (lf 10182836931263069331460) (lf 3342703) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 16644513944) (lf 9224371956933029675210) (lf 9372026984762097385646)) (node (node (lf 1946378261) (lf 16912449541) (lf 1946378261) (lf 1946378261)) (lf 13624713411) (lf 140202699612319) (lf 68727329366077)) (node (node (lf 2751782947) (lf 17046839422) (lf 2751782947) (lf 2751782947)) (lf 15906480331) (lf 7449927719) (lf 3449251))) (node (node (node (lf 1679517) (lf 3424579) (lf 1679517) (lf 1679517)) (node (lf 3557187619) (lf 128657893703776) (lf 3557187619) (lf 3557187619)) (lf 122610110881991) (lf 139104396091621)) (node (node (lf 5838659603) (lf 3506553) (lf 5838659603) (lf 5838659603)) (lf 4094124085) (lf 15101305051) (lf 958547)) (node (node (lf 2214846487) (lf 14362402902) (lf 2214846487) (lf 2214846487)) (lf 1026932878448541828) (lf 12986944728738600517664) (lf 2089087)) (node (node (lf 1400875) (lf 12482723880) (lf 1400875) (lf 1400875)) (lf 14027448523) (lf 7584145481) (lf 3326223))) (node (node (node (lf 1433759) (lf 3359063) (lf 1433759) (lf 1433759)) (node (lf 1482900) (lf 131957099724906) (lf 1482900) (lf 1482900)) (lf 53332287234073) (lf 62129856929871)) (node (node (lf 84628054252200188107210772) (lf 3506559) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 516155) (lf 9298167940976811278492) (lf 8389566517)) (node (node (lf 14966579351) (lf 16912539772) (lf 14966579351) (lf 14966579351)) (lf 1035945575865442438) (lf 7181475939) (lf 9445881521099734106334)) (node (node (lf 1053944579064430763) (lf 123157382692916) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 62128917192777) (lf 61030211084363) (lf 3162395)))) (node (node (node (node (lf 73733) (lf 3506479) (lf 73733) (lf 73733)) (node (lf 3154468903) (lf 14630469704) (lf 3154468903) (lf 3154468903)) (lf 14430134419) (lf 9224444023324234498218)) (node (node (lf 5570256915) (lf 3539297) (lf 5570256915) (lf 5570256915)) (lf 3825639465) (lf 52232909840411) (lf 132507192058031)) (node (node (lf 102814874558611) (lf 15033171973) (lf 102814874558611) (lf 102814874558611)) (lf 4094042145) (lf 123710025195727) (lf 17114833147)) (node (node (lf 6644129827) (lf 15302008932) (lf 6644129827) (lf 6644129827)) (lf 1053955576194228418) (lf 59930162520101) (lf 1157564758855909600))) (node (node (node (lf 79174032212100) (lf 3359035) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040583343) (lf 138552827412566) (lf 16040583343) (lf 16040583343)) (lf 118761350267028) (lf 68726792429645)) (node (node (lf 10537312403) (lf 3539313) (lf 10537312403) (lf 10537312403)) (lf 11584834534455804051498) (lf 9224362949183415074970) (lf 62129856946225)) (node (node (lf 6241394717) (lf 1187975) (lf 6241394717) (lf 6241394717)) (lf 14161600707) (lf 8265145767599913156766) (lf 1711436585662906428)) (node (node (lf 6912598055) (lf 10201137176) (lf 6912598055) (lf 6912598055)) (lf 14832738501) (lf 131407143297191) (lf 3383707))) (node (node (node (lf 385041) (lf 3424585) (lf 385041) (lf 385041)) (node (lf 417811) (lf 139653010145376) (lf 417811) (lf 417811)) (lf 9076798002144061571222) (lf 139104396091565)) (node (node (lf 118208171548823) (lf 3375485) (lf 118208171548823) (lf 118208171548823)) (lf 33539064504365) (lf 14832853197) (lf 1666395640378834994)) (node (node (lf 4228112411) (lf 15033491552) (lf 4228112411) (lf 4228112411)) (lf 47834058006599) (lf 141302345490653) (lf 210015244501054)) (node (node (lf 10994520702001000833058) (lf 15033172008) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14966972619) (lf 6912811049) (lf 3227925))) (node (node (node (lf 1187857) (lf 3539287) (lf 1187857) (lf 1187857)) (node (lf 1396149973103820838) (lf 136355548954736) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 15101272279) (lf 69826572574767)) (node (node (lf 88520954929301) (lf 1187845) (lf 88520954929301) (lf 88520954929301)) (lf 516143) (lf 69825498701915) (lf 16712130775)) (node (node (lf 6509830175) (lf 10201735192) (lf 6509830175) (lf 6509830175)) (lf 5436416009) (lf 6913024067) (lf 9445881518900173848766)) (node (node (lf 7315234859) (lf 131953475846196) (lf 7315234859) (lf 7315234859)) (lf 132506252353741) (lf 61030076801099) (lf 3522847))))) (node (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 7315234853) (lf 117660227125306) (lf 7315234853) (lf 7315234853)) (lf 5839151171) (lf 13355938164705535279146)) (node (node (lf 1187977) (lf 3490139) (lf 1187977) (lf 1187977)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (lf 136903762043033) (lf 69826438324271)) (node (node (lf 7969822186296669536392) (lf 1089576) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228341807) (lf 69825498701903) (lf 2039929)) (node (node (lf 123705863954585) (lf 12482723857) (lf 123705863954585) (lf 123705863954585)) (lf 58829174300739) (lf 15504023779) (lf 141304358969585))) (node (node (node (lf 1220741) (lf 3375413) (lf 1220741) (lf 1220741)) (node (lf 7449600047) (lf 16107044936) (lf 7449600047) (lf 7449600047)) (lf 14564352149) (lf 1941613)) (node (node (lf 14161240211) (lf 3441003) (lf 14161240211) (lf 14161240211)) (lf 66524279119897) (lf 12765561280206010400794) (lf 131407411994799)) (node (node (lf 120409073901723) (lf 15436128358) (lf 120409073901723) (lf 120409073901723)) (lf 1441184869865881632) (lf 123710025162911) (lf 17114816731)) (node (node (lf 29139809902627) (lf 16107044881) (lf 29139809902627) (lf 29139809902627)) (lf 6241787981) (lf 129757741859012) (lf 3219847))) (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (node (lf 7583703085) (lf 128657491050586) (lf 7583703085) (lf 7583703085)) (lf 47834326425623) (lf 132507057873101)) (node (node (lf 6641530511650192507012) (lf 3539315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015911211163) (lf 53332555816989) (lf 1153054011731837136)) (node (node (lf 10537361557) (lf 12080021511) (lf 10537361557) (lf 10537361557)) (lf 42336097181763) (lf 1843297) (lf 141304224768221)) (node (node (lf 26940786663461) (lf 126454038577176) (lf 26940786663461) (lf 26940786663461)) (lf 7449747535) (lf 1108016365720617126) (lf 3293453))) (node (node (node (lf 9961593105864873607174) (lf 3490127) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 93091568025198314593337364) (lf 138553766936676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 53332287348809) (lf 8855504637150434525356)) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (lf 4094074909) (lf 15101305037) (lf 2056403)) (node (node (lf 10805829787) (lf 15704342535) (lf 10805829787) (lf 10805829787)) (lf 98531217785703672605851654) (lf 8302034753247350751392) (lf 141304358887615)) (node (node (lf 129205167038635) (lf 16643981352) (lf 129205167038635) (lf 129205167038635)) (lf 8781650092566125297862) (lf 8120999977) (lf 3227927)))) (node (node (node (node (lf 1335431) (lf 3408169) (lf 1335431) (lf 1335431)) (node (lf 15906250925) (lf 126456320278586) (lf 15906250925) (lf 15906250925)) (lf 12470404365078690807826) (lf 131407546245291)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (lf 8120639541) (lf 136904298930329) (lf 110621361578709332299202606)) (node (node (lf 50029859676187) (lf 12483338298) (lf 50029859676187) (lf 50029859676187)) (lf 69823216705567) (lf 52232909938719) (lf 136905775325369)) (node (node (lf 1335331) (lf 14362001425) (lf 1335331) (lf 1335331)) (lf 129206509478091) (lf 15772475619) (lf 141304224751841))) (node (node (node (lf 319495) (lf 3506485) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 119861129461846) (lf 12819243183) (lf 12819243183)) (lf 14832836805) (lf 59930565189709)) (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (lf 136901614280857) (lf 122610379350171) (lf 140203773452463)) (node (node (lf 981886983818403986) (lf 16107217008) (lf 981886983818403986) (lf 981886983818403986)) (lf 6644392003) (lf 140202699612375) (lf 16846119099)) (node (node (lf 55528894341157) (lf 16912449553) (lf 55528894341157) (lf 55528894341157)) (lf 14027432139) (lf 15839568068) (lf 3326211))) (node (node (node (lf 1417361) (lf 3506497) (lf 1417361) (lf 1417361)) (node (lf 131953275027600) (lf 139652607492186) (lf 131953275027600) (lf 131953275027600)) (lf 12617969311018801217558) (lf 130307900350637)) (node (node (lf 2080579607) (lf 3424633) (lf 2080579607) (lf 2080579607)) (lf 1126004372998013082) (lf 68725987057693) (lf 1153054011731607728)) (node (node (lf 14832345237) (lf 589831) (lf 14832345237) (lf 14832345237)) (lf 13758931139) (lf 53332555800609) (lf 140754468946140)) (node (node (lf 3825541159) (lf 138548666662936) (lf 3825541159) (lf 3825541159)) (lf 7449731143) (lf 6913040457) (lf 3244303))) (node (node (node (lf 1302663) (lf 3342673) (lf 1302663) (lf 1302663)) (node (lf 1507509) (lf 136354877866086) (lf 1507509) (lf 1507509)) (lf 48934106505241) (lf 1957999)) (node (node (lf 18143619768329) (lf 3408255) (lf 18143619768329) (lf 18143619768329)) (lf 68723570810925) (lf 139103322218653) (lf 8121131109)) (node (node (lf 12819095707) (lf 16643981319) (lf 12819095707) (lf 12819095707)) (lf 963883583311200390) (lf 9445746396616225063072) (lf 140204310388927)) (node (node (lf 129205167022243) (lf 12080185396) (lf 129205167022243) (lf 129205167022243)) (lf 62128917192783) (lf 7583899689) (lf 3424537)))) (node (node (node (node (lf 1597603) (lf 3260715) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 138550948364346) (lf 3288719399) (lf 3288719399)) (lf 1728659) (lf 131407411962027)) (node (node (lf 5570207763) (lf 3440993) (lf 5570207763) (lf 5570207763)) (lf 3825541145) (lf 51133398278171) (lf 132507192090799)) (node (node (lf 10404224882845128286226) (lf 14362386518) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 140200551866527) (lf 69825364418591) (lf 1153058410315055288)) (node (node (lf 2886000675) (lf 15033171985) (lf 2886000675) (lf 2886000675)) (lf 129207314800843) (lf 15772442787) (lf 1157564759124410608))) (node (node (node (lf 1368199) (lf 3424567) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 128657222615126) (lf 16040452267) (lf 16040452267)) (lf 120960776290500) (lf 68727060930661)) (node (node (lf 99516071190675) (lf 3408241) (lf 99516071190675) (lf 99516071190675)) (lf 1531963) (lf 8191345281055680184474) (lf 9372022478413690945710)) (node (node (lf 4093878299) (lf 16912523388) (lf 4093878299) (lf 4093878299)) (lf 14161584323) (lf 140202699579599) (lf 68726792364093)) (node (node (lf 3154452519) (lf 10200875032) (lf 3154452519) (lf 3154452519)) (lf 14027432133) (lf 61029808365607) (lf 3482023))) (node (node (node (lf 1679533) (lf 3227973) (lf 1679533) (lf 1679533)) (node (lf 3557187603) (lf 131956428636256) (lf 3557187603) (lf 3557187603)) (lf 122609976533143) (lf 132507057823949)) (node (node (lf 5838725143) (lf 3539321) (lf 5838725143) (lf 5838725143)) (lf 4094124077) (lf 123709890977997) (lf 958515)) (node (node (lf 4228128799) (lf 14630469639) (lf 4228128799) (lf 4228128799)) (lf 1630279) (lf 12986944728738600452128) (lf 69826438225983)) (node (node (lf 58827831877675) (lf 589864) (lf 58827831877675) (lf 58827831877675)) (lf 14027448519) (lf 7584145449) (lf 3424531))) (node (node (node (lf 1695903) (lf 3408215) (lf 1695903) (lf 1695903)) (node (lf 4228325399) (lf 136355146301546) (lf 4228325399) (lf 4228325399)) (lf 66526963769369) (lf 62129856929839)) (node (node (lf 84628054252196339615170568) (lf 3539327) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 4228341807) (lf 1826911) (lf 7852564533)) (node (node (lf 14966841503) (lf 17046683655) (lf 14966841503) (lf 14966841503)) (lf 5436416071) (lf 6778806339) (lf 9445881521099734106302)) (node (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (lf 101553901283135817486237712) (lf 61030211084331) (lf 3195163)))) (node (node (node (node (lf 172037) (lf 3178801) (lf 172037) (lf 172037)) (node (lf 4228243499) (lf 15033172040) (lf 4228243499) (lf 4228243499)) (lf 14698569923) (lf 8781713157805590528170)) (node (node (lf 82814444134824463330082835) (lf 3342691) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3825639449) (lf 50033349713947) (lf 140203907735759)) (node (node (lf 120407060603027) (lf 15033475168) (lf 120407060603027) (lf 120407060603027)) (lf 1441185969646010416) (lf 140202833862875) (lf 16980599019)) (node (node (lf 11476983971) (lf 15435874321) (lf 11476983971) (lf 11476983971)) (lf 1053962173398221003) (lf 7315693637) (lf 1157563659344281824))) (node (node (node (lf 237585) (lf 3391803) (lf 237585) (lf 237585)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (lf 120960373522580) (lf 68726792429613)) (node (node (lf 12147925139) (lf 3359091) (lf 12147925139) (lf 12147925139)) (lf 11584834534455804051482) (lf 9224371956382669815962) (lf 7583965233)) (node (node (lf 4093878293) (lf 10200743943) (lf 4093878293) (lf 4093878293)) (lf 15235342531) (lf 9371954918371161194654) (lf 1711436585126035516)) (node (node (lf 88859811084653856798556166) (lf 117657945423896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15906480325) (lf 1108016365720846534) (lf 3178765))) (node (node (node (lf 647185) (lf 3457353) (lf 647185) (lf 647185)) (node (lf 3959840787) (lf 126459138850916) (lf 3959840787) (lf 3959840787)) (lf 9076770979996205891734) (lf 139104127590605)) (node (node (lf 118208171532435) (lf 3391869) (lf 118208171532435) (lf 118208171532435)) (lf 33539064504349) (lf 16980353243) (lf 2056439)) (node (node (lf 6375596059) (lf 15301640199) (lf 6375596059) (lf 6375596059)) (lf 56630687899719) (lf 141302345490649) (lf 1720444884026638398)) (node (node (lf 10994736874783114616866) (lf 15301640232) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 16040714443) (lf 8121098341) (lf 3277077))) (node (node (node (lf 139273) (lf 3227993) (lf 139273) (lf 139273)) (node (lf 1396149973103820822) (lf 138554572243056) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 16711885015) (lf 69826438324327)) (node (node (lf 101715094462613) (lf 1187973) (lf 101715094462613) (lf 101715094462613)) (lf 516127) (lf 53332690034719) (lf 17114783975)) (node (node (lf 2214830105) (lf 327697) (lf 2214830105) (lf 2214830105)) (lf 99135164195684672269221896) (lf 6913024035) (lf 9408965512754617893054)) (node (node (lf 3288703013) (lf 136351522422836) (lf 3288703013) (lf 3288703013)) (lf 1008921229322190992) (lf 61030076801067) (lf 3178785))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf457684f715f224e43c0852f126a2464174826c95f30c043ae48fb86be140c5b988f995ee1122469c8d110f12246476887490b7123438c47f180362bbc480401b81a6006a3dcc4e90e9d1ede2c486ea8d130ba449a45b585b60afa1e3c3c5078d006e59c893116a20324067889100350fe62d68045886a09d200dc29b122a23f400d86df0dc61c0c380892512720c0402286ef0dda248449a85b502f2060c48e847d09d215a42b784370e96148c1a986550801011648a804511f6008c00f801d0e1223e446588d311aa1f2c3de87b70f721e8c475885f0fe221a43ad875d01f619e434484f7030624741fc847d08b60d5c5b6401b8536245400f801d161224d457c885b12721c74598891d030603ec3f887b911aa006a42dc4110dde2484011801d060216d40bc818316222474475847d09d21ef4488845f0ade216c59f45b5853616d257cc29b122a007c00e8b0d12722dd457c80fa961b0a6c48a801f003a0c0438488cb11aa1ef43dc88eb0fe22c4407d4b098536245400f801d168623543dc87f101f6060c48e8b0d161224e259fc35707d20dfa586c01d003e0a6c5a188d50f721fc407d8183123a24541808b0c91232ce4498891516a203245aa893511221bbc4908b41030624743c88b3e96832ce4498829b16a203242da8b41127116d600e801f01f61fac3de88eb06022d1c3ad81b30b6a19bc49287031713161c2e04891926a0a6c00f801d0e12232c46a87bd0f7223ac3f880fb030624743c28791127224b4180875b0cf224943818b108fab22443d8c0670f621f525aac01d003e24c414d8b4311aa1ee43f880fb0306247446587bd11d62454594893906022d545884b3981a62ce25c3c2e1057d2e161fa855896bf10645af4b398526245423f8b39169224525c1c33306e12ce648a86fd16a2032400f801d167224e43c48781123a24d40c180fb0fde1ed444b8aed09ee14bc2aa84c512312ce61808b3897031a243ac4b7f8e561baa59ccb51003e00745bf89390f121e1c48e892d030603ec3f787b5109a2ce41924b7f922a1bf45a880c9003e007457684f712222dfc07d8183123a1e4c49685ef12092dfe59b87ea96a3034c5a84b7d8cae01625a8cb51126211e44884b558e062d544924b7b8c861b2a5a8c91516a211945a44b79953a1cf25a8c90516a224743c9892d16ef17bc4884b758fe21ee446a870896bb19543a6465b8cb62d7254eca9d10552dce281875c96e314dc5b7c6ad0ee92c6e010801f0de22c6a5b6c37f12212dae3ac8b6995fa224a5b3c23900f52d963da889696c72d8442543c7878e1d625b0c8e110512d7e28d845c96bb197402c4b5b91361fc25a3c01f003a03ec3f587f10f7a1ee441988eb11aa09f43ae86d709ee1c245a34b5988ca1c4a5abc6df05992d562ed89048b7719fc2dd4b53906623b44244b5188ea24425a7c7b5119d2d3640f87f591b21fd25a5c8cf11a221325a4c6fd0e252cb63ae83d10eb5006e47e801b0e121bbc3a6874f165a24825a3c931168b1bf45764b438dda1c225a0c7810f0624c459fc92d0bda241259ec06702321f343fbc8db0fed2cee37887089673092448243cf88920f3c3ac4b378f7a23ac3ae46bd8042007c1748263104e20a441587bd0f661ed4475884b11c61d6c18f86bd0e752cd639182cc96670b6c39e4b318dda24d4597c4e90e3a1e143a74b2d89e213cc595c66100b12ca63808b08964f1a643bb4b25919a2c8e47088de96432bf44134b1f88fe1c6258ec47f0e2d2c6e129826895f32c2457c4b198042007c128826904fa2c5e5588826962b1c8425c4b1389fa1d72588c411030624743ae847d161f13dc22e4b038a62118a47cc8fb11f21c2446587bd11d61d743ad83d116052c3646587bd11d6104423e845d09ee14943ae8938961719bc2e04b098a4a104423e845c960b104c5824b07873212fa582c4d509712c0e345806690631eec4184b01919a2384414826895ff232c57ec8ed11d509b6262873c84c7098c36b826c95f70af441ec7bd10792be60c1891c95ef21e446888f095eb1a643674ad195a220a2579c7930e25205e458881695e3094c170826495df030c157827095db104423f845c95d7094447588f10f7a1ed44138849106e099c19080e904fd2ba62d585a9077e196402c4add87c62b72573c6af07c601ea572c1ef0c492b8e348862495c31bec3754adf8aea18b43014add847a01ea56dc6f90f0e1dd256cc59300312a9637a8aa495ab162c56a4ad78ce2294a56ac58d003107860f082ce95a716343754ad191c22332567c1bb037a2a86550800a959b1c0418b85390efd2b2e069827e959306e413e4ac789e20162562c31705992b0e16687710dd52b063d9882904cd2afe37f8abd8b1e1baa271c4e300b12aee3e68ab980961e9e3d387c0956f1e840054ab58b2a165c00c4ab38016012c3d088d90f7d2ac64768832955f1d44329c6530ca20162556c3970a6612d2555c6f104c92aa6185875a954f18dc552c2e90e752a8e1ca83429543019c3d288db0f992a7e3e68066953b1ed44714a9b86720cd430d4a99852a1c2254bc0bf04e92a562c38a50952703140618059052625f2548ca8f146211cc50d4a8f88d211b450f4a8d951a299453785cb14f92a365468a5f0ba6298a546c5cd0bbe29b2545ca3308d22942544c0270146051c095806900b1) (ReplayFast.packedGroup 6 0x1ca4255806b00d2013c026877f05960b34258812d014e004c3de86ea896312c409486eb00da01ac49e88ff15b22ad435848338e0211723dec61703e512ae25589ad186e26a46128c1917ce264427b84c100da01a4419855d0ed21d844cc853d095e1ef4233898c8f7b26c46078b59112622543de87b310ea237c629897d17de1b5461c4c538112021c157848d1865303e4d889850dea30e446f87b3112a2d662a983f5131920ce5f38991183212ac4d686f9184a26c427b84c100da01a46298b590e261c54246848918a20a1c4be89990a7a1b6c06981830e4e12bc2aa8893112a1ef43d9883311be09fc59982f3181d2d6625589ad18321be45ac4c538daa2d643898c51891a12244be8999189f060c5f78c4b988e1552561c6270b511db6170873c895712ac46f87b3119a30944d886ed17ce264414a8c4b0e1112ae61289b10dda30dc4d48c19098201b40348051009a2ccc4c487290e72189c31b862b133a26942c484ab0eda186c1cd8015082a04b4561476d8e521db43b986eb014e0b32255c41309561bac3b6861a986f30944d88c1917ce2644260806d00d230dc2ae87690f0e1d844cc853d135a11a425786ed052a2d0c46687b311be30e2626c2ad12f930de61b8c18989711b44c64c37986e1a64624c9a1188a2602623c891112531162ee898c986f023404586ce984b2f9c036806909be13a429e4c1997ce01b4034854309aa151258ec6fd16392f9e61b8c19184a26c44da84f7098230545f389ac985f02340458c2e97cf2f9c376808d0116237439c86270da2310e61189a8982b1bf460a4c4180d224f407f80a101c130fe39e81ad187b23a44188264986f30644da8c25136213dc260806d00d215744cc8541095e12b461b89ad0dfa11fc61e86f5130a1c64157897d15f2060c47587bd1126155423a898c987b26c461dc9b500d601a418d8af911d61ef446e8c398e7a0b6c6074c379832157461287070f3130d60448087050e0a3c14d898512fa1204619c0c3021530c6586873c985f1b4436786270cde30b639c8c2b961a1d62614c5550e7a309e5918894984b01b403484df09d2150260cc525183226a402680510a5e13d460b89ad184717ac4c64c218b2e1baa60fc3f508e6154a60bc781182d307612882649837039c1584c19809a0144292852f09ea2f7c02680510a4a14bc27a8655133a30644d68bad0b9a268215ac2b301860ad260cc04d00a2149429784f50f06305e3808c1588fe1c4a609c61705a53046046808b0d9e1d243654c0f859a2622606c1830aa9302e1fa855298130c0457c8c0784fa30164788c0391a220da451c8d11145300632286b697ff21ec44d883897fb21dc47088c095b324f447f859115b12fee0448087050e0ab4084897c97f317344ce4b6596ca233a5fbc3010505029e034804d014e04b258bcb1704fd2fd6339875897e7137c3a74bf18f7a21d45f74bd397a626a25f7c0d308992fb639084d90e9d2e160c18b8497d70ab45f4c70911962f9e3de88eb15f12f96156870897c70e7425f4be185f62c4a5efc71d17bb1e0c3a64bdb91ee214619087bb8f7621425ecc5030eb12f5e394877697ab096413f4bd38bc626025e8c6ef17912f3e13e81c7063d2f362f389809797101c3d14bc98c5a1cea5e1cbc313012f1e41988ed0fd52f1623f8990978717a44c647a591b61e925e0c183064d2efe0c08abb9576019a5dec357089d19ae046808b00a2013c34c8bad0cd61b2a102c20503fe0c9a5ddc25104fd2ee633f8b30976f05f417f8324976b02bc1334bb385aa0c825d8c43104e92ebe150825305aa2aaa5d6c08d01161e0c57a47bf8f7e012a5d5c9b50ce626a25d4c47d13212e9e2f88980956f1ecc46f8aa48f471e8c55b4ba586be11225d1c2e90e792e86033868d0fa6223c4594b9f83ae076c25184a1022204541c5838515652e7620984b897371d3c3a684f30cb52e662b9857514de1a4453b4b9787760edc2d34b958d3a07042e04b4786da2d1a5c9c01706d616fc2e2869d03852dd65ba8b9313ae178c5104b938bde17844ef4b918d3a1b3a5c7ca2d0bd229a25bacb7514c52e3601489130bba17a44938b4112452e2e151803b01f52dde23f8a3e96eb289c2f489e496db2db451185e913c12db62e785d113ad139638e8721150a13f452544e389ca138a5aec6990b7d2d5617a832096a31bc4150870890bf22ec42f4b478d3616fa580c6f10042007c1288b010e112d062c385aa967f030c13a4b3986162dca598c3010eb52c6624687128fe30abc38a427984f20a243f84b118e722c3657e88dc8fe324c43f8890884f324c43f8890904f22c3437b86f5124224d400d8901091a241438986df0df624942eb8b5d12592c3600d89010fe22424482848d0e261bec37c8925127206e41808b188d7b1a4c56d427992621fc448482790dea24d43c686bd125920a62d38749086d1ed631386c08d7b2ddc482427992621fc448487b504f224743c787930f1224d4496893906021af2344c7bd11d62dca13cc7f11212008400f825104d2209c41487bd0f6623ac407884b161224e44828021003a1e1c496824903a609e43c08689063d2c262818af88f6b24c448a87f112120324010801f120a09441348827105220ac3de87b30f6a23ac42588e3161224743c787930f1224d4496893905d20924180831e9613)) (q (ReplayFast.packedGroup 6 0x308c4d4866b0da21ce447188d1119e013426a87b313311b46046808b0c4e1b42635c5870dd52dee5bd899c8cd719ac383804d09aa1e6262ac8e3180609fa608c0bf04e120ee429883a9817135402646b5802a02945f1466b984626a4046808b18aa268434c86cb0cd6190c35a466b8cd6161c0268c018e4e1c0420c86ea91ff1c0c00a836b01c2118a41bc7030dd50dde26f804c84ef1e0c34c86ff18c1013641b837711fe01344da86f90e250136026875511fe09dc1bb8c0b13522f34046808b00d601b46088c010da131a623a855489630a1c2584c0b933a2f342e589a0979b1bec38948ff809a09dc4ce8377095623fc028878d13522f344c884110dfa2bb45d684590b9626841b58355188210f25e6c04d09d226644ca8781136a13f43c689a909822f344c68bd388ce302a5e6c899113623d45844bad8dfa1c62026c4ab011a0ddc044804d00a213d42b68277175a20de41b89ac975b26743c98bd2906f09dc35acbcd133912c65d6831e84ef0ddc255808d0112013402886b509ea15b425883770d6a013402884f5136209dc25584c1106e313243cc8e111be315a41bc411011a02242b6806b00d224f43c986fd15da116406488370dae1bd44c28c5310f2161c38c828701c20c0413f80131076070c42985c111ee19bc3ad487980d224f40368371002a038241bc9a910f2262441b81a31876269241bc0c9135220dc1438718987716245fdc72d0dd520de46e88ed11d6238c468883706020a0c3ad81b30cde19cc33c89a5134216242e0487981920bec59988e311ba2344476883711d61d6c33786730cf226944d085890b821c640d98287050509de255808d06ee022402680510d6a13d42b68277096312c44da4277932a2644255808d06ee022402680510d6a13d42b6850d04ee26b43c989a917f6237447688eb0eba2fd417d887897f712ac04683770112013402886b509ea15b413b89ad0f2626a44d88995132210142868c6909822ccc0d188799876262213bc3770d6a26544d88991080a14344c6846d04ee23c44688879119e11345a180c917f509de35a899513622644202850d131a1d743ac82fb131231ac4688879119e09da635c6b5136226544c884050a1a31a4260888511c6128439c85f5187726943968c3a98d31b5c37686f5135a2614629897d131a11bc43a427788da113413b8b42987726444ca850d0eaa101435a89b109822be447888ef11a2238441b8883094604341808c3a98af0ba437a873c987730ec36b86ed0dea26b44c28c5312fa0a4c56546b58d6a315c60889a898cf10145d24c57931a315c632c5eb1359318638e8774917322ec45c4c5798c2315c4d483770e261d246078c638b0e16a2630cc5718a326a460fc6fb181f26842ea898c8d6b0ddc6288c1f0d6a26b460785a898bb1e043894c0f80d601b43a4864b0d661ac437f87128d6b314460f806b00da1ad43258c0f0d65307e035806d0b12161c35846b598a226a433789950d6a26d426084e9133213f43ac88eb11da224c60f898c8d6b169c38e86b513421bfc21486ea8d6b01b4628806b0b621ad438e89a906ee2654255893d098213a44cc8c5d131a16b45c1842918be264420284f906be307c623844898bf1c0422c4c5d88d2264462dc70118b310443754c578caa0234045878d0da131562ec898c98a31954046808b0da21e34626c9ad18732e9c4c64c19882211623bec65517bd0dde1bb877d17512fe638087748efb0ddc3be848913592f9e47081d5107e0af247cc8f90eb121d6069829317de0c045ff827e8f9f1f3c033477d932a21d428689b506ee158c4c6808d0116310c3be86ce956b16242d6477d8d3217644d0477b8ef61b7c3be487586ee21d42458c4c90eb0ddc55a846510ea1c225d6c249130121d64ca840508ca232c476887506ee122c5f7897c956b1bb427489b086ef26540268051133213d45fc848d131a26b41bb8ab513690dde24689ad090226444c68be70982119420284f906ee2eb43ac437791e223ac46888ed10f2224c22483770aa52fe64cc84c117f226b423f8991080a13e460c4c37912e3096468887917dd306623f899108ca31425fccbf9136a303e55a898c97f325f44cc8465098213f44c68c0d1132226c47a84fd0eb219bc6088be78bd626a25d6c66f18212e8e5b4855496b30a9c59d4ab58bb217ac4d08bad13511d9e44d88988ec701a449e80c3017e0382053c051009a029c27a84b18f121e2c62189ac814f135405341a38c561ce2053c0a70ec61ca420986eb133226c405387670e5212ac2588adb135a0a5437681a30f671c24239898c834726c4376841313321ca4260893d11fe23343d988df156a269439c862d133a068c2c6858b05a204a400c4ab5882612ac49e88ff156912c620984ab127a23fc4d484b1156b2ad409484bf15ab186416844b1882612ac036805109621ef600a812917c512c649e88ff15b226842e58ad51339029e39484ab00a2013405387810f0e1be43c4877f09ea12c416644b388261baa1fcc2cb0c2e1baa053c7290956014402689ad014e1e0c3c589b1133213d420983f90d261dfc37086ff059a2684259861b0c862fe21fcc7290596068e4d286ed098201ac02781f303461bac3808991052a11a45a188cd0f66237c39c8ba30c4e18b44c283f91339029e4d689a9014e1bfc2e989a0814f) (ReplayFast.packedGroup 6 0x6244dc9690031223e4a880189113252400c488792820062441c965003122064b0801890ff251400c487b929a0062423c959003101c6038801880df01bc00c40398072006201bc037003100ce019801880e701cc00c4035806a0062025c8470095002e423800a80cf223c03347ad911e1eb23f0c88f0fc11f1645887c48f5f22c43d747ab91621eaa3e9c8c90fa51ea646487a890e7232443f4805919220123f3c8c90fcd1f7646487dc90e3236c455486791b62222430c8db10c1204e46d88128fb7236c3ed440f91b2103a408c8d91021202646c88088fc723643f147fd91a21ff2198c8d10661027e468809e90cb2384460486391c2220a41fc8e1107d1f5e47687d690a723b4440416590a60592422c85310891fce42987f287a7226c1e947d191361f4242ac89b110d207644d887a875b22ec1d646dd918e1b7240dc8c50db91ff646186dc8faf22fc36e4585913e1612207c871081d1f4e439840e87a7219c1e943ad90c60eb23e8c86507590cc642a83308453207411447c9903608a20b2c7fd02c9027e3eb809e80cf1f4c03347c58fa2019a025c7c900951f0e3e1804a8f5f1f14025400b8f5e002a3d6c7ad00151eae3d5800a8f531ea40054ae58b2e1cb45724aeb851a2baa567c01117252a4e0178ace91ff004447f47bd88421ef2013c02715252a9e3798aa699531cb416547a180421e8263ec6f519512f5e37a8cb097931bcc5e445bb8af616ea5cac6ff17ad1db637a876c9707164c5ca4b01851e2c025a8c46916a12bc614a8b4295cf1bd45784ae380722b9a06cc02d01b10d9e2c78ae28497020c125418581020612058c01f016102ce00f80b2836300840d841bf805e06fa1a6c03106cd008e011834c955b1cac55640b5803e02d21fbc08507ed2afe3928abe95db1bf457643bb811a0eea35ec7250d792b7601c8b8286df00e41b7437380720dca1bac03906e90dc601c8370807b00cc01e4acd8e522b321ffc08d07fd10060468400818f009c063424d81160932127c08b049d062e044818a86ab00e456e40e1806a0382071c03501c5071601b81c4838700dc0e140e5806a03920c6c089031900a60148354986b0ec461a4c7b98fa31ea5dec28304fe06cc36d8bbd0b8d1e862b9857d0afe002c0d887a111b2200a65fc183053e0c825ebc69917ad22a645d88a8997732ec3844b478e062d1a65ec613097932be132882b91a220aa452c8e111491f3637c8bd68f8332c434280670f9a236c3e08caf0c6a18cc0254cbb91be233265cc171059932de323864900b132d60f382ca8f971f2c0334cb3841a07ca658c4cf05e30bc439e4caf8e761ce417882ef099a012a112c227044a09f2656c313195714243ae4ca9815e0bc41334ca78282099a3e3c04b111e1f1a652c50d194710142244ca18c561cea64fc25101a60a341408bff08a1208659188768f4b1e9400547a780961e9c41048579192215a64ec219042e09f264dc0ab04cd326636d8bee992f067c1654c95898a1ce246fc8e111be1cea649c6e70dbe1172648c67f0eb1323e0f782ca88b71b8c22d4c8d8a5e1dfa5bec7eb01f1199632c8b7c8cc7198c02b866499171cac30e4c8984b20c2c15f466780aa014c3334c878982137c2aa84f913e52bb60b9817715d9321628b875c9907034c237844e9903277452b8a5d1416092417d831e98ff03dc07a818313ba00ec50f4ac789e62b1a276c4ed09de016263ec7270e5e286263dca4f0e52282263cc2db14210eee1dd83fe98ef0a4463ac25918e70bd413e48c191821b725b3c03716cd31c63508c6f862a1dda636c41108fe10ea624c6f90e0228ea3e5c8d90f9530d619a839c97fb1b745fe8448985f1c743a74c25804e00a421f4c238f3e1dd25e2c25304c92b663c086f918c1029e0538c48927b17744c048eb84a22b2a467c6f90f0e1c4a450c62d0e71224e2d5899c8da3189c2d646b583de0b422b1c6a30ee9029e053858f009a12c639583778df612ca053c5630df61854260837713621c4c05387930f0e26644da8503096223bc47588e111da237c4498c57130a314c4be846b181912c63c989990f0e2c244da40a78df626942b18377136226a4315804d0982135438c879b014e262416d873f11be238442582f50961158e2b18587178626722b1c4650c2a130435a8563133212344be86d10f0e26d428188998306155444c889b11ea2be235ac3770d6a1b423f7c8d111411b46028804f06ee19a44d4842f0b4e26342f0899c8d6b0134046808b0d9e1a644da86d10c2a022c04686cf0cde26c423284c10a0630bc3ac848d0daa23c4612897c8c2b013426f86148cd723443f746158c2a19ac5e289ac8c2b1304026866b135a26c425589910dfa106422e80c90c2a26144678459127a01b435a80db0dd62b6419f8370919f1cbc4c488cf0e4e26d2467c30b10b91ad637e82b10e31185602684d5133219ac4d684ab13221bf420c845d00d601a449e806d00a2314c4be80e1014a233c4da87270dd61ad425f86150efe2fe40538318919f1bf420c845d014a01b40288c2305e60c2c467898898471bf420c845d014a03244d8875500d601a403680510636060c14988cf13120b6c12c832116a609fa467c72f0f7a0b4c3758619097d21761288c57051231523d9c8d110b919ae4c883770cd51b4626a89988cd730d44d884c10dda))) (q (q (ReplayFast.packedGroup 6 0x23dc3fe87bb0ae23204664c6550b510d361298cd519de3324232846708d60d3450e4cff8dc216aa1a6c253080a0bec16a8b7311e223bc47b882b18061ff441f87bb057a0afc0ce8111022a0d3438d8287063e099c10a81f901621f7c40b857b03bd33f6124829d063d0d3616a82530e361c4c14386fb063e2f141a689e099df094c66a8cef199333244ec4cef84a633bc4ed82fb053a0b545b988f111de23dc415883f0f7633ee13382bf197e0c84099809302a633e608c80b10fba1fe267bc30b04fd33be129840519de24144a182fb05aa2dcc47888ef11ee20ac46987fd107e1eec22482bd057e32fc196819d022204543d187d9016233d6144826699e723bc3ac4cef880a094c17d829d05aa2dcc47888ef11ee20ac46987fd107e1eec5e282670892113415f8cbf0042069c0488031065a044449d4ceb8fb202c2547c3e306dd244e2c386fb0b7d1a260768cd50d12296c5008a83147a27a46758a868d132a3c50189f513fe244c4f8829505f61a243844a8f84a62a3c5428a5d13d628fc52782a508d2101438488cd10ca15c42d486550bda2a02547ccd5151e28ec4ec82a512a223c45a78a910e112a3e66a8a8f13ba279c4a88acf91e22d3c5a84a8f99aa33bc4a888f1169e2a3c5678cf314952a3e5478a58959f23c45a78acf19e70a942348708959f23dc3dd8acf107e2d84129893112de0bec14e82d5197e099c15f82bd178a0c7c0888115032606ac12080b10fb220443d1858103bd33be1298cef13ba279c4ed8469080a2194678c8cd153133be1298acf10ca10145208a4b19d711a41528ce98e12232c57e8950959f0adc46688ef159e2a3e1528a8f0e1103b666a80ed13be27dc5348cdf84a633264a888f111ee20ac60187bb05f60a7416a890b979e2f121a6c1c704f903b61a68cd501da242c4e98ad18bce27fa485c90b19aa332454289eb11b22b445a84cc99642279c14a8cc905f61a2634488ca92173354485434d99aa0d34076ca3f13b22c844f840e981d203b42aa434d869a293c4ed8b2113e524ee05887ab0fbd0d361a68465080a24ec5e689f90ae6280c643cc8712a124ee232840504a6242c49d82531642236441387d70ae62f34539490b94ba2c844ee434d99be10141a68a031402242c1858b73190f23c412c87fc9217260c4a389851212242c20285770af215d44fd82fb16e623bc47a88630ece339c2608c87158e12842a984a3030207dc1d18ce3822a2aca1a6c40504a60d3449dc9eb1276219447789509277250c48282530ae615dc2bc89e10df60bec16a8b7311e223bc47b882b107e1eec15f8cbf022204544db87a3091a1f6438b80b1050e099a1a6c253080a1c1c17a8ce312762a1c5b988f1069a1ff249dc253080a33ac383857519d213cc053834d0eba24ec53d8ced8e3e194c3a6434d8af215dc2b9840511e223bc46988630892113425184a104f204541a64ce384a610146718ceb8fae209c46c4ce38982338c674c575164229ec46c829d05aa1c7c5b0874b1096191418f82491501339e38f874e99cb1f743e14ce396422a1a670c0850102156266fca5d13ba2c844fa4cdd94a228cc27c8a42932b2654008800d001e00ca66bc2491185216666b8116869b17a41a647e78fce1f3a1e4c86511dd0d3601883c9069a002c42c4cdb8ae6219266cc9f309f227c2590c2fb11b22c843ae4cd78fee2a7a46cc2d511b1335666a8cd7148214345184cd789fa140c5174cd594ba28fc27c8a4e89cb139452c4cd384b209f2668ca59098a292a667c96d067e117a666c2f505b60c7a665c1ef195133263848a8b0bce277423489d8998f0fcc1f78aba97a3226c43d888915e22c945e8429b81a6114214cc29b053226da662c6df0dc610d419a84bc9987277423989d6998329742628a4e996329a42f389ea97270d4c2d64b55846e08ec0d24ad783821722567ca1512a22a124bcc1ef196e18724baccb70c3525c61f083dd068525b601c803508bd25a60ba80e292cb060c2ab496194aa1314523495d94f618b4534495994f629a416d8bc8925f24bc53a862d14c5255603a854092a30c2c3ae453f80ea150a29dc53f00ee14ea4a6c07300de150a4a4c4150b2a1baa4a2c945129211cc23c89c29293287c23b89bc928b29644e68475145125062c885be926f2b5c52a403d810e00f2499c291052626da497c62b0c6e2982495ca51098a290a48fc0d313812306460891f0e71249e21e814f086d248e20b86ea923f1cec17089f5098a27ca48dc20b0c39245e01984c5113d0d3e19a834f11d9244e4fa89f108d227fa487c2e10c6e236c54e873a920700e401b85c891ff111c14048ed8c36231c33648e1850e0abc4e5818316a9236e0d68ae69183230439c48d984a60a740d6826491a30bd4148831e91930e641a148c78c36083431248c583060aa419348c384b20bd414881b904fa2d4c18f48c19416131450448bf8b222b3a45dc41b11fd1ef639787bc803324bc00c48b1922e22fa455c9371175227e48f88b0913724cc455488f9276227a444c92b1135221e489888e9107242c44448819206221a43fc927110521ee4918880908f241c43f407b921e21ea019c91b108d00960128032807b009401e4011802201ea007c00f00f50036006807a803325b400c48bf92aa006245dc975003122c64ae8018915725c400c489f92f2) (ReplayFast.packedGroup 6 0xc47188dd105620f457e890b178a0b7413382bf057a2dcc3ad875d034e024c110850902321fe43fd87dd102e02c40ef85ff0ffa1f4c0028d91182a263a001cd5104a60b843b6873b0982133457d80030eba23c447788f50cd620ac41f876712162f1413382bf057a069c0558093087611946708ab90f861f1c6ba886b0fba2064030806302b6054c05881df0c563652001c76d09821c1c12982e10a062c5c001898f0dfa11fc6368b0f01562b0258bc279162e242a001c50905c21cec57d876d099a35441298d8d0f5e000c01687fb04fe046441a883f057d354612982e11aa1364e249825305c2364c47188dd10562d3c41e8afd12162f1416e8267057e0af45b9875b0eba069c04982210a1204643fc87fb0fba205c05881df0bfe1ff43e980051b2226ac5acc47716b1364e249825305c21db42668d7d1b261d7447888ef1056300c41f890b057e35d40ad827e9b271db46c98549160224c26cac55901f200ec1fb4d938eda15246c58d8d0e1225ba6a8cbd711c62374415883d1aa13646283850904a60b846c688e311ba20ac41e8afd04ce0afc15e875b1b1f02b46a14d8d8a0e142412982e10eda1cec2668afb15721f1c54f88ad1b1a1d6c47888ef105620fc6ba82be9b1b094c1708687044219f415e8641108220ac46d4afb84a62bea672cce50161362e12982e1119a232c5918b61107e2bf43b68bd7057e1d7426685091ae9362647387670aa9361e33f8a6e9b0b0fb42ac4d83815631b26c0c47f091a26fa00ec5f903bd006e00f801d003603da6bfc39307fd35f64d585f1131535ee5e282dd034e2aca6bcc409013211326bbc351086d35d612982dd04ce1ebc04987fb0231345e12982e10d0e1a2c1108a5514a60af42c78841108a20ac47488db0e762b0c5284afb85ba07f457d8826879f14541e743c78a0e0f1a066c0cd1a2e2fcc5004d7393f619cc4fe4d718e421d3c3a6866109c535be2bc85770f49345e0668d1717e6296a6b6c67f14a935ae52b867314a935a62c485a89acf067c0f84d65904e2d8457e8b73147a106437e8487161f20d4477827f0eba03245874d63821a12e26b0c22115752f3e46588d715621eec5e747e784fe08943f380d8878f0f1c2a94d5f94c619cc5304d5d8aea28da16ec2dd03562f126adc5810ff935665b182669aaf194c0f2c59703ca322a6aac2d502fa0c826a2c0d3136d345e0668d4517e6345a6a9c011001a00da6a8c267026a0afa6a7c7f71026077c1618093023135362c38d4b8c8616a26a4c8cd11ae2d8441f87bb1a83094c17d82d51a81351e4158b4f04ce1c24055846508753516066849317e62a1c6a28503182a28f26a2c9e90516254467dc8f70f7623bc41f88f11056094c17d82d519f5350e1108b3c9a83099c15f831f197e0c840498133048202c43ee87ce9a7f1c843a74cf9812633e25f9c72117e534f61ee8c349a771a442df4d398ce62aa269bc84511ed3426529867914ad2b4615282531a112a6637e84870e2503360668a9915a227745288c150bce2962692c4f701922d12568ca99019a34944e989f7182a2b4269acd2910ca34ce20687a89a5f071c6694d259532033469289df182a279c2f289d69a4b349454c80cd1a5e34cc27e8c15149534ce6978c1516422992698c99f12c62aea697c5e71a5b17c45104d07830603e254ccd071a362a646838d2509fa276c695ca4b0be22872692cd071a4934a62c08d278816219254ccd07153234966908a849a471b943a64d2193d6347e2f88a2c9a3b161c6644a999a0e2a6468dc9dd1a3329642f88a1e9533341c54c8d1793d22a0c689c5f114552a6668989ff12a223c45a78a9908e627ba689cd1312a223c447b882b169e1eec68b89e705f60b5414e831f03a22f1268ac4c31a29345e54c85db198534561f885529a270bec16a875d11e223dc4158b4f0f76344c2c38d1505422ebc384831f03a2330a68ac2d519923432689c2d514de27841508d11975e074418f4d0f854a1c22686c9e719fa29f2685c249063d342616e81ab1555341e60a80cc9a0b09244624c4794ea0fd4512490b803e00841344689850e094c57c82fb05aa23c447b882b18061eec48540ed988e2f4a066c0ed19aa1a240668a4d140228f44f48a87080a34142328bcd040229c2682c951040223c453888d30df62fbc389848d139d34065b98cbf0fa31eec47b420192a20c2c14581b91a01033666a820114ba27ac51f8a4f140603341a6c467145903361298405019a29cc1148a7b0af62ff41af8a2c8453162432585a8819b1014129829d05aa26cc4bb89390b0e1bec389848d13a228b40c1803b069a29ec682866b1056234c3fe80f917162f1422485810b06034406680af03560d5c1ae87a50f4616ac2d487bf1226171454f83450c4e130c1c283f10cde06cc17b824103b21f441144d0583060b544268897197e23142aa855905ee0be412284c70986340e1f68aba869b1c7c32585a7085e1d2a100ccd5069a274c4fa89f313e208042328bcd0e3627e414381b915f20bec680cc0519a5080620282fb16e623c447a88f71806234c3b387bb0892113410086fb13f206e412c8cef852209f2100c983128e24243898715091a0a1c4dc89ef030603441ae8555064a0c8426384c30402090455d434d99aa0adc129834d13ba2904518840505f60b5414e875d11e2)) (q (ReplayFast.packedGroup 6 0xb5465f82bf107e212a066c4fd1496140c51d84f7139a1204066409b8136344c4f4409b81360a9c23b8709119a20fc27e84f704a62abc4ed872109be2e74086830b0f292abe04d82a708ee1c2446685070a1213f417d8aaf12ae264c6a44aaf907e13dc129872109be2e74086879585aa0afa2ffc6b90f39026e04d8473145611cc23284fd09ee0adc50e80cd88261c8426f8c25086e10ec5ce84b5028e028c0958335076201dc0348aaf0739026e28185070a12094c00280cd12e626bc4f48795054a343c35c88cd119620fc558830b155208943f3827f04fa019c04d8099037222cc43282c50bfe1a32066c0cd0a0e142427e8b6512ae264c6534b658982140c27b8253056e104c3908b9d096a2ed41528d0f16ca23344bd898f16c2120421b843b076202ac54482690ea206b4330899a976b13dc3908b9d082612d46128503056e26044ec89b7090210dc21d83350762030405c812b0ea201dc329839c85bf094c16f40cd8a0e142427e80cd176a255c653c9db054a35246874bb58a0613dc1298413176a27a44e78a3d054a343c24088cb15620c2c669827f03720324538870308b92ed627b84df0e422e740868bb4819b021404080cd12fd2ed614a8709119a20fc16a8c8896cb094c1528d0f11962ac45b2802d005e0a025b2c2a51a1e141c2848d48902706e453647378c961d4216fc2df194d16d61d58ab88a97204c0ef438784a60b7c5da40cd8ab62d946874005819a0014501838713ea27cc262854b1a8e23ba2a5c9f517c227ca1c3c005019a280c4c18947121227d44e984931b16364c47888ef18062c8c41f88a51a8e13342678259061633bc55c87bf0fea20442da829704fe334c06780cb0a9606d40db82bf058a1e8c54f873703be160434283870c0516d612c830b19de26e424685b499df0b8c39d81fd057916d618584cf099a260c48487bf0fea33bc12c828704fe152c2da4cef8616096438b86fb13f206e46774d93800a280c6c589f512a2140c60a89f099ef096467b4d9185f62a626c6c4770e11362e0028d4393fe0b066a189d284bf0af4160825f0231351e5918b329a8717c44f74d19875e0ffa54cc2db1107060c19048578dfa1064243838384b22c3a074c985001a00440078882803b1cac3db4005819a001400e89eb051627ac1708cc10eda237441e825305ea293c15f8111022a239c3b3885311c62d3c601882b14ba2f1416e8267034e345c5428857070603a413f4383936625dc49c89d101622a643ec87df147e1e8c3d7840507061282460c469147d007600280cd11820a2c00280cd003a23064ee89db06160ca200ec00504a60334170801d14820bec4608827106220f457e88e9057e1d7424a876c91830bec68c825305c2099c46d80ab14a2210446e8afd0eba215e60a8cd49083290412982b711821db431384c118da3354518875d080a23c43fe86898ae216a2030c43b0dd216a200ec005019a0bec6a883291232255c4c98d8b1082292c00e882710622bf44748d8d0eb90076194899312ae24646a8825305c20adc5e282dd034e1a244e08d910eba23c44778b23107e23043b68003057e0af41d584030f8e35d43fe881900c20072344c3290d12237457e8b73153228ba344c48d0652264c4ab89191aa2000c6c686e30d121c5a420c70908e62872011cab90f86215c011459f882210f2194c4c509fa1db4586875c800b00144f5828b000a104c4f589b3127229742498253019a0b8417a8d510652209c4188ab1107a23a415f82bd0eda1cec0fe84cd0f5e1fec13f854b82b6026408c432986522a146a8825305c2099c2a588e311ba23a4601883d0f760afc65f809301621f643fa827f02b604622a5c2e104a6099c0558d51136625dc49c876d0e7613042668c6d087610fc51f8465091a0d144e88a2d015a00ec6bd840706b6152c16e87c710322f140d38253057e0af46ba806102be00745fe43299a860ca46c9876c86530b84129826701560b746a889b3127213042668d4708761f0c42084650fba0afc5a18a2d1aea024c46a815b02a602c45ad803b01f1008e6ca8a9f06ba365c224859f0652008a6cbc3ed06ba0dfa6cac1630a022a7a2a5c8410f66234c1bf854b0891364e4718b4f1a2d350e41888d71a2f1c242398a2c800b124c066800513ba0bec1458b3d932e24744ad825305c22bec47188dd105620f457e8267057e1d6c3ae8b2d026a024c68b815f16792bee12982e10eda1cec1d58afb102e04e40a082bf198b099c560c82b1081205e26887af111500162498253019a0b8417d800515820a1c6a1875d11de2c8c41f876d057e0af4260810d03aa0a544f38817053e26da40bc413091a1c5c21d84370dc21b7c37d86fd198a02e45ce84bd102e211a6b0c00f108d350e143850313b20a5458e89e6958324144bf825305c23544560875d11e223bc4158b23107e2f14133876d057e0af40fd8193012613343e187c70f5e201440c87fb036204645e4806103bd2b066a8894312fe094c17085090a0e2b0447188dd105620f457e8267057e0af43ad80931a852b0628189d90a0e14246a88943120a25fc170876d0e7613342a48ac10e1230544f34ac184a623344658b61107e2bf45e282bd0eb6081c6b04005853a001240bc3dd0a86069403a81c48fa7024c0584063801e226a002c4130926094c1708d511b26) (q (ReplayFast.packedGroup 6 0x215a63ec2fb05b6274c3ae88ef16461cec3138c7d13dd344e37d8718998b0aa46c84c7d8bd217744fb8c6313f12ff614381b319a50b8e171863b8c761cea5e7c2070e7500160118005140211dc3c6895992b227f255ec4c10ea125664e988c58bde27ba42fc5e313ed20c61548183064920be0dc8cd2905b10dc2a4c335076200a223bc0231a850d36066843e83930bec4414023800a000c4f58bcf051627ac68f8a85004629a446d883111d21db44ac8cc108261cac2e88a730df62af2011c9eb1a3e2a141708a5d039220b4413882f10622d8442f889116b623a4425876d17ae1cec2608cc10c4e104c516802308ca0d3423a843708ee2742011c4c11982104c313802313a21234662843708ef02e41a8888f070f16342d4402394ba28b426682e113d626cc4bb893900760e1c5bb8a99118a0bdc17c824500450e1e52e8a2d198a02ac0c18b8a8393094c57389eb1a3e2a1452e8a2d17fa13dc1c3854908ce1db451f88e3168a300c06481c905010e1e5fe89eb1a3e2a141708253145a26cc4bb893914ba344c2468b7713a213e4282850118fa060c1c384cd07e21db4613855a870f0e1c6ba8a9f05ee11da689cae705c2094c13380ab13d633143b688e90f7607446894bfd93d62b9c170825304ce02ac399879b0d722ff42328cc50eda238c4748c030f76344c17a8d2e97fb27ac68f8a8505c2094c1338a2d05ba166c4d98977127229746a8848d16ee274463e80ad0306362c26687c71af622b4203835b08922ff443b85811646190439d4d8b9b121db26a8c0ab05c227ac4d9897712722974662876d1b16239c47483f107da1d9c3dd8b210aaa344c55c817d04822a7a662c4c11982104c21d4bcf800600145438cc5179d345e5408c25984a27aa689c8d113d50d36636834d147d33e63dd889c998b27ac3c68c81950230962f78a2c979f000c4f58a85054a297412982d51a2e23345b08baf05ea2f3a59ec35b1b1d2c860c081410aa9210604880d88e6f120421d454b8826137c21d409b8e3e1cda001c0050136000c4ee854b14b60a7417d82e1108213dc59e849319aa2d1454480c910b9210614e82fb05c2265c48e82530eba2c8447888ef14a220ac591826715f602ac24988409513094c260849518da0afc0558cc48a9b20ac133454b93ba265c4ad8253056e1e3452b82fb05aa0a74640884d10962124415883f15fa0b745e282bf057a1d74194cb2d0eb6069c0af8221153e19cc2a5400380062a24170809b04a60c2c1948c250eba2dcc27b89d9168a0324144827f10ba2ac42a6884906412a7654e826680072a24170809b04a6344c27e850905f6365c6ca829d1aa2000c47188dd105620f41338cf9057d365627e82a31b2a000a6cbc411082633526cac2a311d21eec54c4d1385f60ca4689875c9b1f101c2244d1b968a31b40508d1a9b171db461385529aaf13143b64cc7810a331a67dc47f17592a2604d8a8913d20adc67d84f709fa140c4ed89d908261c8426f847f168a12e421d816d014a0334060812a99f72a2417d8943120a1d7447888ef11ee20ac3dd8d0f19f6276c12982d505f620fc15f811502220af41448c09178a099c10e819703f6362a67dc493184b0a2467d4a8984a62a246128973126a293427e82fb05aa0a743ae88f111de23dc415883f0f762f1413382dd057a0afc687831f034e044408a82411b150e1e151838705ba2ae2612c09b000a1e346128d5711e223bc47b882b0f76363c6c9c2fb19fb0b5467e4d8f907e094c524896b125a0bec16a829d06420c7c1338bc5057e0af416e81810482024c0d38d8b81621f6440887a31a52077a6abc00501361e341298d5705f60b5414e82490eba0c7c27b8cd5109a2d146b2cc03019209fa6abcbe114913096002809b184a350647b87bb1a1d3096151878d05f6094c3ae875b165a13f428489571326292416a8d0f08ee19f442687c510561fec1c38267015a0462544c09b09260bec5448d13135e25cc20982530eba2dcc59684f70a1228f437e847f168a032461289cf051609fc5878d65156220fc4248d40984b1d742848b2d0eb626bc4b9849304a60a8c16a8d0f08ee2134425882b107e0e1c1338d8f05792a2617d84931512344c3ad4a898136124c15b866f1b16344c20984df184a1c843ae8b7309ee360425a8b9d087610dc1d88335019a030405c8a890256013c03b806f1aae30d26c5c4df0e42124c68984770eba043427b8b9c9a3711fc2098c6d086e03340638333173a12dc02a872b07b60e725b2cb650969026e002809b0e661e622ffc7dd0161026e04d8a5b13ba29642f385db0bda29445298d1d14ad08061f985528137026c10084fd0bfe346a100c5ff13ce2a0c6c5820114dd362e4f38d8b164234745324d8b8f3a0012653c4c7194d352653b857514c9343e17d8b5985aa32fa2ffc09b11e22d3c6878b59000a35244ed85ff11ee1eec477883f11e220ac129829505f60b545d782bf057a0c7c13381ff0222045410a824b01621f844124d49813623c447b87bb10560a9417d8d1185aa3442687c4930136343c68dc9e71a270a7467d4d0f89260a5467d409b8136346a653c11109452ed625183a509512d960b884bc874f15641d385548137026c4a84aaf8702186a066c1470146031a04dc2b709ee13f404d8a831496139426f8b9d021a0c2c066847784a6) (ReplayFast.packedGroup 6 0x194a167c149059d38261df80289c0f14343ac4e0587620e6a701c7910e952bee0a4812c878b0f1457d4e018b1e1bfc2e44dff818a09d26fec5030aa50f3622783cd089937ee0d4825504d137e606980f49b631cb42c786a71b6137de3518776970314c422e45158a2a2e026fac5cb003137ce202850d089937c6286875c9bdf101427c844c9bdb0f9430d4deb8d5214cc3bf415982ae05643ae4de9863e379e39d82239646212a10bc223042d06660cc819104c9085e10b831e956702445594ab58c862ad25decc0311a62ef26f2c78d1799378e3c98bcc9bc3300c5c6c8f11611241e5c689069bbf12340824ddd85ca06ac13241ff85ca09940ff831e8b3f12042cf4ddb900a06c26ecc8791095375e11e831a9bab07b418a82d29ba70ba41808251051223c447b882b18061eec132827d1ba3071c6e7c2e9063d3736128828905fe035c13f4b4b8e122d2c190435d8a2a0d742244dcb8e461d425d9c28905ea2eca6e4c6730eb5371e0b480e49b8b1d7459685189b87315c592cb2515e1370615887169b7f1bd454e873a9b7b1a143e5463b85de18ea189c313019e09fa6ddc4df1b73104c21f4db78df21dda6d3cda7107136d617984f70efd355617c8d5499570c3c655467b8a2a19ea5e9c4f917a536ce18882250eb536c60f6861c9b5f0c0413e4dad82ee05c41674dab8b7e171434e81c29b5315dc2bc87a291a309244684da7903a320a6d2c7d711b9368e1ee84bc99f333e41904aa182d606322c2c47d0b090d96327864d00b10d8e1b183651541368641d86dc9b3f1bec6ceca73145a17744f54d9b880a1ff26ccc0d313a1365616d8cd683bb08740cb81dc9b1f0b34168823519653156180825118aa2a926bdc2ed02fe0c9a36cc6d904c935d60b5818a9ab72664007800d113d34ee2c78d3a9a6b1bcc177863f0e75347e2bc825510c9342e0b680e0962f16442c9888895f7058c54f4aab84fe088c1404a89880e0d6c22748f9815a095c13346bb801e004401a45118a222e0231cc6910b81125622f83e115b90ca623c846f147503ce2868a3281d702840634023800a008c16e89e50616250c482897f05c2094c2a386bb13ce03ac54488ef061a1d6c59686730cf2278c4f080f311c62374415883d057a0afc0af87c500ce1f7c40c819d15ce09ac0498135053e02c20cec19303f6077a079c6fb0b1e250c482897f092a276c2098b7e81d7250c482897f05c2094c3ae88f111de20ac4698b23107e1db439d82e3057a0afc26081390c7218dc40b87af0f8e1f0c24b81150fbe201c3fe819d03621ea4573826b065a02ac1948c6d01d603cc22889d88d77250c482897f05c2094c2a388f90eba0c343ad8b2d0d76238c46e882b107a0af415f815f0f9e201414a85df1556064c0fd81b08d770b8435d873a91f30b8412988f111de20ac591883f0eda1cec17182bd057e18e431b81390f5e1f1c40b87df100e125c3fe819d03622aac13582a7065119ee33d835d11f1243e0ca81b085bb008c0028d0b1a6a0b7417d829d121d2a261708253164620fc3b6873b05c6125415f86390272205a487cafb121e2a2257dc70704a62c5a487c90f05c2266c2eb899f1a36212c2c38b2315861cea544c5471512347c4744a8985c21db457d850d092a2a244a942dd9a6a0c2c244829d134e24b44b582e104a6151c6ba88e311ba20ac41e8afd15ce099c16e82bd057e1d6c59681a70156024c0af82210f9e019c3d487d5103229240ef849b1ab535d64d3892d05c21db457d850d151228e26a8c0f91a9f1fcc43e4d3596560b84129854712d624b44d3830b0eba23c44778b23107e1db439d8cef057a0afc14e813907561f1c45687c31056094c46d8ae70c82069c2fc8d35102d342e68585ed1a9d1256289851105c2094c3b682e3092a132426582bf1572211454f88f70619353e2f78a2899bf237442984a0969321144744329822a04440584023800a008c19489e91692122427b878f17da276c2868d4f13b12d26244828905aa0bec129875d11e220ac13380ab0f1e13a421d88578dc61c4a194c02304a6001466f885712e626bc53f82fb05aa0a74194485789122d243c78bed10ad353e3c784e91a5e2d146a780fd0ad1353e3c784e91a5e2d142b480a10296031a42bc8570f1e2f3468885d7146934463c78c1490af094c28b85150a1a255c4c982fb05aa0a7442b884d10962124415883f15fa2f1413382dd057e0c343ad81a7026a2a7c3398d4e969312243c78bed1492143451c878f16911f5620984d5087514663ea851896570a74688467d89ce00a2011c02313ce27942f589d680470a74129802286530ca442b430d861a19f43ad465f8cbe2caa2b6c14b0add12ae2b68089011a12ac2b74d2f89d21616208843a8adb0224046856c88ef15ec432400b80161612011c0231a1617b44b789ab05f611da68fc7bb1a370bec42b4d1185f6215c686c7d10eb9342e53e8c7d8be2289a23bc47705aa0ca6426884b109220ac41f8afd05ba2f1415f83290579215e16a8d0a80470bec3ae88f111ee20ac3dd8477054a17b4011447785aa3432011cd1114f9001615b80231406274c4fa800508ee0bec63e84f709fa140c4f989f11a36215c5994d1b8dfa1064260847f18da2d1421b8c190142346c06e80c101fe04ac68984b707b62b7242bc8e916461eec66289b90522))))) (q (q (q (ReplayFast.packedGroup 6 0x17c44c64027930231144d0898d0bde26a430a89b50df624f401388ff036617042e2866f06ae1d6447888d300d21194246847f0a8a25f2034c981188a26844c685ef135218544da80270df624f447f81b30b8219bc3ac88f70f7607340e7806b00d201b46898989055e03a41808dce91ff260462289a1178626744c685ef135218544da80270df624f4035806d11fe19bc48985c10386005c1b78af908fe23c46018b10804f029c013899909ee140c4c88c6d08fe2eb46208b4491ff260462289a1131a17bc4d48615136a1d644788c0311a62c44232848d08fe25f44c8829711fe0a6a588c981188a26844c685ef135218544da806b00d201b46898989055e03a4585c3011c252bd654f82eb157123fe47f8bee934b06cc5854989919e26d40138999050e26044c6897d007601ac034806d030626943f5866b15fa21340448af9161236444ca8d971322262439786fd1c8926960138999131a11d405380fb01f202ac0698c6d132126160f7861c91fb0bd45ea47b386420c9c10c824a8f4f094414047638c3a1afe0cf81c28c2b1e1c57a454585362642255c6ff0d3217021bfc20304120c9a078c5071b0903be3228750811b1cbc165408b898a2c44044c4fd15f1021e19d837080fb19143a54027804e2632026c13d0641009e01389ad16f601344d886ed0116262416d8089010e0bd412c807d199a21344158c03169e09fc5a180c908ca11e44be80ef020901f6045898904b20bd401389ad16f601344d886ed05b6151c03e88fd011a26442368cbb1686080c46688cb164620fc5588b33057e2b2c1d581390f5e20045a58153030903be055826701862612046c08b1312096417a8027135a2dec02689b10dda2e9c2558c0b011a022403e806b00d223f4036844308fa104430a8567136a1e5c27b851b12a22c3c35c899511e22c8c41f8c03166633bc64e85f10992132c3d3824a804f2e9c02689b10116262416d84ab1816023404484890f121e4c2b389b5135213dc17d8545132238842088c6d068a254412c88f111ee20ac60187b30f76009c66689a504fe0c8406480f101de117c1ab86bf06fd009e0358069009e01b402880270ec51516045898909561e244da82fb0112302c04684890ace13dc02689b10eba23c4601882b00da01a422185450faa02ac16d806b04b22eac07486f519e92eae027805118a6009c69f897c974f12ac61c89ad0f263142045c4ab011626d43c5878918ca26a25bdc089010e0a1c15682a112fa26142458c32811701ac034806d174e26b4045829312fa314c3b1c28901d1022e0448c0b011a2e9c4d684890ace12ac3c989a90eaa24f4034806d01161514209872f183e1baa045c089181602345d389ad0912159c27b804d1362022c035806900da31b4055875911e220ac3b180e909671bd42594763981631b437e84111c4212ac3c98489009a24f402780510ec61bac22f872d066619a42d48028934b01344d8806d00d601a44be8c5301d21bd4605899118da094464d44b385d20944133408b8956022c394872d136a269433989a90f263132045c4ab011626945d389ad0f121e4c5d5408b8cde12cc2558793135a023404585e516f52f960948b9c896726a425989b509561e2463244b3935212ac605804d127a0234044806900da1d5433c87971342122437d856717ca12cc2a24be5927a31621a7c351069d12ae02689b1011a0224605856b17ca147c4da84ab091226b4376848b12fa13dc2328bea97cb12ac23e8991091226b402689b10dda122c4be808d0112302c2b584f708ca01ac034806d132a10145f28bf11195392e3ae816182c21132483c243120d1856046808913221854292856695eb02340458af49c93107c37543cf91222bf41e74e47884204a439784b89c8b24f43754e4385b61cea621c2eb063d0136026878f135a1e446214d3f86022b2a5d4c399096901362558ba9011a0224026856b1c8601b403484431a7e1512721c04d185d13661248326809b13640264e41867e0dc271fc203063d38f609482d09c771ba421d4e39894217d43ac4e3790d60fda49ec93d131938d62ea89a0927b2f0c4ce8587127a2682719c223064138c609484bc9c5f0ce40144e2d86723822715c865106a2b2a714c405079237c20dac25b036a36ba6bbc4151aed171e37085c69c4f030c21d41098216042405c80e49bef1bfc3928df69c4b18a430148ff8db623fa710c4111c41388e2c685ac824b108429881250971388623f84369a67102c6994e1f9c3a1c8c277865b0e99216625484a102ba04e442c4e1d8e461d3a70dc75b165a056410d8a9e98e731cc50b4e19809622bc3204e178b3a1b6270ac0bf018a04b26d1c4131b462e72440c97d001e004400688809c270944144827c8db31b4c36c4e118ce227ea707ca3919fa281a706c82f04fa09fc0dc80d3138d382e4e989f913fa335c4f6482f946a20bc5034907848e2aea35dc9070d75197e483865e86cb241c1b24ced920e33b26b8c9071ae1354e4838d5292f3241c4bc4071920e01c24a6c907129925d6483897480df241c0374035920e00d2039c90700e500de483803692db241c4b64039920e00e2481c9071205333e4838cce958f241c5634665920e1992276c90709d932de4838cb69737241c5cd465b920e196a271c90709c52ba64838ae880b3241c02c4653920e) (ReplayFast.packedGroup 6 0x18925fec411082628bc13986e908061b9c2118a3d05b6215c38b8e3f14761b8c12c8bfd0de616a45194bfd8eb62cb45fe8af314712ff6337898f12a6245433982e3146e0af4216c1d50c3909ce37484030dce104c2088423147a0b6c38b8e3f1476105c20a88b1031e1b8c4778b2317fa189c139842d0e792ff6477883f164623c460182db0e761b5c15e81d5034a06cc38c82871b5d10b612c8a2f09961324477883f164623c44c78953122a0af415f87fd19de075408a85f90f8628dc3d486230c3a15dc1ef8a331c0a169a139c8ef107e23c460182db0822105c20a88b10dd21b5c37a86f3057a27c451981d50b5a06942168bfd04e5215e3aa8a2f131e254c48a8a3119aa13143ae88ef164620fc431826d0e7e128436b862707020af40ea8b9f0c4628da38bc755082238fc51d8413145e11942448d81146233540c184c517461d72211c4110eaa104c71f8a3b08461c5c21384891b0228c466a875d11ee1eec687827113e11c5e21184110eaa104c15b8e3f14761b8c38b878d0f1e33543ae88f70f76215c4f88e0f13b1215e2088e3f1476104c517885715de26fa42bc6e30e2e1e3c42b8a309a1b09244184857856e0a4c68689d88847104415b8e3f1476104c517828710ae27c415789bf13b2108c6868a310f1e1b9c3dc4d0d811223c447b8c030f7620bc4188de5049228e2211c4111c7e28ec37384230e221d3a42bc28708221d542098e3f14760b5468d8857091236045188cd51a1a072268dc2870eaa1e343c78a3919aa1d7447b87bb1a36276242bc4111c7e215c51d4a8f8b822a3c2e242e3907e211447788e9061a1d74171873d0a2613242658aba9ce3003c4c68235034907ae0f5800e96ab2d542e04e6f8d5e1dda736c65f0ea110a66ff865f0dce1ba42d684290ea139ae1c28aba9cd31e0c5cd42b584de0ad413a40278f22009a71fc41113b217c450d4ba18eb62cb45d04209841238fa0dac2910369399e096805902de078c1654e658de61bd44fb4e1f9c3e277c2ed8a5e9c3f17342f389e0804f009c70f465f804e197a1b2c02706c933b60138cec9ae3009c6b84979804e25e24bac02712e9003e013800e801b009c0064011804e0042563c027158d1996013866489db009c2764cb7804e32da5cdc0271735196e013865a89c7009c2714ae3804e2b8a574c02715d10d56013835480b3009c02c4653804e194a57dc2d1059605bc57d4e63804e26040068011001e00e42e14e61804e138426e80589cbf101427c8ba480c7009c00880629cbb1bd405682669cb71cac30d4e598dd20efc1e0843e9caf0c045404e558372294a729c30104fd394637a80229c9f088c7214e4d804e194c30e4d61804e00446b04e458292311271ac0a101c132e60bb8cb89c5b08ec0e14e25804e139c27580589c23119c5d247e589ba12f203dc027001e0034008807a8edf1b843b7861a8fb71f6c3f241f1804e1a4c4ba86210eee165c11a81f099cf009c67384f319d9382e1ed833b07353806013839300b2136c08d84b89bf71abc3bf4deb880215aa622c16d18891b162b486c50acd03f607e818b8296062a6eec17702de2c526eac12105a1374e03b80790635369633f89fa9b3f0a544ff48099012200a6c2c57b0c05091e1758247063d1d0e46b87bb119a2c8c176804d0e85359e2ed89d29aa71a7c3ba40df81be01ba69fc3d51a3134c61858259050934be39c8d1f961a2be2685c5cb13f933d6105824c999f2aa45868e42985730ac4504cbb961a25421e5cafd10a61d743ac84a1044e0f2c5d04c7183820692632c25913d931661d9839c98ab369439c4c5393da0b6c7054c5182e60c62626ca130c6e2832622c0a50255302e013877918161dd2620c9b913da30e614982f515311aee013800d0d7530ce4fe8e1113f130be0f68ca8983f14dc3548774983b08f43584c0f804e003c008800d1155302e0b9835497eb17444ec4bf184762606013898080471d54011400384c2000a5f5c2931a7d23ae14688ea974f1b845d345c7804e051c02c45c38b8e170a16ec75505b92f563768cba86c700c41b1402384c2008a001c75500052f0e1448c54869f0ce41a74bbf924a34c25d6c5751c4918ee37a863a97270a746ee46578cae2e4a5d5c6f71a3d2e9e3748cce917f1c0c45f4b718e022dc2450c6f311412dee33f875a96cf1cac6f54b178e5a3752588c6f71bf50f1604283c495af164c56b48d98dee23624dac72918e126c63518e00935b11f469749a98df2367a4d0c2331acd021e1ed80868b4b1694716499d814a342a4ccc58f162d21fe013800f001a004443f4991804e0034008800f120526360138b669303003c6a9493d96c22f12449c30b19a5009e013898c814f1bd4174806d85123072013cbc3133a009c4c0806c804f2f0c4ce802700db24f42d4406b8dea374a028c413157d013e0be8bbe804f26a4632802700d601b402780510cd2029c3c086b31352224c5e1899d06a22644208836f1226303a4c8c04f00a2009c33480a70e8a26a460f8e44814f029c0278051004e19a4617802700d601b43598bc3133a224c4d48351182a0dbc4898e34912724f45e188929313140c5fa402797862674325802693032f0c4ce8655004f009c4d8497d85c236fa47fc2db11a118561748c3c8a8b1bd4170873a839f1bfc034c7290dd5009e4c08027135a)) (q (ReplayFast.packedGroup 6 0xb4a7b0c1c1001d3d7e0f181a4908f00642f188469ebb2ee45114f5b85d232827acc1ef05a52fd65fa8a349eaf288c2368a349d171a4c7454f55800a3cec50685e313a914fe03c853e9ea72a1c7a8ca191e9a280a7a7c4131e223a0c61a8e8f80ee3ad21eac07707aa3a3a7a6c6f500093d2e200807707b23b4276bced708b93d2652f89e111b227e27a3cd95003132ee65d8b329e8b2ccc5868aa898ef06e463b4f438e7a0b6c62b89ec9e830b6c17489ec9d6328647588a029e7f034c67b4cc5942229e452a89e3198a2722785cf0b065211c450d4e278916389a79ec3e106e1062e0c585689e77284c01189fc9e73029401a4f3785ea2862581c41916053cd617d8a0e9e6705d47994e979d2e2a12799c16d096d3c7678e87589e633a046454bd995522f64505430d81820c326f6c72b072e37b2797c72b072e147425a4f2d85863cae15e815d02313ca651a8bef138d136626c89e083bf0b0c15f821f03bd3c9e48589089e4b0acc081482f940e0bd4417490399c2265a1b1c99115ae240a0dec1bd01aa0d8a791c5971e43028401a4f1f8c3608dc3114f1d9e3a19e44a88a129e3b2544507476d94261db44fe4e7b8dfe39ea78dc51b18313c662a289f49e2f299437b89fe9e2b0b841614f138b2e07ac6454f11896a3c3425e4c6584a23192787c7211d06152c786c1711d693c2e4df846d1379371e5028473141530460858c111b8e041a0b3c4b70ace059c7684f0988fa2d7a783c54900520ef425a4f05886609d2781c2fb142d3c06006812a9dc73b8c39e88a118f1310662089f49dff3bfc33c867314d53bfe536867f14e93bf638184589df70a3c4fb4ef9946e140c52a4ee182ee3b826aecd5d14653bde4ce824e9dcf165c7734ef5947a280447589ce97b32f645034b4985b62d243b64c5398a6280276fc41f0e5600541cc8ede9de7136c02c4ef18eda27f40d189fa9ddf053c13a4eed83462842775ca0701a626ea774c23d0ee92d265a482bc9dcf02a40374ee594e22a0c2ed89e89dc72ccc5064ea99d5229943798a829dbf3b7c25f4ee180ee05bc61a84be9d73278475c8a5e9dbf05240b7812a9dbb279403589fc9db71bc437789f697cb1cbc5f28ed3096938c639784211c61071e0cc81c69d7f285453b8a8314fa3afc4ff4ed98bee0af2700c2531c0112ee50a8a850976279a6b9cd7314053b5e62284b6905f20bc4ec4ed5942a27fc12982be9203006c480479584a61e5258dcb1b12193b4e61a833500e53b3e0028e659cca3b3a768c4131da212da6d2cda513f13b4675a843a9d9f299c37b8a009d9b0ccc1b74ecb8a6612d420f842100e53ad60518eb49d9324bc39d4ec7942e280446c89e89d833b04762c6ed0dea27fa761c45506dd3b0654186f114013afe31585449d7724bc75d8a6683d308e40f481a49d7b0c5418b800e9d7729e43148a7e9d73178c5364eb7847a08d430e44bb85ba27fa25bc4b70dce12ea75ac14702553ab675689fc9d672a445148a3b08ce2962758c6f100093abe03c807706312e1e1298b869d5b27e4755c5d513dd3aa637686ef14cd361e6c38a769d4f28ac74d8a7e9d4b2a1c51e850314b53a4e7498a329d47294c2818a349d432a0451c850314ad3a7e2c98ae0931329cc5298a3513c229ac4e389891d3b1f446864e9b8baa29c274cca2d150217545394ba99752069274bca3b0a06296274ac9e514c6179c53e4a8b95162992460ca5d11822a12749c50314a12dbe37f8b6e9d231c0c22f4e8f8316159a549ca9304f93a3618d82cc9d1701641c98974975308e418d4b5d82da029407246218dbe1b945ae461f8c421b9430f49798e5a25e2184c72b083e2ea2183c30706122a7a744c6e90b0e117c22e83e11c813a1e29385231ac7003c6b14e858cba1d32741c4131b4630d425e4e818d9a08ac67a4e7f880a13e423484489cf71a8c73d4e7d98be11741b680dd0d7539ee392877e99c704446714e798472070a73bc72918b539d638e8e689ce7088c67e4e0f93ba17b452b4e0185c215146f2cb49057d373e21e8927018d36f62af855d086d35d638e86ea92e30dac01c439f97e217121a1c34312e20e7a6b1c00d0022223a352c6a70d4a1aea107c6cf0d8e083c1264cb5900a1f0a646c36b06da003401c48b18022003400788b097fb1c9c6464b6b8f3e1de2559cb33057e13046b1480985b62a644258b2304d9198e02c8353086d16de02a814b0802159a1ebc3d706dd0c362458e25087508762908e0083f7064410e81fb061911865b5855688b71a1c6de424f88b61182108c24f0cc608422dac413173a12d4090839300b1071e1748217063e1bd413281ff038e0c360df88090361080e18085b70afa0c3209ec2e9109a238c4788dcf06422a9462b82031c3604f42da48578dce1ba431288c713411c5e18f8b6304c915be37e847f183115963968cb4884715bc6ba8564861b0ba437a828904a21d6c47888ef11ee20ac6018b230f7609f413f8c57154a07fc133819902820eac55942e38e461baa139c2fb0822104c71f8a3b082e105445886e70dc6100c3748423147a0b6c38b885704e62ff41868a3904b20b8a186c4111c7e28ec3718af285c7189c517875d0a261d6c3378b2d131e254c48a830d0ce619e454f8a37146a346c51986f30e760b8c47182bf0ffa04546b74d1b8c9a244c2e08e0b033e) (ReplayFast.packedGroup 6 0x1dbe03a85350ede40e61cc8f7a9cb71cbc35581ed1cb616541cc8624837b0a2460188d31b9a384c13f81bd089140de3ae82f319951536128830105121532724c5951c9140d60c182931fc62f1c6fc5033938a40c65f78bff1fc5080e1018daea05f26a4389471b85621c6a816cbff11d540ae36783bb87761b22814c5d113c93fb63c386a10eed221e0068011001e221a49dc28900da099c0d4893a85f30be43ca47c18d0e1f027aac7551ea932f63958cbc9a371bec68d412f802604ba3dcc78f0f713c3e26f8f0e9dcf16547734e8b8d723fb260fc701183d3a163518e8b0b1e1c946fb8b710e021dd429c8991046a189475b83b5131a382c2e444ed8f223a14276874e952709fc06b80d515253dc626a8f70997b32f402c4203805e080a68dc5931a35386e0418e1a91f7119c47d4ed78e5e0b325a4c2531691399e20c8ed6825f399c0974ffb8e52308a28cc95b0a313c3e7878f589cfb3b0400245b78e0639f20a7c14f0b6d0b7613082dc9f6f1c7c7db4f7b8e5e3dea7b9c7271ee53d3e21a8f4e9dcf1ba4773421d8e56087272ec2571cb925f6129897c9f87122c7e14e3d8e5a38f27f6c5b11ff537563978dd49aa71c9c6a943958e4e0e5278ac2531e293c6e23e8f1a9dbf3b7c184407d8e3e01f2744c6e11d11397e2338e5e983f1c9460f47e588261f926fdc6ff1bf5393638f8e4c92f3165c4bc4fad8b1a3fb27acc4df1f593c2e3968f589d871c1c7854e8787c23b0a702c5251d0d195e2c38656866b0cd470250278102020c19345058a0a05f42aa50258a0632420efc09303bd34de17d8aa91a6e1e52811c6fd090e1c62810cb330446364280fca5d13a23cdc4f58ff71531007620c801ca03b40742ee85d513c940765138bcb8bae275a2dcc40917950a162dc8284a03728d451c90198bae276280bc289052626e280aceaf0efd404e5a98fe384b20a4c7f14fbf84b2368463b4cab94a23efc529454d8ffa04f21e3c54d027907260c182fb109a225c47881c9064a0f1c2ad8cab15520b5c16c821b07e22aea808c5dd13bd403e51985e313b140364fb862913f5402e00a84211fd612fa5f6c78f17d9402637a80029e9739444fc41679e96059a803c2490e2d401600289eca007003443d5001878219b27ffc9e50bba289a7fec6f91ed21dd47578c1c9ff73bfc3388a7a9ff3104c26a8489086d3f660068fd89fef2d4c63b4c1181860abc2468c109feb207440d4ff3802a03827f8ca3f0cfe28da6d2cda514053fbe51585dd13d1391625a8e45097d0a0606982970501379612c82db1c860bd46f24fed8cc216b27f5c3df07393fa651b8acb13913f9e52a818313913f9626f8d7e9fa3282c5038fd11375199e33387509fc70bd45654ef185aa27f2358c07700ea1ac2776ca0f0bb228123b6cef11dda1db21cbc39711d9313639c873d05b631327c0cc7714dd3cc633285ac8edf1c9c18b8f8100dd07c62c486930c8607c43b78f309fc30ecc25f4eb5973a36e40b78eb49aff35fc5ce4fdf84a20ad44ff4fc1872e3f027eec7830e4e2e6a7edc64517bd2ff63808bfc91b70a9446d4fd9801e004443d4fd7802a0e727e9cfd3146d3c0603b80790d3e0c643bd4be39e0200445f14fd59c8628327e9ca5513923f460c18df89d8f3b1c5334e5b862a332c0384b4d82322d341254d7f9d6a36e23b7c76f0a660ffa0f8c05500ae07c23b7c6930e4e1dd43bd86e10ede396c6bf4f8780a63e1a745c7270a5e2fe20f8c7271d1607c402c48c9883e23227d3cfa714553f3e5188a3d1532281a7e6c0db006907c6370839303e13f2e5998a0a9f9305540c24fc79e2236e25edcbdb16f53f1621d8fad019a3a0a71ec1e71c793f0e06087d4997b048465e8dd49f83231c2da4fbf8b96295a7dec28f177534664dd8b33139d323e3668d190c3d07be0f78c8f05a205bc0908cb71e253eee11a82cc9f73094c3eb4d5b8e422e6a408c0111ab5077640881dc9f6f079c1684fb585aa0a8418f4fb3940e094c4f84fb19436140c50f4519932e14627d7c95113d93eb620984369f5734d43df4f138b2e396c00786971e253ea62ca8399118d3e9e5998a048b6b1cac2da4fa58e5637541c986229bab375402c486b90d62a7c1fb817d0aad16d673085b49f47020404183249ac300346b04f9f8e560b3416581211f3d23262ca88c89f43141c2848a9f1572133c176873c9f3f079c02c404d91ae1eec4668b2305da013439e4c43848a310a7cec7910ea53e164528b2311423e1456f4f9b819203e27ccc0bf1b713e5e5548a129f2b22a447946d196461b442a24f939f1239841a64f87882603147c34f9185c2094c15e4f8f9c4e271a7c6ceff0eb53e2e1808a849f1339845ce48219042315a765c25113de17744e94395872a3b2a6a9c5331aa53be657e8b371d462dec77c4f879cc210fa7c2c4c1070212d2031c00d00c53bce0078011001a22c4236888689af135c7794e5b872e1a5472d4f83886e10fc06184909f0304a41664395872a01ca7bfc39500213df616682d1046a07ca7bdc41f0022049c25f4f7985d227fa792c03d1e493dde512847314a93dd653f86f314c53dce29985351cde0042256c4af095a0b327b8c4891e96159a7b7c3e50d6539be37f8e6e9edb0bd45064f6b81a61e9a7b4c6f90ef13d9e37c8787136925364b6894c9ecb3bfc3ac4f63824e))) (q (q (ReplayFast.packedGroup 6 0x354e37f8f63108d12b603d8eb303c212b2637ca2914fa2f462f08a64895b104c03d86ff1ff61ab43de866f0e4e37ec3cf903b1ec600440318fd9181e2bc44448f851199078637f807b0e4e14cc29a851f1ec62d04256869918de398c3b481e10ee7104c6dc8437092202e47f6476594ee29943168a82895f17942f389d683c3398425781e0895b12b43b28f58895b01ec28f8eb30a6a14cc37f84130e4e1e7c5e88c6f1f061dcc2564bd18dfe14cc29a8f630a3e1c9c3cf8c6f0d5e37d40068c0f01d20ba45e8476580f6147c2488d5309be1bfc29985351ec6104c393843f01721d9463787731ee51d9637f87651fda398a6a9c6ff0a6614d47b1851f0e4e1e7c63786af1bea0034423c8471fb13116722839d18b20154622407b80f61be4209872718d6354a84bc5330a6a424a7c9c4dd1c5e2fc26a9c07b0df2354c5ba87870d32233c84b87270eea1ddc29a831904723e4c1aa4d5380f61be43938b750f0e354c34c903b18dd42660c083209ee73dcc423887a98df31bc73150638e4e1dfc0b78c59097e416619d8940a0270bd48098d0ca0730dbc2df50158d5a405281ac6f90f0e1c52108c21114fd3fb60388fd18b221baa7c9c5c30b223a1a7a3c69915b5396e2098f929beb14cc29a80109bab0ba454e4cc781563146260843a97630bac663418d831a052c0a6843a96cf175450f48df9462282c52889c31fc60b6c37988df10691dbe3798a3280f701ec3c3901c8423272c52b8a39142607c68098c3880f71be41ba86f90e4e0844209807b18422c5c81d81f1129230ec3f88bb116ce1dbc0068df51cb52ec658b903b0e4e31443ba851f17613146354906297630bcc2978533110222c443f800d10223584499818301a6006412481b91baa0c92464c4890e2501ee37c807b06eb1c4c38a848d056101ee5f981f1182a084437c84130e4e30841ba87270ef21ddc5b385350d56303c43f800d1ac200447a3807a86eb3abc209872704221be41ba87b704221be420987270e2623243ba8edf0d563c1c18c8c511d6a1bac0b784311dcd232620987270df2308429a8773063208d45d888c91f0f15247f6861e919323247cc807083e31be410886bd0a6a354c0f88f672139356e84d887e83e3084435e851f03e21be439386930eee0bcc60a8d531ab6104c84c8235045e323c3138649196e39847f68f87086e10fc23280ab091a399482a9059206a3f447218ffd93aa17745024fd19fa217444db4fed8a92169431242118df2104c3938fed00f214cc6a98f690eea0f7c25a84bf1cc23ff481c82c717e608427fecfed0a661be46a987271ff9427e24688ce96a72b2c5a98a989fdb3fb437c84130e4e427429a8f6902de12fc62c83410dd5427643f8887213717746b050998df21c9c56d87770a6a0c627f6d0990df21c9c80e86a11fda08bc815503594a227145069035146541664e38a53146a40d45074fd19266238c474866b18061eec7e88a9920b13d267a48a0ea133104c39384d51ff2147c61a84b49fff3ffc53650978e4e14cc5b750959f0e0162849c36f17e142463c78712a11f2814509908d8bde2752845d06506762fc2353c6a70c4942264f490878bd228aa842c017001e0dbc3578ad69ec7164c0078ebd0d5e3d8a6fdc3151bf50da635683690b7d420e6018bbaa1032e0c007507f8c4e318a83ec3e107ca16fa118c231045a170211bc233046e170283dca3f140623ac4e85079a01e28e283bca81073f0e7c4f5507583ce192430e5073944e19cc51250719abe29a23dec72f02521ef4723506f80d61d6a7f0c1e305a11ef67f087bc86ab2fc44c683550b813e563018f950eb500de01b80390b8941b639784b50972049c5f8833b00712a8e1b48aa2a0d716442c9905ca0d309444fb439f8bc629a211dc5c50b7e08ec3594363873e0d8a6b5cd6b14b93d8e39785c10382067c7b18e6297e317145f885bea0cf107c00b830917c941961ef83db0b7d0f8e2e083e30b89418e18b83151d7a00447ec800d1bea21fa81cc4bf025240e437546058af61812830c72f1f750f2612883c8a073162c2c68072a0232db4510901114bd2c363ae8b0d0e75342e2c481e706ca188a55dc15906412a7612882891539268e03a80772071259e4fc8d0b13ed19b602a80530cd924a6494896713462aea82fc92112be266c55d505d807200d4231505b980a2be280fd01f143141665058c7713b93eee7dd82d0a0af294c2ee89dca0ab3fbc53850538bba27ba828c62d13f5413e5918b0ea09b0abc811501da03a412e536904993c217bc5114c59897e316425c4c4794aa3f9c62385589f4329445318a61138a28840c183f51f41411e144829113a5403680689fc97770a245dd4fa18ab22da46484c3198622be2603cc070eb52a7654e873c90a30c046568af9153e3e8455c88e903020bb4428503b8e5e40ea822c5e1144538f652f8a63197b175c4ef41ef8e5e07ba271c4e31c7a1594038806f0635138e2718dcb0ca232f2820c0552081410e2ea8a2aa083014c334503f80a62ba26eacb5305051ed63268dd48edf2c5c5b3876f10fd154626083250aa21ed43a8503d85d234122a6c0d50f4d080e12882890406153281dc53520070c5c3bc4f0b84a21ff2549c25106020a245494e5ba0061dbc7ec8b179cb604a458b476f824e3c2c3b75003862a3af418b80112005) (ReplayFast.packedGroup 6 0x367e244909097171ba42d54245971609140578ab89b330d5c4894d7f891a36645bb488f8b0621921e3c2e9078d202e3798e428d5b41941ce453d8a7a00742a14257854e095c05686ac8a03151c2218a4f19aa131462740f58156140407a8d4f1bdd14065278c7b082602fc5708e9f0b22223a1b0c1bf101620343d28067080e14041b084489aeb0ba41248dd9063d35c617486f50602315c09e88e91056300c3dd82651ba236ba6a9c6f504c23d0a6a5c29f06022fac681cc03027933c6504854513e531e63908f4e98b3161c41b4c458ce62cc20abc1b30b8505560ab815504fd2c5658a8c59188a29fa62ccc59150631be2f58a2a98b32c54622c721003a104c6b884df0f3a157c6de8f0f1d060484736491b8c92246c36445638dfe158a611c6330c6a1f0a444c011001a003c44446af8dfe1abc3ba4c018dc216a25fec33b06dd2f8e17a828904f52f460938c589783161c2df4b17962e09fa555c7c30f7e1ea45e080d515552f063e587a301aa0f325d6c1fb0579284617a8a1096d717ac2f689d696bb060c4de4b159d2a2c545e88a2895670b6c5594b1785ea282a58ac5df15bd0b5e16b8ab895c7161c5f84aada06226da46fc8df14b525a663a8a0a920715d47dc43db87b612fa45dc6ff12811f965058bc113751ef651e89cf14020a9c7b5479f8512367a1edc3db067631623b9c5d713cd1c9e4b480a8839f161c0e746ad8de209a22e6c6ff1ae916f62c8859300e114d61b285a88a67288c2f28a5e8a5f16246a545058b1216aa26ec413097203346dc44ad8b7221921cac6530ea10c660ea8f2c80f71b6c15f401d80f6007418c839508c7176421cc5db13ad0e5600e8a230be227821b4ca711bca283a1b1ca6b0bb2289218cca2914de17744f342ab8b160d442d541e58b9a176451041258b9e2992081ca710b9a299a052c5d30bd6288a028c0c11cd9007637f8051014a007402880a5024a163c209852f1cf6040c76f86a30dfe1c9c78382ab09c2398465b81e512464172155c4391cf5049602880a50a5e049426a8318824b39ec2c786ff08261c9c55684b902de0d52081c6a30b1e14bc3938dfb1f822b3473140a58e4e1bfc58a80510a5e040c0528727024a13047ee86ff00f6104c1558c010b2241ac622845d152e119448142ab8a5e1bfc3939014824b029408180510d322ff429784130e4e12d42a48eb48207029402886990a5e1bfc20987271bf62b34731836d08c6116424088bb01c2004c6a940a580a214bc37f84130e4e040c15586ad0d5e049427084dd17c602940b7817320163164581801712e1029609284df00f60144052852f0e4e1bfc5b5412585561abc08180510a5e1bfc2098727096a12e42a48d7f024a05b48358b0306d600e42de8feb00ae07d40d242ab82060144052852f08261c9c3b982ab06d23c1c7f285348557104c2978773014a01ec3938e630556137c282410380a2029429786ff00f6104c3938dfb1bea0e5435687bd20d612b426f81030d5a1bfc3f28ae306c512b637f8727097241b40938f62872b14bc3938dfb0dfe01ec2098acd1ff6398c26f8394814b14bc37f84130e4e3c245828f1b014a05b41b6836b15c600e46228ebd17f9040e3cf903a80a3014408143198e4e1a8c37f877500f612b2081c6ff08261c9c635810283c3161c832812b986a16aa081c10303c21bfc20987270256135425a85491d6a1de43c58b7485330a64384412b80f614cc26f81e109ba138475981030dfe104c39383190cde1ab4357869917c601ec6378ea908261c9c3cf877902de12fc1c0812b19e12b7e2f58a208633040c0f084130e4e1dcc37f877f202a0c642c8835492073aa478c8ec719e10c6637f877f0632405411c836f0b851dce37f807720c514d639386ff0eea01ec3cf45338206078437f84130e4e12d42a48eb50efe1a645ba451f8b22164c0374505882612d403c8075186a35fa21cc7271d690aae37f86af184504ae75d8b23114a04ac7648c7915be3f52095ca7f14f22eb45334103962e39147ee869900f6147c75985350a6613dc0f08ea91cc6084c08184c11cc207dc2828f19095e1c2415589de82071c9c72285350a661a64731807b0a3e1bfc84281e102060dbc2e1822d0ee600a470483b70d95040e01e8413002a164484589411e2212f4199843902562d747c182b3092205140814505919a235459187671f4e3b8c481893512e6296c51e85550aa614140c083f11a053b1e5b08b231dc63b1a78cca2914ca17a44f34e4596ea2c5e37f858716820d4484b4aa391a2275a4c8cf191415078637f872703c2163c3518b1715463f0473d831713212a8e37f85330a6a26423f2c59115460042256c4df0f3d078637f84130e4e078463585491bea14cc29a84ad21023b3434c8bf11cc62504717807102521f926fac7271bf63c1c2a483691ef512b60f086ff00f614cc29a8d3d1ec63b345f885910b0e3e4c718801910f6177c44d41e18dfe1c9c0f08dfb095a1a643bf83171cc60da46fa43958e4e12d472383949beb398c2098d530b261baa6a9c073025212fc1ed81c30b850da637f859106d112b60f086ff0e4e2c5425687271bf601ec20984d5160a12d47238127072a221c03185e51fb10e5637f8394962b104c63544ad8e4e07846fd86ff082612b426f8b15096a391c0938f7f1aa60e5683285930729)) (q (ReplayFast.packedGroup 6 0x34bc47184f719aa19ac7cd8b44813f13f404488ef11ea2c8c3b388a11fce31a45124037938a2884521818308ea3d12019c6fb1efe02d41128383006600dc20a86fb04c23dfc7ea80b504de1ccc3aa82af044a0e0c0198dab12e2027c66a803719c20a1c570872d124e10f421b84f501560f041dc8f3d0cde1d6447888ef0cd6234c59187391f8214645be8c2b1ba2271228cca37139211ac7e940338b222664019887b011718b4045438388261cbc5708e9f0b220e0c4778b23152e2664450887a8707104c3978ae1060216443ad866f152e147a112c26f0eaa0abc14380b51faa3dfc37d8f370706124c20982250a32237447388e915322bf43b387bb137628144c3894b121a275423a81831062310c2ad80f10eb6086c1f888508a3302d47bf85191dc52a663aa8f3711ba23a45918afd0f762dcc12c8a99137e36045874a998eaa3cdc54c422594a23f2c50589c311c6089444ccc0317290e0e3aa826f0df63cdc39982af050e02d47ea8f7f155e2da420888991f96282c5918382913322644e089bb09fa32ea44ccc9908ea226427e9021141132668108a0496d31d5479b873319aa2be447888ef11ee2c8c3dd8ee31a323e9c7e7869108de034c5de4aaf84de1d5415780b51faa3dfc37d847f19310b660ec82bc85af0b6416b450188321462213c427139d0e8e36a86f3089a034c4e2409f88ca027c52e8a87147e27445278133880a140204fccd5013e294452d8a3114821bcc2028aae813f33542328fe5013e30345b48088813f3354202893303962c2447788f510c61d9c25084a30aaa154c1d18133013d326666a846515f223c447a8c0311a61d9c6068b951fca1554202844906ae34ec79b8cd51266060c0e58c9913892e564e18fe314152df651988a114792d4e79b8a5d150e28fc4e88a1912662d4a2ded0590a3e419481c451f8b26147c2de80731cc52dde6608a868c4328c451e84c5145d109e5438ea516fa2be205ac4c11faa3dfc7f580b5003a40d43c388cf0d320a1c1578c1508ca072c21389c31482287c51884050c4221f441d8fe314161ca47b38b9515b6083c18b83d90a7918866418bef06ae13dc3108f46913f00745208405156222447f18bef141613dc3948f46884f007426288de8397273c4f48a5b149a28ac51e81831ba200ec0698d50816b13047f58fd51efe1bec05a8d13050e0abc2138b77139e27a45438183039622fc63684111c4202ac05f80c512da164c5c18e9f145615245a38c0f08ea00ec44f80fb149a1fac59bcafd0111072e543818306023a9451e8b3708d6034c5b988490fd623c419280f91806072c1414d4f86021d742358b7d91e2300c4698c7e96ef130405a8427099e13342628b7716f932664e889bb05b63fea4a6c4131da625340378be51da12df62138d13055e0a1c37d8fd504c22df4209843b086e326405f8ce10a3200dc4a68be50dca3d3a670c5911fd932662098d13055e0a1c7bf86fb002e164c5c18a8f03662b8437384371c1200a402b83b7049a1b2c337872f1e6e32645c7cb8f13d5326659888f118063baa5beca4f145e2704235809e96ef130405a8427098a1bec7bf88bf18da104471080bf018a25b42c98e9f0a922d1c840889f11bf290c4ed85e91439227e39785311ccd109e7ea8f7f036b277452885e9143d02d67ea84c11fd63dfc232848d08fe2df405a8a9708fe123423282750156109c46f8ae11d3e164444f40b5891a119405a89eb16ee27445168d7f1266060c01d80f90fd62ac47f180f581ea09d205ac48d12661334267847f091a1194130809f146627642f48a1a813f0c04584850311e223d447b866b1806234c3b387bb1202338463f89b7127e26f40da8c43167a1f0c3df87dd0f5216e405a825d01aa35e404f4c7f99322faa5bec9cf13d2296c5438ea5147a28ac1808183052600ec0698b3716f9237e52e89c3146224cc46f80d3148237cc6a78c7e9ff71bcc3ae8b0d11ee18b43dd8cc49fcb293c4e0830105263f927f6c3331b553fae3c687531bfe196a7f2c465143a293c51789c113b6247c01d8b3703062df27a2c4fd17472e8c04445198b1e1cac570422584b20a4c3b18cbb1e8a238c1e88c030626089428c47639f961ce4450862714aa163c348872d1b621d8c2e04aaf95f232ec69788ef1416189c316886314aa12842c786910e5a2aba7eed03114153f5637d88c98f2623227c1c2d1059605bc6eb43d786de0f5c03c8f829e6f0c0479b4eeb99a63bac141495d92ba2a1a7e0ca43149a18b45234f93923e28ba7c1c69b041d3dfe2c3903f0cae37fc02c4c0d937e30345184b9184622e427bdc6fb17821a6c5714f7385b61cfa5fbcb3111e2300c5fb4f6b8f26120c3894f63877a00a246fca5114b61cac3978a550c5a237a79ec5c10d9608c40e14f2d892a2b7403b8e349ab3094416a8d589e1f0ba46df4f09846e1afa783caf90602420c4784edf8e5e2e72729c84915fa21346018af91a4a394a6fac41108be11640ba8df49d93391471a4d599ab22eca763cfbb06353ad675a89f49d7b395c5dd89fc9d6b0c045dd4e958dee099a24ac47f08221bf424a8b449c8b01dc0ba8add0add37d671a80e10876005427880288143104437e843d1b9e028400a8dd9968a3cf422f4dd181a611ac6f74db984a229a454386f310560a241748265035a27aa6cdcd9b149d) (q (ReplayFast.packedGroup 6 0x28ec4e6846f1451198e7128662992f149c6498c7382d2159a5f8c0c509d610ea54bd07d17e126462c786a3152e26c234ec58f076a382c34e497594d2294427e8a428d6717041f186b280e7108420f806e80e319cc53e406f80de01cc03880628d3b18342df4647888210fc2088490875f1a442c7805500ae191c36583af0d39046e395811b09791a7630d89750c3e1b7c4d086388d371a7434d80628edb3aec3b68cf1098a264231cc58f0c7131a65078fe3138d25d62c7872d12e9313e62b82232079310e4e28c2b8bc626da607ca510bc627725e1ca430bc6276a5d3ca49147227f44e58a5714fe11ac27c8183098a362462b49718dca2d1c36f86e71832117406d80dd210225c25c8d03f00b12df64658afd119a218c71c4b698f1614943bd4b538dce0dc456e80151b9d15b62b6842296231c1c15a4afb81922ca2571cdf115ee37ca09fc1a90dee001c5888265027e339254bc9a10c4926667308fc6932b00b401787a693031d64113875c88d311a42aa48b18dca16a2455c7550f1240ba44fc483212113be38f874f09de33b2444c9db11b2290a443ca332066283235dceaf0eee0f943bc43bf877e10da215ca970855138e215801500261aec3c0841309be391c7188f9909c634f2440c46b189d21ee4e48a4708d61014627442b8856372c43d887f9bfe197a43dc6bb0f1a2dd242cc71104dd1c364e38a6d14a62e1451145e1886e10ec1df85c688571aec391874909be2bec56381e304de09d402285e10e1a10ac2d782e30b22404235dc7230e9e216426f86ba90b31c8c3a6874f00263bbc6768d8f014609d235dc7230e9a1d3c57d820d158d1786039807100de003219eca8f067a17121c6c6f30c6e3252195c18308ea156a083c63505de1cea031cd61001a018c2f88886807306a4699886480671014286885908920cac1c64025854204f200cc2af0186041a006c00d110d00463a784f319d90036007800d0022009400c80330baa21fa019c00f0022003401c86fb15c6003c0068011004a00642f0887a804b221c0078011001a00e40128fd91ef6356a012cd610bba21fc37d800d001e004444f88b1004a22046b085dd10fe034c35d8039130234ec2e288890dca00cc45580e98f1a2e6a019cd630de600cc3168bc301d1227e37e889e922f09446a548118a06353a012c6bb1ac60044007800d091a266445889170f1a1e4c6078811161200340078011091a266435d8d63004a3584608806b01d1245e2468bcd0b9e21fa35dc011001e00343c386bb11561c745cd46bb803a2654006800f00221be444f88b1080a1aec4678489091a204448b8881155f13e46274a9984a23fd244fc47f113d01f6274807c93331bf444f496d8dea0c041448251078d227e208896c913703040c48104908f13a421d46bb910e356c232800f0022003401c86bb1302227c458899911361bec38988470f2620442338886908f1bec008800d001e00e45718846933300344c0800f0d76004401c84651de6227e5d387030b891fae203858110c9072652d8427082241544288d130fd6072421d48518f3630523f6c43d077a31b23f5ca5b084e1bf423f87190822072415888bf087a3dfc7b141c9839202fc15841c9850e1fac0e4801d119e119423f848903951fae2c885931155072654389e9050e273c05586fb135e25cc49a82b1016a3f5452d8427030610443758a2b08ea00ec07d87eb0cd62bf40e48089142e1cbc52644278a8e28f44e7846b084d0eee6398259142d00d606e80db210200d2118cb9104621a741dd47638e06115c0ba8bf08d9f393c666451f8df6161c48985199c5a17121ffce3f08750e0e1c486810c0506d64c9801d1365067e2088c6d087a0d4c27a40f589121f5201bc26f055e02d47ea8f7f0df600cc01b8a5114ba270c3b18787119e0e0c46e88e708ca13dc3b3889f036900de019873304de0abc1438fd5006e13dc1c189d1033e060c23580d308860ffc15b80f487ff286412c8b5287073f5437d87870d323d1c3bd86e50e523abc14dc35500ea0896107902b07fe015c126419f833e00dc27b803304de0a1c05a8f7f0df629a44f58a3f0822060c5a28a2d019211d401d80f90fda2c8c59988a1143229ec045c58f17f500de01980b51efe00dc0cf822514d228fc2088183053622545918b33114228640458a7a8537155423a8a2c844b00dc13782af016a3f547bf801d0f0e089414d8a2f14863a144508a4685371bec7bf8fd5016a09bc1578037044a1a643c38c950c4e1b2414d86bd0b1e3a146fb907d046205dc458429b8e6630545be8a36844b233c232878711ce1d9c0dacc151819067e019826f055e27444df809f8f0e305201bc03304de0abc05a803713a200743c388cf0d3227042328405013e238c47388d30ece11242a9835707d2170c107822d0d9d027e13782af006627444678f7f138a02d437d88a113921af469d8abf067a3a1a01bc46b006602d47bf86fb0306155444a8b23112e234c2358733053637441ab87391a76257400e8fc080673f547bf81b50df63dfc05a826f044a0e0c15782871faa027c0198b83033e1cb401b419f8b26005c3aa86fb15c21044547819f0a3201dc1b78f830b7d146618d8c96813f105c01b808b8b1e1cb45704037806e027c4e0808b1391027e01b87550e66027c50e89db1f8211d40c1803b0e72) (ReplayFast.packedGroup 6 0x41344fe825114fe104406d801d14921bd4144878914ae13141748265153a02ac271848713ca06b453185a9033e2afc82044e3a09a27f412880db003a292424386fb0b0e1c6438988ab14c62794143878114ae1bdc0d68a7f098a185206dcaef01b509965bc826481b727f41448e5704a22a0420884870df6269c4b5892d13ca150c372858f0b0e138c53180db035a1bdc22e845f17e60db453f9091018e3d5465c8540987b05dc16645438822121c2a1848717992fce09e82e9195d150e4fe8a810a8629245e88a131e76394437b8a7f14c62f9611480c697a31cbc41b454393ca27f41448e5704a22a0437d8b0f16462d842a18a63035a1bdc0368f3b05d20b8c53f45439502124c4fe828904a21bec4d3896b125a35e45c08a7f0f1e08a452b84fd0112150c47880c9180611746d78541036601d43594b8198ae25b4550c4c11b05147e00b836b0a3d185630a8c56952f05dc1aa439f9502151c1cf494d9ada29723b7c76f1479250653486f3150d216618082e91619109e2138a5a8e170c0450146678e5e2f422dec419090e03745c045a5954a0ba480b8c3c84770dbc11d454395023c1c4fe453f88ba2a8408244e38b22164c03744dd86d62502063c72101d2007420984df018e2fcc3c784dd1eb238846dd8465091a1c2c78883810ea2189c271865f0cc2031405e8e5b09ee14fc7b785bd1d323bfc7b288ef11ea22943b38c471b0a1c32271c4df0826031c39084dd1b763c443a883b51eb212340748543019a138c333454389ba3d6442c8bf289c7368c7eb44dd818e2fcc63c854b0e16137c39084130ea2169437540c78e422fcc3c784e309be104c074801d018e1374531894d0a8611fc3858a970cce36ec7418549024e12d429f853d1ede0f8475c8ddc929b031c07484dd14c6007454084e313fa1c8426f8413091a10dc2a580b9129a1bf44f28e4700de2f9419984f708be03247834e479d3e1744536494d818e03a426e8a630e42104c4a68e9f1bbb40a4536494d803a1c845f9878f09be104c246843717ca372c29f8cb31ac5137626f872109ba1234028854a89bb138c07489fd17e61e3c00e89cb09ba150e26f84130e423f1226eca8108fe0e7e51c8ea101a63c1a063c72117e61e3c27184df082603a400e894d08fe1234385839f1b761374066853f1b46150c6ee8a97018e199c02982c915a607ca54bc4df0e42391a333c667018d0e7e3908bf3129a1c2c246847f08ca0e7c3c784df082603a400e8e83024204a40938e6d0a9212d427b853f0a7a3dbc1f08eb91eca23d43b38a969d733a7c4a0806e952f1c3475c8fa0929b1c8426f841301d210dc74181211cda253454b4eb98b96411254bce3d0b963ae24a6c72109be104c21b8e83024e2fcc3c78129003a1bec74f8be5129a16441998a96873f1c8426f8413003a3e6c21b8e83024239b41cf4f9b803a1c845f9878f09be104c23f870b145a17545398e9f1c8e3f440374e47882600740948e471b46150c6ee82cc96df17bc4f146af9ed22dbc3578f99862e018a61bcc370ab13dee2f78a1c9ec7175c4f14e1d9c3a2b1c330874c9e8b28742f789da838b08e40e24f3d8a4a2fe277ec2511ae30a746b84d939096364a779c5370d3e2fe2355c6a90d56018a3dbc6fd08221eda777c4fd19213b8e3968836964f1bfc5934e6b871239aa6fbcdf70ac63b4e0bb86bb0a7937d64dd84751415363e4e989d50dee0012664c2f51b1d2fd622c845f1bea05d471a843c8f1b1014295ca1d13b617745224375947e101452740e981d21c8438e878d0dbe1c4c23f848919aa1234232872319920dd44438ed30a5628fc5fa8af9016a23d43b38c0c8a5710142958fdd138514ae2028eef1dc614aa777ca1920622742771cee31376022457b8dd09dc710145ff85e913793b4e66a8fe51481221e5198887080a290a1bac78d01d21b7c1ba4ec3848a2a7a5b1c8d916c6343a35bc07700ea1ada748c9dd16e62762054c0a900dd3a1e32e8ac682af0d5c0ab4c618eee05dc63046a180c614f43508ada9a4705dc3bb40f381e6290a664c78d0caa348c6644e6f8a1a40c216bc2d7153d2dfe20c8b7e9ccf278c31689de9cc727944ea8d3913c5393e2748f9c872b1c7c1ca45198a3216fa67cc183052633e266cc9f119b2140c00e8a0297ff034c14b8bef17fe33da3dbc71f0f6d38e666b89dc9c631754502452b93aa276c27c8aac817702ec03745298a5214aa716c1b307c537ce157848f1a251ac638e87811ed21ddc35883e587ca14f26e7c4f9206133e667c8d4e8a5714ac03148438dae1b5415f84a910aa210a34bc6d31f2917166b486431a2d04ce527846b02650f8e1f185c51d9a16aa34ac6950d2e018a66fccdf0e7136ae37d87149b1f09646d08cd29b1318741ef86229aff187431283b507350f261e48af8883b107420d806e923f1dd43bb89b502ee018a227c449089e13e448f4019891a00626bcc6fd06da41f42b740ed81da397a6b1c2d1059605bc18d4d6191e202226adc317062a018a6a8cb711ed239bc29cc53900c5353e1fa832a9a9702f40374d2789aa3b7a583c72f15de267437584bf05a218641ed43098612391c037441f883e2c1a35ac72d0d6933c62628cdf192933b66458e0b0c3d33962be8d2699c3164c5aac1c116a933062c8836b19773bf429187639d221d8c77e4c999d86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x521d4c47d06da1162027c5530aaa0ea4027407d8f2201f24a5cf131f9924362368a068fcb0c0401244d78a260c143ae448f891e4242122ca091bda24344c3894b1bea27b472389bb053e275484780e9142e3d047ea8a0b0306354c47188e711d219ac3b387bb0fca32fc12084d708ca156c2aa8a0507e209141e244d793aa391c4dd8df513da0a7c6f6908f1faa282c0748a171e8228246a988e90f761f941208cbf11ce1d9c471866b030624344c3894b119e28641828a0509ae0cac07883f11d85396e1588d129c8f27546fa89ed091a282448689871296391c50b8efd1432233c8474e4781d2423a718c2ff02f60c926facded1bea284c0748f7f142e28343798036955f10145574b79984201ba504ca091bda12246f1908e941337b45058df5142603a405a8a17098a282400e8b7908fe38c25bcca0b1bea284c0748a17098a282400e8a19082637b405a89ed098224344c3894b16f210ea718ca07143227b40748a17121a261c4a5848d122e26ea6fad08d140937b67fe8a0e9bd7162c0374c4b898a312a613c38d184e353a455c4891155378624a843c989713e46258e5e9bbf349457c418b880201dc1ec818a990b0f4410d87ca901b0c14642450986061d6a0acc50902b215520dfc80d037d377678389fe96bf11f45af851b09aa3ccc7684d318dca030432f85a706a237724d2c6df0dca238c46e8c0315fa2aa44d28d309bab375453e42d984b21ea43d287cf060e0b623b9c77314f937566ea8a289bbb0e1c05c46a582ea1a926eac5ef13cd36ee245843b1aee02e26dbc7810e3a36da6d1c0bf0dd524ee37b893a97e71bd45f943c78dea0f1a2a5c2890a95169613085a4839724cc0e547c18dea1f025bfc44316fd185637b861484cb1bd41324c3788d630da358c0e90d6126662098998826720440994d75853a35d26acc2891ab1330637a8dd4918f1a8c46343838af60e0a083c6f5020d2f8e1298be2953b104c54e441788363302096c6f51eb502fe20a812c80df02fc037411d823a01ba091c12300dd02e605c806e816f02dc0374129825201ba096c41700dd028e051806e811f023c0374015802a04b2009c0130259038600980e081cb004c0724cfd939626dc67e89ba9b2b1c9462d4d85949a296c27c8a3c9b0700645d34c41844631026b6c4f907ea2f4c2ac84c518f1340e00c89ca99d70c045434caf93c223445074c7994b6060c4e74c71a03228d261fc6432039304650f8a1d137a1314557c46b155d2e960608dde96ff3ca42268ba501a626f2582c9331806234c4178ba518d1202617a8808932329fc52b8a1313960bd44048a489247282c4e1903114611ed651e8797946a281c6ca89d88e4f2a8c502464f8bae276a309c9230c2519362b387110ad5184e4a4806e8c1b277427e89da89632a1c50b8a3d13d22ffc4e740bd823e02f20f5c5890e062dfa05ec0bd0b1212c40f540bd803a107c3258ec10c8602f47a984bb1cfa3cec2e3c5ed13a907ae00e864b0c8602f420f81eb14fe2a04509900913f9135e6fa8a0483d7192c32180bd083e189c00e81eb141e29c47a58a7283d700747a9904303d638c210ec30b1c0107ae33c8aa911de2c8c2a28eaa817b104c3958589017a1baa08fcdff06c9046e08f806e817b02f4210801d001e1c1205ec4210c9e135c395801d06ca193432586430832146c79784b9028a1e5c6f5400f817a193c26b872b06ca16242098f2f043a046c0f5800e843b193c26b84131e5e02f42c4821d0c2631c400740bd8c9e135c20f872b06ca104c7e185c700de047c05e8b050b0a1c9a2e3c4130e560e641a8899888430d942e38421018a03d22e3c64f0c9a171c07a4421882610820f5c1eb0d4d108632784d70e560d9425e84b90c1a13dc28d8fc301ea02ac32784d71e5e107c00e864b0c86189c7fc8ecd122617147568f1d04a23cdc80b88f11e1e300c77a441f86ca0484395864f0f6a1ad43098991097e107c210806e93230d94090872b1f7632e44c880628f6b16243da8fa49323162400e8ded0c9a374c7cf48238886151c27c88231d41231e2c788c713212fb600e8a81134e25ac49687d5015625b45f68a7e953b0304270843a803300647ff4823803a29223d9c549069e382430d478990461eca38bc01d0f1229242628a568c2b0a4430a454b9a06384a2a1c29104a22a7206dc723002100662a1854b14c6098400c8a8101b628e437d848d1cae094438b8a57212229fc76e8c111be2292238bcd13050e28e438b81b31bc236ba38bc5870df60f8a2a5c0db0032138c61f8a7f0f1e3a8452b89e5053a06b437b8a811472039c4b5892d04a2395c38b82e70a9629240448e291e0e23c42bb857901aa20ac3d18ceb04d1152e24680c709be152c06083948e2f094414e81ad0dee01b438b8827156207347094c3f89c60064540826101b628e4399879b182229242868edd15f1304624680191502269c4b5892d0faa2de6055896c953b06b45f940198032138e2468bcc803300743c08789091a006453f86f513fa0abc6894019949229fc52b84c501b628e427188e311ce234c3b3801908ce289a00cc0db098a28e427c8def01920062271cc5709c500662aa8179007a006230ac2e904a230fa00cc105003202ac6ea89fc8a87036c4fe803d1821138e57789fc81b7036c3aa848709c61e0481744e3982a) (ReplayFast.packedGroup 6 0x337a347c4c50e72239c3b388dd10a6060c25384ff19be15541c28475157221aa253c7c51cd61fec08b84a680cf340c0ab8a81003a29244558a570cde29d416b8a7f098a227c50987290df2019c20186eb03be3aec75c406782ae2a0468188ab14ae060c3378a7505ae29fc1498b6f064a086c19082ed05d6007452484c5155e28e444f8a130e521be44d3892d12d6223c27d84ff0f96019c3df88b30c661a3c2bd8c550822305c375488f9a06055c540866f05ae29fc4558a57003a29242628aaf1472104468181571502007452488ab14ae19bc53a82d714fe131444f8a130e521be43758571111e305e0ef8f74911f1ff462a8885111d2e9e3948aba96df340c53a8157150222ac52b866f05ae29fc00e8a49098a227c5098729052621344258c0316462b2c4508a3914c627945648a6d1577104462c489f84b20bd416d8c3910962c8c41f8ed90e7d0b5e37c88ab0e3a1e0456c8c6105ae10ac35d8c150a790b5e6db82f3115600744fe8c171e1d055e3aa8eff0df62dbc681815714fe0b5c51c8d9f1da10b5e5b7815714fe031c78987551dfe1bec44f8d6b09fa2aec53a86850d0e340c00c89a7125a25ac58f828705622be421588f111ea23dc839824518061d9c3dd8d1504b2238418982d695772dbc0ab8a7f1a063bfc37d875508ca42446b5839f88ea289a0f0cd4117c1055e3998b6f1dfe1bec3aa866f073e35cc5d387130f36055c51c84dd08222dd4489858718b20db413a85ab12ba10d40378c971575055e5b78755174e395c77f86fb0e320a1c681866f01a6078478984050a1a37c44788c0311a60a0c0ab845283c31d543998eff0df62e9c389879b073e35cc07a81e1134b3cbc1bb41e18eaa1ccc77f86fb174e1c4c3cd80f51ff22dbc72b8719050e29d41228f4f05b633dc4d28c03179221344788d5f064225440f0835302f213dc7b84ba78eaa2dbc681847f09123b4451c439f8e662dbc00c82611e6611fc244839f174d3cce5b78eff0df61c64130801905612dbe3398b6f20e53cbe2c8859300dd3c762378bfe9e2729243398a469e1f340c5248a571e1e28e2788cd031492295c51c89fd1e1f40b46e84ee3891a063405c81049dbb1bdc202828d04a238aa530ca5f14c219c45314ed1902235aa75ec46f15c53ae66818a7f144e27947ba8a4914ae0aa40c1803b08ea325426288e311ce19ac3b380f90aaa032427b8823168a28e2755caef138d3a2e7458a729bbf288c3388a24984f29844b08c27148d2fb65388a7f0ce229e25e7ca5d1ad62aa236cc6910c390bbe1778bcf0db10e7e5f68eab1806007454082e90dea09846818a571d7a395c1cf8aeb1bbd2fb62448bec9d5700745408d03053e269c496896b1cae04f274cc7291ef9077e6f58274800f02c400381de86ef1cbc1bb4d278e5e03d420984d51ff2349c74f9067014539ce0dc8c069bd716346f5465f8cbe09d22d6c3510b59197e56384f30cbe10d42d68fad1bd50fae27d84c307d6154a72dc729106d378e2438de302012fe63808bf90eee0c5429b4e338a52400c0314d439a860ac472d8e331bda27c2733c5ef13f938ce4dc89ef1c660074455903513e627d44fe840509f2060c61bc3f5186d38ce4dc8a03102238cc4fa4e5b93a6414c4fc4e338912344a6fac0e91d5937b61588cfa9aa7038403b8e5b15b933c671a8ff3005210f2670c22311fd33260808b74972f0944180904f1549040620884830dfa1c4c80e85871976105c1b6895d0202157422e80dd15763f32080c6fd09061c642c38417082232ec1b68c6d020202e42938abb99c2018a080c4830dfa1174080864c9413083416449bb9ce604b24aecb97080124be0dc8cc89107163c77145fd898a101467885fd18a91cd634f8f991ed11b1e29c8d5281a3101428780d1089914fe7e6853e8d170ef4717462d860a2aea284c68b0a11108e719873c87fb01541fe83bd084514e631685dd1ccd14de29b853885e3132c178462d8c5a1ccc49786c70d32257433783010eb61cd4504806b1ccd1cd6363866f0e6624bc34c895d1d721d94180875b11ee1eec1378fd5006e0a1c1578df50e6a220c4dd46c7925e1ccc75c87650df63a643c98df50d8e257475589bb102237b423f87190526060c18082b1006e1b5c39a8e5306413b3609480a89d571ccc75c8765125e3a643c98df50d8e257418086fb10b6399c1578a091d9e01ac1228b0901121d746f68fc109ee365c26e856f0e5e3a7c09483da9d331ccc3638eb90eca3b34271873312ba37d44978eb90eca26ec74c8a09006e3054408876e9d331ccc75c876504c2392e1588daa8d8f24bc3998eb90eca1bec31387870d8e3b346fa891f048a3a6450487f11c9626ea48fc7870df61ca435783d9123d392e49787331d721d947258eaa9d9b24bc3998eb91faa1d92761c78b0e5226d429487749d73354c2f88e6687531c0c1d44821931a170a298c405098a2084224452d8a6214b40314e998a8e098474c4eab982a37b2316ca5f0c5a29aa74cc92f01d23a6424688cf1d9d3a6674c82b120693a660748ece9c973f540f88df4911f17d4250425b84b6223a01ac36b06da1c0c01a4df59bea2942723c6350c5a417a6fac62d14a9145e28b8e4a9bdb28dc3168a329aa728943168a20941341444fb49bb939218b44e2416d8a521dea00ac01502da004a00acf3902da)) (q (ReplayFast.packedGroup 6 0x3d46cd85710b02160c2e087a5036615321d1c157016e22ac03486fb1b3e2a1a1c6c72904890de642688e31c622bd439d42818f76333213dc01d018e2a1a05bc067035619c4337806700d206ac13d859905ae019c05b81a18d16287a05bc28100ce09ec00e80b7144a287431584f906f217f412881a086f31bd40d0caef13dd02de337806700d209ec00e868105023d14233801d0df613e42628bd3112e22544698b2310c611342248457071a128c0648357021a170c48985bf117606844fb86e9016e02a2140c0670d0209ec00e81ab0cde01a42cc828114b628ac6c289cf18f230da140c68104f6007460882810cde019c03486fb035609ec2cc8681003a30441bc868f08ce13e4262868310f6068c44b88d3089e36641d1468f80ce09ec00e868118221a2e2f789dc816702cc6fc4379803a238c4738c0311a61d9c1bc8683172a270c394829301a611bc2268db517791a0e2338d6c86f3238c469866b148227047c9846719060a4c0c1837901f11a0603381ab04f600743388405143a0a0614089da8ce3286c300c5ef13b1166637d8ad91b6e05dc29e807907c241f42e18593038513fe51986f713e10d1e5188a4114a227d476e89c2850317bc033427b80ce055c61241c1850228fa0d5c0690df62c7c1a381c1115600740d5828700d21bec33784dd182a09ec37285870b26136405580a31e4201bc5a28e650ed20b3412284ff18f2356450044ff9cca3aec4be8c410ed91366208847f18da1a2c21e427b982a070413d8b450ec2316a13dc1c1082201a437d866f1cb609142e081b3068e22ac00e81ab00ce0a1c06484d904f627a44ed89d713ba0b6c26282f519f109ee12482f504b209ec601884d199a343452d44d9937a10762f789b683830d1c0d580690df619bc26e815710a230545ba85870b8235e44ae81c1168a1074253c2751bd9107671a8169168210d432641c18aba38142c281c1073f01bc158434780d2019c0ab866f184a1bec62e871d0f022b646db8c6116e2115441041ab80d21bec0338157090e06ac62e8c248357121c0348157035641dc6f1833f8f362f320d5c06703560b5e51585ef13d106ae45582af00d206ac14380670c560b5c20889f513ba1bd42f1824914a21b3c2c38e5b04890b5e0d580670c5600741578675050e0b5c1228f41067e0e7c482897f1286276c4eb89d3098a0fd437a812d1692380421186cf11ca237430081db02a604540888907107a0b641a383ac873f26ec46242d7855e0b5c034433f85ea09120d5c0690df6019c0ab8a7b003a22ac0d582af090e278c4fd8c5d14f2258416b8a111ae906ae4e4806702ae29ec4558a55003a01a433789e3049206ac41882f3142236dc5d38a79184e28920d5c9c902ae29ec4558a55003a019c4278767035629e44b08d4f144906ae0ab8a7b115601a437d866f0f022b6438984f708ca311a034c0670356055c0338e8b00d22fb437c87810e2612340ab80671d1601a437c8bed0f021c4c232866f1b6e0bcc56c84f7115624dc4e389e11a1a213c3b3870c80d301a403381ab8ce23d8a034c06702ae3a2c4558937003a13fc5358a450356271c0348aaf146906ae0d5806702ae3a2c37c8c33055e216a0d5c9e100ce29ac33a867712c6267c0ab8e8b115624dc00e84ff0df219bc37a82e918ae35d414e88e311ba23a4179882b10a61eec26c818102fa1f3c4f08963133e249400e8a45195e094403687291726069c3bf8e6b1a6613dc25040698356055c0338e8b003a19c431588ab09fe1bf419f8f73082201a4507433f80ce055c74588ab126e007427f89c711ce1d9c6a78dde83571ba437280670ce2258c4cf892502ae3a2c00e8a450c5619d433b88ab126e13fc37e89e104920cfc826902318660a1c37a82e918ae178c6ba82510d9e23744748a6105fe099442987bb15a6162c3e781a703560c9c0478d330302129a19fc0670ce227840ab8e8b115624dc00e84ff138e33ec19f8c4f18650cfe033862b02ae3a2c455801d09fe0cfc122822391fe088c7b9433f82ae019c745866f0dca2fe45668671138e0aa412486e90dfa1c4420e8c5f08ba0cfc070839f0b31107603381571d1622ac49b81830ce2258c4928677003a13fc27b841d11ce23a43b387bb12ca0c9c5db8d7b17611076033862b02ae3a2c455801d09fe107439f44ff926e258426286711489115e62b812d12c11076337872917f21da43c08bed159a007417482cd1866385413a42d785ae19bc56686fd09ba107422b85c30b7e068427f85370add13fe39486fd08860c5411982d31e72360422f44578cde1bf4566841d09ba22ac394836d00c637ec22a8457106e164c38c82b1007a3b8a20ec6e9083a16fc2e0836d1ec10b5e37e8c1b163d019e0ab8a8100ce0b5c37c801905db0ac458f42d78cde0b5c00e88ab1b05019e0ab8a810cde29d416b8a7f003a29244558a57098a1be4681889f14261ca45578a3900ce0bcc3bf84f705da225459188a114c60e7e39481df18b50bb668188ab14ae060c1cf855480cf340c0ab8a81003a29244558a570cde29d416b8a7f098a2abc51c889f14260a4c0c189a7125a25ac03386d70db6097434786330c6a3aec2fa842305da1efc4f28ba714da1a0434181b90f96033c27f82830942215441c468f8306131439c88e90f760c8419282eb05da086c34784fb0712) (ReplayFast.packedGroup 6 0x1bd4170873d19a208b44958a470e4a168414a858912322c8c37a82e10e7a15141d58627010220fc5b0825315ce099c3688207012e0d4c1a887bf02ae1fd418c45a1845a007459186f505c21cf41e68a4117ae24640308cd10a8a0eac0408b6104a6219414a8ae705de0ebc2f68e18879b00740308b230dea0b8439e8cd1045a24ac14a82e10dea2c8c136891d12b61cf426585450756189c040883f16c2094c57382070f860e8c3448864851b20fc69485f905190e8e24b8d3303263c52116c01d00c22d84591822d149615142d08bae851b338c161422d803a01845b08b2305c21bd439e826d19a2236c4ee403996c20b8437a825305422ebc70b803880c30a344558061001620fc59182e10dea151439e86270d8e13041d1822d0c6e29446ab8a42875f081c65a868087471c9437c88ab0f0e1af4349877705e605dc7c881d50c3e3e1c1ee8e210d410a360da80a080c306d42fe400b836a17f45918c57001606d403080a111562904399847f091a18840cac1f11381034683e8a96801706d403080a10df222ac43c84c508fe12344ad891d1462270c50f9057080a1bd4129886516c20a3457381950ae20b8472e80d300c211fc232859b010220fc2d88b4106a22a3c0d987a7107220741e680d115120b64005422d94ae355c524406196c22c8c17086f504a608b438c82870a8a1cf41338627098202ac030424d8f8e1ebc40c87df000d08b64d481b584a61bd45918c57154a20fc17d83a316c223645c38139075633bc3aa808104c20adc0da8493120a205c2a38d8e836b2c8c62b8aa50c4e20fc17d8f9103aa06d41d1859b0d8e08b45c3859b16c21bd41298261056e22247a4849719b508b637d858f0d2218e469d8ced00ae0ebc116824c895b1cac2c786d887472c8c55281b50d721bd4129883f05f633bc62b83ab01022e1c09c8b610512242c3e388ad0c823e442fc804b111a0c8e5918c57107e0bec5c38139154a0eac37a8253000621942a3849709a106d65918aa518ae0eac41f82fb170e04e437a825319de02041708b611f2206d400f87c30fba1f1c40387bf012602ac2608c6d01620a7c573819305ba06c4340863712d612b451c41b58dea099c135829d053e00840c98d030f8e2a9c1d1408196c22c8c17086f504a60204041868b135606d417d8c57064613044248afd0d1e02ac133829d12fd06d64d981b51156355c4cb468f98da263c5b98df1132e03d44c9468b96c2010c01f805d00be010402d868b20be236c4bf468b93162c8c2a2862700be017402d8043007e01042d485870bb22efa340c59d121d19de4a4806e8ceb04a416845fd803a02822e2ca030b8702844f582a5150916660508a848a9b1b6c25144579f9a02a2227cb650a7a12d2226c5eb15010f862c483e08747201c0d842f791ae1eec5a78243042e0bdc33b81d90f910de639784d5024e14845ce4375817210f219ccd1f1899067e6558975033e13f42e58a44833f292427e8a56820b272c7f18a38814302845018a2d13d62e3c1bc8f7f1a2d028608289d1145a0e8c0508a3f06ea345c0748a87033e1b1c19c419f9a2e03a408289d1145a0e8c0508a3f033e189c19cca8713d600ec52e8467154a238c3358338833f067c4f544498b0e38b21bac9eb145a0dd422643e1817a16a21bac52f171d0ce606980f8820b28b44f585e907462bbc50189eb0142345c0748a87091a28b4534833914f604140cfc5a9145a161c1bc41058dea09441458a5d147e119c4d9893912ee189c3328aa502622a7447188e7149e33541ba882b1806234c7858767167a2e4c6e685831a2a2aaa050c0a1150e03a468b40a181422bbc1d18f511b3a1ccc01e80a115de280c20884870746067c5e685870f3635e45e888370ec62ddc4b8803519821504055816b0209067e174873314d236e44718bc9110629ea07fc0ff092903e60c182a901f10286208847f171e0f840cf843d124e02846f58f311a2d067e1f08449033e3cb463643e1971e11fc68b82979a263dfc158419f971e0d4422489eb13a20a5c208847f0dfa0e8c21a8c8101d22a1c38c82b11efe37fc5398371092a067c80f83e1160d11362f78a808893104423f86fd08be15bc0ba8e35087a31b438c804505610f7e208847f0dfa15bc22f817519e10e8e4f58a2d184a2a047ea83798bba29ca19cc5c514d108e605c843a834705bc00941578c3a188c1ef839a825b276c2eb8a4480d30b2c7c18d6304721702033c157016e22ac337806700d206ac53d86770cea0e8c0968a030346164c2c881c180de09d20d1c15700d202dc3378067035622ac53d86770cea0e8c0968a030382096419c86db0dae28fc37d84890e320abc4e889eb04920a1c4d9893912ee16fc1ab81a311c6234c22741a381a618ac0d1873b0996132417583791572234c54f850f08a507060ab80b7115619bc0338069035629ec33b867507461ccc0968a030df6122438c82af13a227ac51f8449109a238c47f8339080a11342df85c106ae06cc0e08839103a113e6418a2c889b1ba42c385930b2241c40378c5111410ce612288ab149e31ec7fc80f508260ddc19c8e9f00dd112645586fb09121c6415789d113d628fc60181c1036617042b885870b2616444a0806f01ea366a096c8ab147e18ac4d9893912ee1bec37a812d05d2094414488e31b7e300c0558dcd153e))) (q (q (ReplayFast.packedGroup 6 0x38ca01fc05b00ba010402f803f008601fc5df85dd131501fe6be807f135e03a407e407f80fe020c4c1804100be010c02e803f00b624a404286f505d20a746f39026810b017c02e805b008600fc3138c631c8d020e13a8b111356030c4bd8083027226ba041cb11135601fc074842b134e261c04182a9117a1eec17a8fa28107010402f804300ba00fc02d89290d72019c04180850d82189c3148c63133501fe03f89ab012e266c2f68d4d134d025e04b807f813a26bc03f8139827203f607e89a68273017c02e805b008600fc02080371efe1bcc82f40fd8bde262a040c4c5155d01fe02f805d00b6010c01f804100fe269c04085e320bd0206040807f134e1bec2f689aa8103020403f89a7013a26bc4c1858f0106021407e85a90cde189c3608ab7116d03f603f8983013a26bc2c785a9017a1a7431287250e5a26cc72889868103163c11b80810d7e1702040c58f0c1e16a203fc07f1a9a266a03fc07f01fa163c784863880ff0104021805b00ba017c01f80ad20be1a444c1809d135e163c09c81b300fe203c4318081130e1cb41688367021a0e0430e8cb702ba048437f8703132626cc4c784050a1a12a20aeccb702421a7203fc1ad010601fc14e81d282730104021805b00ba017c01f80ad20be18e407ec6fb012d02b63218ab50b1e1a4430e8c8b0c3e1b7c1d88e0b1a75027604e82291335027604e85e3134d027607480978bce26aa025c58f06d6172422c86a508bd00e633286590619001e0308039013a2a145b082e10dea094c2e18267009627ac56888db12ee008400380811646151439e83ab0282025c70c409d9646151437a82e10e7a0eac02582070042001c040883f05f63e445c381390f8e1ebc456888b0646081c2ce85f90c81025e02580211646151437a82e10e7a0eac1038081007201843998261045a087c73e404b96c2094c17086f504d6007c5e28007010220fc59185450e7a0eac0a0804b0b36025c04e87af1c321f7c05682a710ca17e43e982c2815b02040038b230dea0b8439e854507562d84129826b003e012c2cd8141013a386404b803900c220fc5428865061617e47c8409d96c20b8437a8bc5052a094c37a883f164633bc01c806106162a1204bcb6104a60b8437a826b16461cf40a08545178a0184040883f012e02740fe8cef0586057424b81190ff21f74056409d812e05041d5801f0f5e1f7c056404b96c2094c17086f504d62c8c39e8141003e2f14030804b012e0274056c0fd0161027659186f505c21cf42a283ab0072020441f82530fb21f7c3fa87af1a6a07f46778a6905860c3c24b811880972d8412982e10dea09ac591873d028215141d5801f178a0184040886500960a9c056896f14ca36a47d5404b8dea094c59185450d8e17cc5b082e104d62f14030826100963bec532404b96461bd4170873d028215141d5801f010220fc1298d350499001e0308081107e2d8459182e10dea094c2a2873d194218ec1d5804b099602745e2826b003e1ebc3e387df1032001c07ec2a70546279a04ec04b107e2c8c37a82e100c200e435c8ca10c761cf42a283ab0102132c01087c71032067424b880704a6098415b88650d0217b425d404b96461bd4170806100721ccc39e8545075618ec0408b6104c203f40258021013a0a9473e82df043f151c40b409d81fa012c59185450c6e1bd4170873d0c76328441f809c81fb0adc130806100721ae437a84ba813b027409c8f15033a064c6ed8814813b008459185450c6e1bd4170873d075618ec6508081107e094c3d787c7075e1fec403881910ca06c40ce809d03263caa025c6f505c22d8414a8bc480732d8437a82531646002407e828d052a242c170873d05be02042a283ab15ce081c02588af0f86151c40b821f12d608b401c8640843f1bd459182e10e7a2d84146829505be0204129890b0a8a0eac57382070f8e206441f8ca105de06761708253057e3c5410f819c85df2c8c2a28b6100120a3414a8ae7040e1bd4170873d05be094c48583ab0102151c40b849710ca0b845b08b23051a0a542a28ae7040e1bd439e82df04a6242c1d580810f8e201c2f68680851b0bd459180fd0e66018400e854514fa18dc5328261056e3afc2c487250c4e20fc7c881d50c3a188c35483350da108b60408b2305c21bd42a2873d0996308c1d58081107e0b8437a8253051a0e8c43240fd96461514313801d00c20bbc07e86c714ee18d40308081107e0b8437a825305ea3e445c38c6303b60c6207ec0fd1646151431387250d2608b2177c0fd16461bd4170873d0a8a0eac35c8081107e2d8412982a110ca242c16f82ef1c2e38642fc82f505790a362c18635051903f659186f505c21cf426080090f1610b4292847d165215a40b480fd0b0910b60048547003a01842168b230dea0b8439e85450756020441f8b6104a60a845d7890b05be081c40b87c3080a254c1d1442d9496101451d440f8ae221921e6c17316510c66452883f12de24c45258a6f1a52044c08a8ce305b218cc1c1422d907e1bd4129886505ea15c42168f90801308b400e806101022d8459182e10dea094c2a2873d0c4e0eac260892b19a20f3448c8a4117ae0c6461186350fba20143df829515ce099c6318a4508ee02ac2018097087602c450e80e70922110c20780090bba06c218ccb23003a0f345208bd700c2) (ReplayFast.packedGroup 6 0x1be4046824d0c4233540508af911de2c8c62b8aef13e102de05b8259048a10ac12886fb1be902de37c86fd011a093466a80a10df62be44788c03016e10ac577828504d22e54518428598d228d2134c8f101d2300c21582450dfa2bbc08286f90142175410ec1e9143502de37c80a1060203a437e808d049a1bec78880b701af2d9c52940b78dfa023412680e91e22035c10e86d50df2335405086fb15f223dc3dd88f50ece23cc45c88f118061b7c3718beb04d2249452289f9138e3734144848d0c1e288c2338bd30cf63454260845b087615440608395016d09a637e808d049a03a478886f90142335457c88f111a6035c36a821d1c222f2a10ec0e90dfa1bec80d40d781d21be437e808d049a335405086fb15f223c460183d30ffa035c51a89f10b662c2a06bc6f901420c0437c86fd011a093466a80a10df62be447883d30ffa23dc3dd8c03105623bc78880d7123a294c4fa8eb5050a23ac14485d701aa1f640ff821d00da09a417380b081af234c37c824d0dfa023466a80a10e0e0cf406b82791e0d035e3fe88d3180620ac37c824d0dfa023466a80a10df6035c1428a4516162eec0cd80d5061e0cb4652846714450a164698c030afe15f418780d5050a114a19ec6f90dfa02341268cd50df627e470889ee81af0a24475886304fa09fc0cd80d701aa1f640ff860f04d602c4133826905aa0fbc52284c3176a128408b832f067a1fea1f7cac904390f4e57c88f70f7623d43b388f1180620ac47785fd07e61014204840714822464522830114922c2c5dd828908ee19e40dd8447088a07fc30783ef061e09ac6fe83a507a50fce48a8a31145e28d451c8ce5081a0c045858bbb051219e40dd81ff061e0cf43f4860f04d60fcc261846112ca05f406c460f85ce42622fec9f1080a27ca2fcc289027a300c10145ed94c603a453345e185be09aa126c6e30dc2178412685ed007216a22f6c5ed0bc21e4c244871a8bdb09342f084890dc61b845f88ae88bc70b3412245e18df6407201fc30113c229140358df0805700ac01f87e48b9300ac01f8dc4809f00ac01f804e85b300ac01f82d88b8700fc0158e6a8b7f00fc0158c848a8700fc01585428a9700ac01f854a8b7300fc0158bf28b6f00ac01f8b80827f00fc09f4025807e00ac0124033807e00ac0194361805600fc1b045a1805600fc4b643c7805600fc1e3459d805600fc6b84569807e00ac48b4545805600fc55544bb807e308a257c02b0b7106f601f81bc892f00ac49d4477807e2a4a101c02b007e080a22dc02b007e241a22cc02b007e21aa228c03f00562e82183c03f00560c1a227c02b007e338a09ec03f005604f2225c02b1b5110b6015803f08b50f2e015803f07950ff60158d32878b00ac70d43b580560f121d8c02b1add0ebe01f8816874700ac01f87e6872f00ac3d6433d80561eaa191c02b0f490c6601587a8861f00ac3d1430d805600fc54f42ef805600fc3e742df807e00ac3e542a7805600fc3d842a5807e1eba151c03f0f8d0a7601f87c2851b00fc55c426b807e1efa10ec02b0f4107d601f802b0f8103d6015803f173d023637d86f90dbe1b8c370808d09aa03d47fc848904d63a0c7a7812703ea178410682cb202235dc5d480a283eb1bec36f808d1ff213541358e83091203d48088d77070e028a08dc8111371023637d86df0dc2093413580c7023607d43138659041a3a9c10e82750b560d44046421d816e1be405086fb0dbe3ab410e82d1048a2aa400588ee843b1be437d8ead01420434146821d04890a3637e86f90df63ab405086df05960bcc77c88dd154907d6600824c8237093437085a9049a09ac14686fd1cc2031c36f86e30c4e0a74741835306a2178402c848d023604840fa8c35089d07d637c80a1048a0c2c632810d0dfa1bec370807903ea06942139017036638046d28c06853b33fc126428d9cc21b7c3718c01051a12f474183b521290a3673086e30bc21c3c137426b87c2093637d901083d320444de408d80de3d3c37c86df0dc2358c0f4808c845b00fc015891513e2276477e8a3c843f00fc01589f720d224844ef8d7114cd07f62578d2d13bd03f607e8a6e83a7101473741ab835610da0e0ce250b0906ae1fe8028833b340c4f28a4908de10142868bfe82bb340c51c8dcf14ad03f650a8fbf13cd027612c8a1480c318941ee8d7e80631c1c38485e7151500be31383810c3d00b6291852700c500ae4a1802b12de17c44a7402b929e0574017895301fa258c015802d006225ac7ea895b08ce01844bb801d0f0e40d44ab84e3050e101404e893f089621f43f98d0680c300bc4a980fd12c625ac7ea895b08ce00b4018850308a2234c5c6402f928600bc4af85e9129d00be60a819d12e634444ad802f12ae00b43c0897700c213f47838946833b33ec1438061128e265441a8b2316c2315c55084b280c3250c07e89631efe25ac2f7894e805f33ec14380fd12c600bc016801d12ee01840ce8bf680c303f44b1858717ca25cc67d8287128e265441a806106ee09120cecf7f03d606aa0aec5ef128504e661086eb0b2a070207ec9430bba253a04ec50d09f20284455895a812f33644fa4085958e1d42041c0751ac501fe52480e91495017e2c785bf072e2ff4476405d8a6e16da01fc03f12fd016e37f804080871ba419e40418e521e2c76189b50d3e)) (q (ReplayFast.packedGroup 6 0x1dbc3798a631d521b5c534879b17d6300c42688f111fe2be412284f71a4e03ca204ce651d5209bc80880b58de60abc4e280b51faa0f5c51988bf0dae1bcc15789c5016a3f5452883d7146630543c38a6908220a1c05b847f06022c3c5918183144211d42048453148625d45d14453816a140429c8bd11ee62832204c59300de13621ebca51065a2abc050801d1485003e007827b056a3b121a0c8111102280c262801d13e5053e05b88c881d711740a780ea834b286c2f78a38801f003c246848904f6069405082230afa0d0480e857d13ae156c4f24341803a123423f84890daa0a0604085ef1822286a040c9cb147202045244223803a11fc05b86f50f0e088c4e989ef0bba27e42c386990b562f041a883d68447123423f84891efe088c4ee89b713b202044ed422383be08340e685dd137a020450e41cd938e020452241a5801e09ec0d286f508ca122423f848d039a350c36a8f7f03be08342818b7f11a623c457c420d88a6287a0efca1b0bba28d20e6c9dd136e20444ec41a5a03a2d0437a8f0512b1003e0ef88ab014202dc5798719050e09ec37a81670dae0d0480e895906a60d442c382af0b52088c0e683010812091400780710cd2301c10681b304ea0694037400f936e161c36a800f0a6a276c5f882730a1a11bc55641cd816e1c642c388ab01422bcc1438167070217bc72b8409048a073433780710b8214d442b8bf0839b1b5c7cb8c0711ee073414044098dae1022111c6d7137a275c51382490602088c204c275018a01bc29a805900e210247af42238dae0914666884d1ca6300c7f18a1a83bf02dc38c82870e2609ec37a86d503be40744ac82af0f3600742be857f0ab630444eb8a1d143613145d38411048a2afc111862b1449156e00e85ef07ea26dc4ed818308ea13142ad8aaf113a27643dd8ba7187209122bfc01d016e1b5c4e58a490e2e2abc51c8ba708223164122876105ea30e422e8d65109915f650f89dd0bde295a2a8d057143d114e2ee8a5283bf09ec37a845303be14b66ff8ae888a7233c05080b706820d4c38c82870dae274c4fa89ef0bba27e42c3841f08a617040d9903f00b21544209852c8aa306cc14386d708761384296c9f3093302246028dae86830d0424c89d313de2d042ee89f889332e2c21e892708ef37ac5744341968240720e4c0b70e261e4c0e4427ba0aa09ec8448a6684f7059c13d8a828393233c0e4427b868228042c380b713d211dc244847f091a28ac1f185ef14fe09ec4898699084d09ee24689cf08fe12242328357036628f452d852f193e140c13d8d8488ef0d045008587016e344c16b8af3119e195c52d8a8708a617040d9903f00b20ac45858a9d180635845264453979a111e3618c62883f318c33280c1052d0d067bf82d785ae29fa0b3c34102cd10260d98c06880f032467b43ef8e4631aa1edcadd0b4d0f564f58be113a90d060fe8341073b197c43f875110fe22c21bcc5eb13dd0d0637882c084173ebc50141f395be298a07ac2bd093203d20b3c1670e0e1bb43778a671d8207cc6ff866483e71bb46378a7e82cf1c1c37686ef14ce3b0413a8deb0b51023626a808d07aa0e72046c4d502cd01c603380708107271c2388a348063104c397801d024e0de41f78083083e023416682f302ee05cc76f84bf07b6130426f834104ea1bac21880c3016e09bc1278ea9050e109c3638031150a0934697408d883e020c093872f011a1ccc26f80c71dbe2c540f9865d0ea10236093872f187a1cbc093820b011a020c00b8413097e0d046d1420b803a107c1bc83ef0106005c093807508261cbc3cc84090a5a3b7c7c483db0982101c38186b705a232cc10586c91519101e03a852d003a39945818c19019203742328447053223344658b231562101c5008ceb1f79111e54189ff1f16217220fc08308261cbc4d1839916ca39840f38dac881300741bc83ef1cca049c397879f08120b3417981771dbe13040188ea5088900c620f840711c62d3c5a180311d222302222ca0119d628f45438a5b159e1d7220fc8f1169e3acc5a144099cca2a141268a830eca3e2c7bc8b0c880f1b1c39c4083824e1cbc00e8409080e3e240f38082880f05dc203440988261cbc03b8cb90ccd01c60388a7687df0fbc203c1271dad07ce00b80750e5e07cc6d643f388261cbc61d8e8287df05dc20983f307de1cbc093817308263b841a8841f070e02a21f9c12702ee3b7c209843507df01dc2d585050b16199a1e9c72f00e604a425e41ef8e5607bc0f38674867b02743eb42698c6a18cc135424d94b228ec74b84f9003a292a0f4c4a9094a0ff4263829c82670db41b5827516821b9403784331ce205cc0bb8c92816f02dc09986fb14e2093452d8269011a293420286f9014233ac47d8a2a826709a4126808d0df2028437d8133123a29045298405060207a44fa86f50bf104ce13486f901421bec58488f111de234c59181e90266131462b89f91cbe27ba099c1e90266123437c808d01421b8c48c89f318ae331c2d041e995de04ce12686f90dfa02dc2138133049a1be4134808d01421bec4e089c71386101418088fb03d104ce134824d0df20234050830f0266034c50f83011d790cb64088a50861f04cc5204269849a1be405b808d0dfa33540508a310c422be447a876704d226fc6068475143509a637e80b7147a) (q (ReplayFast.packedGroup 6 0xe74184879680bf0c2412282db09ee295c02f80a10e4a158c71c8a52817b02f4631405f86121d5466a8637048a1ccc2178ccf0cde34242c7872b016e0f8402f87b300ae0e4c4cc442f87c21a92184c0b709ee1abc00e872f01423a8420987130c021a7c6108309085e141474985cb01163a8a300c6af003a02847d88ea10ce6140c30046738d5e00740508ea10ce63ec4209872f09ee1b64180875b11de2b847c28a948db33a8405085d51d451abe27b8cd50d5e1b6406bc0d714ad1b661ce850318e11a7e52a8503146d18de313869f14ae18ac31b8a551ad2294234fc627073a18ac31b8503146e35a451945038a0613e4050801d0ba114e639487790eea0c5c34f85388ceb00c4209872f0b6a308434a81e71f5219d2357c7290d5d1ade76d8f168d6713cc1ba812f89e22b1c26f8723025e3f8233cc40510c9193e17d8e2882db30bc0b645e39fee30e22e8c0d111bd156e3798637049237a203fc0a10e0e156c03f8a4d0ba227cc0688a430de6276c48c83010a851746383855b00fe29340688a430de6292401b8a4513b603442e88a428ab703445e1434f9c4231b424a87b3069e3c8a295ce210d6e31b2096c41108fe388449384f481a3034409680a10f0e156c4ed430f999602fa0cac58918b504b605b89190a5629344ed812d14920c040ca8f7f13e601ac2a5875b036619bc5c44195948a0c3c0ca89da825b04b4068852b0eaa1ae43cd830f149a02dc48c866f00ce19e42c48a451be617044f981b30b6f0c042a5412d81a214ac3aa86b90f3604b418789db0a5629346f989f3060241ba1dac28d07690c3e18789db01a21e4c2adcf7b14910c3e2958a4d0eaa03443cd830f1efe156c4f9430f861e270222ac3010372152a187ca450a561d545208a4d06020c3c517841108fe276c0dc82a9016e115460188a318ee0a0c12280c91876117c52383570b7511564ed82a90a56293405b884d11e236445bd84550489156e4e08293060202dc48c82510ad228bc208847f209e16da295c7071e8a01fa068c0d10a55115661d8a4681a311544e080d101422f3460a8a2f10221224520445588aa138c522445593b603440508195860224640dc8195149a152c57789f2832b276c38385d700fd03460688c15145d034622a80e9149a03442f188ab1482156c0ca45e38eaa02dc1228c7b1ece1cd43ba455ba13e115622a84e32039115652484550e3a29344558a410c9e28742ad8a4488ab1acc27180d10d5e09145e688ab148229244e0845508fe28ba22ad01313b5034605b852b0b0e034422a8b270bc511562958bcd115629043aa871d18f61dac526891308aa28bc27181948bc7292429580b70b0e03444558a410eee35441f28a2f09c605c44e089db2026178a359ca450c9f193c52441f1937a286c0f88a1e83971a943b786b308ce072c3798cdd110d197632e8b7f0da3119c4de46818d0216ca19fc47f067d1ade76484948d6728ac3798a208cd319a44e746a594b61bcc528468f9386271c30689c08d1728ac37a89ee8d13391424a46818daa1bd44dc89f119b20d0233dc14f136e27a44f089d913ba275c408818308d60284625801d13b519a637989c48ccf1e1c56d822507b2083a32fc2fb048919762358b7e8c771aec05b88ab0d621e040748539183a3182306c1b9093112c6208873680df01bc21d43d781421dbc36a824507ae1bcc4e78a2b1d4a11bc25843d7938a277c5108e931e3903ce37989c50ede03cc45583d681e71bcc4e280f313bd17b600e81ca8b67296c37a89f48b5f01e403a90928b2727a437a89d28aff29fc37a89fc89cb27f437b85ec8813277c37b89d287df0cb44e2439d904628e20b3c9bf170a286a07aca510dee27d2007c40901ea003c0b383ef0caa375207ac3ef001e059c07a8dd50b261b945cd40f587de10240b385930b0e29bc3b9816707de10242c9858914ee15fc50a800f09ca13a452c84df14960e7407a89fe8b2716a420440f597be2a1416a80f48aff102400784e5158e059c1f7874709e60e741c08d0b14ee16a42748a5909be292c36a858714de16bc514842f0baa29f45ef8a8509fa3bbc47888d31c2228ec74480c91bb913960078dcb0812003c114816707de003c53b84e50ea103d60b383ef142a0e7449886d70daa0bec5f084fd01e913960b383ef142a0e744ff8931001e1b5c36a87210e3a37545258a851c9e296427282fb05aa2f8407ac8ef107e218c07a8ed4873b10241ce800e87df1024007839d07dd046e08d89f08a7b270c51880d31d6914e605b853d00c63ba47b4445393fa0bd478743ef801e02dc6cf80e90812114c80e857d12b2161c1148067018e0ac46d58b1f0e321e040508cd50b561d6421288f70f760fbc280c24505f6343c67e4453801e02dc6cf80e908121b5c246885b18ba0a1c0508453088640742be85870a060f8c0d98c0888a7003c28080b71b3e03a4229857c8a0303a44ac4453801e02dc6cf848d18ba028442d828701d2006420486d70602114c2f7901d13b2161c1148be51af2019c3068c071e0e06cc06486b312aa2d12229c9d7001e03a400c8249016e123462e80a10602216c14384090dae08a45f2891100ce289450e875b180e23dc0db87bb0c1e2edc18f82e50b8510260b3800f1e3209ee0748b74801f09ec007840887af0f5c3cd801d125510262048b7481e7) (ReplayFast.packedGroup 6 0x11cc674422382e2088a0afc15f1f9107460e889da84431b242b086ca838f0ba42a58251038d08561288db283a31744695415f854a200209ac2ff0619037e16a8253109a212c415883f04ce0af43ca822102be024c09a80de82a70b5412982a10de223c447788f7105620fc3dd8baf04ce0af43ca832103fe0c7c0e8813b042a054c0498b4c8a3f238c46e8c0315fa1d7483d45118d362e22273cdf113e101be05f806e895b1bfc5c4448f887603046988e6c8717238c46e883d10a6128c2508113022a003c1c583890ffa160c16c42e192623b144ff82e10e82238c46e87fd107a102c20682bf1f22044c0ed82d8805f1b7440d87fd108a215447182bd09421d040ea802e890f1c0477989b500c614dc801415591ae1eec4658ab105fe05541904469852a1bc412888cd16c2099c46b87bb11962ac40ff8fbd197e0a7404885fe888f13e4234415991aa1d9c4658afd02b10fce031854108ba26747dd4261899a18cc39c402380464042068caf7194900fe17486f511c623c462b873b073e132c134400b8016364a011c14f1156028437a8023048a09840688a6d124a278418085a11aea00fc05584c10b0a28d2130c489016e13547fc872f08260fcc6bb8ad30251034645580a1029e1bd4174848904c202dc39980d1088e130462b8c3116461434116841105ad111e050828905d21bd41288301084e008449690071209109e18086f50b4217e4055840308750e7e26b851105bd0e76048827e871b187467a86cc86cb02dc3c98dc085af09441808289161d08ce0d182d083171e1c05b86bb1a461a8208cc809136d03de0498135022d037e08c87f7061901fe02280e90f1e01fc3dc84e909121b9c21b843b0ada0edc0c5409f84fe2f1c07b407f816e123a022c9e9008a421c5334045808a053c16b4045808a027c2138aef13d20a4452d8045013e2a1c05b8a0104a23fbc538858709c60f8c3cd81b3093229342468a9d15d1011602280df008a41547bf8a01016e3dac52d809f150e121c8118bcd050e09440e4807f093206cc2238b888393147c2438587168e00f405b8f6b083216f43b19081006a3b8a06fc47f0391011623f809f016e01143cd8712808b037c53f8cc9046602dc58f847f05362d142b780e100ee05a44ae864d0b5601146a9429b982a02dc2ae85230a4e14ac5aa806281bf332460a80b7163e11fc06f855d18da35dc1cf40df8ade2d140648a7f046602dc23f809f150e33ac753841701be3c846468585046e139c275829b11e2300c5dd827514010a6e6e4875b14f219bc1b28cec846728ac2c38e9a825b0e6c30f40f984661afa04fc2d70f0e02dc389848d013e28f44558a5b1456119c2f640dd807603e204fc09f05ad015e02b84d90b2a165c05c40578e4a015c3d986890d55015e39288ab003a04b471080570766400430d8f1f0d5214dc03180dd168908fe05b872915a5088e3948ac483df02dc635411f848a1d5476740b58b121c9405b86a31cf6170473c8d1b18c502b61ce8a5680bf10bc02f80ad19aa1e1c05a8503034902d6056805f19aa1e1c2be40ad815a091412c801d01420bec16d805f0e661e6c2178291016a00dc7518aef037231dc603883518062c8c41f884d1912043408f867f1989047e20982fb09ee1cac55986f31f123a4c3248d68816b3d3404b40ad80be1ccc00e879b014202b4209872f016a3a8c01b8097014202dc2178c6b0512094417486f506023a4c3638543003e36fa01bc03704dd02d600e80a1060202dc02f87330f3602b434f841300621cbc27b867f16f623bc7c28e9315a602d457786eb01c6162c6f58ecc816b025c035842e815b00c439784f70b6a1a547d481ee80bf02dc27b805f016a1a7c35e8cd5015a19d412240ad816a1a7c02f84f70d7a028405b8733056e02b4337869117b23a8c4788c030e2631dc246867a815b10bc02f84f7016a1a7c35e82db0142335405b8291015a3a8c4618c770e2a1c4c11f8835091a1b2459182b10c4e047c4058e92815b0adc395858f0c72246c0d989a1112612b405688350c4e3a4c591880a816b017c05b84f7085e02d466a838d0a0a091478087130a721b94111877b0ab60a6c24e455b848a0b6c461823f2055088e12c82db0ba2335421782910d32088a29cc0b709ee017c05a8cd50a0a0914389825905b60e342e8842f05223d1c111c49d0af631dc41a8b23107e2f2415f8cdd0936088c4974505816e14e21c6c2f305ea0e347b440b5885e017c05b801d0142141404b8715006e3a8c2ee8fb0806f3dfc05a80368a0b00740508301085e02dc130806b16f63a8c38a84e305610c263998680837f390c6f288e309361ff202fc42f00be06fc24e801d0612091416d80b70e6614143f88cd70421141639985d71b0512765298503146910be4ee850313b1017e02f85f300ce0c24122863701420bec6678397801e1a5a0dfc0b70e26119438a8287003a17442d8805f0be6019c18482450c6e1ccc271839704220bd40df43978ba217cc03382450e661b4c0078603114e22a460188e51ee618842628b94837f390c6f286cf11c6239424e81150492090c3358c0311522404303860303b6160477580bd872e06fa02fc4f70d3e10bc02f8cd50e4a158a02fc42f0d3e017c281839d0612091400e80a1017a3a4c17d82db016e1c54143855b13b110be34f805f0a06))))) (q (q (q (ReplayFast.packedGroup 6 0x3940b98ba5028a0b220b9c05f061205cc2b0416f82de07445ba81ad0b220dda0d6c031016e04e4209872f1d3e06b4031812920c106b639780790dd616440948e8c82df07b40408b7501d2399402281ad0e72238c09c80a10202300c0408e65001a02dc1588d43043e2c7c128853d02de08b20f6c08116ea03a47328045035a1ce446e8afd0202123446780a1043e0c04044891d13ea150c4ee41ad89262dd407480450202020449584c5123a27d44ee8251035a0a2c0f6848d119e028418085b883db124c0808b7501d201144958081098a27d44ee81ad04a239942d2413384a2125a07bc4a1001e03da080c1010b0e14e2080c8ab014200347ea8067016e122404085391a260ac408083e3166206cc4788c0316162562040c00d08560114040848903da04cc0e889a50fa907b63138c630d8d04ce04088ab01422bbc05b893308563f5400680670912011411c8af911e223bc47988f71806218c45c87bb058e130411d813303da0a042c38d77151e06cc45580a106020a0c0698d03136e0924131423b850202dc0408fd5091222ac577800d1aee161c037907d053608ea163c56d18590a0629c808084c71b0419283e902f2159a11cc0811156028427b850d03db02047ea81a5026702047ea848915de02dc2088b450ade2dd45f8899d18d6161c3318133141216a20d1c4fd0b0233ca040c42b008a2bbc0d180370f3615f404081d10e5e104c01883771d3e3054797859101c63b32040c4930856068c022803715de0cfc04041a395de10ac022801d03a21ca409c81ed03460206262800d00be020411c862b10f628da11cc0810b0219c443b84050502083e4db8dd113b107b609c857c83472aec62d8f2f033f11fc20885ad087a00a419983de8337154c2aa83f516b905be469816e82e7238c60190170142147c6d782510e1505be2028dd10ffa15d44e4415789c6392a09cc6990f0e3d9c48f820e825b189c1c08cde822f163c39681ed1b621a7435340d98fb6036207bc25105122be478383c9181223c44778279033620ac43184a3094202640ad832f06321fe407b82e7022d008e3968262801b00341878023001a1cb405b83f8823b1cb46098bfa82370f041df40b58c362a6c1c8892700b10186396855a8047003439682cd00461cb405b800d1996368c2c786190ae202fc61d894900c207440f681e7023a028c091805904ea018c2d6811b158e38941de83b9008a399402f843d08ca123405a411b8e5a02dc0068ccb1b46163c05f89490146008c0f3811d00b216b461d827503da048c03186190c2215c403081d1047238ec3a8843f08ca12240228e65076e017c05ac37307ce14ec3e687871b06403c6a1840515322dfa030c1ed03ce1cb401885b51cc2018c1ee8e4907a5008e0068ccb0e5a02dc011894901460b4a011c06100460f041d9861e804700343968061059e008a030c00d199602fc39680b7087e30ec7c34023801a159402c400d8e5a02dc08d82c702de252403080bf0252028c08e8c3b0b06008c00681730ca613c46e9812c801b1cb408d82c700c202fc05b89490146368c61d816f0b06008c08e8129001a374c45584f5071e396430f40239f0e10fa006c72d02360b1c05b894900c202fc09480a3023a05bc2c180b5008a368c2c78c3b001a028409c861f0c4e09d40118e6512ce067c42c40b5996e187c05a813987360cd41d9843e816b374c1ee8ada80c3046c163872d016e308420989490b2e068c02a815702de160c6bf80611ba61af40b980b482371ad408d40b58cda02d461f411b8e5a02dc4a4811a801b0c5c18a800c823702fc39680b717f62b542de80b7017e2fec2c78571187604e418d81d105e61cb408d88ab02e601141b287870ed20d0426084c504720d3c1a34341808a22ac2b8837501563c8405c8cc1168a0d1c4f880970bfa0d044dc4375808a22ac05f80a9019213646c1885d13f2172c4fb436582360c5c18a80630b7a02dc05f8bfb02721cb45fc877507b20b440f3861106ca0dd40548b1901c50dd605b80b9086237021b2c0bf016e08e407180a91a9601641e184331b8105ce3c080da823702dc05f8bfb1ba6046c7db8ac706ca018c0b98ee71a960e521b2c72d1f75046e6e980b7017e2fec2c78571187604e418d82f30e5a01140118365023611fc57683f282370744050805f068e147c2628c5702350d9605f80b9015205cc7634023808a02fc244802312ce0d9411c867d06e916f605b80bf17f61cb430b82d08b5b11fc3f6413982721ad405f45678912159a09cc72d016e04e22c1c6ab1bad0c6e018801d20c20c6a11cc0bf091a08e20d2c1a513b1051e0a3814918d916065918863098a32542b6c6d5001e128206ec47501b9158664a873b05d227d229ccfd516e9069e0d3832281a303446f842638b2a184408e82d08043303c52b401f803e0084131423384660b2a267c24514290f56377870911962bf40d683d482830e9c2aa826b02820b9e1738266899b0a3471b439d85d20a843788dc30e122f5426784cd11962d3c31a8afd027a0a3465683030a710c7632185890c3a186c69f8e8084bf165c4c24095812a0e720fcc2fb078a0c743fb828d03f2097a214c58708521baa2aec58b0b59156e3a8854b9952079c56345398a72141c1864539919a232c5918afd03ea1d62257c4af100504be279812e85ff) (ReplayFast.packedGroup 6 0xbec16d8cfb050e002c03f89b703062f6c03589e280ff03a4006824508fe233c05082fb19f60a1c005825900d606e47298cc50cfe301a005c0b709122bcc005403b801a091412c8e0d19ee35144174029980631da005c07f1156028400682451ca22564005800d048a22ac05082fb16ea02340148d03144e038401d8d0308de22ac0508489001a091412c819d01a61f54055809e811b2bbc45580a1001a091417d8489016e275c4db846f0e320a1c79f80d318062b8c47881d11cc6104c2c480d680532bbc221800d048a01fc16d88ab01420bec499825911a221344248c0315fa38347f18d391be2161c01481d1084216a2005cb750016028c0e8808d13b2038c51c400b89120034122807f0e6622ac05080b701ca002c4ec89d3082206d416b40e58afe3cea005c00d048a01fc45580a116ea002c4ac40a396ea2bbc249800d048a22ac05082fb00fe1ccc499825901ca279451c80a300ce1cc46038abb102503965ba8489001a091445580a104e62fc433181f704b22bbc499807f05b60bec05b80e313b224144db8e5301462c3c190831f00ce278c591817b02fe090c650862b0b861a5a071c489001a091445580a104e62fc412c8b7515de24cc03f82db0e0e234466b88491ca628d457e8587155214d4038408d816e12247fc835309aa35dc3ea800d1992146c78d8b5f011a07ac04340e19a060aa44f240a3829e10442418b750b12028c06bcbf10a69028e00682451156028403f8e5112b101ae05b806b050e2c7a035c47f082203a4022800d048a02841858259016e2c3c0da806b15de3b3c4e989f50c862ad430684950d120d444a581d080d703a4006824504b2104423f830b016e2c3c5918e530a56130403589b71a321a3c33484e10b122ba2035c0e9008a00341228c39166614bc352401580d60052040c47f082210ec71080ff0a55005600a89d880ef003405b871d0f0218ea035c47f119e407202bc725032a11fc20880690e4a02dc62e8b1f00ae067c158894916f101a639288ab001a02dc35e87870d26062c60f831d0eee104423f8537046a08bc7c38c8f124e32da00ac01500630114010c0e92039005600a88ab041900560068245002a178c23f800d048a0b6c66b88cf1a0500560068245002a27c457785e3137d00560068245000e0a2c41a882e801b00845b6800c8027271c57789f8801b004c0108707002a166400e88ab001a28d4529904b119e03a424681cd008900360068707002a16643c38f67002622ac28287290cce088c1f2400d8026008480d8707002a166400e81d111560034022801300be008406b84c5155e340c0768bca801b22ac394801d0026008400680b708561ac43c082f31c3a32f47884015802a0114074802120390056180806911e223bc47b882b18062c8c3dd80150062094437a8c5705120ba40358e131216029c0ff81c709822bac0dd82030362109c2578d8080630c0401089f913a6411c7658ac8802b008480e800d002a1b1c5778013016e053c03b80a300620c0403488f10042053c82b8aef0026074404080c5839a28d2040c021029e2bbc00980808147087450f408191a617741079056802b0c0400a806880631cbc20980310dd62b4c071858b1d9901a60108013001a3e3457c814f00bd005618087550042004c00688f111de300c5918aa5002a1b4c36b800f010201a4073829317d63fa451a8ff1072d02063aa8da51f2a27ea034c3010042003401483970cfe3aaa014caef139100564778b230e760bac39c814309822a9445288f111461ccc1808755002602dc0148aef002a1194244805f00d21c54138879b00ee0fbc5194077818a11da034c01300420a1c034806f83be2762034c8d318060c045bf8c7f0db626dc56489c6802b02dc00a871280531d540108013001a0adc6d289f913f627c4484857b0c0a3e544f783a506be09ac0ee85ba802b008457780151aee4074037858d0a5900560098021146638f44e287930659004e00980212021004e15580210052004c577801501c201dc0ba83710add005623f84110029004e014858d00d23d7c0f1801300420714164406980d21044014847f00b20d4c08d8e2280d302dc208802915a61cbc0e8858d05c60114010823f08fe014c49384950d120384060803d087607040a6810b050e2b0c01080a108fe104400680b7172e36940d189f4805300a47e68f21094d00a623f84110042005605b8dd8802711fc20880210026028c79c8de08027051c20880b715a61cbc00a801302e22d12010c0690c4e318c03486270102003415b87070d8e011403f80e9018e1c8c3a8874d00ce40340e884c10f02008405084fd0eb223bc431802920f2101407b4029801a01a436380450e46189c3a884f108223a7c072847f082210f405b84d900520ccc28c40e58e46104423f80690c4e1d44278800d018e020405b843501ca1acc17640e5882216441b58343183101a6006810102de04e40e880e500ce01a43918729008a02840d1857c80d305bc05b81ef0b0e104402185ab084a1c4c07c80bf18c604e4072800d00d21e04820823282731cbc20981ee81cb04e40b7803d0b0e0404072841108fe31646bc82970ec600d44b8854102d62e9457440e582de02040ab8b4106a207440748045027200f42c38101016e0f8c2d781b301f2070c6318ae90d86244c1b780771ba6)) (q (ReplayFast.packedGroup 6 0x34122800b003a114c0e880770b6200440228c530f6a3d0402f84c5000e03b44258aa2802316c400a801080cf0084005800d000a091200ac00d048a019c22185b1002a0284010801300ee411c756806b05aa140400c85d51545019e040806700ae166c208847f0886008400580b7179a161c6bc876306d601a40e8807f008a0bb4414848f007a10d42798749070e14fa03fc00d048a0a2416a82f50042319400980770dea001c2628809084620d44258cc104ca2d24681817d11a2091c0c981fb03622f8c40187e3108101a6009800b003a2f943cd4067804227bc4e980210026399a02bc01316e900ee17d8d008063113c0514029801a002c01080a1023e1ccc03b8245005227c44df89d916c628ca014c00d048a02840058013004201dc28180050812197c2728b2b0eba3a744dc4013802600a43c3802102ad00a600980e9008a0034122802100ee002c05b80a1000a3b3c36a86d7001e1bd42c982fb1a860a44246841f005210440e48b0f0962074443184c109fa1282014c5870dae0f8c63181b30cca126454e81d08027002c01880e9008a00840068245000a1bd42c989f90052004c02f402980420034122820b005223c2018c8cf08fe1234010803100ed00865778020806f00740e84021806e01dc010804500ae004c01d801d018a002c03b80370042011402b8013001a091401d801d03a2131402f80150f1a01a432e888510ee12840078d4680770084022803700ae004c01d40578042011402b807700160034122806700fe02843cd808d013e2c741438f3704b2301c72981b9187226da04fc02100fe00dc01d8044811b01fc0508057006e002c006808114da3cd44c4407f806e412c0108037008a01dc00e81d1098a002c0068245002a110c28181f101da0842010c037004101a603b800d048a300c469828518ee083a01dc00b00be00ea02bcaef016e015c38f806908221edc6108677033d01a602b8ce70f0202840748aef006e01dc005803b043a10bc2f780ac80af015c577807f00d2011403b801d03a21314005805f006e0034122904b03e20844076801480ff01fc02bcc15006e002c02b879b0026015c03fc0450016017c01b8aef007702840068f371266416c01d4057808a2bbc01b807700160034122801d03a21e1c02b81f104221ed402f8683080a119c5828896806f01fc01b809f0119028e0f484c30949027e06b8c150e8a22c2046c27b006d01fe01b80e900fe069201bc07f00ee002c0068245008a00dc50d805f15de028c16d89bf147211d40b3889d0f7634144ec4037a09a00dc05b808d003a074458f8933008a01dc262800d048a0b6c04f86d5001e031c61c89b711fe2382063c00d048a21344258c0310c623f469284a0813f011403b84c51266002c0068245132204646708b32811b002c428407f81462dd403f801d014200345778443001609147bf83e100ce031c5ec804511e2300c499821103e23cfc20e407f801a2bbc2218077001609140e8807f014602341148045042207c43418897113a234c3dd88ff041d023603f800d15de01dc2218245011a339c3c080a1167223c4601810503a201dc0068245167223c44698dd115de310a046c08d00fe003412281d115de110c03b800b016e011410884c501c2027c49980f3189a338408c40e183a201dc02284c5001a2bbc2818443001602840e58338811b01fc00681d115de01dc281844300161c9438f80a1008a13141eb833880ff2bbc03b807f08d61b4203fc00d00fe01dc2818443110e074412280a3011a30ac681408d880a40c203fc07f03a2101403b850308863dfc033808d17de083c68185ef137902360e880770a06110c00682450e0e21f4469883b112e23c408287590b321c7402284c5033501fe383807f04f2074420280770a06110c005800d048a034c4e480a302ba023402280d71856221a06bc0b70851023612c82db0c5613141c5873e80ff074403b8def10fa20ec0068245126623f203bc00b0afa01fc0098077011a039c15880a381d200de01b804480ff002c0748045011a039c0068a3100be01fc47880a3003a07442028a1f08de248a051c00d048a2544050407f80160034518808d01ce226203bc0770016003412280a314ae03a4137807e8147002c0d04077801640d42be40118e3a1e040088076811b002c4e18aef001a091400589f505aa270c24689dd011a03a468180b7014603d41148c5d179e1f4446840a3801602340068245016e3174002409f9d0a37da046c00b13860114046884b15de16cc4ee848d001a091447f8a57119e0012046c00b13860034122800715de27d2018c01d03a2002c00682450062127451a8a2313f2271c2338183209229b40748045098a362a018c06f003a074427c808d013e119c1af80311a0626e40748531008900c600e81d1030600c42338c4a813f13e40068245144e27bc4de80e905aa11ac0c180450d161314614408d8d724072040c013203901ae006824504b2394a009c00b001a0914074804500d6294c4f0892508fe33ec46782870142020412c84c11ca6167461c801280ff16cc002406b801601fc4ee800d048a11fc46780a105f633ec1438e5504b201ac4a68c0680ff03a4022847f119e028467d8287001a091400582fb00fe0abc632800500d61bd42c98da51ce501fe006824501d2011423f88cf0142) (q (ReplayFast.packedGroup 6 0xcc20e6cb6111b202720d2c36d0349072e4778be08393166c0e18e7501c107165b58c7d13c9070e045807f0c5200720dfc2c100ad005e07c81c30c3a189400b865107ba06820dec9f70bce274a0ddc4c3098e116a0dcc98d0a2106d62088bf4816b165405a400184aa0002059c0b30ac1012e381804a8287148c0a141ad8e4638720d4c49309e9069624985408343124c1cd419f897a07420cec4b503a1066e25c81d0825304a40e8419789c20742090c12103a1049e09381d0832b137c0e8418b8a4207420bfc51d03a105ee28d81d082f3136c0e8417789aa07420b9c39903a105c61c981d080e701cc0e8416f883207420b6c41303a105ae39081d082cf1cbc0e8415f8e5607420aec5910e06005c1b58518816b105405a413f89f214c2000c001027d055e147821480f301e411840098dda00220a7c7bd00d5020e0418f28829b02cc7a1404b8836012a0a3ceb10b31051614484b280871b8c021414388220ea209cc725118d04c6245889a825b1cb483a41258e5a097a091c7291cd1047e394848682371a6425641199602025a041c0830041045e38184dc822b2c6c04b410b9eee022a082cdc7099d040e661809c820312dc0e840ff897e0742005c00b1b0d03f600582e081ef002c35b40f580160932079c00b067903b6005864681d3002c6a440e580163752071c00b19310386005876481af002c7c040c780163c92062c00b1f1502ee0058f78816f002c76a40b380163b12056c00b1d8102a60058eb2814f002c19440a18016251204fc00b1731027600589e68133002c52c4097801624c2046c00b0f39022e0058a768103002c159407f801629f203bc00b0f3101ae0058a8280d3002c51440678016124202fc00b1475015e00589fe805f002c4e6402380161c12010c00b14dd00760058a64801b002c0108fdb001a14bc00e80131c3e2a0c53289e713fe334430a402180421a4c392858f0c3a03e40114009964600740e88f4104da282c00489f48047163c25540218e4a0074324802100461bfc34e863913420d9a011c0210c4e3f6c006852f003a0744017800b1d52015c54880230205015e0058ea9150629945378cd1147602742b9840518a900be0178d9480472c940114045855a3632017c00b1fb63b940108cb71fb6003429786b9001600740e88ea90c4e008c47487bb11c620ac46e85950b2e1ba42b881311c3e29645328a15067a33440228de5187202ec08684571399008e7218c95141500860108d95196e165c0114021804200345488cb70c4e3f6c297801d03a200bc081800b1d522bc44668b231bfe1582017c693003a1bfc34e8ae5017e022a010c00b196e14bc5328057005e15c42b98a6f00be002c00e81d10e4a1a4c7ed852f1d522a0c0068cd1049a008437f861280bf002c2978a650d2632dc00e8057005e15cc53786ff0ae22b3408b8b4700c5015e392801d03a2100c2028c491842008c37540458016102c20686db12623de44ff879f0c2a029c24b81a9035e060c1fe8788805f002c7ed8a830a5e3aa4313800d003a33447ef8c5480432b94096825e802b100c55f400d80ae002c349852f0e4a1e2c79e8021001a0054593802f1d52007402281d080af14bc392878b004200345938e1e805f002c70f8a6e80431e2c277400d8016008417986930e4a1e2c79e852f003a0744754800d0082016c6ad86e30ee229bc4928a71146a0fec14a802f00be233446a874300ae2c8c5ad825104ba1cec39c89f905d613042648e27054a15ac4e380830fbe05e4059405f801629bc7ab8af080af002c537829514e223344658b2315622a9439c8acb13f213047c7402f8d261c943c5800d00821b846ad83fb062a189c1c6400d801600740e880210d261c943c58f3d1d5e015c51a8405141e0964537852f14be29c44928ea905e60b6c14a800d00c605440148af117aa2334465804d0c7e18f4558889110ca15dc2bc85448053002c7ab8a6e801b002c01086930f163abc02b8a0f04b214bc52f87251e7a28d453889251d5200740e88213001a13dc285850f0eea0c343708eb70c4e0da40df81150761003600580210d261e2c757805714de0a545078a7105b600740e887251e7a28d42028259124a14bc75482f30a8e017c2b8840f0dba1f5c017800d1c56212c42288dd09961324014405f8016008434987250f163cf45378a711d6e189c7ab8bd480af1c9400e858f0ac605dc294898d046a26c4353833b1afd011651d8a65080a15cc07e40218a5e002c0f2802080530b6c1908cef02bd00860928a2880330a9c45a40158f1605b2009c00b05690046005802709021044258859f06a204bc7e680a902460634792400d84b2368447e400b802a0084006801300ee091400880a100ce002c01484ff081200642818b2b10bd002e0068011014200540108c650026002c05b9047008a025c7568449181101160088067002a004c010800b001a091437a804517ca0744229800d048a0b5401090470022019c00786d50142005479b8c6500ee1c1c27e8be109323c1c595884311e223bc47b82790132276408988d3107e218c3dd82bd09422ecc10b81970a9e06f41b04011802a004c010807700160034122801d03a2114c008806900ae166c0ab8781008a3d0402f84c518c6189c2c0884b112a1c9c5e9807f13e101a60088013209500460098021002a) (ReplayFast.packedGroup 6 0x1c8c0b1812103d210fc21b80c100cd044607b859900ae017c26780e904a6193a069c0f70a1a281c6ae82d505f63ee424d81a4808727bc23c89b8804f2cbc013402d88221c0423e852503a1009e0168027008619547274043891613a4021843b0882076408840438182072a016c013005a015c01380c50b3213a4823848b041a0944069807f00e2301c0d980690baa00845ba8043091d03ae2a48e2f0c45034e20880d2805b13a4013802d0822122c069c48f16e900b627481430059032e57f820a814f05b4416819c80fb1c2c273402d804e122c2748b75005a1134516402d8026123c823816d1c7e077c4788c03169e082c23689ef144e2c2c2e981b30086288a013c4e9005a01f43c880270196038c05381d302e1032e3c884e9019619543a940cb882211f427686df09d210dc3c881ab066606d2053c01318ca038c05386d50de203dc50189b913e2195443a850d02d61d2a053cf37002631948238709119a232c5b08afd15623c9c83d875d165a05c46f881ef0a2627c451b8a0702ae3ef45858d2905aa0bbc0658199063100b62748013038a03142cc80a7135a03345ba802d0136015c017808b001e03ac038839715d500b6009805705aa00b426740a78026015c03f802f09d2038c02f88eb01a620d46018ae316c223c46e4808b013600740b5801300ae13a41ca8ce702a2029c26780ab05aa00c2106c4e90287026c5ba40eb88fa10447c68af902861c0c27b80ea805b13a4208847d086e0d4c6bb8723166a374c62c8fbb005905460b68151024215246de819a84172cec1bc89fc840707a421f41d38b3200bc26781d300bd07ee2ef8a5683e30fb427d855883df26fc6f889d083db0bd4509406582da019421d417d91e223bc5a7886302fa1c220f5ce070eb213f451841e9833e34f40cd417d8dde15b427e8a5082c71d3c0b18750814705f468b406582d605b40518065086d078e27c84fd147d077e0ef850d15f1077e51b8c45147107765898df11461076619b8e08814f01a43c2859909d226b402f80a701a62b8c0b68847087e157c2a4819c83a320cc6058c5e8397196c72741638cb602320b0c16302c1072604a80b0826b0bf409a41c38542235c3dd860f08d106967d982bf140d05f6589817c8323134c152888a82fb06540b5875502e702343a7417182d61d3a0b2c571013e1872094c12102ca25e4094416582be05cc2ca861a80b3057c30d812d02e201620adc587168d0546090819e805b00b41b8840100c631cc127413b9c820f6a09bc1670252066a088c6e71c050386117823d0441035e18882de801f004c0458627001e03840728e4f00d601a402b80bb208e04442cc8137099e001c41a8c6301ae027209bc05b01b9044612886350b36025c31383010b6e16842dc813d0322300c631802117b62b2409d81b1100a12ea070c00f0c4e038472781c281ff03fc0cd83b30d59030e0b38063210208dc061410f80d2026404b805f01522cf468a844e81bb02742ee8020801f003c00e862718c6008403485dd0139030e09482d2801f166c0708627001e013a051c19d1e1a067a032cd3d186a3a3c0cd404f82d606543a8403180ae411c1288e94801f166c070808b03921664318862f0c52026404b862709fa003c018804f00ca0c0c3af88f111de23d447b8c0310c61d9c3dd80a30186166427e83030ebe23bc43180a30ada23dc3dd88f11056022c2ba802f167e000627e809700ae411c1e480010c1e0ff414e40c381ce060c4b2855508ea13344998321064a04dc2a68c9c8147028c267404f8062166c070800f099e1c8c04c81c90b32022c2ba8627009e2af4267808b07121c8c27e875911de218c45284a50c1604340ea82d0809f00c400784cf013207242cc84fd0b36038404586310c5e18a404b86270186008464888ef11ea23dc43187670146013c06e84610b9e13341fb886910da0b7c439810f0946101423d8305019e059206ec18102fa1782061c59b01c2003c26780990392166404586310c5e18a431380a30186031404c81810b3213f404b875f11de23d447b88630ece013c2ab846501ba0a9c437837b07ed037604c859909fa0544087816509460324201840500be1c0c22e81a508bd030e31380a309fa025c146830d060a05f43af88f50ece013c22c837b0aad028e3918abc8063166c070800f099e1c8c04c81c90b3213f404586270bea00c40518abd0949028e04c886311de0222018c08b0bea07242cc86870d0a166c070800f099e18c43178629018a1c8c04c859909fa025c313875d11e223bc47a88f70cd620ac43187670f7600c46e584c1009e09d406180a0806313f404b80570146183c01882a3051a060c412830d064a056c125875101ba130422c40a38512015a018c4fd0002183c14e83fd157a1282007c099039216640e581c90b320bec04c8097011618bc318800f10c620fc27e86850d0e17dc2fa8111098e0a34186811309521b6c162400f914a218c41f81c90b320bec04c84fd011618c43178575012e1d7c478800f0c1600c40ed84c701460aec15c81d100d1003e0e4808b0aea17ec00780990b3213f417d883f190e1b6c24f82c48063182c25081db081600c2088c6850d0e17d425281130222178203dc863107e329c088807a83a318bc318829d051a15d415e82bf0bf607640ed8113089e0ff4186834906b2)))) (q (q (ReplayFast.packedGroup 6 0x414a8065008a0244378807b0126012c00888cb15fa0182008c4110caa1c2423280a1091e157409780b900210186049808900f5012e32a8a9103c62cec4658afd1122012c04f80a30caa018204fc04b15222cec4658afd03c60184539404b95222cec465889115fa078c025809f1dde028e5168e5f147d027e51b8c671449012e5488b3b11aa1d9c4658afd03c629cc5358a23146a32b40f586851a2a012c4c08bbf03ee2b1c6e5409380ca009c2a8409180ca004c042cd6713f1013e00080450caa013a03dc001008a19540ca8dca80cb000468e804480ab34740004045804e0a54000859b1a2e02340d6805505f60194378825305aa0b7470780a311e223bc47b882b169e20fc3dd8baf04ce07fc0228795057a183c0c981b10126201c3f080b080cb004c013829513de27d423980cb014501562e38a12802f02640178183012e01a405081f10306353c0dd8326802b044c17c400180021c74734801500fe005400981bf00ca133c00b884b05aa234404e4017802606fc00a8065099e073400e40159c3e004c00081bf002a019450682d500f6003453180270b1e0a5438e803701ee3db462d8a5112422a44519870909f223540e187670986080200ac00100f6005403d80010e3a163c62d807b002601940008c650b62009c14a81bf006e03dc5488709119622440428abf0dfe1c744a4858f0d4600dc05f8e3f1cfe0d5c09c89b115ae03e400b8e4d1cf6015475781a0810b2a4438488d70f76232c55888cd0232282c5188679162e25a45d582d50bce15dc06a8217017901ee009802700ca0004042807b03e5023e16a8709119a232c46a815503862d8441f825b1a522ac43b383eb04ce2eec04882d8810b39d4000407b806e06fc2d8807b03f611cc2ef8a2680f70a5407b870900f610342058085081610342ef88cd16c2045446b87bb142607b4778860f197e04ca042c8cd16c204544658ab1141629544b48a5711b20b5417b8199017901ee38488cb0bbe284c4818a7480cf1bfc38e8783164e3b4c13b40658002048c5ba404b8302131c223403189361e52000cb8f0026411c013803101320004208805f0026015c03480bf031e02a46cb816d01ee025c0628b7315c6034412880d511e223d447b835b10561d9c3dd831903fe3454307829c8063009c00084111b2e004c05480a680032e3c00080650026012c0fe801d208e004c0138099088613f426782fb00ae0b5457c803103c223c447788f71e0e300c03d87bb012207246aa80d88097004c013806502d6065403384f7000203dc8238c651e6e012c02b84cf05aa254457588f1005e20ac64d84b08097004c823802700ca05ac0ca806709ee000407b80cd0096288417f8a0c8097000479b8013004e01940b5819500ce13dc2f289ef140a25442ef815280032e3c032801301ee030406980e9003a033c24080e7004e026402b806901b602343228723208e03141288499036600041d080851b96079c07586b30096173c0104001a08e015c04488f70f76183c12888f1105607fc04b800104d615c404f844b025a049405a808e819f009c04c801300ae033c03440e981a601940f288830a6501863ae82f300c1034e060801301ee009c0fe8069003a003c04580e90132034c0738057208e0314044825111e223cc47b882b0f7607fc000834b070a0fc426183ac81a7030401381fd0132004c02b806901ee033e050802f03060a7c27e8097018a02241288f07019e2bac47888f511ee0b944158c030ece1eec0788141064a327416f40cd94a2179450f40c1971e009c03280130e46065403380ed09ee03dc39980c1012e01a402b801d001e03a404c80ef11e223d43f7866b0ece034c05080cd005d034e0ca872301a5033614f81830ab20df407d80ab164210fc0668345035e168a077c0c50eb903b60ca80db02c60232069c151096103362aa83a7032103060138723032a030423280a102a210ea060c0650026009c391819500ce13dc053c0f7052a2fa2033c0a70336067424080cd0a9203b2032c01301ee009c054814300ca019c50185990b8a28645348a5d147e2d4416a88cd07aa24f2033c06502862dd400980f7004e019c38f86450182015c02f801d099e03d412982d505f6254471488ef17ce0592060c0650286009c054801301ee0a5438488cb15fa3cdc0ee40678286009c0098065022203dc05482950e12232c57e81bd119a20fc0698af880cb019c0328b8e80cf06540b580ef16e901960ca816b02862dd4013801300ca019c0ab8057099e03d416a82fb12a223bc027883f0cb602dc060810d0405055e0138143032a0194033816b16ea02a400980f7052a1c244658afd02ae10fc2a4819d09ee2be20abc0c10cb6013a0a1cb75004e004c0a18195158e055c0b88a030b3229745168a3f16a2232c4488e5f14e61a442c7812c82e32b1c0f38e87032a1c8c01380a9002603dc0be805700be007407a816502e105f60ca84c1004e0a540be81dd05e6152a0abcb8f02860654013801301ee055c02b805f01d203d40b8415782860654260802701520a540be815682872dd40a181638c8a372a018c031166e209a094c129024e1a520a1c01301ee009c0b1859900ae017c07480f5028605c620283c882c732c40a18027002603dc05482950e12232c57e815783ba07ac3ab8af882a303040b14143804e) (ReplayFast.packedGroup 6 0x3ed41908241078a1144025808d08e21c244668b610fd62f1447c81a680df00940028003003a3d04025805181c641fc5ea404b82da00e463140258d72027c01280490be201fa012c005000600742c3802302de05ec381809f1e6e01ec232841700aa195c0bb899d033604040af86ac804705bc3818485197600d402a400b804a2332001c005003a027c001806b0b3202ec0118077001e002c39d88dd15fa2cc2011c06b003a015c267800711de2aa4297800a80070114002801d013e01bc025806111962bf40b3817702da008c57c8ad309ee36ec0cd8051000501de025816d0b12008c5fd404b82ee012a037c09f00de018446688cb11ae2c8c41f8afd0f7601dc484808f13da27c44f78f41029a1cec40682fb08da2d2c1d5804d03f20c7a03bc02700e302242ec807e80df00140bb801d009711f42c2817b00960e1c332814b0d89012e0bb847d1aee05ec2c2816d1b763c84649804a80c31c24027c06f005211b421c4027919a001c7764005800a02642cc802700d6131402b8097003a013c2d8859b013e01c462b4027800a02642cc8057003a013c2c3816d00c2133c6a68094800b001450f85f113b9001600280270106280c5168067898a11cc6e14027800a027c013807f08e61c2459b88ca804f0074027800500ee161c2d886b9004e1c0c5a38079044a19bc83f81a2804f131427e809f15221c240ac88cd1646160462b806713e1001600e804f0b0e05b46a68005004e051c04ac09515d100160b6809f000a00cc04e80a50159009e00e804f1a9a027c0588a910e12232c5a78afd0032009c1ce80cc816305b400e804f013e001404e80b7200902760b38c58812b161c05a85aa809f013c048c06b012e015c2cc802108aa0272030c06b000e0bec4778b730129013e022809f000a0074776809115221c24465804f15fa2a4403080bd0162176c06240b1924a27e41ce8a6a80c301dc03080bf1b2e40da048c04f013e0014776801d0182104403b88cb15fa0184058808917720242058c8cb15fa23345918b4f013e032c00c80cd1eba176405889f8819b00ac4fd40cb821611cc7ae40618e5a0c7433787590eb613f4179806116ae0472062c9e3204a2762058cbd714d6041c13080b104d5030638484730206176c51140bd811202946488090816f027c79b810500f502d60908167032e07a200ec1fd003a01a42f4809c812b32b4035809704a6001c55482fb12a220d442583d116b20f1c04a83a2816332b40fa87590eb6141c06b4001800206a2056c0010889029e000814e814b000475240a380023c0a04fc0010159026e00083ba8127000449a4091800229e203bc00100ed01ae000806a811f0004500408d8002273a044c00114e1021e0008a5a81070004543407f800228aa023c001147900ce0008a16804b2c8c62b8aa50756001c4318b611196235c5a78afd11221eec0128515101a142418682df10c2219c43887ff0c82011c1bf820709a2061412b8471006501ee3848019169e0092039c00119d63bd2024c001126a285c781825305aa054c5548951165a037c7da862d0642086c2df881f0496011c02481ff158207e200bc167002d01c647188e910561eec18081c68023224457e84050a1a381c1e7851713020042033c8cb080a14345be83ca80cb224457e846d080a01940b08df080cb2bf4032842d1c0d01964488afd08da10146f88e070a2e0d74113801080c3048465b812880ab05ec0b7845c80a30d441a6404b82de06740cd80871ded00ee51a8405010500c614682a3026a0c34403827d036e06c2013c9f519b22be200cc1191211005e093818b033500560c2837e80230064346400380e604da000c0010022000c3be80e48023000c2cc80270132004c02b8001002a1c7c32585890022133c12982d505f6005c5f088ef107e0af40ea86231b1215742d383530341005e0008015032a026a00ac0030b32004c02b800f01160044267825305f60054010800b155215ec1cb8d371f2a23c43fe810d0702100c24f816b032a067a00ac0030022133c2cc80130002009c018803b208e161c02b85a9013213f417d82d504a6022c00786610caa2b1c03f8071072e1d7c47888ef11ea23dc415883f0ece1eec1338015015612c400b403b804e00040b581951a3a05ca018c0030b32004426782fb0026015c16a82530116009c04c800100be03d45b9803b11e223bc47a802f11a620fc3b380b7057a04340eb81db021e05ac0ca816d03d2014421f4011800601a40138001035a023402a80dd000700041148011014a004c00181bf004e0a5402580110aa200dc0008c650efa00c2008c04b0026000c0df8027052a00042cd85b1002201942088a9118ca019c59d88cd16c2045446b87bb11962ac441f86f1006e01ec20285eb140a0184512407b940e0b545d782f519a623445d640318de224b45098a75144e07b416a8473011e2cec46688d5038620fc3b380311a29019e5488b3b119a2d8408a86f1006e019c0f68a1314ea28e4202808e80cb00042c385cd0005018617a808e8023000c38e8027143e00442f58bdd14ad00460138a1f00021954008404f94a6176c4ee404b8006048c0e240118bd6295a001c0110122004c013804f028e1bc401382950096232c38480030209012e0138b370de2000c505401180ca0044022ca2d0bb229ca008c013004e)) (q (ReplayFast.packedGroup 5 0x233403040118006002400e80110d32161c08d8b4716d20f344c64011800600243c5811f0a4a004400dcf0100061494380878b08fa00b45a98c188023002400185250f16047c78084850e020074208803902763062004c003037e00dc00e809f00361a6437f811b178206cc1ab802315221c2446588910012011c73f80868013027c54887091196224455888cd006e0024394825104fa0bcc3bf84f7194600445184023803a000c00d811b0366027c01180a10e1223344658ab1004a10440e7809a804b007400185871cee0022011c01b003f007400186ff0d322f0401a81170822120402e80751706063405c80c6803701c400181bf006e118c511806714a500462628dc280171ca45698e98800b027c035874111ba20f447288a9099e025c010857b070603cc07e840d08160c1c19181db0586127c3044003802200740058003000a020400a801b1a42166200ac03d0029006e0718019003601ac01980568037038c00c809f0532232c5a78afd156201f40158072802b006c0c380148037161c245810903122ba200ac03d0916161c574801502ea04c200bc90d1409004600e800b000a1c0c208847d0022149c22e8169002b161c63180170d89004623e841702b61c0c8408c630cca19646a581c0801702440018005003a027c0118071010a011435c82e90016249451a8a2300521c246e18bd51196132c008806504d1002e2a3859b0d72002c07180e7002a0182005c709119623545a7801515fa2d6c00d8509007e002c2ec8a1a802b0ba446688cb11ae2c8c5b08afd0f760bc462b8aa5003e135c284839f09921ffc00a826a80470114042800508fa00742218463124a0224180813d04a21684601827f015603241ff8e89002f13ac5744003800a0074001801700d6025c02b859900460094025803380be15a401740238006005c0358057099e001c41a8599004600bc00280331e7e017a019c06b00ae133c00388350e0611f420380548047000c00e804b0009005e00e8003000a008c019816d02ee005a019c16d02ee1a6c0b385870086018c6a68049006604847dd404982ce04ac0ce404382ce161c0bf819b0cae04845c840338cca0884070822b059500960b385870e0605ec0b78b4702ba0094093801701fe05e4348864300b100962c381b90185008e6908003000a151c00e809f004a242404789ed00463d0417d804b01c61c245ea88cd11ae013459187bb029a08241d583ae804700742c38547013e110c01189b900861c244658afd156227b4632830b1b660c4c2e44025800616c4002801d0d72027c012806f0126011c01980a300920b540a98951155220341298b2d01be) (q (ReplayFast.packedGroup 4 0x2403580010d321bfc08d8bc103660d5c002800b00b6133c003883518e9002e02f806b013202a409f4005803a00042c380030dfe1a640068009001e06fc1288037168e002c0028b69079a0d52005c01d0002000c37f8699178200d4594801f0003002403580bb00060034007808b037e094401b809f004215ec000805f080a1f5c46e873a8003000c0068009001e06fc12880370e020004002878b0a4a010400d4005805e01ac05d8097013e02640598dbf098a060c47388e9015e099421187670f760c9c102806901420864195855507e20ed2000c0030e02002403581bf00020104267800705ea20d457d8bba8003000c380800d0012022c03580bb001e06fc1288037003a02646df84c50156104424084b1087a0d4c00080530292002c0024009800600dc00e80090022005c34c86ff02362f040d98357003201fc0238405002a02346d380a6802b00240088015002d0066001801d00b63d040288015803a020400a401780e2000c01b81bf0022007400b800d06c6038c2cd809f0e12006446688cb16462d84558889105e20ba46e18aa5099218d42318a35007610146e6825100da142c12d8030802f00240088003037e005c02086e30916013c04f8709119a2d846e184c1087602ac0a24017802206fc04f8017004e1c2200bc017000e) (ReplayFast.packedGroup 0 0x4c001800101c9000e0e28001a08e000c0df8037003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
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
  intro h27 h32 h52 h59 h61 h64 h82 h84 h89 h91 h94 h96 h100 h106 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u6 Z1071 6),Z4061,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z2060 u100 100),Z2716⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3733,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4164,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u106 Z2253 106),Z2818⟩,⟨⟨Z559,Z3903,Z559,Z559⟩,(R u32 (R u27 Z1541 27) 32),Z2387,(R u121 Z3037 121)⟩,⟨⟨(R u32 Z755 32),(R Z3982 u84 84),(R u32 Z755 32),(R u32 Z755 32)⟩,Z1852,(R u57 Z2505 57),Z3291⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3546,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1126 7),(R Z4106 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u121 Z2109 121),Z2750⟩,⟨⟨(R u65 Z396 65),Z3778,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1388 32),(R Z2297 u61 61),Z2841⟩,⟨⟨Z616,Z3925,Z616,Z616⟩,(R (R u32 Z1610 32) u64 64),Z2412,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z834 65),Z4004,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1905,(R u52 Z2554 52),Z3317⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3593,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u32 Z1168 32),Z4132,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R (R u106 Z2169 106) u122 122),Z2776⟩,⟨⟨(R u106 Z460 106),Z3835,(R u106 Z460 106),(R u106 Z460 106)⟩,(R Z1452 u61 61),Z2329,(R Z2883 u64 64)⟩,⟨⟨(R u6 Z651 6),Z3944,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u65 Z1685 65),Z2432,(R Z3183 u61 61)⟩,⟨⟨Z937,Z4023,Z937,Z937⟩,(R u70 Z1951 70),(R Z2642 u116 116),Z3373⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3663,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1269,Z4148,Z1269,Z1269⟩,Z2221,Z2797⟩,⟨⟨(R Z521 u91 91),Z3875,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1488,(R u106 Z2362 106),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z703 7),Z3966,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1757,Z2469,Z3240⟩,⟨⟨Z1032,(R Z4042 u84 84),Z1032,Z1032⟩,(R u71 Z2002 71),(R u52 Z2659 52),Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3498,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1077 6),Z4081,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u57 Z2080 57),(R Z2725 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3743,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 (R u27 Z1376 27) 32),(R u106 Z2261 106),Z2823⟩,⟨⟨Z578,Z3907,Z578,Z578⟩,(R u27 Z1546 27),Z2392,(R (R Z3075 u59 59) u64 64)⟩,⟨⟨Z778,Z3988,Z778,Z778⟩,Z1866,(R u121 Z2519 121),Z3296⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3564,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1132,(R Z4110 u100 100),Z1132,Z1132⟩,(R u106 Z2148 106),Z2754⟩,⟨⟨(R Z417 u89 89),Z3806,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u32 Z1392 32),(R Z2302 u61 61),Z2846⟩,⟨⟨Z625,Z3929,Z625,Z625⟩,(R u1 Z1649 1),Z2416,(R u121 Z3144 121)⟩,⟨⟨Z854,Z4008,Z854,Z854⟩,(R u6 Z1921 6),(R (R (R Z2589 u82 82) u116 116) u122 122),Z3321⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3614,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u32 Z1181 32),Z4136,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R Z2191 u59 59),Z2783⟩,⟨⟨Z474,Z3854,Z474,Z474⟩,(R (R Z1475 u89 89) u94 94),Z2337,(R Z2907 u116 116)⟩,⟨⟨(R u70 Z668 70),Z3948,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1696,Z2436,Z3198⟩,⟨⟨(R u52 Z955 52),Z4027,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u7 Z1971 7),Z2646,Z3380⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3689,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1293,Z4152,Z1293,Z1293⟩,Z2229,Z2803⟩,⟨⟨Z528,Z3879,Z528,Z528⟩,(R u32 Z1494 32),(R u106 Z2367 106),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z717 71),Z3970,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1784,Z2484,Z3247⟩,⟨⟨Z1041,(R Z4046 u84 84),Z1041,Z1041⟩,Z2011,(R u52 Z2663 52),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1105 u82 82) u94 94),Z4085,(R (R Z1105 u82 82) u94 94),(R (R Z1105 u82 82) u94 94)⟩,(R u121 (R u106 Z2093 106) 121),Z2733⟩,⟨⟨(R u1 Z370 1),Z3757,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 (R u27 Z1380 27) 32),(R Z2274 u100 100),Z2833⟩,⟨⟨Z590,(R Z3915 u100 100),Z590,Z590⟩,(R u27 Z1552 27),Z2396,Z3097⟩,⟨⟨(R u1 Z795 1),Z3996,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1884,(R u121 Z2528 121),Z3304⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3570,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1146 71),Z4124,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u106 Z2156 106),Z2760⟩,⟨⟨(R Z443 u42 42),Z3823,(R Z443 u42 42),(R Z443 u42 42)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),Z2309,Z2855⟩,⟨⟨Z633,Z3933,Z633,Z633⟩,Z1661,Z2421,Z3155⟩,⟨⟨Z868,Z4012,Z868,Z868⟩,(R u70 Z1938 70),Z2594,Z3328⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3619,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4140,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R Z2195 u59 59),Z2787⟩,⟨⟨Z481,Z3861,Z481,Z481⟩,(R (R Z1479 u89 89) u94 94),(R Z2351 u42 42),(R Z2911 u116 116)⟩,⟨⟨Z686,(R Z3956 u100 100),Z686,Z686⟩,(R u106 Z1727 106),Z2450,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u52 Z964 52),Z4031,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u7 Z1978 7),(R u52 Z2651 52),Z3386⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3697,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),Z4156,(R (R (R Z1318 u89 89) u94 94) u122 122),(R (R (R Z1318 u89 89) u94 94) u122 122)⟩,Z2233,Z2807⟩,⟨⟨Z534,Z3883,Z534,Z534⟩,Z1500,(R u106 Z2372 106),(R u57 Z2950 57)⟩,⟨⟨(R u71 Z727 71),Z3974,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1795 u100 100),Z2488,Z3256⟩,⟨⟨(R Z1051 u69 69),Z4053,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z2022,(R u52 Z2667 52),Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3524,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1118 7),Z4089,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u121 Z2102 121),Z2745⟩,⟨⟨(R u1 Z379 1),Z3762,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u27 Z1384 27),Z2285,Z2837⟩,⟨⟨(R Z602 u5 5),Z3921,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1581 u91 91) u96 96),Z2404,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u1 Z806 1),Z4000,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1895,Z2537,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3578,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1153 71),Z4128,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u106 Z2165 106),Z2767⟩,⟨⟨(R u106 Z451 106),Z3829,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1436,Z2325,Z2859⟩,⟨⟨(R u6 Z642 6),Z3937,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u65 Z1676 65),Z2427,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u27 Z907 27),Z4016,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u70 Z1946 70),Z2610,Z3337⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3651,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4144,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z2217,Z2792⟩,⟨⟨Z496,Z3866,Z496,Z496⟩,(R u32 Z1484 32),Z2358,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z695 7),Z3962,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1747,(R Z2460 u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z1019,(R Z4038 u84 84),Z1019,Z1019⟩,(R u71 Z1993 71),(R u52 Z2655 52),Z3412⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3719,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u27 Z1339 27),Z4160,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2243,Z2811⟩,⟨⟨Z552,Z3895,Z552,Z552⟩,(R u32 Z1537 32),Z2383,(R u121 Z3026 121)⟩,⟨⟨Z739,Z3978,Z739,Z739⟩,(R u52 Z1809 52),(R u57 Z2497 57),Z3260⟩,⟨⟨(R u6 Z1060 6),Z4057,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z2035,Z2707,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u6 Z1073 6),Z4062,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z2064,(R Z2721 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3735,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4165,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2255,Z2819⟩,⟨⟨Z574,Z3904,Z574,Z574⟩,(R u32 Z1543 32),Z2388,(R u121 Z3039 121)⟩,⟨⟨(R u32 Z758 32),Z3983,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1857,(R u57 Z2506 57),Z3292⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3547,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1127 7),(R Z4107 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u106 Z2144 106),Z2751⟩,⟨⟨(R u65 Z399 65),Z3787,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1389,(R Z2299 u61 61),Z2843⟩,⟨⟨Z618,Z3926,Z618,Z618⟩,(R (R u32 Z1611 32) u64 64),Z2413,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z837 65),Z4005,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u6 Z1909 6),Z2566,Z3318⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3595,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u32 Z1172 32),Z4133,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z2170,Z2780⟩,⟨⟨(R u106 Z463 106),Z3837,(R u106 Z463 106),(R u106 Z463 106)⟩,(R Z1453 u61 61),Z2331,Z2887⟩,⟨⟨(R u6 Z653 6),(R Z3945 u84 84),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1687,Z2433,(R Z3184 u64 64)⟩,⟨⟨(R (R Z945 u84 84) u91 91),Z4024,(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,Z1952,(R Z2643 u116 116),Z3375⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3675,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1290,Z4149,Z1290,Z1290⟩,Z2222,Z2800⟩,⟨⟨(R Z525 u91 91),Z3876,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1490,Z2363,(R u121 Z2937 121)⟩,⟨⟨(R u7 Z706 7),Z3967,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1760,Z2473,Z3244⟩,⟨⟨Z1035,(R Z4043 u84 84),Z1035,Z1035⟩,(R u71 Z2003 71),(R u52 Z2660 52),Z3422⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3500,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u70 Z1086 70),Z4082,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u57 Z2081 57),(R Z2726 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3746,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u27 Z1377 27),(R u106 Z2262 106),Z2824⟩,⟨⟨Z579,Z3908,Z579,Z579⟩,(R u27 Z1547 27),Z2393,Z3084⟩,⟨⟨(R Z786 u96 96),(R Z3991 u100 100),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1869,(R u121 Z2522 121),Z3298⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3566,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1139 71),(R Z4111 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u106 Z2150 106),Z2755⟩,⟨⟨Z421,Z3811,Z421,Z421⟩,(R u32 Z1393 32),Z2304,Z2847⟩,⟨⟨(R Z627 u69 69),Z3930,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u1 Z1653 1),Z2418,(R u121 Z3148 121)⟩,⟨⟨Z856,Z4009,Z856,Z856⟩,(R u6 Z1925 6),(R (R (R Z2591 u82 82) u116 116) u122 122),Z3323⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3615,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1186,Z4137,Z1186,Z1186⟩,Z2192,Z2784⟩,⟨⟨(R u27 Z477 27),Z3858,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R Z1476 u89 89) u94 94),Z2339,(R Z2908 u116 116)⟩,⟨⟨(R u70 Z670 70),Z3951,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1705,Z2437,(R Z3205 u122 122)⟩,⟨⟨Z957,Z4028,Z957,Z957⟩,(R u7 Z1974 7),(R u52 Z2648 52),Z3382⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3690,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1294,Z4153,Z1294,Z1294⟩,Z2230,Z2804⟩,⟨⟨Z530,Z3880,Z530,Z530⟩,(R u32 Z1496 32),(R u106 Z2368 106),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3971,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1786,Z2485,Z3251⟩,⟨⟨Z1043,(R Z4047 u84 84),Z1043,Z1043⟩,Z2013,(R u52 Z2664 52),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,Z4086,Z1110,Z1110⟩,(R u121 (R u106 Z2096 106) 121),Z2736⟩,⟨⟨(R u1 Z373 1),Z3758,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 (R u27 Z1381 27) 32),Z2276,Z2834⟩,⟨⟨Z596,(R Z3916 u100 100),Z596,Z596⟩,(R u27 Z1553 27),Z2398,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u1 Z798 1),Z3997,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1886,(R u121 Z2529 121),Z3307⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3572,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1148 71),Z4125,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u106 Z2158 106),Z2761⟩,⟨⟨(R Z446 u42 42),Z3824,(R Z446 u42 42),(R Z446 u42 42)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),Z2311,Z2856⟩,⟨⟨(R u6 Z635 6),Z3934,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u65 Z1670 65),Z2422,Z3158⟩,⟨⟨Z898,Z4013,Z898,Z898⟩,(R u70 Z1940 70),(R u52 Z2598 52),Z3331⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3620,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u57 Z1223 57),Z4141,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z2196 u59 59),Z2788⟩,⟨⟨(R u27 Z484 27),Z3862,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1480 u89 89),(R Z2354 u42 42),(R u57 Z2916 57)⟩,⟨⟨(R u7 Z688 7),Z3959,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u106 Z1736 106),(R Z2456 u64 64),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z972,(R Z4032 u84 84),Z972,Z972⟩,Z1979,(R u52 Z2652 52),Z3388⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3701,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),Z4157,(R (R (R Z1319 u82 82) u89 89) u122 122),(R (R (R Z1319 u82 82) u89 89) u122 122)⟩,Z2240,Z2808⟩,⟨⟨Z543,Z3884,Z543,Z543⟩,Z1534,(R u106 Z2374 106),(R u57 Z2951 57)⟩,⟨⟨(R u71 Z729 71),Z3975,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1796 u100 100),(R u57 Z2490 57),Z3257⟩,⟨⟨(R Z1053 u69 69),Z4054,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z2025,Z2700,Z3439⟩⟩⟩,⟨⟨⟨⟨Z35,Z3539,Z35,Z35⟩,⟨(R u7 Z1120 7),(R Z4103 u100 100),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u121 Z2104 121),Z2747⟩,⟨⟨(R u1 Z383 1),Z3763,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u27 Z1385 27),Z2289,Z2838⟩,⟨⟨Z610,Z3922,Z610,Z610⟩,(R (R Z1585 u91 91) u96 96),Z2409,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u1 Z808 1),Z4001,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1900 u69 69),Z2541,(R Z3314 u96 96)⟩⟩,⟨⟨⟨Z161,Z3579,Z161,Z161⟩,⟨(R u71 Z1155 71),Z4129,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R u106 Z2166 106) u122 122),Z2768⟩,⟨⟨Z453,Z3830,Z453,Z453⟩,Z1445,Z2326,(R u52 Z2860 52)⟩,⟨⟨(R u6 Z644 6),Z3938,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u65 Z1679 65),Z2429,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u27 Z913 27),Z4018,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u70 Z1947 70),(R Z2620 u59 59),Z3339⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3652,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4145,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z2218,Z2793⟩,⟨⟨Z504,Z3868,Z504,Z504⟩,(R u32 Z1485 32),Z2359,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z697 7),Z3963,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1748,(R Z2461 u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z1022,(R Z4039 u84 84),Z1022,Z1022⟩,(R u71 Z1997 71),(R u52 Z2656 52),Z3413⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3722,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u27 Z1343 27),Z4161,(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R Z2247 u42 42),Z2814⟩,⟨⟨Z553,Z3899,Z553,Z553⟩,(R u32 Z1538 32),Z2384,(R u121 Z3027 121)⟩,⟨⟨(R u32 Z745 32),Z3979,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u52 Z1816 52),(R u57 Z2499 57),Z3261⟩,⟨⟨(R u6 Z1063 6),Z4058,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z2045,Z2710,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u6 Z1074 6),(R Z4078 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u57 Z2076 57),(R Z2722 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3737,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4166,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2256,Z2820⟩,⟨⟨Z575,(R Z3905 u84 84),Z575,Z575⟩,(R u32 Z1544 32),Z2389,(R Z3050 u91 91)⟩,⟨⟨Z761,Z3984,Z761,Z761⟩,Z1860,Z2511,Z3293⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3550,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1129 7),(R Z4108 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u106 Z2145 106),Z2752⟩,⟨⟨(R u65 Z405 65),Z3803,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1390,(R Z2300 u61 61),Z2844⟩,⟨⟨Z619,Z3927,Z619,Z619⟩,(R (R u32 Z1612 32) u64 64),Z2414,(R u121 Z3142 121)⟩,⟨⟨(R (R Z840 u82 82) u89 89),Z4006,(R (R Z840 u82 82) u89 89),(R (R Z840 u82 82) u89 89)⟩,(R u6 Z1914 6),Z2573,Z3319⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3596,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u32 Z1174 32),Z4134,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z2174,Z2781⟩,⟨⟨(R u106 Z466 106),Z3840,(R u106 Z466 106),(R u106 Z466 106)⟩,(R Z1454 u61 61),Z2332,Z2899⟩,⟨⟨(R u70 Z661 70),(R Z3946 u84 84),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1693,Z2434,Z3186⟩,⟨⟨(R (R Z949 u84 84) u91 91),Z4025,(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,(R u7 Z1967 7),(R Z2644 u116 116),Z3376⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3677,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1291,Z4150,Z1291,Z1291⟩,Z2223,Z2801⟩,⟨⟨(R Z526 u91 91),Z3877,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u32 Z1492 32),Z2365,(R u121 Z2939 121)⟩,⟨⟨Z709,Z3968,Z709,Z709⟩,Z1763,Z2482,Z3245⟩,⟨⟨Z1037,(R Z4044 u84 84),Z1037,Z1037⟩,(R u71 Z2004 71),(R u52 Z2661 52),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1093 70),Z4083,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u57 Z2083 57),Z2729⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3749,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u27 Z1378 27),(R u106 Z2265 106),Z2829⟩,⟨⟨Z580,Z3911,Z580,Z580⟩,Z1549,Z2394,Z3085⟩,⟨⟨(R Z789 u96 96),(R Z3992 u100 100),(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1875 u5 5),(R u121 Z2523 121),Z3301⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3568,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1142 71),(R Z4112 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u106 Z2152 106),Z2758⟩,⟨⟨Z424,Z3816,Z424,Z424⟩,(R u32 Z1394 32),Z2305,Z2849⟩,⟨⟨(R Z628 u69 69),Z3931,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u1 Z1656 1),Z2419,(R u121 Z3149 121)⟩,⟨⟨Z860,Z4010,Z860,Z860⟩,Z1926,(R (R Z2592 u82 82) u122 122),Z3325⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3616,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z1210 u84 84) u96 96),Z4138,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R Z2193 u59 59),Z2785⟩,⟨⟨Z478,Z3859,Z478,Z478⟩,(R (R Z1477 u89 89) u94 94),Z2343,Z2909⟩,⟨⟨(R u70 Z674 70),Z3952,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1718 u42 42),Z2439,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u52 Z958 52),Z4029,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u7 Z1976 7),(R u52 Z2649 52),Z3384⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3691,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1295,Z4154,Z1295,Z1295⟩,Z2231,Z2805⟩,⟨⟨Z531,Z3881,Z531,Z531⟩,(R u32 Z1497 32),Z2369,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z723 71),Z3972,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1789,Z2486,Z3254⟩,⟨⟨Z1045,Z4049,Z1045,Z1045⟩,Z2016,(R u52 Z2665 52),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1113 7),Z4087,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u121 (R u106 Z2098 106) 121),Z2738⟩,⟨⟨(R u1 Z376 1),Z3759,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 (R u27 Z1382 27) 32),Z2280,Z2835⟩,⟨⟨Z599,Z3919,Z599,Z599⟩,Z1575,Z2399,(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u1 Z802 1),Z3998,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1889,(R u121 Z2531 121),Z3311⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3574,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1150 71),Z4126,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u106 Z2161 106),Z2762⟩,⟨⟨(R Z447 u42 42),Z3825,(R Z447 u42 42),(R Z447 u42 42)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),Z2323,Z2857⟩,⟨⟨(R u6 Z638 6),Z3935,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u65 Z1673 65),Z2424,Z3176⟩,⟨⟨(R u27 Z900 27),Z4014,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u70 Z1941 70),(R u52 Z2601 52),Z3333⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3625,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u57 Z1225 57),Z4142,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2201,Z2790⟩,⟨⟨(R u27 Z490 27),Z3863,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u32 Z1482 32),(R u106 Z2356 106),(R u57 Z2917 57)⟩,⟨⟨(R u7 Z691 7),Z3960,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1742 u100 100),(R Z2458 u64 64),Z3211⟩,⟨⟨Z1004,(R Z4034 u84 84),Z1004,Z1004⟩,(R u71 Z1988 71),(R u52 Z2653 52),Z3390⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3716,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z4158,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122)⟩,Z2241,Z2809⟩,⟨⟨Z550,Z3885,Z550,Z550⟩,(R u32 (R u27 Z1535 27) 32),Z2379,(R u57 Z2953 57)⟩,⟨⟨(R u71 Z730 71),Z3976,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1797 u100 100),(R u57 Z2493 57),Z3258⟩,⟨⟨(R Z1054 u69 69),Z4055,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z2028,Z2703,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3542,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1122 7),(R Z4104 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u121 Z2106 121),Z2748⟩,⟨⟨(R u1 Z386 1),Z3764,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u32 Z1386 32),Z2291,Z2839⟩,⟨⟨Z612,Z3923,Z612,Z612⟩,(R u32 Z1601 32),Z2410,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z811 1),Z4002,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1901 u69 69),Z2548,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3589,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1156 71),Z4130,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R u106 Z2167 106) u122 122),Z2770⟩,⟨⟨(R u106 Z454 106),Z3832,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1450 u61 61),Z2327,Z2863⟩,⟨⟨(R u6 Z648 6),Z3942,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u65 Z1681 65),Z2430,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u27 Z916 27),(R Z4020 u100 100),(R u27 Z916 27),(R u27 Z916 27)⟩,(R u70 Z1949 70),Z2639,Z3341⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3654,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4146,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z2219,Z2794⟩,⟨⟨Z507,Z3873,Z507,Z507⟩,Z1486,(R u106 Z2360 106),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩,⟨⟨(R u7 Z700 7),Z3964,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1751,Z2464,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z1025 u5 5),(R Z4040 u84 84),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u71 Z1999 71),(R u52 Z2657 52),Z3415⟩⟩,⟨⟨⟨Z315,Z3724,Z315,Z315⟩,⟨(R (R u27 Z1344 27) u59 59),Z4162,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u106 Z2250 106),Z2815⟩,⟨⟨Z554,Z3900,Z554,Z554⟩,(R u32 (R u27 Z1539 27) 32),Z2385,(R u121 Z3028 121)⟩,⟨⟨(R u32 Z749 32),Z3980,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u52 Z1818 52),(R u57 Z2502 57),Z3262⟩,⟨⟨(R u6 Z1067 6),Z4059,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z2051,Z2712,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1076 6),Z4080,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u57 Z2078 57),(R Z2724 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3739,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1375,Z4167,Z1375,Z1375⟩,Z2259,Z2821⟩,⟨⟨Z577,(R Z3906 u84 84),Z577,Z577⟩,(R u27 Z1545 27),Z2390,Z3052⟩,⟨⟨Z772,Z3987,Z772,Z772⟩,Z1864,(R u121 Z2516 121),Z3295⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3563,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1130 7),(R Z4109 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u106 Z2147 106),Z2753⟩,⟨⟨(R u65 Z412 65),Z3805,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1391,(R Z2301 u61 61),Z2845⟩,⟨⟨Z622,Z3928,Z622,Z622⟩,(R (R u32 Z1613 32) u64 64),Z2415,(R u121 Z3143 121)⟩,⟨⟨Z847,Z4007,Z847,Z847⟩,(R u6 Z1920 6),(R (R Z2588 u116 116) u122 122),Z3320⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3613,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u32 Z1178 32),Z4135,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z2185,Z2782⟩,⟨⟨Z468,Z3841,Z468,Z468⟩,Z1468,Z2333,(R Z2906 u116 116)⟩,⟨⟨(R u70 Z664 70),Z3947,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1694,Z2435,Z3187⟩,⟨⟨Z952,Z4026,Z952,Z952⟩,(R u7 Z1968 7),(R Z2645 u116 116),Z3378⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3686,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1292,Z4151,Z1292,Z1292⟩,Z2228,Z2802⟩,⟨⟨Z527,Z3878,Z527,Z527⟩,(R u32 Z1493 32),(R u106 Z2366 106),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z714 71),Z3969,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1769,Z2483,Z3246⟩,⟨⟨Z1039,(R Z4045 u84 84),Z1039,Z1039⟩,Z2005,(R u52 Z2662 52),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3509,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1099 70),Z4084,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z2086 u42 42),Z2730⟩,⟨⟨Z368,Z3756,Z368,Z368⟩,(R u27 Z1379 27),Z2268,Z2831⟩,⟨⟨Z584,Z3912,Z584,Z584⟩,Z1550,Z2395,Z3088⟩,⟨⟨Z792,Z3995,Z792,Z792⟩,Z1881,(R u121 Z2525 121),Z3302⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3569,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1144 71),Z4123,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u106 Z2154 106),Z2759⟩,⟨⟨Z433,Z3817,Z433,Z433⟩,Z1417,Z2306,Z2850⟩,⟨⟨(R Z631 u69 69),Z3932,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u1 Z1659 1),Z2420,(R u121 Z3150 121)⟩,⟨⟨Z863,Z4011,Z863,Z863⟩,(R u70 Z1935 70),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3327⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3618,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1214 u84 84) u96 96),Z4139,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R Z2194 u59 59),Z2786⟩,⟨⟨(R u27 Z480 27),Z3860,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1478 u94 94),Z2345,(R Z2910 u116 116)⟩,⟨⟨(R u70 Z677 70),(R Z3955 u100 100),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u106 Z1724 106),Z2448,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u52 Z960 52),Z4030,(R u52 Z960 52),(R u52 Z960 52)⟩,(R u7 Z1977 7),(R u52 Z2650 52),Z3385⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3696,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z4155,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122)⟩,Z2232,Z2806⟩,⟨⟨Z532,Z3882,Z532,Z532⟩,Z1499,Z2371,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z726 71),Z3973,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1794 u100 100),Z2487,Z3255⟩,⟨⟨Z1048,(R Z4051 u100 100),Z1048,Z1048⟩,Z2019,(R u52 Z2666 52),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3522,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1116 7),Z4088,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u121 (R u106 Z2100 106) 121),Z2739⟩,⟨⟨(R u1 Z377 1),Z3760,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u27 Z1383 27),Z2283,Z2836⟩,⟨⟨(R Z601 u5 5),Z3920,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1576,Z2401,(R Z3101 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3999,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1892,(R u121 Z2532 121),(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3575,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1152 71),Z4127,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R u106 Z2164 106) u122 122),Z2764⟩,⟨⟨Z450,Z3827,Z450,Z450⟩,Z1428,Z2324,Z2858⟩,⟨⟨(R u6 Z641 6),Z3936,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u65 Z1675 65),Z2425,Z3178⟩,⟨⟨(R u27 Z903 27),(R Z4015 u84 84),(R u27 Z903 27),(R u27 Z903 27)⟩,(R u70 Z1944 70),Z2607,Z3335⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3635,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u57 Z1226 57),Z4143,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2214,Z2791⟩,⟨⟨(R u27 Z493 27),Z3864,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u32 Z1483 32),Z2357,(R u57 Z2918 57)⟩,⟨⟨(R u7 Z694 7),Z3961,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1746,(R Z2459 u64 64),Z3231⟩,⟨⟨Z1013,(R (R Z4036 u84 84) u100 100),Z1013,Z1013⟩,(R u71 Z1991 71),(R u52 Z2654 52),Z3405⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3718,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u27 Z1328 27),Z4159,(R u27 Z1328 27),(R u27 Z1328 27)⟩,Z2242,Z2810⟩,⟨⟨Z551,Z3886,Z551,Z551⟩,(R u32 Z1536 32),Z2382,(R u57 Z2955 57)⟩,⟨⟨(R u71 Z732 71),Z3977,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u52 Z1805 52),(R u57 Z2496 57),Z3259⟩,⟨⟨Z1057,Z4056,Z1057,Z1057⟩,Z2034,Z2704,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3545,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1124 7),(R Z4105 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u121 Z2107 121),Z2749⟩,⟨⟨Z391,Z3774,Z391,Z391⟩,(R u32 Z1387 32),Z2294,Z2840⟩,⟨⟨Z613,Z3924,Z613,Z613⟩,(R (R u32 Z1609 32) u64 64),Z2411,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z830 65),Z4003,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1902 u69 69),(R u52 Z2553 52),(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3591,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1163,Z4131,Z1163,Z1163⟩,(R (R u106 Z2168 106) u122 122),Z2771⟩,⟨⟨(R u106 Z457 106),Z3833,(R u106 Z457 106),(R u106 Z457 106)⟩,(R Z1451 u61 61),Z2328,(R u52 Z2878 52)⟩,⟨⟨(R u6 Z650 6),Z3943,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u65 Z1682 65),Z2431,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z921,Z4022,Z921,Z921⟩,(R u70 Z1950 70),(R Z2641 u116 116),Z3372⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3656,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u57 Z1235 57),Z4147,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2220,Z2796⟩,⟨⟨Z513,Z3874,Z513,Z513⟩,Z1487,(R u106 Z2361 106),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z701 7),Z3965,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1754,Z2467,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z1027 u5 5),(R Z4041 u84 84),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u71 Z2000 71),(R u52 Z2658 52),Z3417⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3727,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4163,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u106 Z2252 106),Z2817⟩,⟨⟨Z556,Z3902,Z556,Z556⟩,(R u32 (R u27 Z1540 27) 32),Z2386,(R u121 Z3036 121)⟩,⟨⟨(R u32 Z751 32),(R Z3981 u84 84),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1821,(R u57 Z2503 57),Z3263⟩,⟨⟨(R u6 Z1069 6),Z4060,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z2059 u100 100),Z2713,Z3469⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
