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
private def s2398605 : Store4 := (node (node (node (node (node (lf 548883) (lf 1441185969646010416) (lf 141302345490641) (lf 3277083)) (node (lf 50031738707987) (lf 1679437) (lf 138004750246123) (lf 3473789)) (node (lf 11476983971) (lf 990910679371776148) (lf 140203773452463) (lf 128656283091016)) (node (lf 93091568025198314593337380) (lf 68725987057755) (lf 1711436585662906428) (lf 93091568025198314593337380))) (node (node (lf 647199) (lf 1613893) (lf 15369789635) (lf 3440961)) (node (lf 2214830107) (lf 1695823) (lf 68726792478797) (lf 125354526933016)) (node (lf 102815948431523) (lf 1777753) (lf 958563) (lf 126458467762266)) (node (lf 8120639513) (lf 16980386013) (lf 9445881521099734106334) (lf 8120639513))) (node (node (lf 29138736029715) (lf 118210990497987) (lf 61029808365639) (lf 3277149)) (node (lf 2214846491) (lf 53331750395977) (lf 139104396091621) (lf 131953475846196)) (node (lf 11879686315) (lf 136904298930391) (lf 8389566565) (lf 136354743648356)) (node (lf 137451705688234) (lf 69825364451415) (lf 1157564759124410592) (lf 137451705688234))) (node (node (lf 117657945956498) (lf 7969930299079227113608) (lf 991335) (lf 3359091)) (node (lf 14966579351) (lf 6107586579) (lf 69826438324303) (lf 109963645616186)) (node (lf 16040452267) (lf 12765570287955625001034) (lf 140754200477880) (lf 139654620758136)) (node (lf 68723570810909) (lf 122610245099679) (lf 3260685) (lf 68723570810909)))) (node (node (node (lf 1597603) (lf 5033730115) (lf 9445746397716005191840) (lf 3309867)) (node (lf 120407194837147) (lf 100344827939109294114947140) (lf 131407411962027) (lf 3383707)) (node (lf 3557138469) (lf 120960776175764) (lf 1974385) (lf 139651399532616)) (node (lf 12349513876) (lf 68725987057741) (lf 140754468946156) (lf 12349513876))) (node (node (lf 1695919) (lf 13758963909) (lf 15504007331) (lf 3227975)) (node (lf 4093911069) (lf 14027448523) (lf 68726792429645) (lf 136349643374616)) (node (lf 129204361715875) (lf 66526426882121) (lf 679987) (lf 138553095848026)) (node (lf 16644513972) (lf 16980353229) (lf 9445881518900173848766) (lf 16644513972))) (node (node (lf 10537312403) (lf 127008023060679) (lf 1071983720075411622) (lf 3408225)) (node (lf 2080595991) (lf 132505178595529) (lf 139104396091565) (lf 1523770)) (node (lf 1433647) (lf 16711950553) (lf 16712130791) (lf 131956831289446)) (node (lf 1126004372998013082) (lf 69825364418591) (lf 3162371) (lf 1126004372998013082))) (node (node (lf 84628054252200188107194376) (lf 972891882211803272) (lf 925797) (lf 3375481)) (node (lf 6509830175) (lf 1728659) (lf 140203907735787) (lf 125356808634426)) (node (lf 401455) (lf 138003676373211) (lf 16980599019) (lf 401455)) (node (lf 8523341883) (lf 140202699579551) (lf 3211535) (lf 8523341883)))) (node (node (node (lf 1245321) (lf 13624713411) (lf 6913040483) (lf 3424565)) (node (lf 102815008776339) (lf 15906480331) (lf 8781713157805590528170) (lf 3539327)) (node (lf 11678310562) (lf 122610110881991) (lf 141303419347153) (lf 126458199326806)) (node (lf 466997) (lf 15101305051) (lf 2089087) (lf 466997))) (node (node (lf 5570207763) (lf 1630279) (lf 107598678076771388835266596) (lf 3359063)) (node (lf 10805813403) (lf 13893198023) (lf 139104396091627) (lf 102266661453876)) (node (lf 1053937981860438178) (lf 53332287234073) (lf 2023635) (lf 128657893703776)) (node (lf 33539064487963) (lf 53332690034775) (lf 141304359002337) (lf 33539064487963))) (node (node (lf 12147990677) (lf 963883583378350274) (lf 7584145509) (lf 3424613)) (node (lf 6375858207) (lf 132506252353737) (lf 9298240007368016167084) (lf 1835104)) (node (lf 7449600047) (lf 16711884953) (lf 16577781975) (lf 131957099724906)) (node (lf 33539064504349) (lf 123710025195679) (lf 3227907) (lf 33539064504349))) (node (node (lf 101715631349897) (lf 129206509478091) (lf 991345) (lf 3506553)) (node (lf 123705863938201) (lf 14698569923) (lf 132507192058063) (lf 136351925076026)) (node (lf 11879694508) (lf 9224371956933029675210) (lf 17114816731) (lf 11879694508)) (node (lf 69823216705567) (lf 9371950412022486253726) (lf 3178773) (lf 69823216705567)))) (node (node (node (lf 1679517) (lf 14161600707) (lf 7181459523) (lf 3522875)) (node (lf 837756402579759250) (lf 14832738501) (lf 1941613) (lf 109961363914776)) (node (lf 58827831894059) (lf 9076798002144061571222) (lf 1085498367919390896) (lf 138552827412566)) (node (lf 8120639541) (lf 14832853149) (lf 210015244501054) (lf 8120639541))) (node (node (lf 10403094675) (lf 56630687883331) (lf 15369781444) (lf 3391835)) (node (lf 14832378013) (lf 16040714439) (lf 130307900350669) (lf 123157382692916)) (node (lf 7315234859) (lf 14564384969) (lf 137455464104146) (lf 139653010145376)) (node (lf 11584834534455803985946) (lf 53332690001951) (lf 141304224751857) (lf 11584834534455803985946))) (node (node (lf 118207768879251) (lf 1646665) (lf 8121098343) (lf 3342701)) (node (lf 10671579287) (lf 6107619411) (lf 69826572574827) (lf 1966192)) (node (lf 12819243183) (lf 9150593986187843141784) (lf 141303956299993) (lf 136355548954736)) (node (lf 4094074925) (lf 140202833862863) (lf 3383707) (lf 4094074925))) (node (node (lf 7969822190145161576584) (lf 129207314800843) (lf 61030211084363) (lf 3375485)) (node (lf 123156108116120) (lf 14832836757) (lf 140203773485287) (lf 119860189937736)) (node (lf 3557187603) (lf 9224362949183415074970) (lf 16846119099) (lf 3557187603)) (node (lf 139650796044462) (lf 12986944728738600452128) (lf 3490073) (lf 139650796044462))))) (node (node (node (node (lf 141841429446674) (lf 1441185969646010400) (lf 141302345474257) (lf 3162411)) (node (lf 10404224882845128286226) (lf 5167996997) (lf 131407546245323) (lf 3506557)) (node (lf 124256223805603) (lf 120960776290452) (lf 8855513644349823500462) (lf 131954818023496)) (node (lf 93091568025198314593337364) (lf 53332555816989) (lf 14020088509751603462204) (lf 93091568025198314593337364))) (node (node (lf 148439304618014) (lf 1459208065542299714) (lf 15369789603) (lf 3522881)) (node (lf 1946378261) (lf 7449731147) (lf 68726792478765) (lf 126454038577176)) (node (lf 129204227498147) (lf 53332287348809) (lf 958547) (lf 128657491050586)) (node (lf 8120639513) (lf 15101304989) (lf 9445881521099734106302) (lf 8120639513))) (node (node (lf 29139004497941) (lf 127007083520195) (lf 131407143297191) (lf 3342685)) (node (lf 2214846487) (lf 62128917192777) (lf 132507057823949) (lf 136351522422836)) (node (lf 15906218155) (lf 123709622509721) (lf 8389566517) (lf 138553766936676)) (node (lf 137451705688218) (lf 69825364451407) (lf 1157564759124345056) (lf 137451705688218))) (node (node (lf 117658348617879) (lf 936859236700815496) (lf 843849) (lf 3391859)) (node (lf 14966841503) (lf 1761491) (lf 69826438324271) (lf 117660227125306)) (node (lf 12819226791) (lf 12765570287955625000986) (lf 136905708208312) (lf 139654889193596)) (node (lf 1564735) (lf 140202699612367) (lf 3293453) (lf 1564735)))) (node (node (node (lf 13020446866) (lf 5033746499) (lf 9445746397715736690848) (lf 3506479)) (node (lf 102814874558611) (lf 14027432139) (lf 131407411765419) (lf 3408255)) (node (lf 6778429477) (lf 1761367) (lf 132507192107217) (lf 119861129461846)) (node (lf 12349513876) (lf 68725987057693) (lf 140754468946140) (lf 12349513876))) (node (node (lf 13825851550) (lf 15369576645) (lf 15772442819) (lf 3490125)) (node (lf 6241394717) (lf 14027448519) (lf 68726792429613) (lf 138548666662936)) (node (lf 129205167055019) (lf 48934106505241) (lf 1666395640378834994) (lf 139652607492186)) (node (lf 16644513944) (lf 16980353181) (lf 9408965512754617893054) (lf 16644513944))) (node (node (lf 12147925139) (lf 127007486173379) (lf 1108012517094375590) (lf 3440993)) (node (lf 4228112411) (lf 132506252353743) (lf 139104127590605) (lf 1638472)) (node (lf 3288719403) (lf 15101272217) (lf 16712130775) (lf 136354877866086)) (node (lf 4094124085) (lf 123710025195735) (lf 3187075) (lf 4094124085))) (node (node (lf 101715094462613) (lf 1663051) (lf 991333) (lf 3408249)) (node (lf 6509830173) (lf 14698602707) (lf 132507192090831) (lf 126456320278586)) (node (lf 401453) (lf 122610379350171) (lf 16980599003) (lf 401453)) (node (lf 8523341871) (lf 8265145767599913156766) (lf 3244303) (lf 8523341871)))) (node (node (node (lf 1638537) (lf 14161584323) (lf 7181475939) (lf 3359035)) (node (lf 120407194820755) (lf 14027432133) (lf 9224444023324234301610) (lf 98966247473176)) (node (lf 15436464295) (lf 122609976533143) (lf 141303419347121) (lf 128657222615126)) (node (lf 3825639449) (lf 139103322218715) (lf 69826438225983) (lf 3825639449))) (node (node (lf 3422740499) (lf 47833655337027) (lf 130307497681093) (lf 3408215)) (node (lf 10537361557) (lf 14966972619) (lf 132507057873101) (lf 109963242962996)) (node (lf 1053944579064430763) (lf 66526963769369) (lf 2056419) (lf 131956428636256)) (node (lf 34638576115739) (lf 69825498701915) (lf 141304358969585) (lf 34638576115739))) (node (node (lf 810733705035423890) (lf 1035941177416278210) (lf 8121016421) (lf 3391851)) (node (lf 10805829783) (lf 1008921229322191048) (lf 8855504637150434525356) (lf 1867876)) (node (lf 91277957943850287122169894) (lf 136904298930377) (lf 1144050661371723990) (lf 136355146301546)) (node (lf 68723570860085) (lf 123710025162959) (lf 3260675) (lf 68723570860085))) (node (node (lf 6789122479188201341064) (lf 129207314784459) (lf 925769) (lf 3539321)) (node (lf 88521290514584) (lf 14698569875) (lf 132507192058031) (lf 138550948364346)) (node (lf 16107577518) (lf 8191345281055680184474) (lf 17114816699) (lf 16107577518)) (node (lf 140200551866543) (lf 1843297) (lf 3227925) (lf 140200551866543)))) (node (node (node (lf 1679533) (lf 15235342531) (lf 7181459491) (lf 3350935)) (node (lf 981871590655615122) (lf 15906480325) (lf 62129722712165) (lf 117657945423896)) (node (lf 10994736874783114616866) (lf 9076770979996205891734) (lf 9445818464107209818288) (lf 139652339056726)) (node (lf 66524279119897) (lf 139103053766861) (lf 141304358953183) (lf 66524279119897))) (node (node (lf 10403111059) (lf 56630687948871) (lf 129757741859012) (lf 3440987)) (node (lf 14832345237) (lf 16040845519) (lf 130307900350637) (lf 125356405981236)) (node (lf 7315267629) (lf 16711885015) (lf 8389599349) (lf 126459138850916)) (node (lf 11584825526706189451290) (lf 69825498701903) (lf 141304224751841) (lf 11584825526706189451290))) (node (node (lf 118208171548823) (lf 119311039013063) (lf 7584145481) (lf 3285391)) (node (lf 12819095707) (lf 5839151171) (lf 69826572574823) (lf 2031736)) (node (lf 16040468655) (lf 1794139) (lf 141303956299961) (lf 138554572243056)) (node (lf 8389107765) (lf 140202833862815) (lf 3178765) (lf 8389107765))) (node (node (lf 7969822190145161560200) (lf 129207314768067) (lf 59930565173323) (lf 3391869)) (node (lf 1335331) (lf 14564237461) (lf 140203773485263) (lf 123158724870216)) (node (lf 3959840787) (lf 9224371956382669815962) (lf 2072701) (lf 3959840787)) (node (lf 139650796044446) (lf 12986944728738332016672) (lf 3162395) (lf 139650796044446))))) (node (node (node (node (lf 1335443) (lf 1441185969377509408) (lf 9445746397716005191888) (lf 3195179)) (node (lf 10404368998033204142098) (lf 6241787981) (lf 131407546245291) (lf 3539325)) (node (lf 3557072931) (lf 118761350267028) (lf 9372026984762365821102) (lf 136352864600136)) (node (lf 93091568025198314593222676) (lf 68725718605901) (lf 141304224653533) (lf 93091568025198314593222676))) (node (node (lf 1433759) (lf 13490495683) (lf 15772475619) (lf 3547567)) (node (lf 4093878299) (lf 7449731143) (lf 68727060930661) (lf 128653061865496)) (node (lf 129205167038635) (lf 66526963769431) (lf 958515) (lf 131956025983066)) (node (lf 136901614280857) (lf 139103322218701) (lf 9445881521099733975230) (lf 136901614280857))) (node (node (lf 1243008891927830546) (lf 118211393167559) (lf 1108016365720846534) (lf 3318163)) (node (lf 4228128799) (lf 12396716465226540220488) (lf 132507057823917) (lf 138550545711156)) (node (lf 15906250925) (lf 136903762043081) (lf 7852564533) (lf 139653278580836)) (node (lf 1126004372998013082) (lf 69825364451359) (lf 1157564758855909600) (lf 1126004372998013082))) (node (node (lf 117658348609682) (lf 972888033719779464) (lf 8121098341) (lf 3424627)) (node (lf 8191210140627843104918) (lf 1794259) (lf 110620845065368920025317422) (lf 119859250413626)) (node (lf 16040452263) (lf 12765570287405265141786) (lf 140754200232120) (lf 16040452263)) (node (lf 4228341807) (lf 140202699612319) (lf 3326221) (lf 4228341807)))) (node (node (node (lf 1122313) (lf 6644359235) (lf 9445746396616225063072) (lf 3375413)) (node (lf 120407060603027) (lf 13758980293) (lf 9224444023324234498250) (lf 3441023)) (node (lf 1368103) (lf 12617996333166656897094) (lf 132507192107185) (lf 123159664394326)) (node (lf 1482900) (lf 12839366271999406604316) (lf 139105000063196) (lf 1482900))) (node (node (lf 1543675923) (lf 15369609413) (lf 15772442787) (lf 3178833)) (node (lf 6241361941) (lf 14966989007) (lf 110016382146554406048989228) (lf 139648178307096)) (node (lf 129205167022243) (lf 66526426882073) (lf 2056439) (lf 125359358771296)) (node (lf 1531963) (lf 9298167940976811278492) (lf 141304359002361) (lf 1531963))) (node (node (lf 10537345173) (lf 127008023044291) (lf 1108016365720617126) (lf 3490145)) (node (lf 6375596059) (lf 132505178579145) (lf 139104127590573) (lf 1753174)) (node (lf 7449485359) (lf 16711885001) (lf 17114783975) (lf 138553901154406)) (node (lf 8389107771) (lf 123710025195727) (lf 3195139) (lf 8389107771))) (node (node (lf 88520954912905) (lf 58829979623499) (lf 827465) (lf 3424633)) (node (lf 6509830169) (lf 14430134467) (lf 132507192090799) (lf 128655343566906)) (node (lf 925745) (lf 121510733373595) (lf 16980598971) (lf 925745)) (node (lf 8523341855) (lf 9371954918371161129118) (lf 3260687) (lf 8523341855)))) (node (node (node (lf 147339658756124) (lf 15235326147) (lf 6778806307) (lf 3391803)) (node (lf 120409073901723) (lf 14832771277) (lf 9224435015574619766954) (lf 1245208)) (node (lf 401445) (lf 9076798002144061571270) (lf 1153054011731837136) (lf 131955757547606)) (node (lf 8120639541) (lf 14832853197) (lf 210015244632158) (lf 8120639541))) (node (node (lf 3422773267) (lf 47834058006599) (lf 129757741859012) (lf 3424599)) (node (lf 14832345243) (lf 16040714443) (lf 132507057873069) (lf 117659824472116)) (node (lf 1417261) (lf 66526426767385) (lf 2056403) (lf 136354475212896)) (node (lf 11584834534455804051498) (lf 53332690001999) (lf 141304358969569) (lf 11584834534455804051498))) (node (node (lf 47830433718291) (lf 1035945575865450695) (lf 6913040457) (lf 3457387)) (node (lf 12819112095) (lf 1080987069898670284) (lf 9298240007367613317292) (lf 1884262)) (node (lf 11879702699) (lf 136904298930329) (lf 2039929) (lf 138554169589866)) (node (lf 68723570860077) (lf 140202833862871) (lf 3449251) (lf 68723570860077))) (node (node (lf 7969714099905612644488) (lf 120410416439491) (lf 991305) (lf 3187075)) (node (lf 123156108132508) (lf 14832787605) (lf 140203907735759) (lf 139650460008506)) (node (lf 3959857203) (lf 9224371956933029675162) (lf 16846250203) (lf 3959857203)) (node (lf 140200551866527) (lf 12986944728738600517712) (lf 3277077) (lf 140200551866527)))) (node (node (node (lf 13691617436) (lf 15235375299) (lf 15504023779) (lf 3375425)) (node (lf 981886983818403986) (lf 15906611405) (lf 68727060930667) (lf 119856968712216)) (node (lf 102816082665643) (lf 9076798002144061472918) (lf 1153054011731607728) (lf 123159932829786)) (node (lf 466969) (lf 139103053766813) (lf 141304358756543) (lf 466969))) (node (node (lf 945840594210685075) (lf 12027736546106405347394) (lf 15839568068) (lf 3490139)) (node (lf 990879889489084564) (lf 1712209) (lf 139104127639757) (lf 126455917625396)) (node (lf 7315234853) (lf 14564384921) (lf 8121131109) (lf 128658162139236)) (node (lf 105015911211163) (lf 69825498701855) (lf 141304224686305) (lf 105015911211163))) (node (node (lf 118208171532435) (lf 119311039013061) (lf 925799) (lf 3309935)) (node (lf 14966579355) (lf 5839151123) (lf 69826572574767) (lf 2064508)) (node (lf 11745452199) (lf 52233044189211) (lf 141303956054201) (lf 139654083887216)) (node (lf 8389107741) (lf 122610245099727) (lf 3195149) (lf 8389107741))) (node (node (lf 1269787) (lf 981897982156300482) (lf 59930565173291) (lf 3416479)) (node (lf 2885984291) (lf 14832672917) (lf 140203773485231) (lf 125357748158536)) (node (lf 1482805) (lf 1810525) (lf 1711436585663037532) (lf 1482805)) (node (lf 139650795946142) (lf 141302345490653) (lf 3195163) (lf 139650795946142))))) (node (node (node (node (lf 1597587) (lf 1441184869865881632) (lf 8302034753247350751392) (lf 3260715)) (node (lf 102815008792731) (lf 7315628109) (lf 130307900137643) (lf 3359103)) (node (lf 55528894275619) (lf 120960373522580) (lf 9372022478413690945710) (lf 138551887888456)) (node (lf 1507509) (lf 68725718605853) (lf 1153060609606910172) (lf 1507509))) (node (node (lf 1695903) (lf 15369543875) (lf 15504007363) (lf 3178821)) (node (lf 6241361947) (lf 7449862223) (lf 68727060930605) (lf 131951596797976)) (node (lf 102816082649251) (lf 53332287348761) (lf 811059) (lf 136354072559706)) (node (lf 12416614552) (lf 139103322218653) (lf 9445881521099197104318) (lf 12416614552))) (node (node (lf 10268876947) (lf 127007486189767) (lf 1108016365720846502) (lf 3375457)) (node (lf 6375612447) (lf 123709085573321) (lf 139104396091597) (lf 139650057355316)) (node (lf 129754184655018) (lf 15101272265) (lf 17114800375) (lf 128658296356966)) (node (lf 137451504222362) (lf 69825364418639) (lf 1157563659344281824) (lf 137451504222362))) (node (node (lf 84628054252200188107210760) (lf 972891882211819656) (lf 7584129097) (lf 3252619)) (node (lf 1318945) (lf 1728707) (lf 132507192090855) (lf 123157785346106)) (node (lf 16040583343) (lf 122610379350219) (lf 17114833147) (lf 16040583343)) (node (lf 4228341791) (lf 140202699579599) (lf 3162383) (lf 4228341791)))) (node (node (node (lf 4899151881) (lf 13356277955) (lf 1859683) (lf 3391797)) (node (lf 120409073885339) (lf 14832738507) (lf 9224444023324234498218) (lf 3506559)) (node (lf 127005338427555) (lf 12617996333166656897046) (lf 141303419363537) (lf 125358687682646)) (node (lf 1515577) (lf 12839492372788972978204) (lf 140754468831452) (lf 1515577))) (node (node (lf 1812111379) (lf 1026932878649893058) (lf 59930162520101) (lf 3211601)) (node (lf 6241624093) (lf 16040730831) (lf 132507057873125) (lf 1474612)) (node (lf 837765199746654370) (lf 66526963769417) (lf 2023651) (lf 126458870415456)) (node (lf 34638710399027) (lf 1826911) (lf 141304359002353) (lf 34638710399027))) (node (node (lf 12147957909) (lf 127008023109831) (lf 9076870067985174806694) (lf 3514795)) (node (lf 4228112407) (lf 132506252353741) (lf 9298240007368016167116) (lf 1785946)) (node (lf 7449468971) (lf 14564270233) (lf 17114783959) (lf 139653412798566)) (node (lf 33539064504365) (lf 140202833862875) (lf 3219847) (lf 33539064504365))) (node (node (lf 101715094446217) (lf 58829979607107) (lf 8121098313) (lf 3449251)) (node (lf 123705863954585) (lf 14430134419) (lf 140203907735783) (lf 131953878499386)) (node (lf 132503030849709) (lf 122610245001371) (lf 17114816747) (lf 132503030849709)) (node (lf 69823216705583) (lf 9371954918370892693662) (lf 3293455) (lf 69823216705583)))) (node (node (node (lf 1417373) (lf 13624729795) (lf 7181492323) (lf 3440955)) (node (lf 120409073868947) (lf 15906513101) (lf 9224444022773874507946) (lf 102264782405656)) (node (lf 1400875) (lf 8191327264458147414166) (lf 1153054011731837104) (lf 136353804124246)) (node (lf 3825639449) (lf 16980353243) (lf 210015244632126) (lf 3825639449))) (node (node (lf 10134659219) (lf 56630687899719) (lf 15839568098) (lf 3359067)) (node (lf 10805813397) (lf 14966972615) (lf 139104127639781) (lf 119858847760436)) (node (lf 3288703019) (lf 15101272279) (lf 1859795) (lf 138553498501216)) (node (lf 11584834534455804051482) (lf 69825498701911) (lf 141304358904033) (lf 11584834534455804051482))) (node (node (lf 47830836387863) (lf 1035945575865442498) (lf 843877) (lf 3309933)) (node (lf 14966595743) (lf 1728595) (lf 1957999) (lf 1917034)) (node (lf 11879702695) (lf 136903761928345) (lf 1693419988130136120) (lf 139653681234026)) (node (lf 68723570860061) (lf 123710025162911) (lf 3547567) (lf 68723570860061))) (node (node (lf 7969822190145161576596) (lf 129206509461699) (lf 1925227) (lf 3219847)) (node (lf 123156108132504) (lf 14832836805) (lf 140203907735727) (lf 117661166649416)) (node (lf 3557187619) (lf 9224371956933029609626) (lf 16846250171) (lf 3557187619)) (node (lf 105015844126878) (lf 12986944728738600517664) (lf 3424537) (lf 105015844126878)))) (node (node (node (lf 385055) (lf 8338874188302428700867) (lf 15772459235) (lf 3408193)) (node (lf 1286173) (lf 8707854109071898132676) (lf 68726792478821) (lf 123155503644696)) (node (lf 129204361732267) (lf 9076798001593970114710) (lf 1153054011597390000) (lf 125358956118106)) (node (lf 991289) (lf 15101305037) (lf 140203773386943) (lf 991289))) (node (node (lf 1220629) (lf 113812943986883) (lf 1892455) (lf 3178845)) (node (lf 1302559) (lf 53331750412361) (lf 139104127639725) (lf 128654940913716)) (node (lf 7315365933) (lf 123709622509769) (lf 8121131061) (lf 131956697071716)) (node (lf 104466155389082) (lf 52232909938767) (lf 141303956250849) (lf 104466155389082))) (node (node (lf 86871620378770) (lf 972891882211819716) (lf 8121016393) (lf 3482023)) (node (lf 12819095703) (lf 6107586627) (lf 69826438324327) (lf 2080894)) (node (lf 12819226795) (lf 51133398278171) (lf 140754200477912) (lf 138555109113976)) (node (lf 68723570810925) (lf 140202699612375) (lf 3244301) (lf 68723570810925))) (node (node (lf 50031738724379) (lf 1053955576194228418) (lf 13355938164705535475786) (lf 3441021)) (node (lf 6644129827) (lf 120960776290500) (lf 140203773452495) (lf 126457259802696)) (node (lf 93089501971846011145191444) (lf 53332555817037) (lf 1711436585663037500) (lf 93089501971846011145191444)) (node (lf 4094042145) (lf 141302345490649) (lf 3244315) (lf 4094042145))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a2431b45ef8c4a1862144c64f051117b6327863c8a57199429545e58cc214aa144c62b0511054e3058152804717bc01145e18bda008a00ac5e50029177e2ef80148ba7178400a40038ba6000a2e8c5d100051e9621685770f492116179884490b70bcc42d48bd8aee07020f0c54303c120ee2a0883a912b15b40e048558a862152417c429105d1eb62a187ac8f4710943d147858aea1e123c6c56f0f191a1e2b786868f2315cc3c8465f851a22520c9c0ed0326080a32ac65f0ca919ee33d8556916b1f942ab48178aa2205a3f9c5510fe5194e24383788c2319bc30845e98cfa194a2eec1e109c2008c2f486770bba22d425184a1002919ee33d866a917703740e148b9896612d400e45e78bce008a45bc143026107861c581e10b0122d62bf857d03c2077c1c4801491670ef42cc48b1815a060a2f1c0150c8a178a457c3c105b20c322e6c5cd000522b608081c091570e042be467b8cfa19ec2bf48a98a6a14b418c48a789be165218bc531062d19b62a5866c8fff0f7c2d544d1898a1ffa267c4cf00361342269c575091d07ee00c801709a507e60fd802503f122961e4859891471ccc39c86e702da07a4100478f87561e3a1d2c3a5074e0072450c1cd0dd9227e14b82d28cc7198c295489d89ee226e0f985a2913305d4364489785c60cec18145e78cea179a44ac21104fd224e393834d0df1175629585d5061922462e385a0911f05d40c0488d8a8e16cc2af488b893e15f2444c4990875221e09681c690b3152442c46518cde19422fbc66f0bed217e19c885e910b107429c4845800e00ec42248838ae2153c175853891031544003824d00be0c7a43fc5510a71217e2a8885e90e316bc277854d10e121f62a4855e90f719f433d887490f3107c43bc5770a7121d60ed85430b0121ce16c883690e3159c2d0486f883a10da436c54f062921ae2a782e30a7121a6171831490871304421486783d2165a432c54f0b4117ae2f580228b53107c21d45a78b4e14b42d448638fe20fda430c19b0fad1936327864c90bf0b8c3bf485d893a15f242dc007012e211242cc2e50a71215e2a7831890ab074c2c0484d8a962132429c80f0b0121461fb85810f9619220d5c42d0a71062e0d5818a83430ccc0d0484f8352013c0d5484d8676157a244c4890391212e124834504cd19b61a285628c6703b41fb45d58c6619f433141a1834203b42ab83f70baa19b2424c4d90b29211e1cb858a872715ac1c9858a900703b4401484584fe0dea421c5670b5e1622311c5670b5e161a2ebc5d70c4521061db8594907f15cc2d1483d8a7a20ee24f857e8b9b19dc2e6478b8f16008a41cc04303051e0e17c818c8bb706540ba81cb0f05172e2ed80148b93172c2e44837846e0c3241ac02309ca17bc322865c90670b941ba48318b1616241d584c6905f13cc416c10f088d205e1278816905700241268829888a112c27981109043208423984690df9209e279851c904b1c2423687449043208439f4823832e003c034482188da1c0a1cec45708da1bfa1cdc39d0735207e1238444903b14dc182481b89de111240cc1950aad205e2788444902b107421c481384560c22408c41d0fcd203e29286788d0f13a43cd45d98bb21a1c3fc47b1846e0edc3fc87b1061918d633786348c631a24318480d86a2158a405c41f0a71202617e818c900f1074223480583a606da401c2c307f51fb617587ec9003083c12947ff898600723fec7770b011fee26087eb845610d2263c4c70fd51dde3bb86108ff30edc2cc47f787ce1fd627f85a08fe7092422247f18a4a191a3f7c163005517562ea864a8c1f19f430747ed87960c623f5c4c9003917e632785f88fd314b40e147e7845610e23f2c5d50cd917ee33a85fa8fc719b433786208fc3152c2af47df8b320a9c2cb47ab8a961eaa3eec53b0aad1f6e2b981c28fb3008c04285e90bfb19dc2fe47d78a7e155a3eac30d054a16523e9c1cd0b011f461d085670b62162a3e7c4cd00391efe2a787be8f9b13bc2d147cb8cfa19ea3e4c5250c191f1e19d85628f8b15ac1ba47c3876616623e0c3e1063d1efe1ea82e3066e0c623ddc2e50f751ef613d837a8f770e441ba47b984560e8417f47b78cd214963448686830b0e042c0417f82fe14940c247b5836a184e2ec86128f670d342af47b18c6a19bc34646298cce18a23d7c5510f5d0efe16c83bf04760c323d7c24905c60ce418d47938f26183a303c65b0c0d1eb60ba81d30301062602781a503111eae171833b06311ea621c84370536131400e479d85721e723d3c501057200aa3d2c12d092d1e8e27384968f43152429c479f8826127c23f479d82ce00aa3cdc5470b6616823c0c5430f011e660f981c28f2f04740e24795884614e23c9c67d0cd51dee3bd80028f23153c0fa83e90b551e3e1d4801c8f1b1534212853887370e6c00e478b8bd2173e00a85cf0bb917262e480028f13000c00a85c90cea176a3c3c58d097f12fc25e801c8f0b09e41f183708f0714fc0c0478183b615fa3bfc249062908fe11f877d84ea087a3bdc0230b9a19dc2f447798bd2008a3bbc5d50cfd1dd6025818c8ee7012c18247718ede1c3419786f68edf0c9419486fa8edb1b2c19486cc8ed7065435747698ed21d043a584510eb11da63b4873b08b21cfa3b4c45308ca1d223b3c70f064a1cb23b2c0b30039) (q (ReplayFast.packedGroup 6 0x176247ec3bb077a05d40e988550afe0e2430685cf0bc61de432b88fd0b2e1a3434586110c2a1ed40db48fd82ea074c271814f09ba06d425686170c22198a306c1750c1923ee341864d07ed0afe15f83fa91f30cec1a8869a91e708ac21e48ed84560bfa474c22705fd1ed60ba81cf0306174c017860101091e4e3c985568c1b073c09c87b50c191f561e387d491ab0a9418648a38ad6162c2c484cd0735208e080812e8ff70d1443e41cf839e042444744bf897e1f26216812309a51d860c180a3036d1ce62fe8605023606ec01780848e571074393c4af086d028633586730c1e18542eb817503d2072c05040038006174436e46678d22175c34586150d1a18440ba81e903961fea2ecc14f0fb102860c181b70402064c101802f014205a402285f30bd50836017820c8ba315ac42341158566197a02bc4e70889000e0018057022a1cb4426846b0e69045602b8003022a1aec42688ec85c30b842e84115822a015c00185d90cce0ecc42687268ccf176442687c90e8117662ec833908d6118439d885f0f5e054c070842708520fb400588dd00b200422ecc46b08ea1bf208ac05700062354426876080af000c02b8115075e176439a866710be081a333c7350beb11d437d45d9822a0ebc02b80030bb20ecc39385f510be118439045f588ea1be22ecc115075e015c00187610512217c1bf42f788320b7c312411580ae000c08a876105ee0dfe230874e85ef10740a9828988ea1c2207fc41d01fd081e230872e822b045435741e788c21af208ac8c30d1a1a4430885d703d2072c0c88201022a223a0f2c37f05820fd20b5c5db022a08020a9c85f0f5e1fcc15d80e107d9046647b8758821b05b41004057909a000a02ac75105861c02001c8e90bb2000c36e40438bae1a42001c8e300061ce438d872b0d8e010c19083230bea1c22021c17505b2072c0c880430e9e01543ab84170baa179411b860d0e12060c1a6822b007e157c298830480ab107c25b843680870b640ba8191039610742a4855f06a20d34356870901da003c17b875702d617dc30886350a56019c411888f061a106420d805700aa010c0848231046a17342e48439086e172c333844b0ef2088424c837f04da0b0426b810d03ca05a408c828902a505ae07681cb0c42192c0c9820707ee0fec0f281e702d60e0c1bf8607857e1e2a17bc569096e10d417b858680071abc47181ad02ea000c38e870d05b207a40e581910b321a34348852b0bae103c45180ff898210da001c0030d9a0c84191832701fe1be42fac22b0abe052e297843881ff05d416c81e903961fe4346868b0d22184429586150bae06d40db80ff00fe02044798565031e08040c1814b026e01142fa8607082e046a47bc16d03220802479c55f11df152436a400391c61b340ba800303d206440e587f90d1a1a2c34886110c2a175c3fdc183036e064c10180a1005e0304106c085008a17cc2ff402d8d161652001c2d902ea07a40c881cb0ff21a3434586910c2218d429586150bae223c0c1830d061e06dc0c98105005a083403f80028edf0ae41284667883a152422245d991d2238c2ec87370d8a1d7c38c876303320c942ab86690a4a230a2ecc76f0d8e1ae436186670d6a1dac0f485d90aad1dbe0ba876f0ec21ce438d872b03320c9416c85570cd618942078437098211c43ae476f8d9a238c479840f11861a343f2876f11de23dc393476f8e6a06642ab84710ede1fec39948f783320c942ab48ef8d22175c47786150c1e05d40f481910396064c0c181b7036a223c100807f010203f40848169008a17c430185c90832046a47ac66b0ed6155a479c17511de1894478c2d90d9d23be33586db0332155c23883250ede1184399822b0e5e130420e843491d323a436948ed88d61b0a0f8c1f103de1e2a2ecc5d90cd123a647188e88007011400185f491d323a4357478981021e22475c569097e1622474c8e90c1e193a474c68b11861b7a473c8e701051ade35b83b10d691f260f4864f0f921662473c5fd0ef1239616c830e8c9f072c32748e391c6239438e83c10e1923961d983b70e15238e39c871b07621caa470c11f0925237e39a83810e4d237615682b704cd236e09688bc91b3155c235876684bb097428c41a383461a5246bc6d7093e1b4a46ac46b0e89234e116843a91a3043c22748cf825a22e424748cd91721232465c0290566125c31c812e9193038403148c7856e095a462c6c9118707a42cc48c181ba0262252c4a50ea2127c39f48bf804a0fba34fc2e7085614e233ac675117e0cbc19a869e917f1bec19986988ceb1cd435483310e0919be33a866e91030384032485b884e1112252c49d094a1cf2415c72d07021c7a344c6d30cc61aba33ac6750e1a0cb434f467d860a02ec17f467785d214e2330c3950cc119d619283330d3519be39a8717064e1aa2333c6b90d6a0c943614665891a18e426a466382161eb2330c367073218e400e465b85ca09ec1398367045e0bfa327c1750322042c0c0464584f6087a31ec34d0ac518e62468143092d081e076819d040d18de213882a8c570bb4440461b8af2216a00ac61b0029008e32280228bc3196c2f045d38cb6174a001c65b0005174633385d08be7199c2f946058cee1812301c6750c0514ae337852a8c4b19f433146198cfa18e230ac67d0c29179634485e48c17) (ReplayFast.packedGroup 6 0x2b605687ac921713e42d1490987821662483c371120b0aec24640c789f60f8c2d540c5818a031c2cc481d8f96187a304c53f103916a620f860883b312bc2d4410983b204240c040c1867a0302481c16703f9240609581f303911f8e0ed8200878f155c3f18202846b0f1c11a830c876b15b42c642bf876a0afa47fc4e10bcd23f61cb88f785ca0c1a03ec3b30b320d8c0f1807d038520760e9867a838b038c06e81c48bcb179433c47e185660de206bc0d701e91dee1db88c48ccf0cdc333423b897612e400e4239847208ec3bd461d811e0de22f7c5490e9e17bc23187088bdf18743a2822b0bdd18762a4861c8e730b441334725841e095a32dc2d10819187622b874e8bdf15243a7852f0872115c3a245278286071a26ec1c3038e057c45b44a78a4e060220ac57505ca1f3c1c8881906ea196c1bc428381ae03ca111c2830445015e2128056878710540bb86248727036402f435d884e0cd6214800a808301040bc818283df139c22341cf866a0cac38b41b7878616520c9c03700a5043629a85bd0b15019e086823309ba1b640f4819107e6019c480868480cf019c1e283c303a605d442a84a706ba0e141c381b70b9e17bc3bc869103dd046633c860b06c1043608c817504661374086875b03d2072c0c88192821b0d241c9810d0b7621f40e7845d0e21073e2dd884c821b05d41e483c7078207a40e58191021a188430f861d0c221854292888f0306073c0db81ef0b2e0414051877909b21ce21c9c3490b760e4c39283c10e2a16ec3f047cf85ca0e4418144dd8db2064447e4119823206440ba88f68327064c08641ef83de13742cb44cb89961f3a333c2e30605046640e86d90cce07a408c48f9882e189247bc8ff11f211c40f488f69203175c0f4810c91ff064447c88fd83d20434021859891f31d643a9c4750e050466307861f0231199e36c81e90cce165c34885d7023311c408c466789b2136c23887530e96193c333874091ef04640e581938c42187c30e86110c2a14940e7888f036e064c0da410d839604323bfc34707220b94476433f867e1dfa08cc1cb023120763af84710eb51ed62a485628eef06742fb41d78716075c2c044a783aa129c2bf4729827a15fa102c19d01da0812333c425096e1faa30bc211051a08ba119c2330d5d184e23a86b28c0b20641834603808e089c0058601884610da2f8c22b103a10e22f0c4730e1108ce00186de810308cc04045d985c60ce417f44bf867a0c0a106c2e5072e0c0a0cbc5690c2d000e00186d083271f7c2cb8105019a053c3bc84d90c0902b63bb8854801f1ddc0c140038006074c0ba80ad07660ef40f48357032606442ec800f0cfe19e43088613030608340db41938766065c0c9800e86af0b8c17288e28327065c34285d70ba502b60f480ad0cce166208dc22b0609020616d830c808b0d5c2b1400382ea12fc0018729076607a40e581910b321a3434586910c2218542eb888f0306073c0da81b703260804082807f010205a402240a18a9218f2001c0a1000616e42f086010d1a1a2c34886110bae046c2e4c1e9039623da08dc61502ea1c940f481cb0322080c1008183111e06dc0da81cf01d605a40178105008b01142f886030b920bdc08d460183d216642ffc3b30d9d178600180a10bc21a442eb81928bc3065c2dc81e902ea16642cb87df07660ef439281cb03261ed426e86210bc2184430085ff0306010404244bf8dba07a41ad84bf0cce165a25fc0a106b606b426b88fd0cce0b941cb856b0b321fe41d788f906e220cc18182ff051a084440c804d008e1d9404c8027001612fc32f48fd872e15ac1ad86670f6a166403e83af106522c61a688ec907320e41b840a1800602842bd85c08143028436d419383d2072c0c940a181421a3434885d70c2206640f481cb02d5199e0c8866681430284368483981ba0de2142c3fb050a0fda050c0a111852066059803900a5028605086da8f6b05d40e58193036e185430f4641839606da050c3b7075e028419786410e321c1c42f876188c21d32320c32f06420ecc1d784610c82238c37c885f0e4119060d682e50ad60e5c17f830310660dc405980390132084414680270f0e09fa0e8c17503a102860cc881907760ef40504617896e16320e8c1d11161183614385ce8c0b181408d4609896e10ea2ffc17503a220e209cc1d50afe04e40da45f783d2174a001c0030d5d06e602480bc82f706d40dc817b01091276235846108ea1aec35e849d0d6517ce14582d28ba707340768202819315d4405400380061b7a00fc8110e9d000e00f800303d20324368440f881e10da24ec41d0fd5032605686ce81830b8c18240ad87020ecc42a880f0b31007e36f801f0da1019e0ba81d310aa15fc143860d0042029c05681b70306184430b4021871a174c320401f800607a40c882e506b605d40e985d900ce003e2ec817503a621542bf837d071218342ff85990d1a1a2c34785f70c221854326888f030606dc0da8105007e00bc18183210b9e177c2f187b50c5e17cc304801f0042032406080450236127400745ff91fa17660ba81d30ec1019e33f86790c22184c2928183036e166401783bd010a17fc2f985d90089003e1fd8067001e0b123b0c1e10cfe19e430886130ec117661dd83bd02ea074c47e867f0cf218443098525030606dc0da85970082))) (q (q (ReplayFast.packedGroup 6 0x1d042a286c289a7074c0dd4037806e002a094c42d0252134a50ac0890126285400e40dd86e203741bc4a158f92002a44cc8990d5d284e2b5895f041a037606e89d88d331a6c19486988fdb0cdc3f64a038c2e08bc14c837085f70bec0c648a183d21bca26fca030b02222c45044db89be136c26c874689bf1d2426f87509423154418a49ff81c627fa507c393062d28362168a06816b0bc42ba800704f602d242ec8550d82217435f4a0b81760632504c85d0dd9281e01e800a940b1d34230875e94071f4c3744a0182be05640a349d393a61d042a0875e816b02d41bd49ff804e036c32f837a93b7276c39d40b5816a036c04c49f78a7e14f435d493d8af224f44fb8370856700ac159892b8af20bcc49549fd8a5a257a4fdc8970a960cec01b831a93f314441b9464182ea19024fbc211001526364c687430a8a1b12021c0431185129601384a493eb083c12849f38dd21bc423286ee93e3065436d49ef87c60dc44f6c2f113d70bcc00549d9807227624f4c6f30c9e1b124f2c9e513cf14ec2a186c286230c4412849e58ebe14fc36244a581c6036c41983730aea197a021c0430eed126e252849b0e85278e093810293c307cc4efc1f50055126e3aa849b0eb527763a284650eb9276e234874886ef059c0af848e86e70dcc29a837693b302cc04c47358ee21c1438b83230e69275e014802703ed27563a184650eb520160ba880493a714ec29e874293a31d8c38c83b70e6d273e21487a082db010c0b649cd8e121d7422d874e8227044c08149cb8e7e11ac3ac47678ece1d023fac54d0fe9272636084650d75271e4c988ec938b154418d49c383fa070a40dc0d900760192249c52d0a66206a248c4930a661242467c577119d24d62ba82f112692706264858892bf0b94290865f06f11e4e29f830705fe00fc19087930305146e28d815512bd26fe16c83b1064a0c323c4c4f90f1126f64368319049e016c01547898ade16aa03fc07f0f1121ae2b9886a9377217c4dcc3e907ce00aa4dbc6dd136b159c4ca49b380b200f24d8c04d01791cce2388732935f172c4d6c5fb0105259e19c896693570c1433e805287fb0ffc1fe82fe9353159c29c498589fe26124d3c27b12f92696126800a9347059422549a189e213cc01541458a3a14540a281708fff15c43ff48ff8b8e16923f1c2ab04a118361a5839f06050c7627188fe862f0c5c18e417382e6133c0a3413b85ca20cc1b8808f04e60072055c1db0c4219fc34687e304061e0443a813b029a02ac306499f8a960cec4344283881a0a0c202499d869a2232102c56d0a7105b60b682048edf111c3b7844a825304a4015499b88d61c3a4ccc4cb0b19265e0e380db013526562d78830909f061c427818c874f16f41d3499385c614dc23584750e1e1f9c37b49918b2e1f7c41a498f8136007406d8121038126362a085430d75262e0238948931311ac230873a930f11ac3a14913838e070406d8912930b091c224498387320e5400e498185b20ec441b497f8842108c005497d8aea12324bdc3e307ca00aa084c5cd0b9e05dc08449798a5e1f9a4bbc54300cd0bbe177805e92eb116436a4973816a14424b8c03700bd22ee07188ba873f0e7c1d1801c92df0eac475496d8562085c13e49418a0216aa288c0d9128110262048511080d25ae07180db0f8925a604781c692cf091418a4965804e00a40fe49638ed61b0a23fc41708fd258627a85a08be70aa42f9495f828205c21a0c3410629257649b895b901e230a4acc5250c1616642ca836102a20a8c41a4957851e09fa2f2c5e50af9255606f81f692a70dec1b880b50131250601d8098889b169422685a09223049c0e0428b85520a2c16a48d382ce140a226c0df0f3905960b2802a80cf1644033400382fa000a224c44d089119ee29d867a80cf05f403340038b22000a15fc323057d160e2a185828213064408444c38986234a1e1c5450785232e15d88ca8cc30da433046378aa218da3fbc54f0fed222e2a0888a818f15d406349018aee2402022c5490089234621488d08c9f1514327489d8ae62272111c4f91221082610482228bdf151c2f7482382ba208a494c2b1128110ce2198928872700ec1c94951903e00aa4a7c2e50f1925362a181d30afd252e2a6853892930d3c1814947820204424a2c54d09de111a4a1c3510f69250610b8252927f02ac101493d812e20ca46ac599019f033c18742a7854e23523eac6310a4a1f5249dc2f3012e15e41ba49398aee123249bc1cd0afd24d613d83709267086c12942578436095a498c097038d24be0e9818288f30d8423c8594925b076c0c1462f8c5e0b12431c0ed10c524ae04b8378842b08541174929842a2462474c2e711d11136297844c80f7013c181407980f601e40238064924f099c3928268924b0734364490b8a9a15bc48542a5876e165418682a50479248e0d2801085c30b8c170492185e60f84049837485c30cec17f42df85be0b821d3c91f0ada0e9c263858886cb0d941b080cb014e239a48fc56d0b15247616883470809246e42f87af01c2017a0a6c5970fbe03140a687788fc3005432c84ac885f10bc253452185ca1f8441944a78a42129a48cc29b045d245e1e08594922b0d3c029428d851a09f22c3c5bd0b0d244e05a809a922310942a6844e921f01440c6458383b6160a486c3530abd) (ReplayFast.packedGroup 6 0x21ba554c2b7057611120adc15b02ae111a542ca210eb91e7609284b5091d03e62bc809701f224ea30dc121038d03e6542861a81cb05943f7879d088d018603080f901c92a9e2bc837106ea02540b2821700151df6125877c944311a43a249a393462882225c579088e043c0808a2d00550596225816508892a9615a82b1088929d61bd809712fe14e239dc2b104bd0e761ce86fd08c61cea407c599101e15fa509ca190da9140e012802714250ee6013879103ea0ee4281493f927e071a504c4630e5d1cf64ab86d4848b0bac18a831914ea091439e4957914e1b5a3f8c26704ca0a4c16a47038e061d2423986fe8e7b0e4c398c37b12ae0dd202ac731141201541fd42c38e5a1cfc39e86a10dfa03b416187f0954711a436c47f187f61fc44534a7585d60c5418c821707260dea007c00f0b0128ae2bc8a748ca7119c37f44bd8e76117439f439b873628ac005439b87360ed425e86529527005c3d44969897225a253ec901018e0ee40154a7587ca28360fa85a49203283404b8900877302541dc802507ca2a2c509c27b148128362bc84fd025629f4215827b092d27062cc81e311b517be2f7855e8cb70d4c32d48fb8a3a227e44f85168fef23ec2be47b18b6613dc2d145dd852e0b520eac54103a9138e27185dc8ca715d4329409d800a0272227c39714250fa62158a0c86ef13e453a84250ade242c3fb854f0b420fa4015815f092e0ddc14887ef12da113a1d2c5bd13820e942c542a5864a0a92329c65300390c8e19187b0931f15e40e1495b85d6256a04ec98f013929c62b988909427284c40e4a6f8852252a4dec551137908fe4f6823e948315e452049f985fa27e2506c53714191dee0d6877a94bb0e6453848e1802e238231cc5750c7128ae2bb8a6e92d315e44b449618ae2258213ac57104e927ee17489fa89a705d42694a1b866e286a05ac0b51269262e174898a867f154419f4981864626024a0c54d1281233e21688ce9263108c549481d872e2972261c57912610ee62bb8a2a839f15540e74311856e0c42146c41d09850846108828c81d30ee407483f68bef1f4c40e85f681930bac064470388c61174381435586aa06942b24aa193ae16aa28fc51f0a3a12d42834a9f88d21c3a179c00705e62a441bd4a9d821606440564a9b8a8e28d42d089d711a52a66172839106920bfa54bc06300792a562a5833b05d60c6418a892912e70dc44b9837a9527133421d4a91856a09fa504c73101da1a9242ec397056507ee0fd858c8a07009c0128502908b1bac22f86e0807700ec422837b051e0dd242ac85d1412215231cc2790c712a3e28185aa92cf153c4b34a8d89a210ea545c57103ea290c0054a4d898a29342684a85851e0dea53bc83311ee036c4ec42b394ee20ca0ebc97b09ee07cc2b881d7150a0aca533c27914cd2a262d7857110611ffe45c897c8cc7153c3ff41998332198a543c4c70b1d2a161b581c29507001c13f4a81804e00a427a81f70b4d29fe24f893693d3072c0ca81750f251d0e4f4874294fb07cc46d800a94f71ba449b8a048dd311ac3744a7986ea27641834a7793b223da483c42b04f6241a523c017148d29d62b883df10c91916178864494b329643834a7380b2002a538c04d129129be092893094db025c0054a6b869e0bfa4a4c2e5129129a60ca86bc8ca7023c329896894cf18e409d49b385ca025c4d94a658e5e0c943884a638e6e0ccc3554a618d2e1f4c355407b869e01ea52fc8b9025124fe0af81c291c322e427688e08c3b072c0ca820083af236c1728575127e002c25a88b904f6260c30e41d583aa075a4d9c0471365297617282fe83ab12ac0ea857e825310b44be802b09da04a252dc42b04f618e252cc7d30dc104ee2ba813a934f15d44b48273092925a64b4801c927f236c005842b134d04ee4c1813a853f12cc13982cd04520e5414f41f18aea24fa0ebc1d703e124fe0e181c1011e24fa322c42b0c8924fe092801c83bb19cc2eb866b0f96077449f8580948b0b941a38a4494af16f42c7491d8722247241ec6bd0e76076c41e4a55809623da444c7cb11122532529c9ef13061812523c2e500a2291a528c1d302ea06d2527c487038d293604789ef930620ca13ac27513dd25861f18960949702540154a498eea25fa523c983060d08fe11f800a92fb09e4275897c948b0e4417f404f85fe0c1c02783589487025c0e1427584ea002a520c2f1147f00ac04a837a947b07a436f4a238026288a1a0c54b068128ee08e81c086d30dac1b481c2947304840e445058576141251bc16f028d212636b88490db1241e1788839120e05840154a358a8e1692519c5470b662272159c3e5012e24041594a3189b61652517c121022528b604a81c8945704b40e449e3885200ac08789e3005528a637f83290e2122fe01488be93f30b9406e895f0cbe009c4ec495b93f20c623bbc95b0fa507362c081cd10ea1ac2376c1cd03b61ac234cc6ed0eaa1cc43bb86a4839f1a640e7832d0ded289e37780670d811f0617587c0920f15d44834a25809a1832483c279120d24162ba8279120902160dd81b501960212511c1a900e520de36588370da9288601588d10015058624681610929066e0cd8694943f04a400548558dde215436047898a9a1e2250ec5ab142e0dc250dc3cb10d1286636984510db1285e15a865e8a8b)) (q (ReplayFast.packedGroup 6 0x15340fb84d709fe1404277802b007a0fa44e982e50ae2171c2d280db06f609ac4ea84df0d021b5c32a879f0e7e181e23786fc83ef013c02282e50ae20d642a685ab122207dc21380e48b63274c464874311e907de2a685ab03ee24440b1825108910d662a6802713650b062b8854d0b4200f42e3419f809e01142a682e50ae20dc430b8a770b5613bc410414985ca0dc401480250cbe0aca074c57114ed024e2a68501112101ce2d885d0809f1fd444d8a89007a0f3c39a83e507c60ebc02289d300560524027837d130604d407488c9033e155a027c57111360f941f184ef005600f41e7854d11a2011402782510892055c049822f12320a4c28c404f80260b9400384271566216c06e8379041e0c0404c881b009e06a41ac80b100e503a633586710f96193452c84df0e6e1c641fb83f501d203ac16086068e87183c3e584df0e852326382846d0e811ba649b86e8913720843fac54d083a205411387f4808b15c4022842509f224044bd8a6713be1e223bec4270efa00aa3cbc1f306d108561cb85c6808b15341728571008a221410a84cf8ae22abc50186170496290210ac0450a9a0f8c1f28115089627d40b28427083a0854495800a808b15342b88045155e133c27785ab03ea00ac12587968f8b15c41b8893b04e91e5e01582e50d1210a429c46898016025c1bd82b102221122125c54d084e092a267c045099e15c455782e507221eec1b8893b012a00ac13ac54d04e916761728884899f15c40228aaf0a9a0b9426783970f8a0dc449d8095005609d6552842904e9133e022806a87d31c143ac817388ce1d02035c03d0a9a29c427f8571155e171c515802a808b153401e857107c60f941e7844b008a13bc44d802b0b3a01ac049c2e511ee0bfc1ac80470b0501ae4c1836b0f2d0116022806b1039011601e804480d700f41e78359008a0e5c2a683e307ca112c1728571060e011c2a68582808b15341f183e5079e15c42e3889b0a0200aa01ec06b07d200f41ef885e807b01ac172878d12c201ac2a38571007a244401e83e900d60b941a688110a8e157c2d6899d093625842da80a10ae205cc11289f90e620c0c4c18045012600ac4a084cf140101161a682e5139e294a01ec3e900d60b941a688110a8e157c2d6899d093625842da80a10ae20f8c0b98225007a273c005403d869a0b940508811093605cc4fc830306d60d34181837d102202840c7803d119201144c686dd10aa19fc30886890d9105ce0c7834d05ca0bfc182837d072a00fc16a8269124626340b986dc92c3151c1f4834d00d6157c2da899d05ca15c44e7896112e62abc545811113092a2e17280f914a7294c112800a94a70b9417f839500160b54121825e92e725842b882e500d6273c2a383e9069a157c1f183e50b3a00ac558809706d2257c17f451192e609fc39880190a2125864a7806a87d301ac2a382e50ae222141f447f587c60f9455a4215872a08540b243e980d6151c4b088210b6613bc44687f50ae216842d183e503ee058c1f480e492c301ac2a38571104216cc4b084ef1456226e44d802a936715c42d580db0e620dec4cfc21710b524b61288444922313fc55045618a8e16cc2b045838016109c29c43e98892109c18843b989de1e6a031c2e5000e025c545806312760be401e406183ea0254030424185ca0bfc1828661008e10ac00540c785ca294a035c06b018e16cc2a382e50ae20fa41ef833b133e0ee42c1892d048a259c12089b30056002c0f989108b07151c1728571120206ac405802a87d301ac06385b30b6a0b942b883e9125a0d3411587e70b060f8c4bf809706f60a2c39d480b85ca15c44054a7595461b4a405c3e309f609e4533837b085629b23d5c0f5016e02e4181406b8a8e15c44058a9b06a2158c53a87ab152a01ac060822b14692a6e40580c70b66151c2b88a7506762a541228a1314fb107c3f34a75925a0fa41a6880b018e16cc2da854705ca15c4458822b0b061f9c1ca8305004e275c20f897f13b20bcc2d5492d818e16cc381480b818e16cc2da83df07c6202a2cfc2e50b3d202e381858314691e0e02383048b3f0374181458385ca0d34458822b0fce0e5412b82d504bd0fa606385b3142505ce2c188990cfe184449686ae818f151c0b980c714fa240451585710b3e0fa42d0459f89f627821f4c3e3005509561a4855e818f151c063815f8abe15841a881a6818f21340b9854702be15c42d285a3018e0f9427e802a82bf151c3d989d705ca15c40b9854704aa202c0b9854705ca15c42af815f0b4202d427e8a0303ee255453b853901b60be41f4415f85ca15c42a381ab07ca167c0fb815f0f0619140dec617037a1242322c64514aa002a51ac6d50f63115c3694583926e160c35841bd8c2e10cc24b41738a8e0b942b887b100520f8c4b08a350b420ad41b8837b13062a6c53a81bd0ba205ca54dc7b107c6151c4b0857115351ec63d8854705ca15c401583e5146a036c1bd8731043a14e23d8cab90a8e15c455b899d09ee1ec40ac88fa95730b942b8839115320f3c32f8370956f151c3d987028feb15c41f187f4801f150c0074ab584a20592559caa5042e0592468c0090056094428088d0808b0694022444b885200ac4f0850108952ac6280800b0486216a557c1f31281092e27f824b08892ab6417802a90a7214c2ca4aab8932) (ReplayFast.packedGroup 6 0x2622087c7430cd501de0d4807681670d7410f8945021e002a036c3e3008a00f417285710896124447b80b306f209fc10e806d1296052e36d862b00e7114c369406d8ae224fa035c57100da0f3c02287bb068e01ac01c87ce80d701ac2b882e500da0f3c1c8803d008a1dfc03987bb126a1e14522814b094a1e243b4414b805615c401284fd047e002c216814a80db01ac0368045007a253c1158768833f13e44bd85c70015048e1a7878280db01b4091806b03ee011401e8a7d0ed1048e036806b05ca15c43c2893506e20dd4139819f148e295400e823f149629dc0058789024508fe01289010131067e2b8806d047e0112036c06d033e0f8c036839505aa0f7c035804512f613f4330842504ae130a120c9f112c5067e0358045069e25ec27e8661085a09020a5c019002e199426a827b143d01b61ef814b0ae201b417288f701ba090c145804505ca0bfc1a784c2833722643b586af0d9224bc36e414b929e01aa036c06b120225ea035c04505ca15c40358391079e0d1c3dd83710296197c01382c70562101c13380b101e601b43e7414b80d62914022406b829600f4035804509fe08ac304406b808a13fc115803d0ed201140cf885f007a1bf427f806b06fa08ac24d406b808a13fc115803d0ed215c4172819f06e213fc32f804512ce00f437e822b00d609d44c5866f03351bf602284ff045600f43b484ff0ae20b940cf839706e2197c035854d122113fe01e84ff102a024c0cf8571008a13fc11f806b0872108c172842100160e5c01e86fd06f61674398828b04be009c4b3834f05f22a5a37ec81513ca0df401c830506421dac2ab866b0f9621543b044ff807a182401e84ff0ed1167615882170e6113fe022819f10be00f42ce839709fd16760cf84cf808a15c411fc2e514d6092a0a5c03d109d03660f98a3a80d700f4427806a81271d6422e874a80d7067c03580d90ae20114115809313060b942678305029608fc04b804706f60a2c158801104c1133e0cf806b01b215c4022822b0126260c031823f0295018e0228339069e0014031423f80520114115897f145e08fa0a5c045033e01ac2b8822b012600f41cb80d9029629c446988fe81270b941ba893b011e112a035c4cf033e01ac049411d930604740f98571038101ae1cb806a899f067c01e857105ca011449d8375011e112c267893c833f00f436d80450b3a08ac0cf8a490871067e37e803d033e0e5c4f2837d07be1cd433781a30cd61f2c42a86dc8e6b01142ce82e504560d3c393c305008e1a0237ec19f07ca0f8c3cb802a833f01142ce822b033e295434046e98a761b72340c97f0fcd19de210800a8cab25d436c419f8b3a011411588f705ca23b41a7857110320de40cf867712ea195233bc59d12f6011411588f705ca23b41a7881903e61f6a0cfc54d033d195636089e90ddd18ae35e89e90dd5167601e859d0c131d0423487588b8f15341ae882c89ff0df424dc9d3093613fc3b3449b89361dac2ab866b0f9615f44c345b193f20632121c217118d087e121821e8337126c4ea89c9033618244f9459d807a13fc36945018a9a26a227fc465139513ee33587cb0dd1133e5378768898700441314491803208a42254301808e0d3c180444b85ca0bfc48a88f682771e7409d444388b21d32091c123085a044a1f4c7750015022649a837106ea09cc04488b914290c7e20f872685e714bc4f085aa8583107c21c42b389f609e43d2880a84970b941ba881911ed045e24c8490810b045c0424045807a01141258461008a11d437f42a98922050428c424b8e0a118c3a54215812e03e4179837b055214640a084c28267293421e4127907a1d1a081c4d1087903a645a867e8193116423786fe816b00ac09389e10381024e01e8768808b15340228093019201140498133084a0b941ef8789020602d427c854d0ae2280c0748399130622e43e481498cee002a074c0e90f1104ce022809307be04cc1c881f682671e24212854d05ca15c43c2837501b60392081c4f9084a0f7c2b88aaf14ce1e4401540d98ae215342ce40938ae215342ce804507be0364049857102060df4544854d007a0b940998883084e0d7428883190eea0c842d8413387be15342b889108207024c06c804509de198c1ef82e50ae20dc430b8a7681b3024c02284ef07be15341728571155e1e44015824f063e0c5419e862b00be00143444093808a0f7c2a682e50ae2024c27f850101b20e54015810301b6037c17987310f8200244d2410381b20e5c01e804507d20f7c2b8854d11fd03660498501042a01141ef854d05ca15c41b883750c2e0acc49080d906ba1f04126800b08862a4400d81330205024e10a804507d20f7c172857106b2024c1258a0310ba0b02049c2e507be0d641f4803d0ae200ac04983970291085602283e907be153401e82e50ae22abc26785c709fe03e41ae844b072e085427f854d0efa1e9c4d1444b8a9a15c41ba8aa7012a112a2e3c3df0ae22abc2a6803d05ca1e44538802b072e1f121f4c3df0a9a0b942b887ed0f76286c06c824f049a1e9c28889e10cc508562e38a2a808b253c02241f78ae213e42a685a1007a0852022c54d05ca15c44428044833f1074552804f8cbe10e2022c04f008a15341728571033e0e441b8861714ee16942db88208347068c2ab419f833e0e5c022837d009e)))) (q (q (ReplayFast.packedGroup 6 0x26436d806d0a9e0ce402e831880db279403685ab01aa255403b866f0dba068c33587cb039901de1a7804700ed01b64f2852f0fd61dac036866b0f9607345024099884a04444a2408980760114035806500f613a44c18399117200ac1648279055101ce03584e90ae20acc039407b85ca00ec3c280650ae2018c03584e9011200aa039c2f302750196035803b00ca0e644c188b9023e28da036c2670aad0196039804500ca018c01d806d04562622036c025005215343c4842501c9019601d8901004a0b942b88a7900c725ec01d806b0ae2019401d8063007a0114035829f09d20b9403d806d016601440c5406d87ca0b94031804500f603dc01d806b053e13a42b8859b035601b4112800b00960c0c04c88b9003a05bc12e406d85ca15c40d5890107be01141838a550c8a0374558824280c700ec035857112f6018c032c98306ce2382031c06b008a00ec14f84e900c602cc52e806b007613a4022829f007a018c0598a8900ca01b4112822b07ca0f7c33780f70132067c0058129093227940fb821e816722e400e816f0a2d018e0318073807a1b6a031c3e5008a01ac01d806d044a02f407b8a8900ca01cc11583df007a15c40598099033e002c216806281670114035803b053e02ca05ec98b14ba297c0054073853e144c0b78129003a002c52e80f7013101b6035803b0ae201b44c1836711c225ea036c97b00da01ac032803d008a00ec27482e500e6058c0ac851d0a2e12bc17f825b0446052a039c90b03b2052a036c97b00d60f94022803b053e15c40368073016722e400e811f028d018e33789e500c619ac3e5860f033600fc05e836f02c2126453d4099811a06e2039c03b00ca00f403584e905ca15c40ec830701ba012413d800b0b8e052a036c2e50a2605bc0948907003a002c024830680cb01ac0eb803a80c30044134403b807a213c022803b045601ac01e809900c2011401d822b00ca0df407c803b00ca0e642b8806113f20114112806d007a0b9403985ab13fe0b944eb851101e901ce01d8045045600f4059406580ca00f4022806d05ca00ec2b883710cbe259c3378061045601ac54489e513ae28742a6807280cb011401d857100c227e44a44061807601b403582e50ae2018450b84f709ea28fa030c045007608a4112822b007a01ac54489e500da01841cc898305fa091403280f5021e19bc08181f300e6011417285710a9a254401584290d11040e01e8045045615c42d580b38a9a035a032c06b008a0b942b880b303e600ac4b3881b00ca149c10a40b38ae2290c331806480c301b4022803b045600f4172857106e224ec32f827501ad00ee03580b30732040c01d80b306fa018407c40638aae29a403184530d7503e60358a89007a2794036810f0cde049a01dc0b30732011403582e5007613443008439024619da01dc03d00d600ec04cc4ef01ad00ee030803b00da00f4172809906b2035a05ac59d06f50266022834f00d60b942b8802b0132048c4a9406388a62184350406180da018403585710265018601d806d00d6047412f8399021e018c05a84f500c200aa05ac03d008a01ac036811d0076091405a406380d60114172857100c603e205ac02b0592004405a826284bf01142b8806b00da00ec1728375012a0dc408e802b05920ac4261411d80da011403582e50ae20d3c08e809503ea09141bd87e90b4a1674287825e81f303e404b809906f504760358045007a00ec08e42458ae202540fa87e90b5504761a7802b0592097c05ac24701ad0266164873a807700f40358a8913ca01b402282e50ae200a401280b306fa0e6405a8099000e00ec39889d901ea043c3378103024d043e02285710a9e0ce412240f581ea0d3c03b4099816a02cc1ca8025005201b4172857112a609fc10e8439007a01ac27b802901660e54012806d0ae20b9405a895304fe0e6404c859d01ae153442d40b5823a02ce267806d80da1dd4059806b15120f8c1f2802b0f2e02d41be804504560f7c01e810e84cf1d9c2298a64821f043c36186f10e822a743af410f93a61dac087846b0ecd043e0878556816701ac1f183e500da00ac02280b5045215c44af808d003a05bc059803d151208ac4e9811509ee0f7c4c5859f0cde097424c86db03ef068c27d8986816b01b405a806b03ee0e6408141f780d623dc024810281af262436d40b580d60f8c1f2806d005602d43cb837d07be0ebc5448045007a0b9409181f6816b0f8c03683e5005602cc01e83df05ca011403683010cde01ac54480d6816715c404b879880db0114059822500da0f941f18571001602d42d841f78cde07da059c06d148e01ac02280b312fe08fe26887ea83ef274c36d81a30cd61f2c53084df03421cda093c6db034619ac3e584df0db902ce01e80b281af274c36986db034619ac3e586d70dba29fc36440b38db602c623586d280db25ec022806d044a08ac01e806b15120f7c2b8800b01620df41cc898306d60bf405989e501ae07dc33787430cd6068c36d40b383e628e2058c06d008a0894005806b09ee08ac01e8a8913ca0f7c058866f0b8e01ce36d86dd034619ac3e58073024d02c6036857112be0114112800b007a0f7c05989f9118202c40fbc34f110201da059c3e507c615c405a406d92f6011434082e5008a01ac0368367016600f40fb821f8e82115c3a541f78166) (q (ReplayFast.packedGroup 6 0x8141ae8a12813700e42dc85ad0b7606242b68585072e244c3c783ab075204840088187031a2024005855d0ab60bd404d843d040a009c10d842705aa09841ce40398ada162c01c839703ad00e62b685890b16001450588eb09ba00e40c641d78ada16242c5891302861e3a04dc09b01d106e62b68997112906ae46e87f0833f128c0ef857e820f041c16f862483170654055417392de162a0b8c5b9106105be1a9873882c725e431e4075809a03c403a416187420c0a0adc3470f71055e16d84190c490526210842304561dcc005401b91f6006c0a2405980b60164556800a8267043c0ad84f3113d03ce2a8831301c2059205cc927004e2374202840b017203ca093c3b707621b7c088c03b0d9d040600e828f05fd03e61a487ce81cb052c36880f902020ebc36f814b0a9216cc44684ef0772169c29984930ae6275c0728025028a096c47d801b85a6006c0b84103884a21da080c0f9030e248c021811f0202040c08887450e360b8c07681270c921f2c3e9888b0dea05bc3ab412787ee0fe419882bd10961c22088c101030e0694021814b023e00ec2d98111024e1c2c38f837711161c8a093c549023e052c0218187034a040408884ef0b6622ac24c8517024e1a1c212890b1552056c071802a824f15ec42681630e25044644683210b661a0c326884d0221040e07c8187034a1ab434d85b31099040607c8187034a010c08086ad007616cc44684ef0d3a0c8416c81030cfe1a0c31a864d061a0fd411882bd089205140ab851c8207061c0d280f90d5a00ec34e84ef111a16cc08f86a10086152444588ab0d4a126434380570f1a145412d821906210406193830b01f2010c0a5854901da0fdc32487cb0fa61b7c36485b309de15cc5198103107d03e60c380430296047c07c81010266049c36941338b2206940c783af06ae0ecc1db885f0e161a6c2fb81ab0dc5049e0808187034a010c2a481270d2a1b34076832707ee192432387cb0a4a222c2cc88c50dae078c212857711b61a7c0a441278202061c2c880f9069a21f449181a5031e052c171884b10be09243d7891b0592143c22480e113f61fbc1f6836902c104060a586d081f3052c08f80f903161cb207cc549023e010c0c3819f037206940a5817301f220bc0808577024d040621480090b2215243d082e30ede04040eb802704a204cc22241d783fa22b20b9c2e9024e05be21285770f41049e34a80f50d96235c07683310fed03e600582e70a92047c0a58043030e15ec2c881a5033e06e41ae8829134a05cc471800b02de1e842bb867d05fe0eb414e829501f2135c2ca868b0f96049c2be41b985ca06ae2bc87a1084e273c1f4419f830e06940c7814b033e0b94368816182c206ac36441618086047c0b084de83571a142eb86950b2204a42e9419f830e06940c7804302961b440cf869d0d2e0ecc3bb419f83560cc40cf83b30bee1b920d5c5f70dc1067e43188c48337150436941738dbe1b4419086cf0d9a238c16c819b0c6a0c34118819f0d1e19340b9419f8b2a135c1ae84448337192c0b9c3f701da1a520b1c70f11161c6206ac99f066a2a94496404386fa052c08f81630086223436e80d50da1040e3cd814503ea0ab404440d5807615541c0889308da1c7a021c37d02c61b74021810307021b3c1be804302060e040cf80d50f6a06940a58163023e0b9418182ff009608940b0800b139e15e436981290dbe1b341db814702e503562a486cf05ca0c0c17f80d50096002c0b7c42702dd035617287b5034a058c0a5811f0a920024214882f0f421b4c29a82ff123208bc00d829302e2146426b84e70af2209406a868b0d221f2c2eb819b028e20ea0cfc37d0086040c1c087b5034a152408f8637112e0b8c170804b00a2002c48d8429139e185c40b8aad033e1c7c23686f8833f15e41f0895a83371a642bc8722831711b437d404382960df40b186dd0da21b7c1c0877506760d4436686950d9e0d741db82e500861b242bc87a082e715042cc880f0d22127c2eb869882df083c41441638b72163c48784c682c310942ba87a0829715242df8254828f249436e4133838e070406d8902824709443f18029024504a651e86c8824f235c36e412389e2051208fc41d15260a3408ec90f0039044634d86330e19043e0ad8826820715242af85bf0da103e6223851902b6044207bc579106503d62ff86d080bf0b8c18d831501c2017a074c93f1385035643386c880bf25c402f8303000e0ea411740bd916202ce29b843881332a9413f409381c202261f5803b07dd01ee15782bb081501de2b589f880e7107443f406d90221aca022c045012601cc03b8073008a01b422140738ed20116022807300ef01b43ad4073808a01cc3af841d08de1f9c3834073808a01b62b5803b05ca228c1cb85c507fe0ff4227895f011e2662022c04500e600ec22785d107fe1712022c6d900da01cc1c885790b160f441e6839105ca0ff408a892b008a08944f1800a80db01b4039c9d50ebd01b601d85c50af2211a035c4a10946177a032c21704a1018e04a873080bb10742224045808a05cc382404588ca181a01ec19501d221d201dc04500d600ec1e785b7123900ee03d898300d600ec274839911721f242b88a5b07d201ec4c1806b007613a41cc88b90f9215c452d837d00ca018c01e804515120b9403980890016) (ReplayFast.packedGroup 6 0x3e6023830481731ed408f81a680f7123c24a82b504f901c645d802a80df02e41a985bf0aca0b44486853100e20c14037826880e316fc486852d0a6214bc426814b01720d4c2b282d10312089411482b902de01bc03880f90c1a102c03d82c7805200941f8407b828a01ec13e851f0a0e14340a0849485731c9401482b9028902e616885bf06a600440a5884d0171007e3ae85e10eba2a1422e801e855f1b6415882af10222a7a161c6d905620abc40882bb88d21b4a15bc5c304cd0ace23986d885630a6436c42af8daa117436c42ad834e1f1a154c57305c601ca0efc1df0e52129a0dbc28b0bce0c740db429f8af2216213fc42304fd0a6e14d818c853b089c21d429b8f1e0eac26582fd087624c413f429988e61b2a0d0c3810341095612a8a0d00550a5e238849d09821b0214ac4730d810a4e35e845d0d8108862df83490ac90826369820908da115c36580a10da9082636980c7030315040d3845701ca1b52063c8d706a21b4c36b8541082606c412c899d0dbe031c2df86d10526063c0d286af03b61e04085867f0cf219443088525086206040bf80c3044214a401f80c1060a0c24366805305ca0df442086cf02320c7431382088527250c14940c7818e0a4e22b86d483631b4c09fc46d0d95030e0f688b2803300641678299050502a61d883810a7619ac33486710f9618c43268581027e186419282d9061e02a40ec862506c6030c01985cb036226b2148c5b70ae6227412a85a0849f0f841ee802a849b069c2b04059849a093c2a88058851f0f2446a428b878a07b42cc4247869a08ac1328269048e08ac2ee843c84ff1084005418986920622034c3450a9600443fd884b049201a420082e3068109d60f688a484b707ac2cb40c5877a03141fb424b8a6601342658603086909161a5830311d2011a121c04b0a7108ee2a184e2812f150c04b403d8a7600f20cfc543033d049e1728126843f0bb410f420d85c6259a025c2e70419002e025800a8117022c00540918122002a023c04700150836174800a83f701341d1881283e31cdc07686aa83af29f42578702837f1164375408d811a002a0dcc575149d02be11d808f0aea12ec0dc8243090e02bc1bd824513d502be11d808f0aea24fc45d80af005506e620f8969134d02be20f803b120a12e44b281f0815302a405781d882e70e0443a4127809a0e6418140dd8ada05ca06ac351000a0e5c106804d04b5031e1a8887c812f1ff40c0407781c6070a031c0f915320e442df881913fa157a02ac0eb07f5014e36881270d9901262bc8062802f093442d40058ad6010c01d82e5072e00142e885bb002e207417088fd06420d441a6855901ba09ac2c6849900a6132c26680510092031c1d788bf0a0a03544e684db14621a2c34785e90c9a015423f81b880a70e5c17280050ad6005c47e80dd0b1a0a4440e8351008601dc40c805303f501de00b881d03ae1742029c5211505005e00285d100ee08341a68559072e15ac172858d086614e2002c00500861b62002c56b0ba216ec002839705ca010c01d828b06760d442ac809711fa092c40c88bf0a420fbc4b5827500a607ec00b81bf0f2a04c213ac3970ad609d20fdc1fb00a5025e2b585d1051615641a6835106760c8413f85bb072e0b94021803b12be023c04b80951332185c1b883af117e022428282b7052628c4347864d051d0a4e4e7885b00150a3e0dc829305850a2e2b5839705ca010c17f895f011e2664145828e85271144329428f897a11444ed428b8ad60e5c17282ff12be025404b8549139e24f40058427041e059213fc56b072e0b9401d827f05fe257c0478999144109fe01d856b0ba216ec1cb82e506760d342ac870908b61d3c4e7858304eb0b9401d8097127614841f7896b0385099e1a6887c84c7247c3c784cd0b11067630f85c8832306740c8869283930f9c27a8864810f021c0e442618766229a0b8c54d0f99026e071809b0111017e18a831b00be03844b8830482bf23c4366404382e215ac2b385b90a5a157c19d834911c60d441a683210ada057c36786cd0da21b7c16c81290d2a1b2c36480ed0ef60c8c34786d50c9a010c1fb415f8b7205c4296815e84bf009c012850684bb0e8452b425b8ad21e1a0d5c6b50d6e0edc01d86c680d306ac3f88315062e009c177400d801a01a212ac3d907b600aa0fcc4eb09da00aa08cc1190af9036e274848109da13ac015848501b6071c0fc4253891e125c148827c83fb071c0e080db03f90946024800a848b0bc43de42438aee221a111c6a7065a1c5210fc427049a03ce50883d3138a03cc50841cf839e1c5c354832b0e09086e02883a306050596554816484331094148896d090611120f7c42503dd085e549801c842b19a4292866b0c3211e2102c4ef0fe507de2db83d50b4d001e29a82531002001c4d541f588f60d820f9c59502a216620ecc32507ed058e2998436817b058c11589790f66248c1348403017906262c885b50bdd048619687dc8137275c2d182bb0b4900e63ba8038800b00e4003800505ca0e5c49d892b14aa0e6c08a403981360ed401c811d921e132a01cc12101360ed40ec8039023a062414d829700c100e601c85b91041076601c81d78aba061a0dcc6a30e921cbc40186fe82870bfc181829b0ec9048604d83b5007216e400b8143099a061c0dc855b05ca))) (q (q (ReplayFast.packedGroup 6 0x5bc01a80270012025401282e50af21704037824f01ee27bc05a837d0092154412f81c7116e050428b876880930094127898d0f8221a402d83210db6068c33587cb00921b72038c02705ca15e4281827b1072260c09281c480df05bc01a898d012a15e412086db0386038c07b837d0dba01ae024867f0fca2362024c8d70af9009e04a85790076009c02489ef024a022a024c0e300d5009e1728579004e22ec0244035806a01ae04a898e80c70024012857902620712028c2e50af221e44af403581c60b9402880350af2025406f82e513fe089c0578601140d014604a80e301ee0b9417e8035804e10e416084210091007625184a10b95002e00586dd00861b6409e88ee8017152c36688ef0a8e1b7c29685310a5e05f436c80630da2014c03786d304121504208806b00161b3c0af8381003a09ac10883610c7618642f686350a561a2c34189810ff221042c086cb035e135c1a686c90f3a19f4080401d80c61b4400586cf0702152c0af806b11de01bc36984110a8205f436c82090a8e1b7c02986cd0a5a14bc02886c900e20494095802b017e01f4466801d09ae0a0442088530d1a1a2c29587cb0c3222ac1b184ab006a02944d7407d80de014436480630da2002c36783810da6150403e858103b6243c357407d80c61b4400586cf0702152c0af85470dbe14b433c85250c1601f2038c52d0a5e125424b88b901b6021c0fc405180c61b4400586cf070201bc36985410a8e1b7c2a580530eed002e035806f0da615040be86d90412151c36f80630da215ec2a586cd0a5a14c4297807100a2135c420868b0f96002c044849506fa260c2c08125028d002e03786d300a223bc22a86cb069a05f436c820903f214b4298848b011a0bfc252800b145a1b22005c06f011a024c0be86d904120144245827b0a961b3426b80630da2151c36f88410d1613b42a4852f002a1abc089800a811b05f436c806f04120144245854b0d9a1b4c26b80630da2151c36f88410d161f2c2a0857b0a5a0df41b68581038e051a028c07100de1b4c2a0817d0db208242a380630a5a14bc247848d04e609ec028801d0f920494364808d031a08ca046c6c9001608ca028c17d0db201bc104852f00e214b4246827b091e01ac36985410a8e018c2a58399011a1b2404980510465024e29888f706060d3430b408d8a5a14bc09d812d01260944046407180d601bc0be86d90412018c2a5852d0a62126445c8399011201c4364808f037101c603786d30a82151c36f80630a96014c4ae406b82fa1b6403782090a5a14c429784eb00d625f43ff863904f212cc1cc837906e21d94047814311ee232c1a68009123101ae0be86d900de082427582a111de1b4c20885410a8e1b7c03186d10a96014c366852d0a5e1b3c0af838100d62334246809f093215f42f286790a4a182c3fc81f306c606cc01a80cb11cd01ae03186d10d9e0e042a5815f02fa1b64037820909d60a8436985410a8e1b7c02986cd0a5a14bc135827704e20d8408c86190bda12a434586830ff2078c0ea86c90f3a236c035406f92f21b2c23188ee80c705f436c85470dbe152c36688ef0a9214b429883490b7e0604357854300de043c4bc84d103ae008436583a30dae1a54031823706560c0c20b86cf02be02dc1e08409081a175416382cb00e22262087c06f030205f436c85bf0692151c2a5852d0a62082445c84b5074619f4181804d016e1024206865b0596142c48c841507e206f400482c7117604ba037c17d0db201bc29784370d96043c477418182fa1b641a48531043614bc3d486d30b7e0d540c0822082fb23bc284813d943225e422d86ca821f1154369401980320bfa083c39f0ccd006600c822e81f314dc211842101f103f62a6810f104e14cc0ac8170811b27b40468a06814f06ac35c408b804a07f203fc9b9137901ee2a685730b6e0a4444e84f504a901ae0e1808b0039008626884c514490056053860f0a861f2c018807b0332074c2c081d1129a0a1c3d6813d002a19642ef83f3004201fc0358107095901fe238807a80d71f2c0e98543129a16041c3806b050e18540e9854302ea01fc07e862480ff106c251807e810b037c3df407b82721b6a018c189007604e43e581d30a8605d44a6858109320df441588df037600c40cc886f0e4223e416b87930456118c37c40318f9600ec0dd871d03c204e42a181d30b02237c0c4882b02fa1c8c2b781df0ed6107c3e5854303a616044a682870932185430781750f5a060c444813d006208b411385cb00f617ec04241df831200ec3e5854303a616040dd871d03c204e446f894d050e183c0ba86250332077c23887e0837700ec09c87cb0a86074c2c088df031220ac0be876b03a6150c3e58581070e253414384990c2a183c0ba87ad027a177c07e840f0c4901fe30a82f708fa01fa07ec35f05be03f4269419982fa1daa03fc07f0375062601d81390c1e1f2c0e985430b02066446f41078c1e074c2a18175032a176c2178106814f029c36f4139814e09f436780a70dbe062443d83810da1029e053860f0c9d029e3e5878112ee14242a181750c2a07a409c8875050e201405385e30cae12b4528847d002a190c3e588750c2a07a440280a70f020a1c2a18175000618941f9835f071909f601d86de811320e40448370845311bc3ae416f8af20e4404a83d11065) (ReplayFast.packedGroup 6 0x205c01540af800a1b6a054c8d701510246002884e80d70014260812b074e0cf4171806b0182089c0328a73140e02443d58a22805b0ecc055802c815b15dc244887680df15dc03740ab8f9618641c088ab004f148c0138360815322ac2bf81db0d71028e08285cc8143173c317406983b6065429f803d0aae19ec1c583890cd21f9425185250156173c06181eb00d10276257841f091e1fac24685f30a35014611c817900a1015616283f500aa0e3a045c1e9029a07fc2fe85cf026e05ea040c339023501c6210829c80df163445e81250f1d01a603483bb0ef101a633586690f96149411d859480cb0eac04e405785a216dc05940538a2e100428c405185ba1892017c1cb02ea188430f86110c2a060c0da8641029e033401780a30fb1010e0e581950d1a1a4430885d702d500e616189b700721b4400286db00761b3c02981a10d2900e600286db0a7626da007c66b0c321f2c1c088ab03ea02a2005c54d100d001600286d50f62001436a800f00e20044005863d015e0d3404481a705c6052429c400580721b2c1598005001e002c02186dd01c60ab201cc005001e19b40d380390086038c36e4039801e01a4002c0050296022a002c0050a1200e402b86dd0b5a099c03281b080730014284806500a21b7436f800500a61b44007869500de00e4094816d118901be00780f703610146002850900ad0016368805300a21b6402186dd01c6029404082330d920014367815f00de1b6402186dd0702038c04086df00a202fc21f820908ee256433c810e8103003c126405180a20204045c2b106921b6400780a1034e02f415d408180a21b6415d805100cb1b640078011048e0a6202bc6d900ae10743f3829880af15ec36c86d30202031c15b4051801e002c02189a10dba052c0378209084a07bc02b80fd01c6069c3e385630142014c36683210d96019408b805080df21bc24c800f01720cec366814b00a620443658321023e014602180a5001e064435786dd02961b4434a81a70f02158404086de801f0d440058563034a1abc00583510abe01bc36e80a5001e00ec02885c3015a1b4c045813e815b069401d8351024e0b94268812b0d9608cc364857901ca118c36a405180761b7c2df86d908d21b4c08c80510d91003e00782c280df03540378351001e1b64056807d04560a62056c35101be003c1584097860601341258998801f010c36e83510d9e002c406855f111a063c0d285bf0dbe1abc05286d101ea0e04087867f0cf21844292860b012e003c08586d2801f041402186dd063e1b5c39e841d10de1ea424c809f03b6257442984e1001d025e0ed8097015a05fc294817706c60d8442980a30546003a080c4670d95031e06386d281171b4c04580c7933a2a8a045c57b00160d34369808b0dbe158c0d286af000611a436486d9018e15dc34f84570daa139c21281ef053e207c080412b869e037a091c26d06c104762a781c9113a00ac4dc8a0c82270ec40ec407d8996013403e406184560d1c1688060818b19c432686690a4a0312084c40d01e22a1a041c339138d003e43a86790c1616640f681f303b604242f585fd05be0d8c089800f02f2020a08cc139033901461a4800b07222a642bc82e500a223a43ca8a6c80cb2a940324113805e028c041410f90ea1aba084c28b03e61de2080c25301fb05744a340f7834e0282072c00b1109038e08f819b01c9036e4fb85448197217c2a8824907c20592004c00908ca088a05ac0b5064a1ccc2aa80b5064a1dc4337832101b6037c06540db81b60b9c3b88225064219f405a832501ed036e2aa80b5064a19bc3b8832101b6038c07bc4d10195038e02685f1019502761d4878f072e15b404e861a81bf08ac07c87ea81b702d419287710642037c06d83050a6e1fac06540df8aaa02d4192866f0ee2013402380df08d608fc39640df884610a44c440db8456032e235872c816b155433787710642266c4c9822b0e4d02ce27780fd028902060ed80ed10a20e2c1c4867f0cf21a0c30886350a4a1934020808103e6030c15f81090ef102be29987e6814b1b74049c5430d5d023631485ea81171b4c2a086dc811308ac13282690556095c3f3408787ce0832035c2e3097d009e01386db00d6010c161407d86120c143c78931009501be3698043154501ae36e819b00d61b7442789e680d701ac36e806f0dbe01f41a682b080fb0cec1a6800b0a8616cc03e86b308c61af420e84ef08720174113812280fb0d3408f86d500e3118c365406f80d61b74135806f0a860c841a6834906761abc291811f00e201dc1db88370c6a1a3446285950e7a135c0eb841f127101c637b84630e2101be1a68703102a150c1a682fb00dd01ae36e806b00e20ac203bca090df501c636e85430d5e292448787a880df0a54359406b8a8601ac3574027804e1ba2035c22b01660c1413f87e680c714dc21d405b900210d2024c4c1006b11bc3604027804e00d414d811d0b1a04740b1404588de1aca01ac0270a7e0a5a013c53d0da50026350832d0e1d00161728579012a05bc01a802700e200140e180e301be03dc1bd80b506fa0e5c10e818d0a720be40058187062e274c0c786dd00d61b6a002c071004e02542bc80090af60e5c00280f7008a018c264858c801302542bc80770af20254024800b004e0024172837b043a090a024c03b00e2)) (q (ReplayFast.packedGroup 6 0x1b402f805104c21b5a036c0450da9019e26080b502a61f5c33485250c62019c0368077098201ba036c067016a1f5c334852502a601bc3a74067816a1f5c33486310a4a054c033806d04c201de38489810e3501b638988730e01019e05a87d70ce21934334852502a61d3c3a386ff0e22030c0a384e103ca008c0f9878b026a1e3c1da405f808a002403b4055808a02440f340518002007c260813f0769007e02280910012000400f80f702960a4c29f8067037e289a022c001102203fc0048001003e03dc0a5805103d2011429f8066808b0244004876b0d661ae41978045022d0146377846f0dc100060578089136a0002026c54d0ace16bc0b8809b10e100ce060846901c9008e07583830225000604880010d92002406d823280031b7c048800901b606c412c81ad00460d5c057812d009603ec17182d70ed6264c05a85570cd619a430c85250c621f540f985990b2a0a3c45788e50ef217ac00085cd0c5200cc11e84410c49008e36f80af0ada06c400480231312032c3d7885f084e10a40708a73072603a2011c04d0012008c36840018002082c1b240238012024406d876b016a155c33485250282051c0a885930c6219ac30c81ad0362096435786d30d9a0b6445780cf07861f54011865d00aa11dc06e80f70a120144272405592ae1b5c16c808d00020152028c41100a101561378364809b15b40d88009012204fc036804d00aa0ce42ec805f06050156004806d017a015406a404d8ada0d3c0264055801202d404880db0ed6155c338864d0cd214940d882590b2a1b5c26c84e1027e15b4004857b017e18b431f8055050a039c07680d101521a5206ac0090da102f609f856d075e050c04780d080df16640f1806e80db04fc06e806d01ed0136026830280db12c41da4063817a02540fc404d809a0342004c7d100110066171854f066e0f5406c4009874200241a5801900c616f4168810880c700640048a7502b608ac08e84cb00c5006600c800900da130412e406d86960e8406a8303061204cc03640d5809a04aa00cc0af0742002400c82e30696025c41040198742056400c40458f6e011200cc00906960e84410801904521c2200cc091012e0014096814f0d1a1f94085804480130e8400c8347001216f41688283081a02dc0868302801302bc00c83a10012020c53a400980320024044815b045612dc03140898db21194369400980320d1c04880d500120044044400981b600243348525029e2772004c009034503561d08127025a0bfc0b0805f9032045200cc3a1056216f41d3801901aa02ba00cc5bd07420064260858e80330b8c19b83a50a5a0e8417f85bd0032083c02f40d58122040c06a853f0d5d03560948091000a155c33485250dbe035448486cc82b3065c41040458fae01143604147922e16541d9870c822b051c08a814281a3162c068858c822f045c00f415387620ecc38d414f8d9a0f0442441418f86242438641338426246206cc857089a21b2043c08701b227844dc89bb151d04ae263825c81a3131c07b40cf81a2033a08bc7c3027e049c2c880f70b150356093858a817b023c05e88cf028102f608f813308561232059c41d102d02a604789b0811b0b64192891703e60a3c15282a70119016e499805a814f04940a0814280db14d42c3404982b2059c029403b88ba039201ac81101ca11cc06b402788e21d4a007c0a7001e1ae409586c100ae184c06a400f801e1aec23580d4801f029c03680d5001e009c052804901b5009e007849902220354197876b0aae19ac3e588ab0d8a159c23789950d81003e088803501aa0cbc1f9876b014e11cc36084ef001e0ebc0d58871014a1b142ab866b0f9600c40548791022e1074059400f88e61b0401d80d5065e1dac088800f0c9619243f28619004e155a007c4730d8200ec0538111006a1afc06a832f07e61dac1fa82bd017a02943628557001e19ac3e58031055202a205ec0a708e61b0427785af0a2900ee1f9811106fa188c05e403581aa00ec01a412b88d21aec06a80a708de01b2030c061023a134409540a78d7a118406a400f8d72035435a80a705b219ac00784a10155017e171805e829715b4131414986b60eb20a3c3790d9d05161b886ce82870dd4367414194da1b3a047c08f0d9d025604a86ce827f0e5c367413d87a21b3a09dc3cd0d9d04e61e586ce826f0e44367413384f61b3a098c9ed0d9d04be17586ce825b0b9436741278ad61b3a092c5790d9d047e2ba86ce805300a409940318a7600c2065c0cb02a5024e04981cc8113204404440838616020a08ec34f03f501d61a5807481b315cc06c40df94c6037a040c2e30101046e2b98994823315cc08e400b89de002a00bc551002d045e2b98aae821f28a4063410b8eda02ba082c3730d9d0016002824081b7001406d4103800a073a080c005144503f6002867481ef00142e240f5800a06a2072c0050eb1038e00285c081bf00143af40d7800a1c1206ac0050d8503360028552818f00143a540c1800a1d0205fc0c303e6179a01dc00500760c7c06b40bd8d8a0e0435c40b98d5e05cc368403b817213a42b78425091e03f405e40318f9600ec36786ed030a1b9c01886b8817b10944a240b98ade00ec25a80b9017a153410c81ef10461e8a05ec31f146902e6057831f131213a401d854d04321e9402581028167) (ReplayFast.packedGroup 6 0x2440018007000a000401a4007800a00040194005800602c40008811004d000e00180c7000200ea001c655000300140578001000e006c0338003017a015c03d86ed007202f407a8012800f000c00080bd000e13bc20e800b102e07dc04287ee800f000c00085b702320f540048a8100060f542a785b7017a018419b8019000e21a2004c00100060f542db811915020d0c2a780bd05c60184010805b10d100060018111017a026c00084ef0a9a01741188009016a155c3348631001a01bc4df807c801b026c05a85570cd61f2c05c8110801302f40018001083a026c102800901fa155c3358067017a000c20e886b0061002600080bd00061534277805d00b2005c20e820505c60cf403f8025105e1eac02381008003000c088809b000202d42ab866b0f9602e403340018006044405e809b0012003c0538087015202242ab86710bf200f40408001007e0032007c0090006003c08880bd0136004400080fd0aae19ac3e5846102e61cba000c339010208ac04180bb04d20b3400040098012118404340098006003c08880bd0012118437f80290e5d002611580be8007008c05e801f083a10fc00480030a12204407a8013002a027c3d44015803a1b7a009c8110026005200ec0af0206026c0d1866b0cd21f2c29286af00ce01540cf80630039005601580ef002900ae20e834b00f203c43d440159022004c1a5841d0f5200540708074804702f400f80030aa20b8c19b802307ae0c640698015883a21bc00a840880470cdc10f80b30aa22ab443784d1098a0944083401f815e006e23086d4802b0e8c3d44009815e02f40048003002a006c09681370045006e09681371342049420e801f00561cac016801b011e24fa016c125009e051200fc125083a04ec0a1828d011e085a00dc4d100a601240aa81c0802b002400180bd003601dc36386f5002a19ac00f871b024200b4356401f80360024001801f0511006e3578009087e000c05e85090136006c01b806f00da02840e580431186219c13a81750fbe00bc30e820302d205344c8802d01120cb42ab866b0c1e055c4478041014500de00d8003001202f4376802d006e00e60818aab0cf500de40880bc805b04b4010886e8037000c004801f003611d4038401b8006002405e841d003604bc09c8551013604a40358321043e013414681370726050c082811f0131006e0978551068603cc02c804c8013000c05e80610012031c23180d68013000c05e806100be000c05e80610136006c01b802d0cd2149401c8125026e04b4066873d0f2a0ebc1228143008a002201cc037025a107c0668876806f04dc01b401b800602f4030809b007200b433586690ce61f2c30a85250bae006c04686b10d6a1acc37680930afe09d40f48329078e0a1c0ee808b0401006e00d8087007b117c0384039800604dc05e803780c20cdc3338139006e180426880b7081100de09b833711d204e4333812d048a00dc4548038805b155c230810e803719ac00a8844800702bc00d8003017a20442fa401b8096000c05e8811003601dc363870900530e04197803c8037019c05e80031022012c04a841d087e14240288551102e00a400d84d7155600b2028c3810766026c05a8557018a19ac3e580ab10ea019435a404b80ce1b7c05e80030e56012c05a86af00d21b5a025c12d017a000c04d823300961b2200ec01d0b960e142be404b824a01ca001c0af06fe026c11980bd0006027405a85570cd2081c29280b50096025c23086bd00d21d1a025c09500a2012c1ab89c0813b081c04d8233000602f404e8557014a0ccc11580bf08c21a8a04ec2e3012a19a42928051013a1b2c22f86d4813b0b8c1158339010202fc4bc867d03260c641d7873c80a315dc04e84d70b2a165c1d981e300a21fa405640a58aae0cbc23086fe812f021c05288a7012d02fe171833d01f219f454640bd816202ba000c001029102a600080de814f00040f840a580022742050c0011141026e00080a4812f00043aa40958002038a046c0010d89022600086aa810f00043a6407d80021cda03bc0010ec501c6000870680df000438c406d80021bca035c5570fca062a033c0010db9008e092802280ab1b2c02a86cc80cb19a416c83c1042a2562031c28b036e0c7412d40558c62149419482d91212245c147823502a220d2028c08f1172018a026c139025e0c6200fc139003d01161138604807304bc0a281431252283a011c095027a050a00fc12f067d002609880a680030004057400388c21baa000c001000600244218471102211843a4400980120324001800110861b62004c01f0006002401182e3007211bc3654039809a1b62011c001083a1404001401f8002007c11585a90072011400080030236007c40882590122003c08880090ed60ed41be878f026a014405a8055055e1f5c338864d0cd218c4335861907620b6401183bf07ea11643a8812301410156238874880a3046c2b3854f010d00e60008003003e052c0048585010600e4115834f00f90116000801f10220024103401f8006046c0134003803e015436f853f0012000c364401f8002007c26088f3008a014402fc70908be1d3a028c091001200043b58045003e015429f805100be019c03286690a4a13041d9806f00d9019617184c10aae0c8407e809700e20194023806a80db)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h27 h32 h52 h59 h61 h64 h82 h84 h89 h91 h94 h96 h106 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u20 := (R (R (R Z4033 u27 27) u84 84) u91 91)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R u32 Z1609 32) u64 64),Z2469,Z3446⟩,⟨Z599,Z1905,Z2728,Z3877⟩,⟨(R u65 Z830 65),(R u106 Z2165 106),Z2850,Z4108⟩,⟨Z1291,Z2332,(R (R Z3181 u61 61) u64 64),Z1291⟩⟩,⟨⟨(R u7 Z296 7),Z1693,(R u121 Z2522 121),Z3616⟩,⟨(R u6 Z635 6),Z1958,Z2761,Z4025⟩,⟨Z1035,Z2223,(R u57 Z2916 57),Z4134⟩,⟨(R u32 Z1394 32),(R u106 Z2367 106),Z3258,(R u32 Z1394 32)⟩⟩,⟨⟨Z424,Z1774,Z2606,Z3746⟩,⟨(R u7 Z688 7),Z2022,Z2790,Z4059⟩,⟨(R u70 Z1086 70),Z2255,(R u57 Z2951 57),Z4150⟩,⟨(R (R Z1476 u89 89) u94 94),Z2394,(R Z3313 u96 96),(R (R Z1476 u89 89) u94 94)⟩⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z1847,(R u52 (R u20 Z2656 20) 52),Z3833⟩,⟨(R u71 Z730 71),(R u57 Z2083 57),Z2820,Z4078⟩,⟨(R u71 Z1152 71),(R Z2297 u61 61),(R (R Z3100 u116 116) u122 122),Z4166⟩,⟨Z1500,Z2421,Z3376,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u1 Z1647 1),Z2484,Z3524⟩,⟨Z610,Z1926,Z2739,Z3881⟩,⟨(R u20 Z856 20),(R (R u106 Z2169 106) u122 122),Z2859,Z4112⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),Z2343,(R (R Z3206 u94 94) u122 122),(R (R (R Z1318 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z313 71),(R u106 Z1730 106),(R u121 Z2529 121),Z3645⟩,⟨(R u6 Z647 6),(R u71 Z1988 71),Z2770,Z4029⟩,⟨Z1043,Z2231,(R u57 Z2928 57),Z4138⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),(R u106 Z2372 106),Z3262,(R (R (R Z1423 u84 84) u91 91) u96 96)⟩⟩,⟨⟨(R u106 Z454 106),Z1780,(R Z2643 u116 116),Z3759⟩,⟨(R u7 Z697 7),Z2043,Z2794,(R (R Z4063 u27 27) u91 91)⟩,⟨Z1110,(R u106 Z2261 106),(R u121 Z3027 121),Z4154⟩,⟨(R Z1480 u89 89),Z2401,Z3317,(R Z1480 u89 89)⟩⟩,⟨⟨Z553,(R Z1851 u116 116),(R u52 (R u20 Z2660 20) 52),Z3858⟩,⟨(R u32 Z749 32),(R u121 (R u106 Z2100 106) 121),Z2834,Z4083⟩,⟨(R u32 (R u20 Z1168 20) 32),Z2305,(R u121 Z3136 121),(R u32 (R u20 Z1168 20) 32)⟩,⟨(R u32 Z1538 32),Z2427,Z3384,(R u32 Z1538 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R u65 Z1673 65),(R u57 Z2490 57),Z3566⟩,⟨Z618,(R u70 Z1941 70),Z2749,Z3886⟩,⟨(R (R (R Z945 u67 67) u84 84) u91 91),Z2201,Z2899,Z4126⟩,⟨(R u32 (R u20 Z1386 20) 32),(R u106 Z2356 106),Z3211,(R u32 (R u20 Z1386 20) 32)⟩⟩,⟨⟨(R u1 Z377 1),Z1746,Z2566,Z3716⟩,⟨(R u70 Z661 70),(R u71 Z1997 71),Z2781,Z4049⟩,⟨(R Z1053 u69 69),Z2241,(R u121 Z2937 121),Z4142⟩,⟨Z1434,Z2383,Z3293,Z1434⟩⟩,⟨⟨(R u106 Z466 106),(R Z1794 u67 67),(R u52 Z2648 52),Z3778⟩,⟨(R u7 Z706 7),Z2054,Z2801,(R (R Z4069 u27 27) u91 91)⟩,⟨(R u7 Z1130 7),(R u106 Z2265 106),(R u121 Z3039 121),Z4158⟩,⟨Z1487,Z2412,Z3321,Z1487⟩⟩,⟨⟨Z570,Z1881,(R u52 (R u20 Z2665 20) 52),Z3863⟩,⟨Z778,(R u121 Z2107 121),Z2838,Z4087⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),Z2323,(R u121 Z3143 121),(R (R (R Z1210 u72 72) u84 84) u96 96)⟩,⟨Z1550,Z2434,Z3412,Z1550⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u65 Z1681 65),(R u57 Z2505 57),Z3596⟩,⟨(R Z627 u69 69),(R u70 Z1949 70),Z2753,Z4020⟩,⟨Z1019,Z2219,(R Z2908 u116 116),Z4130⟩,⟨(R u20 Z1390 20),(R u106 Z2362 106),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u20 Z1390 20)⟩⟩,⟨⟨(R u65 Z399 65),Z1760,(R (R (R Z2591 u82 82) u116 116) u122 122),Z3735⟩,⟨(R u70 Z674 70),(R u71 Z2003 71),Z2785,Z4055⟩,⟨(R u6 Z1067 6),(R u106 Z2251 106),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4146⟩,⟨(R Z1452 u61 61),Z2389,Z3301,(R Z1452 u61 61)⟩⟩,⟨⟨Z504,Z1799,(R u52 Z2652 52),Z3817⟩,⟨(R u71 Z723 71),(R u57 Z2076 57),Z2808,(R (R Z4073 u27 27) u91 91)⟩,⟨(R u71 Z1144 71),Z2274,Z3084,Z4162⟩,⟨(R u32 Z1492 32),Z2416,Z3341,(R u32 Z1492 32)⟩⟩,⟨⟨Z578,Z1892,Z2703,Z3873⟩,⟨(R (R Z791 u72 72) u96 96),(R u106 Z2156 106),Z2843,Z4104⟩,⟨(R u57 Z1226 57),Z2327,(R u121 Z3150 121),(R u57 Z1226 57)⟩,⟨(R (R Z1582 u91 91) u96 96),(R Z2459 u64 64),Z3437,(R (R Z1582 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R u32 Z1610 32) u64 64),Z2475,Z3517⟩,⟨(R Z601 u5 5),(R u6 Z1912 6),Z2729,Z3878⟩,⟨(R (R Z840 u82 82) u89 89),(R (R u106 Z2166 106) u122 122),Z2855,Z4109⟩,⟨Z1292,Z2333,(R Z3184 u64 64),Z1292⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1715 u2 2) u42 42),(R u121 Z2523 121),Z3619⟩,⟨(R u6 Z638 6),(R u7 Z1974 7),Z2762,Z4026⟩,⟨Z1037,Z2228,(R u57 Z2917 57),Z4135⟩,⟨(R u20 Z1395 20),(R u106 Z2368 106),Z3259,(R u20 Z1395 20)⟩⟩,⟨⟨Z433,Z1775,Z2639,Z3749⟩,⟨(R u7 Z691 7),Z2028,Z2791,Z4060⟩,⟨(R u70 Z1093 70),Z2256,(R u57 Z2953 57),Z4151⟩,⟨(R (R Z1477 u89 89) u94 94),Z2396,(R Z3314 u96 96),(R (R Z1477 u89 89) u94 94)⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R Z1848 u116 116),(R u52 (R u20 Z2657 20) 52),Z3835⟩,⟨(R u71 Z732 71),(R u121 (R u106 Z2093 106) 121),Z2821,Z4080⟩,⟨(R u71 Z1153 71),(R Z2299 u61 61),(R (R Z3102 u116 116) u122 122),Z4167⟩,⟨Z1534,Z2422,Z3378,Z1534⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u1 Z1653 1),Z2486,Z3542⟩,⟨Z612,(R u70 Z1935 70),Z2742,Z3882⟩,⟨(R u20 Z860 20),Z2170,Z2888,Z4123⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),Z2345,(R (R Z3207 u94 94) u122 122),(R (R (R Z1319 u82 82) u89 89) u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u106 Z1733 106),(R u121 Z2531 121),Z3677⟩,⟨(R u6 Z648 6),(R u71 Z1991 71),Z2771,Z4030⟩,⟨Z1045,Z2232,(R (R (R u57 Z2929 57) u59 59) u61 61),Z4139⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),(R u106 Z2374 106),Z3263,(R (R (R Z1426 u84 84) u91 91) u96 96)⟩⟩,⟨⟨(R u106 Z457 106),Z1784,(R Z2644 u116 116),Z3760⟩,⟨(R u7 Z700 7),Z2045,Z2796,(R (R Z4065 u27 27) u91 91)⟩,⟨(R u7 Z1113 7),(R u106 Z2262 106),(R u121 Z3028 121),Z4155⟩,⟨(R u32 Z1482 32),Z2409,Z3318,(R u32 Z1482 32)⟩⟩,⟨⟨Z556,Z1852,(R u52 (R u20 Z2662 20) 52),Z3859⟩,⟨(R u32 Z755 32),(R u121 Z2102 121),Z2835,Z4084⟩,⟨(R u32 (R u20 Z1174 20) 32),Z2306,(R u121 Z3137 121),(R u32 (R u20 Z1174 20) 32)⟩,⟨(R u32 Z1543 32),Z2430,Z3385,(R u32 Z1543 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u65 Z1675 65),(R u57 Z2493 57),Z3589⟩,⟨Z619,(R u70 Z1944 70),Z2750,Z4016⟩,⟨(R (R (R Z949 u67 67) u84 84) u91 91),Z2214,Z2900,Z4127⟩,⟨(R u32 Z1387 32),Z2358,Z3231,(R u32 Z1387 32)⟩⟩,⟨⟨(R u1 Z382 1),Z1748,Z2573,Z3718⟩,⟨(R u70 Z664 70),(R u71 Z1999 71),Z2782,Z4051⟩,⟨(R Z1054 u69 69),Z2242,(R u121 Z2939 121),Z4143⟩,⟨Z1440,Z2385,Z3295,Z1440⟩⟩,⟨⟨(R Z468 u66 66),(R Z1795 u67 67),(R u52 Z2649 52),Z3803⟩,⟨(R u71 Z717 71),(R Z2059 u72 72),Z2802,(R (R Z4070 u27 27) u91 91)⟩,⟨Z1132,Z2266,(R Z3050 u91 91),Z4159⟩,⟨Z1488,Z2413,Z3323,Z1488⟩⟩,⟨⟨Z574,Z1886,(R u52 (R u20 Z2666 20) 52),Z3864⟩,⟨(R (R Z786 u72 72) u96 96),(R u121 Z2109 121),Z2839,Z4088⟩,⟨(R (R (R Z1214 u72 72) u84 84) u96 96),Z2324,(R u121 Z3144 121),(R (R (R Z1214 u72 72) u84 84) u96 96)⟩,⟨Z1575,Z2435,Z3415,Z1575⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u65 Z1682 65),(R u57 Z2506 57),Z3613⟩,⟨(R Z628 u69 69),(R u70 Z1950 70),Z2754,Z4022⟩,⟨(R Z1027 u5 5),Z2220,Z2909,Z4131⟩,⟨Z1391,Z2363,Z3243,Z1391⟩⟩,⟨⟨(R u65 Z405 65),Z1763,(R (R Z2592 u82 82) u122 122),Z3737⟩,⟨(R u70 Z677 70),(R u71 Z2004 71),Z2786,Z4056⟩,⟨(R u6 Z1073 6),(R u106 Z2252 106),(R u57 Z2947 57),Z4147⟩,⟨(R Z1453 u61 61),Z2390,Z3302,(R Z1453 u61 61)⟩⟩,⟨⟨Z507,Z1830,(R u52 Z2653 52),Z3823⟩,⟨(R u71 Z726 71),(R u57 Z2078 57),Z2811,(R (R Z4074 u27 27) u91 91)⟩,⟨(R u71 Z1146 71),Z2276,Z3085,Z4163⟩,⟨(R u32 Z1494 32),Z2418,Z3372,(R u32 Z1494 32)⟩⟩,⟨⟨Z579,Z1895,Z2706,Z3874⟩,⟨Z792,(R u106 Z2158 106),Z2846,Z4105⟩,⟨(R u57 Z1235 57),Z2328,Z3158,(R u57 Z1235 57)⟩,⟨(R (R Z1583 u91 91) u96 96),(R Z2460 u64 64),Z3441,(R (R Z1583 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u32 Z1612 32) u64 64),Z2482,Z3519⟩,⟨(R Z602 u5 5),(R u6 Z1920 6),Z2730,Z3879⟩,⟨(R u20 Z847 20),(R (R u106 Z2167 106) u122 122),Z2856,Z4110⟩,⟨Z1295,Z2337,Z3198,Z1295⟩⟩,⟨⟨(R u71 Z311 71),(R u106 Z1721 106),(R u121 Z2525 121),Z3620⟩,⟨(R u6 Z641 6),(R u7 Z1977 7),Z2764,Z4027⟩,⟨Z1039,Z2229,(R u57 Z2918 57),Z4136⟩,⟨Z1417,Z2369,Z3260,Z1417⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1777,(R Z2641 u116 116),Z3756⟩,⟨(R u7 Z694 7),(R Z2034 u8 8),Z2792,Z4061⟩,⟨(R u70 Z1099 70),Z2257,(R u57 Z2955 57),Z4152⟩,⟨(R Z1478 u94 94),Z2398,(R Z3315 u96 96),(R Z1478 u94 94)⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R Z1849 u116 116),(R u52 Z2658 52),Z3837⟩,⟨Z735,(R u121 (R u106 Z2096 106) 121),Z2829,Z4081⟩,⟨(R u71 Z1155 71),(R Z2302 u61 61),(R (R Z3104 u116 116) u122 122),(R u71 Z1155 71)⟩,⟨(R u32 Z1536 32),Z2424,Z3380,(R u32 Z1536 32)⟩⟩⟩,⟨⟨⟨Z141,(R u1 Z1656 1),Z2487,Z3563⟩,⟨Z613,(R u70 Z1938 70),Z2747,Z3883⟩,⟨Z898,(R Z2191 u59 59),Z2889,Z4124⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R Z2351 u42 42),(R (R Z3209 u94 94) u122 122),(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z370 1),(R u106 Z1736 106),(R u121 Z2532 121),Z3689⟩,⟨(R u6 Z651 6),(R u71 Z1993 71),Z2776,Z4031⟩,⟨Z1048,Z2233,(R u121 Z2935 121),Z4140⟩,⟨Z1428,Z2379,Z3291,Z1428⟩⟩,⟨⟨(R u106 Z460 106),Z1786,(R Z2645 u116 116),Z3762⟩,⟨(R u7 Z701 7),Z2049,Z2797,(R (R Z4067 u27 27) u91 91)⟩,⟨(R u7 Z1120 7),(R u106 Z2263 106),(R u121 Z3036 121),Z4156⟩,⟨(R u32 Z1485 32),Z2410,Z3319,(R u32 Z1485 32)⟩⟩,⟨⟨Z564,Z1860,(R u52 (R u20 Z2663 20) 52),Z3860⟩,⟨(R u32 Z758 32),(R u121 Z2104 121),Z2836,Z4085⟩,⟨(R u32 (R u20 Z1181 20) 32),Z2311,(R u121 Z3138 121),(R u32 (R u20 Z1181 20) 32)⟩,⟨(R u32 Z1544 32),Z2432,Z3386,(R u32 Z1544 32)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u65 Z1676 65),(R u57 Z2497 57),Z3591⟩,⟨Z622,(R u70 Z1946 70),Z2751,(R (R Z4017 u27 27) u91 91)⟩,⟨(R u52 (R u20 Z964 20) 52),Z2217,(R Z2906 u116 116),Z4128⟩,⟨(R u32 Z1388 32),(R u106 Z2360 106),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u32 Z1388 32)⟩⟩,⟨⟨(R u1 Z385 1),Z1751,(R (R Z2588 u116 116) u122 122),Z3719⟩,⟨(R u70 Z668 70),(R u71 Z2000 71),Z2783,Z4053⟩,⟨Z1057,Z2243,(R u121 Z2940 121),Z4144⟩,⟨(R Z1450 u61 61),Z2387,Z3296,(R Z1450 u61 61)⟩⟩,⟨⟨Z478,(R Z1797 u67 67),(R u52 Z2650 52),Z3806⟩,⟨(R u71 Z720 71),(R Z2061 u72 72),Z2805,(R (R Z4071 u27 27) u91 91)⟩,⟨(R u71 Z1139 71),Z2268,Z3052,Z4160⟩,⟨Z1490,Z2414,Z3333,Z1490⟩⟩,⟨⟨Z575,Z1889,(R u52 (R u20 Z2667 20) 52),Z3866⟩,⟨(R (R Z789 u72 72) u96 96),(R u106 Z2150 106),Z2840,Z4089⟩,⟨(R u57 Z1223 57),Z2325,(R u121 Z3148 121),(R u57 Z1223 57)⟩,⟨Z1576,(R Z2456 u64 64),Z3417,Z1576⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u65 Z1685 65),(R u121 Z2516 121),Z3614⟩,⟨(R Z631 u69 69),(R u70 Z1951 70),Z2755,Z4023⟩,⟨Z1032,Z2221,(R Z2910 u116 116),Z4132⟩,⟨(R u32 (R u20 Z1392 20) 32),Z2365,Z3247,(R u32 (R u20 Z1392 20) 32)⟩⟩,⟨⟨(R Z417 u89 89),(R Z1769 u3 3),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3739⟩,⟨(R Z682 u94 94),Z2011,Z2787,Z4057⟩,⟨(R u6 Z1076 6),(R u106 Z2253 106),(R u57 Z2948 57),Z4148⟩,⟨Z1468,Z2392,Z3304,Z1468⟩⟩,⟨⟨Z513,Z1836,(R u52 (R u20 Z2654 20) 52),Z3824⟩,⟨(R u71 Z727 71),(R u57 Z2080 57),Z2815,(R (R Z4075 u27 27) u91 91)⟩,⟨(R u71 Z1148 71),Z2280,Z3097,Z4164⟩,⟨(R u32 Z1497 32),Z2419,Z3373,(R u32 Z1497 32)⟩⟩,⟨⟨Z580,(R Z1900 u69 69),Z2707,Z3875⟩,⟨(R u1 Z798 1),(R u106 Z2161 106),Z2847,Z4106⟩,⟨Z1269,Z2329,(R (R Z3179 u61 61) u64 64),Z1269⟩,⟨(R (R Z1585 u91 91) u96 96),Z2464,Z3443,(R (R Z1585 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u32 Z1613 32) u64 64),Z2483,Z3522⟩,⟨Z609,(R u6 Z1925 6),Z2736,Z3880⟩,⟨Z854,(R (R u106 Z2168 106) u122 122),Z2858,Z4111⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2339,(R Z3205 u122 122),(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z312 71),(R u106 Z1727 106),(R u121 Z2528 121),Z3632⟩,⟨(R u6 Z642 6),(R u7 Z1978 7),Z2768,Z4028⟩,⟨Z1041,Z2230,(R u57 Z2927 57),Z4137⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),Z2371,Z3261,(R (R (R Z1422 u84 84) u91 91) u96 96)⟩⟩,⟨⟨(R u106 Z451 106),Z1778,(R Z2642 u116 116),Z3758⟩,⟨(R u7 Z695 7),Z2042,Z2793,Z4062⟩,⟨(R (R Z1105 u82 82) u94 94),(R u106 Z2260 106),(R u121 Z3026 121),Z4153⟩,⟨(R (R Z1479 u89 89) u94 94),Z2399,(R Z3316 u96 96),(R (R Z1479 u89 89) u94 94)⟩⟩,⟨⟨Z552,(R Z1850 u116 116),(R u52 Z2659 52),Z3854⟩,⟨Z739,(R u121 (R u106 Z2098 106) 121),Z2833,Z4082⟩,⟨(R u71 Z1156 71),Z2304,(R u121 Z3132 121),(R u71 Z1156 71)⟩,⟨(R u32 Z1537 32),Z2425,Z3382,(R u32 Z1537 32)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R u65 Z1670 65),Z2488,Z3564⟩,⟨Z616,(R u70 Z1940 70),Z2748,Z3885⟩,⟨Z937,(R Z2193 u59 59),Z2893,Z4125⟩,⟨Z1375,(R Z2354 u42 42),(R (R Z3210 u94 94) u122 122),Z1375⟩⟩,⟨⟨(R u1 Z373 1),(R Z1742 u66 66),Z2548,Z3690⟩,⟨(R u6 Z653 6),(R u71 Z1994 71),Z2780,(R (R Z4048 u27 27) u91 91)⟩,⟨(R Z1051 u69 69),Z2240,(R u121 Z2936 121),Z4141⟩,⟨Z1429,Z2382,Z3292,Z1429⟩⟩,⟨⟨(R u106 Z463 106),Z1789,Z2646,Z3763⟩,⟨(R u7 Z703 7),Z2051,Z2800,(R (R Z4068 u27 27) u91 91)⟩,⟨(R u7 Z1126 7),(R u106 Z2264 106),(R u121 Z3037 121),Z4157⟩,⟨Z1486,Z2411,Z3320,Z1486⟩⟩,⟨⟨Z567,Z1869,(R u52 Z2664 52),Z3861⟩,⟨Z772,(R u121 Z2106 121),Z2837,Z4086⟩,⟨Z1193,Z2317,(R u121 Z3142 121),Z1193⟩,⟨Z1549,Z2433,Z3388,Z1549⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u65 Z1679 65),(R u57 Z2499 57),Z3593⟩,⟨Z625,(R u70 Z1947 70),Z2752,Z4018⟩,⟨Z1004,Z2218,(R Z2907 u116 116),Z4129⟩,⟨(R u20 Z1389 20),(R u106 Z2361 106),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u20 Z1389 20)⟩⟩,⟨⟨(R u65 Z396 65),Z1754,(R (R (R Z2589 u82 82) u116 116) u122 122),Z3733⟩,⟨(R u70 Z670 70),(R u71 Z2002 71),Z2784,Z4054⟩,⟨(R u6 Z1060 6),(R u106 Z2250 106),(R u121 Z2942 121),Z4145⟩,⟨(R Z1451 u61 61),Z2388,Z3298,(R Z1451 u61 61)⟩⟩,⟨⟨Z481,(R Z1798 u67 67),(R u52 (R u20 Z2651 20) 52),Z3816⟩,⟨(R u71 Z721 71),Z2064,Z2806,(R (R Z4072 u27 27) u91 91)⟩,⟨(R u71 Z1142 71),Z2269,(R (R Z3075 u59 59) u64 64),Z4161⟩,⟨Z1491,Z2415,Z3339,Z1491⟩⟩,⟨⟨Z576,Z1890,Z2700,Z3868⟩,⟨(R (R Z790 u72 72) u96 96),(R u106 Z2154 106),Z2841,Z4103⟩,⟨(R u57 Z1225 57),Z2326,(R u121 Z3149 121),(R u57 Z1225 57)⟩,⟨(R (R Z1581 u91 91) u96 96),(R Z2458 u64 64),Z3434,(R (R Z1581 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z1687,(R u121 Z2519 121),Z3615⟩,⟨Z633,Z1952,Z2758,Z4024⟩,⟨Z1034,Z2222,(R Z2911 u116 116),Z4133⟩,⟨(R u32 (R u20 Z1393 20) 32),(R u106 Z2366 106),Z3257,(R u32 (R u20 Z1393 20) 32)⟩⟩,⟨⟨Z421,Z1773,Z2594,Z3742⟩,⟨Z686,Z2016,Z2788,Z4058⟩,⟨(R u6 Z1077 6),Z2254,(R u57 Z2950 57),Z4149⟩,⟨(R (R Z1475 u89 89) u94 94),Z2393,Z3307,(R (R Z1475 u89 89) u94 94)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R Z1846 u116 116),(R u52 Z2655 52),Z3830⟩,⟨(R u71 Z729 71),(R u57 Z2081 57),Z2817,(R (R Z4076 u27 27) u91 91)⟩,⟨(R u71 Z1150 71),Z2283,(R (R Z3099 u116 116) u122 122),Z4165⟩,⟨Z1499,Z2420,Z3375,Z1499⟩⟩,⟨⟨Z590,(R Z1901 u69 69),(R Z2721 u61 61),Z3876⟩,⟨(R u1 Z811 1),(R (R u106 Z2164 106) u122 122),Z2849,Z4107⟩,⟨Z1290,Z2331,(R (R Z3180 u61 61) u64 64),Z1290⟩,⟨(R u32 Z1601 32),Z2467,Z3445,(R u32 Z1601 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
