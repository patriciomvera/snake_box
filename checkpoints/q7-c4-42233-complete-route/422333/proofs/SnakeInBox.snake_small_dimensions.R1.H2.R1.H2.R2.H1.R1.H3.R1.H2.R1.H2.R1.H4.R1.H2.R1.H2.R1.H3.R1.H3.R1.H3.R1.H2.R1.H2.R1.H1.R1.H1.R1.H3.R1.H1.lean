import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s1866941 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 89464347826474012186542088) (lf 2031716) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127008023060679) (lf 843843)) (node (node (lf 1712273) (lf 57349) (lf 1712273) (lf 1712273)) (lf 8781505959783715651750) (lf 7449731143) (lf 138554573168812)) (node (node (lf 84628054252200188107194376) (lf 11274616849) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3825639465) (lf 999917878962176198) (lf 2072701)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (lf 8523341879) (lf 121510733455517) (lf 3162383))) (node (node (node (lf 565253) (lf 3490133) (lf 565253) (lf 565253)) (lf 1400875) (lf 99135754527527676485861384) (lf 127558852591782)) (node (node (lf 1220629) (lf 14227767301) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 62127843418185) (lf 140203907735759)) (node (node (lf 10404224882845128286226) (lf 92369177608216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064422427) (lf 136904298930391) (lf 210015244632158)) (node (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (lf 1144019321196298414) (lf 69825364451415) (lf 3195163))) (node (node (node (lf 237585) (lf 3342687) (lf 237585) (lf 237585)) (lf 7315267629) (lf 58829979623499) (lf 136904835915945)) (node (node (lf 6641530511650192507012) (lf 16912449541) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101716973740181) (lf 14698602707) (lf 141303419363565)) (node (node (lf 6241624093) (lf 98967321215016) (lf 6241624093) (lf 6241624093)) (lf 1548349) (lf 1558297154291458122) (lf 141304359002353)) (node (node (lf 99517413499043) (lf 14227898452) (lf 99517413499043) (lf 99517413499043)) (lf 13624713411) (lf 140202699612375) (lf 3457321))) (node (node (node (lf 647215) (lf 3449251) (lf 647215) (lf 647215)) (lf 3154468903) (lf 13758980293) (lf 68727060930667)) (node (node (lf 118208171532435) (lf 14630469639) (lf 118208171532435) (lf 118208171532435)) (lf 101717107957927) (lf 990910679573217428) (lf 141303956185305)) (node (node (lf 6375596059) (lf 109963242962996) (lf 6375596059) (lf 6375596059)) (lf 139100906021045) (lf 9224371956382669815962) (lf 3252619)) (node (node (lf 127004935774371) (lf 14630551642) (lf 127004935774371) (lf 127004935774371)) (lf 117111747289283) (lf 141302345490641) (lf 3424567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457353) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402149) (lf 131956831289446) (lf 128104447402149) (lf 128104447402149)) (lf 127008023109831) (lf 13060772241828668260386)) (node (node (lf 1812127763) (lf 10200743941) (lf 1812127763) (lf 1812127763)) (lf 3288703017) (lf 14027448519) (lf 62129856929895)) (node (node (lf 101715631349909) (lf 12215001142) (lf 101715631349909) (lf 101715631349909)) (lf 101717107974313) (lf 999917328870719638) (lf 208915598639164)) (node (node (lf 123705863954589) (lf 12214681654) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705583) (lf 139103322218709) (lf 3293455))) (node (node (node (lf 1613957) (lf 3424599) (lf 1613957) (lf 1613957)) (lf 10994736874783114616866) (lf 119311039013063) (lf 62129454243941)) (node (node (lf 46732801122323) (lf 1835013) (lf 46732801122323) (lf 46732801122323)) (lf 12282388643) (lf 132505178595529) (lf 1144046262788341966)) (node (node (lf 102815008776339) (lf 109961363914776) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 136903762043033) (lf 141304358887647)) (node (node (lf 1351717) (lf 117661166649416) (lf 1351717) (lf 1351717)) (lf 4228358193) (lf 69825364418591) (lf 3178785))) (node (node (node (lf 368645) (lf 3391845) (lf 368645) (lf 368645)) (lf 12684992683) (lf 120410416455883) (lf 136904835670185)) (node (node (lf 30238247673875) (lf 10201653272) (lf 30238247673875) (lf 30238247673875)) (lf 101716973625493) (lf 14698569875) (lf 141303419363537)) (node (node (lf 14832345243) (lf 116559507521576) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 138003676373211) (lf 141304358904033)) (node (node (lf 810742502000967812) (lf 138552693194836) (lf 810742502000967812) (lf 810742502000967812)) (lf 14161633475) (lf 140202699579551) (lf 3244331))) (node (node (node (lf 1695879) (lf 3391869) (lf 1695879) (lf 1695879)) (lf 7449600047) (lf 14832771277) (lf 68726792478797)) (node (node (lf 7895918115861830975622) (lf 1106020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855785096552530086) (lf 1761367) (lf 140754200363224)) (node (node (lf 86441664369572614550798358) (lf 15033860148) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971869) (lf 68725718605901) (lf 3416479)) (node (node (lf 100617059360931) (lf 138553095848026) (lf 100617059360931) (lf 100617059360931)) (lf 954873085387358340) (lf 141302345474209) (lf 3359035)))) (node (node (node (node (lf 1335443) (lf 3375437) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 2031722) (lf 128105521160359) (lf 128105521160359)) (lf 1646665) (lf 7047274535)) (node (node (lf 12013707411) (lf 12080021509) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 14966972619) (lf 69826572574767)) (node (node (lf 7969822186296669536392) (lf 1835153) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297241) (lf 48934106505241) (lf 141304224522429)) (node (node (lf 1008894837687255184) (lf 139650191573046) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 105015911309487) (lf 139103053717709) (lf 3227927))) (node (node (node (lf 1122439) (lf 3178841) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 128107668906181) (lf 62129454227529)) (node (node (lf 46732801187861) (lf 15435874309) (lf 46732801187861) (lf 46732801187861)) (lf 6863008549520194945170) (lf 132506252353737) (lf 1974385)) (node (node (lf 837756402579759250) (lf 15033630744) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911211163) (lf 119311307448473) (lf 140204578824383)) (node (node (lf 55528357437477) (lf 126457259802696) (lf 55528357437477) (lf 55528357437477)) (lf 11806195463340117327904) (lf 140202833862875) (lf 3195173))) (node (node (node (lf 1679517) (lf 3309933) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 119860593524939) (lf 1117024664621220008)) (node (node (lf 47832447000599) (lf 12080701492) (lf 47832447000599) (lf 47832447000599)) (lf 846776247694688404) (lf 12544200349672429617172) (lf 9445818464107210014896)) (node (node (lf 12684861589) (lf 11275108392) (lf 12684861589) (lf 12684861589)) (lf 4094074925) (lf 122610245066907) (lf 141303956250849)) (node (node (lf 30239724216359) (lf 14362116182) (lf 30239724216359) (lf 30239724216359)) (lf 55530236715075) (lf 9371954918371161129118) (lf 3375413))) (node (node (node (lf 927837191354318982) (lf 3539325) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 15906611405) (lf 62129722662957)) (node (node (lf 18143619768341) (lf 1106026) (lf 18143619768341) (lf 18143619768341)) (lf 855784546461073558) (lf 1540279456911376406) (lf 1153058409375531192)) (node (node (lf 14966595743) (lf 131953475846196) (lf 14966595743) (lf 14966595743)) (lf 1135011022429847708) (lf 12839352759550854397980) (lf 3547567)) (node (node (lf 6715398561535624495238) (lf 1835114) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 47833655337027) (lf 9445746397716005126304) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (node (lf 6789194545579406164104) (lf 138554572243056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 99135754527527676485877828) (lf 131407143297191)) (node (node (lf 14161207443) (lf 12482723845) (lf 14161207443) (lf 14161207443)) (lf 1080961229026328720) (lf 16040845519) (lf 69826438291535)) (node (node (lf 50029725442067) (lf 868369) (lf 50029725442067) (lf 50029725442067)) (lf 136901614182553) (lf 119311441764553) (lf 1139548160517701820)) (node (node (lf 352291) (lf 119859250413626) (lf 352291) (lf 352291)) (lf 140200551866527) (lf 9298167940976811344028) (lf 3424537))) (node (node (node (lf 40134926082057) (lf 3178845) (lf 40134926082057) (lf 40134926082057)) (lf 3020251173) (lf 8560226109437932765320) (lf 136905372803303)) (node (node (lf 117110136283283) (lf 16107044869) (lf 117110136283283) (lf 117110136283283)) (lf 1387141674337476628) (lf 14430150867) (lf 13577312605488510992432)) (node (node (lf 6241361947) (lf 131951596797976) (lf 6241361947) (lf 6241361947)) (lf 9224227824150620029082) (lf 136903761928345) (lf 1153061709118423230)) (node (node (lf 88255274378863047984037892) (lf 139651399532616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969377509408) (lf 123710025162911) (lf 3309863))) (node (node (node (lf 385041) (lf 3441009) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 6241755205) (lf 7449960491)) (node (node (lf 84023517546408279781031942) (lf 13422878792) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396149973103861798) (lf 121510330785941) (lf 2056403)) (node (node (lf 4228128799) (lf 138549740404776) (lf 4228128799) (lf 4228128799)) (lf 8389107741) (lf 8191345281055680184474) (lf 3187075)) (node (node (lf 88858040197222780681601030) (lf 16644751446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55531042054213) (lf 141302345490653) (lf 3506485))) (node (node (node (lf 663569) (lf 3441023) (lf 663569) (lf 663569)) (lf 16040452267) (lf 5436465223) (lf 110016382146554406048989228)) (node (node (lf 48932092846103) (lf 16912449543) (lf 48932092846103) (lf 48932092846103)) (lf 31339772813337) (lf 122609976631495) (lf 17114816731)) (node (node (lf 12819095703) (lf 102266795671606) (lf 12819095703) (lf 12819095703)) (lf 4228341807) (lf 139103322218715) (lf 3244301)) (node (node (lf 57727112241189) (lf 17047486590) (lf 57727112241189) (lf 57727112241189)) (lf 98531217821735768159698950) (lf 876645) (lf 3473729))))) (node (node (node (node (node (lf 286725) (lf 3375433) (lf 286725) (lf 286725)) (node (lf 89464347826477860678582280) (lf 16912449636) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 118211393151171) (lf 843811)) (node (node (lf 1204243) (lf 1105925) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 7449862223) (lf 131957301805228)) (node (node (lf 101715631349911) (lf 12080021521) (lf 101715631349911) (lf 101715631349911)) (lf 3825639449) (lf 999917878962176150) (lf 68726792364093)) (node (node (lf 2214846489) (lf 15033876534) (lf 2214846489) (lf 2214846489)) (lf 8523341871) (lf 139103053766861) (lf 3211535))) (node (node (node (lf 1122437) (lf 3539285) (lf 1122437) (lf 1122437)) (lf 58827831877675) (lf 114912455614661) (lf 1071984270166769830)) (node (node (lf 29138736029715) (lf 14228168788) (lf 29138736029715) (lf 29138736029715)) (lf 12148170915) (lf 12396576851988690042896) (lf 140203907735727)) (node (node (lf 10404368998033204142098) (lf 98966247473176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1414164371881812010) (lf 123709622509721) (lf 210015244632126)) (node (node (lf 12013854883) (lf 138550948364346) (lf 12013854883) (lf 12013854883)) (lf 1144019321196298398) (lf 69825364451407) (lf 3244315))) (node (node (node (lf 368657) (lf 3514795) (lf 368657) (lf 368657)) (lf 4094009381) (lf 58829979639883) (lf 128108608430249)) (node (node (lf 7822122132367603810436) (lf 16912523388) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996995733) (lf 14430134467) (lf 132507192107217)) (node (node (lf 10805813403) (lf 100066832859176) (lf 10805813403) (lf 10805813403)) (lf 4094124085) (lf 1558297154291458074) (lf 141304359002337)) (node (node (lf 99517413531813) (lf 126458065109076) (lf 99517413531813) (lf 99517413531813)) (lf 14161584323) (lf 140202699612367) (lf 3506473))) (node (node (node (lf 9961593105864873607174) (lf 3187075) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 14832738507) (lf 62129722712141)) (node (node (lf 118209782145171) (lf 1835015) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091751) (lf 972894631594852500) (lf 141303956185273)) (node (node (lf 4228112407) (lf 116560312827956) (lf 4228112407) (lf 4228112407)) (lf 139100906021037) (lf 1810525) (lf 3285391)) (node (node (lf 100617059377319) (lf 126458467762266) (lf 100617059377319) (lf 100617059377319)) (lf 117111747322053) (lf 123709890961617) (lf 3473719)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 101716705222823) (lf 138553901154406) (lf 101716705222823) (lf 101716705222823)) (lf 7896134315035445444742) (lf 7315693605)) (node (node (lf 1234000593027235859) (lf 10201636888) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 7583703085) (lf 14966989007) (lf 69826572574827)) (node (node (lf 101715631349897) (lf 14227767313) (lf 101715631349897) (lf 101715631349897)) (lf 101717107974297) (lf 1777753) (lf 1711436585126035516)) (node (node (lf 123705863954585) (lf 131953610063926) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705567) (lf 123709890928797) (lf 3326223))) (node (node (node (lf 188423) (lf 3473751) (lf 188423) (lf 188423)) (lf 96218878664867) (lf 128107132035271) (lf 57731273498665)) (node (node (lf 29139004497941) (lf 1835141) (lf 29139004497941) (lf 29139004497941)) (lf 12282388627) (lf 132506252353743) (lf 1144046262788341934)) (node (node (lf 120407194820755) (lf 116558433779736) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648923) (lf 136904298930389) (lf 141304358887615)) (node (node (lf 29139809902627) (lf 119860189937736) (lf 29139809902627) (lf 29139809902627)) (lf 4228358177) (lf 12913148743045081579550) (lf 3211553))) (node (node (node (lf 630789) (lf 3424613) (lf 630789) (lf 630789)) (lf 15906218155) (lf 120410282221763) (lf 1117024664621465800)) (node (node (lf 47830433718291) (lf 11274616839) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163571364) (lf 8043744303020015894674) (lf 141303419363505)) (node (node (lf 10805813397) (lf 117659019165736) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 122610379350171) (lf 141304224751857)) (node (node (lf 810742502202318980) (lf 139652204838996) (lf 810742502202318980) (lf 810742502202318980)) (lf 945866985711370435) (lf 9371954918371161194702) (lf 3260715))) (node (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (lf 91277957943850287122169894) (lf 15906513101) (lf 68726792478765)) (node (node (lf 7896026202252887867526) (lf 15435874311) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 855785096552530070) (lf 52232775720983) (lf 140754200363192)) (node (node (lf 10805829787) (lf 12080414772) (lf 10805829787) (lf 10805829787)) (lf 851282596235411612) (lf 68725718605853) (lf 3449251)) (node (node (lf 127005338427555) (lf 139652607492186) (lf 127005338427555) (lf 127005338427555)) (lf 954875284410613892) (lf 9445746397716005191888) (lf 3391803)))) (node (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 101716705222821) (lf 16912449642) (lf 101716705222821) (lf 101716705222821)) (lf 44535120453701) (lf 131407277777095)) (node (node (lf 14161191059) (lf 12080685108) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 16040714443) (lf 69826438324327)) (node (node (lf 7969822190145161576584) (lf 819217) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 48933972287513) (lf 1153060609606910172)) (node (node (lf 2617548835) (lf 109963645616186) (lf 2617548835) (lf 2617548835)) (lf 105015911309471) (lf 139103053717661) (lf 3277079))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (lf 95669055742114) (lf 128106595131529) (lf 62129454227497)) (node (node (lf 99516071190675) (lf 15436128358) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 8265082710607389065360) (lf 62129856946225)) (node (node (lf 981871590655615122) (lf 10201366552) (lf 981871590655615122) (lf 981871590655615122)) (lf 102816351084699) (lf 136903762026649) (lf 140203773386943)) (node (node (lf 55528894308389) (lf 13422641224) (lf 55528894308389) (lf 55528894308389)) (lf 1441185969646010416) (lf 123710025195679) (lf 3211559))) (node (node (node (lf 1679533) (lf 3285391) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 1679437) (lf 7449976939)) (node (node (lf 47832446984211) (lf 12214255623) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 1531274456747122708) (lf 8892402629997261095088)) (node (node (lf 14832345237) (lf 126455112319016) (lf 14832345237) (lf 14832345237)) (lf 4094074909) (lf 122610245001371) (lf 1157564759124410608)) (node (node (lf 56628540153895) (lf 126458199326806) (lf 56628540153895) (lf 56628540153895)) (lf 55531042021443) (lf 9371954918370892693662) (lf 3391797))) (node (node (node (lf 139273) (lf 3359103) (lf 139273) (lf 139273)) (lf 16040468655) (lf 8707854109071898132676) (lf 68727060930637)) (node (node (lf 18143619768329) (lf 16107044871) (lf 18143619768329) (lf 18143619768329)) (lf 1515577) (lf 1540282755446259734) (lf 17114833147)) (node (node (lf 10671579287) (lf 16644472884) (lf 10671579287) (lf 10671579287)) (lf 1135011022027194524) (lf 12839492372788972978204) (lf 3383707)) (node (node (lf 8486322024707295297670) (lf 16107962480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 47834058006599) (lf 9445746397715736690848) (lf 3375425)))) (node (node (node (node (lf 73733) (lf 3375445) (lf 73733) (lf 73733)) (node (lf 8560081976655523119240) (lf 139654083887216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754491495030974873608) (lf 130857454854342)) (node (node (lf 12013756563) (lf 12483338298) (lf 12013756563) (lf 12013756563)) (lf 1080961229026295952) (lf 8781650092566125297862) (lf 140203907735783)) (node (node (lf 50031738724379) (lf 1187946) (lf 50031738724379) (lf 50031738724379)) (lf 833265998702641304) (lf 136903762043093) (lf 1153060608667254972)) (node (node (lf 11208532131) (lf 15033909306) (lf 11208532131) (lf 11208532131)) (lf 140200551833775) (lf 9298167940976408625308) (lf 3473689))) (node (node (node (lf 6198790635083801870468) (lf 3277149) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234859) (lf 8560262138234951729288) (lf 132506789404873)) (node (node (lf 99516339658901) (lf 16107217008) (lf 99516339658901) (lf 99516339658901)) (lf 1387139475112755220) (lf 14698586323) (lf 13577312605488510795824)) (node (node (lf 4093911069) (lf 16644243480) (lf 4093911069) (lf 4093911069)) (lf 9224227824150619963546) (lf 8265118743802991411352) (lf 1153061708313116862)) (node (node (lf 88255274414894044026257412) (lf 117661971955796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1441184869865881632) (lf 140202833862863) (lf 3375401))) (node (node (node (lf 647185) (lf 3457393) (lf 647185) (lf 647185)) (lf 3288719403) (lf 7315628109) (lf 13355938164705535279146)) (node (node (lf 100615985504407) (lf 14227767303) (lf 100615985504407) (lf 100615985504407)) (lf 1396149973103861782) (lf 121510599237829) (lf 2056371)) (node (node (lf 6375612447) (lf 139649252048936) (lf 6375612447) (lf 6375612447)) (lf 68723570810909) (lf 9224371956933029675162) (lf 3195139)) (node (node (lf 88859811120685952352403462) (lf 138552827412566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55531042086981) (lf 123710025179345) (lf 3522869))) (node (node (node (lf 1187977) (lf 3473791) (lf 1187977) (lf 1187977)) (lf 12819226791) (lf 6376005711) (lf 139104396091597)) (node (node (lf 48930482233365) (lf 16912539772) (lf 48930482233365) (lf 48930482233365)) (lf 3825655849) (lf 122609976631447) (lf 17114816699)) (node (node (lf 14966579351) (lf 109963377180726) (lf 14966579351) (lf 14966579351)) (lf 4228341791) (lf 123709890977949) (lf 3260685)) (node (node (lf 57727649128487) (lf 15435874404) (lf 57727649128487) (lf 57727649128487)) (lf 127007083520195) (lf 827459) (lf 3522881))))) (node (node (node (node (node (lf 548869) (lf 3408201) (lf 548869) (lf 548869)) (node (lf 89464347826477860678565896) (lf 17046683748) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127007486173379) (lf 876611)) (node (node (lf 1543675923) (lf 139269) (lf 1543675923) (lf 1543675923)) (lf 3288719401) (lf 100949364644900102929465414) (lf 138554371571884)) (node (node (lf 101715094462601) (lf 12080783412) (lf 101715094462601) (lf 101715094462601)) (lf 31339638497305) (lf 972895731106496662) (lf 208915598770268)) (node (node (lf 2214830105) (lf 12214632502) (lf 2214830105) (lf 2214830105)) (lf 8523341855) (lf 139103053766813) (lf 3244303))) (node (node (node (lf 1220741) (lf 3359063) (lf 1220741) (lf 1220741)) (lf 58827831861283) (lf 128106595147973) (lf 130857387475110)) (node (node (lf 46730922074131) (lf 14362001413) (lf 46730922074131) (lf 46730922074131)) (lf 12148170899) (lf 123709085573325) (lf 140203773452495)) (node (node (lf 120407194837147) (lf 100065759117336) (lf 120407194837147) (lf 120407194837147)) (lf 1414164371881811994) (lf 136903762043081) (lf 210015244501054)) (node (node (lf 12013887651) (lf 139650460008506) (lf 12013887651) (lf 12013887651)) (lf 1144019321196232862) (lf 69825364451359) (lf 3277083))) (node (node (node (lf 630801) (lf 3342691) (lf 630801) (lf 630801)) (lf 11879686315) (lf 58829979607107) (lf 136905372803273)) (node (node (lf 7822230220957683957892) (lf 17046683653) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447589) (lf 14430134419) (lf 132507192107185)) (node (node (lf 10537361557) (lf 102265856147496) (lf 10537361557) (lf 10537361557)) (lf 8389107771) (lf 1558296054712582170) (lf 141304358969585)) (node (node (lf 774711505958748292) (lf 14227947604) (lf 774711505958748292) (lf 774711505958748292)) (lf 13624729795) (lf 140202699612319) (lf 3522857))) (node (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 15906480331) (lf 62129722712109)) (node (node (lf 118209782210711) (lf 1835143) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 990909030104334484) (lf 141303956054201)) (node (node (lf 6375596055) (lf 117659824472116) (lf 6375596055) (lf 6375596055)) (lf 139100906021021) (lf 51133398294605) (lf 3326211)) (node (node (lf 127005338443943) (lf 14630600794) (lf 127005338443943) (lf 127005338443943)) (lf 7822338331541218279556) (lf 141302345474265) (lf 3506487)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 139653412798566) (lf 128104984289447) (lf 128104984289447)) (lf 8486430125394151096454) (lf 13134568226422339960868)) (node (node (lf 10134659219) (lf 11274616837) (lf 10134659219) (lf 10134659219)) (lf 7583703081) (lf 16040730831) (lf 69826572574823)) (node (node (lf 7969714099905612644488) (lf 14630469649) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297269) (lf 48934106603593) (lf 1711436585126035516)) (node (node (lf 725166411895472272) (lf 16644489270) (lf 725166411895472272) (lf 725166411895472272)) (lf 69823216672815) (lf 139103322218701) (lf 3490067))) (node (node (node (lf 319495) (lf 3490135) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 114912455614601) (lf 62129454243881)) (node (node (lf 46731190542357) (lf 819205) (lf 46731190542357) (lf 46731190542357)) (lf 12550824099) (lf 123709085556937) (lf 1080995317645164718)) (node (node (lf 120409073901723) (lf 117657945423896) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 123709622493337) (lf 141304358756543)) (node (node (lf 55528894275619) (lf 15034024008) (lf 55528894275619) (lf 55528894275619)) (lf 4228259873) (lf 123710025195735) (lf 3277089))) (node (node (node (lf 9887797121271134814212) (lf 3539301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686309) (lf 120410416439491) (lf 1117024664621465768)) (node (node (lf 30238650343447) (lf 11275395112) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163571348) (lf 1744981) (lf 132507191877809)) (node (node (lf 12684894365) (lf 119858042454056) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 121510733439131) (lf 141304224751841)) (node (node (lf 1368103) (lf 119861129461846) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 8265145767599913156766) (lf 3309867))) (node (node (node (lf 1695903) (lf 3441021) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 14832738501) (lf 68727060930661)) (node (node (lf 7896026205551422750854) (lf 15436144742) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 828762948696850582) (lf 1540282755513507910) (lf 140754200232120)) (node (node (lf 10805829783) (lf 126455917625396) (lf 10805829783) (lf 10805829783)) (lf 1135011022429913260) (lf 68725718556749) (lf 3482023)) (node (node (lf 127005875298467) (lf 1835108) (lf 127005875298467) (lf 127005875298467)) (lf 954875284611965060) (lf 8302034753247350751392) (lf 3440955)))) (node (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (node (lf 101716168319113) (lf 17046683754) (lf 101716168319113) (lf 101716168319113)) (lf 57729796874311) (lf 131407277777063)) (node (node (lf 10403111059) (lf 12214255621) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 14966972615) (lf 69826438324303)) (node (node (lf 7969822190145161560200) (lf 1187940) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280873) (lf 1549287205854937160) (lf 1153060609606910140)) (node (node (lf 2885984291) (lf 116560715481146) (lf 2885984291) (lf 2885984291)) (lf 140200551866551) (lf 9298167940976811344076) (lf 3375385))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (lf 102266259726498) (lf 8560262142083443769540) (lf 57731139051561)) (node (node (lf 117108257235091) (lf 868357) (lf 117108257235091) (lf 117108257235091)) (lf 11363464596172608667668) (lf 8855378520966094717072) (lf 62129856716849)) (node (node (lf 2214830107) (lf 126454038577176) (lf 2214830107) (lf 2214830107)) (lf 7010609527555859234970) (lf 136904298930377) (lf 1153061709118554334)) (node (node (lf 55528894341157) (lf 131954818023496) (lf 55528894341157) (lf 55528894341157)) (lf 1441185969646010400) (lf 123710025162959) (lf 3227943))) (node (node (node (lf 918828892453732484) (lf 3375473) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 5167996997) (lf 61030211084331)) (node (node (lf 47832447049751) (lf 12214919222) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 1531272257522401300) (lf 9445818464106941382832)) (node (node (lf 14832607389) (lf 11275157544) (lf 14832607389) (lf 14832607389)) (lf 8389107765) (lf 120410684874907) (lf 1157564759124345056)) (node (node (lf 56628540137507) (lf 14362165334) (lf 56628540137507) (lf 56628540137507)) (lf 46734412161093) (lf 9371950412022486253726) (lf 3424565))) (node (node (node (lf 270353) (lf 3383707) (lf 270353) (lf 270353)) (lf 11745452199) (lf 1695823) (lf 68727060930605)) (node (node (lf 31338296188951) (lf 16107233392) (lf 31338296188951) (lf 31338296188951)) (lf 3825655861) (lf 119311441748167) (lf 16980599003)) (node (node (lf 12819095707) (lf 138550545711156) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 123709890978005) (lf 3178765)) (node (node (lf 1384489) (lf 2031840) (lf 1384489) (lf 1384489)) (lf 56630687899719) (lf 9445746396616225063072) (lf 3408193)))) (node (node (node (node (lf 172037) (lf 3391829) (lf 172037) (lf 172037)) (node (lf 8560118005452542083208) (lf 16913465468) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 99135754527523827993837576) (lf 130857454854310)) (node (node (lf 14161240211) (lf 13422362629) (lf 14161240211) (lf 14161240211)) (lf 1080961228892078224) (lf 1712209) (lf 132507192058063)) (node (node (lf 50031738740763) (lf 16107044881) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 119311441764505) (lf 2089087)) (node (node (lf 11476967587) (lf 12483067962) (lf 11476967587) (lf 11476967587)) (lf 140200551833759) (lf 1826911) (lf 3490073))) (node (node (node (lf 7379382255801213173892) (lf 3342685) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703013) (lf 8560262142083443769480) (lf 132506789404841)) (node (node (lf 117110136316053) (lf 2031621) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608667668) (lf 14295916739) (lf 13577312605488242360368)) (node (node (lf 6241394717) (lf 138548666662936) (lf 6241394717) (lf 6241394717)) (lf 9224218816401005428890) (lf 1794139) (lf 1148555359906676926)) (node (node (lf 95119098552483) (lf 119860995244116) (lf 95119098552483) (lf 95119098552483)) (lf 614467) (lf 140202833862815) (lf 3408169))) (node (node (node (lf 647175) (lf 3482023) (lf 647175) (lf 647175)) (lf 3288719399) (lf 100344827939109294114947140) (lf 1941613)) (node (node (lf 118208171548823) (lf 14228185172) (lf 118208171548823) (lf 118208171548823)) (lf 1396146674501730326) (lf 121510330671253) (lf 1728691)) (node (node (lf 2080595991) (lf 100067638165556) (lf 2080595991) (lf 2080595991)) (lf 103916399665325) (lf 9224371956933029609626) (lf 3219847)) (node (node (lf 96218610196643) (lf 139652339056726) (lf 96218610196643) (lf 96218610196643)) (lf 97926681079912863791333380) (lf 141302345490649) (lf 3359031))) (node (node (node (lf 1319057) (lf 3506559) (lf 1319057) (lf 1319057)) (lf 16040452263) (lf 7449747535) (lf 139104396091565)) (node (node (lf 84628054252196339615170568) (lf 10200743953) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3825655833) (lf 118211661586583) (lf 16846119099)) (node (node (lf 14966841503) (lf 116560447045686) (lf 14966841503) (lf 14966841503)) (lf 8523341883) (lf 121510733455565) (lf 3293453)) (node (node (lf 89462576903014139050622984) (lf 868452) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 118211393167559) (lf 827427) (lf 3547567))))) (node (node (node (node (node (lf 286727) (lf 3424585) (lf 286727) (lf 286727)) (node (lf 101716168335525) (lf 15435907174) (lf 101716168335525) (lf 101716168335525)) (lf 127008023044291) (lf 876579)) (node (node (lf 1812111379) (lf 1187845) (lf 1812111379) (lf 1812111379)) (lf 62125695688745) (lf 14027448523) (lf 1957999)) (node (node (lf 119307280507017) (lf 12214255633) (lf 119307280507017) (lf 119307280507017)) (lf 3825541145) (lf 999917878962077846) (lf 208915598770236)) (node (node (lf 10625473221738958618640) (lf 126456051843126) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 69823216705591) (lf 123709890928845) (lf 3260687))) (node (node (node (lf 1351813) (lf 3408215) (lf 1351813) (lf 1351813)) (lf 10994520702001000833058) (lf 110514274869385) (lf 1908841)) (node (node (lf 46731190509587) (lf 14630469637) (lf 46731190509587) (lf 46731190509587)) (lf 12550856883) (lf 123709085573321) (lf 140203773452463)) (node (node (lf 120409073885339) (lf 102264782405656) (lf 120409073885339) (lf 120409073885339)) (lf 1414163272302936090) (lf 119311441666201) (lf 1720444884026638398)) (node (node (lf 801734203301724323) (lf 116561655005256) (lf 801734203301724323) (lf 801734203301724323)) (lf 1144019320927797406) (lf 69825364418639) (lf 3522847))) (node (node (node (lf 237573) (lf 3375461) (lf 237573) (lf 237573)) (lf 11611234469) (lf 12175328513094859710530) (lf 136905372803241)) (node (node (lf 1237015) (lf 10200743943) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 14698569923) (lf 132507192074449)) (node (node (lf 12684861595) (lf 109962437656616) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 1558297154224209946) (lf 141304358969569)) (node (node (lf 810740302977712260) (lf 131955623329876) (lf 810740302977712260) (lf 810740302977712260)) (lf 14161600707) (lf 140202699579599) (lf 3195179))) (node (node (node (lf 1433735) (lf 3375485) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 14027432133) (lf 68726792478821)) (node (node (lf 6715326495144419672198) (lf 819207) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107859607) (lf 990910679573102740) (lf 136904835801273)) (node (node (lf 6375858207) (lf 119858847760436) (lf 6375858207) (lf 6375858207)) (lf 139100905971885) (lf 68725718605909) (lf 3350935)) (node (node (lf 127005875314855) (lf 131956025983066) (lf 127005875314855) (lf 127005875314855)) (lf 918844288368394372) (lf 123709890961569) (lf 3522871)))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 101716168335497) (lf 16107044970) (lf 101716168335497) (lf 101716168335497)) (lf 8486466157489704943750) (lf 1892455)) (node (node (lf 10403094675) (lf 11275378728) (lf 10403094675) (lf 10403094675)) (lf 97318524526761) (lf 13893198023) (lf 69826572574799)) (node (node (lf 7969822190145161576596) (lf 1835025) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297257) (lf 48934106603545) (lf 141304224768221)) (node (node (lf 1008894837821505680) (lf 138550679928886) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 69823216672799) (lf 139103322218653) (lf 3211543))) (node (node (node (lf 581639) (lf 3539287) (lf 581639) (lf 581639)) (lf 102815948431523) (lf 128107132035269) (lf 57731273269289)) (node (node (lf 46732801155093) (lf 1089636) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 132506252353741) (lf 1144046262788145326)) (node (node (lf 120409073868947) (lf 119856968712216) (lf 120409073868947) (lf 120409073868947)) (lf 105015911276699) (lf 136903762026697) (lf 140204578824415)) (node (node (lf 29140078370853) (lf 13422592072) (lf 29140078370853) (lf 29140078370853)) (lf 4094042145) (lf 123710025195727) (lf 3178789))) (node (node (node (lf 1417373) (lf 3391851) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 113263389532354) (lf 1080992019110232232)) (node (node (lf 47830836387863) (lf 12080021511) (lf 47830836387863) (lf 47830836387863)) (lf 828761849185206420) (lf 1531274456747122756) (lf 9445818464107210014928)) (node (node (lf 14832378013) (lf 15033761832) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 138003542139035) (lf 141304224686305)) (node (node (lf 30239321546787) (lf 15034138710) (lf 30239321546787) (lf 30239321546787)) (lf 46734143692867) (lf 9371954918371161194654) (lf 3457327))) (node (node (node (lf 1695919) (lf 3473789) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 15906480325) (lf 62129722662989)) (node (node (lf 1253401) (lf 868359) (lf 1253401) (lf 1253401)) (lf 855785096552431766) (lf 1540282755513507862) (lf 136904768684216)) (node (node (lf 12819112095) (lf 12080463924) (lf 12819112095) (lf 12819112095)) (lf 1135011022429913244) (lf 68725718556701) (lf 3514795)) (node (node (lf 127005875364007) (lf 15436873830) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 9445746397716005191840) (lf 3522875)))) (node (node (node (node (lf 873787397950718084) (lf 3211601) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128105521160357) (lf 16644964464) (lf 128105521160357) (lf 128105521160357)) (lf 48933703852101) (lf 128108608413863)) (node (node (lf 12013723795) (lf 12214902838) (lf 12013723795) (lf 12013723795)) (lf 797232803100295312) (lf 16040714439) (lf 69826438324271)) (node (node (lf 1269787) (lf 15435874321) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 123709622509781) (lf 1153060609606779068)) (node (node (lf 319523) (lf 117660227125306) (lf 319523) (lf 319523)) (lf 140200551866543) (lf 8265136760400524181660) (lf 3408153))) (node (node (node (lf 1630343) (lf 3440987) (lf 1630343) (lf 1630343)) (lf 3288703019) (lf 7969930299079227113608) (lf 62129453998121)) (node (node (lf 117108525670547) (lf 1089642) (lf 117108525670547) (lf 117108525670547)) (lf 1387141674337476644) (lf 8855446076609906966672) (lf 13577312605488510992464)) (node (node (lf 1946378261) (lf 10201415704) (lf 1946378261) (lf 1946378261)) (lf 9224227824150620029098) (lf 136904298930329) (lf 1153061709118554302)) (node (node (lf 88253503491431971867082756) (lf 138551887888456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441185969645944864) (lf 140202833862871) (lf 3260711))) (node (node (node (lf 253969) (lf 3408241) (lf 253969) (lf 253969)) (lf 15906349229) (lf 6241787981) (lf 7315742763)) (node (node (lf 84023517438318590189256710) (lf 12483354682) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638307581975) (lf 1531274456545656852) (lf 9445818463007429755056)) (node (node (lf 2214846491) (lf 131952670539816) (lf 2214846491) (lf 2214846491)) (lf 8389107757) (lf 9224371956933029675210) (lf 3162371)) (node (node (lf 56628540203047) (lf 131955757547606) (lf 56628540203047) (lf 56628540203047)) (lf 55530505183301) (lf 123710025212121) (lf 3473717))) (node (node (node (lf 401425) (lf 3408255) (lf 401425) (lf 401425)) (lf 12819226795) (lf 5436465227) (lf 68726792429613)) (node (node (lf 48930482233367) (lf 2031751) (lf 48930482233367) (lf 48930482233367)) (lf 31339772813353) (lf 122610110881991) (lf 16980598971)) (node (node (lf 14966579355) (lf 139650057355316) (lf 14966579355) (lf 14966579355)) (lf 4228341815) (lf 123709890977997) (lf 3195149)) (node (node (lf 26940786663461) (lf 16913268860) (lf 26940786663461) (lf 26940786663461)) (lf 56630687948871) (lf 843877) (lf 3440961)))) (node (node (node (node (lf 303109) (lf 3424597) (lf 303109) (lf 303109)) (node (lf 8560118009301034123400) (lf 139654889193596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 99135754527527676485877768) (lf 1071984270166769830)) (node (node (lf 7748434236364146507923) (lf 13422862408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 62127843434569) (lf 132507192058031)) (node (node (lf 50031738707987) (lf 16912449553) (lf 50031738707987) (lf 50031738707987)) (lf 34638710399003) (lf 123709622509769) (lf 69826438225983)) (node (node (lf 12013838499) (lf 12483117114) (lf 12013838499) (lf 12013838499)) (lf 860289795624386718) (lf 52232909938767) (lf 3162395))) (node (node (node (lf 7379454313395251101828) (lf 3318163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094042157) (lf 8560262142083443753096) (lf 136904835915977)) (node (node (lf 117110136348821) (lf 2031749) (lf 117110136348821) (lf 117110136348821)) (lf 101716973740197) (lf 14295916691) (lf 13577312604388730732592)) (node (node (lf 6241361941) (lf 139648178307096) (lf 6241361941) (lf 6241361941)) (lf 9224227823600260169882) (lf 52233044189211) (lf 141304359002361)) (node (node (lf 99517145063587) (lf 15034122324) (lf 99517145063587) (lf 99517145063587)) (lf 13356277955) (lf 122610245099727) (lf 3424553))) (node (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (lf 7449485359) (lf 14027432139) (lf 62129722712165)) (node (node (lf 118209782161559) (lf 14362001415) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579666835849238) (lf 990910679573217476) (lf 16778936498)) (node (node (lf 4228112411) (lf 102266661453876) (lf 4228112411) (lf 4228112411)) (lf 103916399665309) (lf 9224362949183415074970) (lf 3227907)) (node (node (lf 100616656707747) (lf 15034171482) (lf 100616656707747) (lf 100616656707747)) (lf 117111478853827) (lf 123710025179297) (lf 3408183))) (node (node (node (lf 1450129) (lf 3539327) (lf 1450129) (lf 1450129)) (lf 16040583343) (lf 7449731147) (lf 138554573168844)) (node (node (lf 84628054252200188107210760) (lf 10201735192) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772715033) (lf 122609976533143) (lf 1144052860663316666)) (node (node (lf 8191210140627843104918) (lf 117659958689846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228309023) (lf 139103053766869) (lf 3326221)) (node (node (lf 89464347826477860678582308) (lf 16107044964) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127007486189767) (lf 876647) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p1866941 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x227429286e915571d444544a91803e006c1008a878f761dcc3ee82d894b7149437447b78fb622440fd88b10c821eda3edc01f003a0aec16c8a3f0fa11ede54687b58a4222a23c9c59d0a050fde25c851704cb16dc28142618b8e172403841d98d0e1872002c0c7000a099406881d9112a22340e6837505de0c3c45e41d9818e057407a80f7000a099406882610c4e225444681cd003e007445e830f15020bbc1768891054e1bac44c8343056a07643e888b10ee6187443986870e561c8c4624261912a22340e6801f003a22f41878a8105da0bbc44882a706ea22641a182b50fa61da4402826103b222c2130ca930042006c3208a2507de0fec20e889c83b3011c442801f003a000c0008881056a1f443b987e9104a0c8c13081d90f661ed43ae87610f421e1409183f700c51d8e3b887da84cb001444681cd01ea05740638047000600044408a5b112a03643c7879315561d743b188910f421edc09081d904ca098453e87d10ee61fa45484a5b950e2294002888d01ea0b5c45e8627039a296c4588a71113a22b431888b9115229de2908a7694b7189c52d4aad8b921a8c0384aab853e0c241764a87914a001444681cd01ee03d445e8a8715531904553c8ad0bee22c2552c76f10412a8e26a82bb1543208454fc8430fb12a764028a9990d62072543c8a90a4207ec4588a71113a2a344488021003e007400d82bb0fa61da44028a8708392a3618a86ee94b722a429086ef0dd20c543a687510e8e224446088b9118a0d543468a650e45184643a887283f717dc4564005839a03dc07a815d018e07ec00286270c22034444a88bd153211d40e68a811122045c4438047110a007c00e801900022204546889902420a9c3d082f10eba0dd41ca8783118a018c13388a90e4621cc3b987d1056a0d041aa88c10e9a1bdc38b833d0e2a163c2388a5a951b2a04546889095332a044488a7f11322a361a18a8d11521f443ec87730ede1fa44108a9906452a6e29586e89533008400e837d118a1d1c54bc6e9152b14ac26a88a09527220c00c82ab0552005a547c8850006220403181db0f0a217c3da4611800a07ec0e680f502ba031c02388850002220445288bd0c22225406c8a810f1e1e443c988910eba1d843b187a10f0a1edc0908a7d0fa21dcc3f48a8f00c60994548c34306452a3e001888100c2076c536c62b115918460e688bd03a629b4458400583f6073407a815d018e007c00d800501a2225445e8611040a1ef43b487d3151b2a04545ca7d112118460e68895075a097402388850002220430880630f061d743d08121075e2a2c544c323150b1dcc3f4461188ea29fc308889894ff0a9c1788a75910e220c1c9839100e100160fd81cd01ea05740638047003e006c0008881000a225406c878f0eba1e8409088bd1502224453e87d30ed21ef453a820494fb007c00e82ba94eb0734308c3af15161dcc1d6861094e710045394005839a03dc07a815d03a6074453e80048c231fa41d783228b3f0aec4484321883a1dbc40541fb839a09840fd859f03a6184444a815d044e0c8407a80c714fd167e0fd815d04c2089c19081cd01ee03d40638047110a007c00e8003000222044588a75112a076c3d987b50f6e1d743b087630f421e143c9812300c603642cf8a7f0c4e22f45408891056a1f443b9882515112a0e414886110f129fe00f801d003608143de87690fa62a0a53ac8b1039a03dc07a80d1114a001445e8a6d94e2227431a88ac900310043104005914a22c44428021003e006c0028881040a1f0c3b7880b14ea2274537841d00c60fe43c287cb90be20020fdc15d04c2089c19081cd01ee03d40638049008e22140018001110207ec3e5812314fe225453688a5150a2a2c3b9882507ee018c3c1875d0f8e17fc11443f78b3e0fdc2764a8b803e00743e88a83856a2a0c4484a85912a09840e68885003e007400188811162076c3da87610f0a018c2cf88bd1502224415a87d10fa61dcc3b48825100a2a1431f8a8989da2a1e1f7862094db098402480030002220427480d90f1e1e4c3ae87630f8e1edc5368228950b29bc44e4a738972146428244d189a22282537c021003629ca3e5c2610092000c3d087a50eba1d8c3d987cb045229fc5374a83917a2a0614f830d05d929fe06881d314fb229445888bd14f70a3445488b90a4229e631c8a778ea21ba253aca71117929ce20e8479084129c6200863f0c4129be001888114db17fc0ed42278092011c00180010242089c3d288530f9529ae1a582b694d31d1c29b86ec94af118c52b4a678972146c2814a6590e621e43b9876b0fa21fcc3f082b9076a03c416d4a5f892e297a531c6a7092e01c2530c1e10c82188252fc27f00e129763a2873494b7092c02a4a5990ea1eea52bc4650e25295636e832b0ab5294e116833a94a30e641cb807083af1a843a0873483ab07540eb8a3194620022527c12f0ab5293606882da949329244124a4b8ed21f4c15c4a498ee6206a2c1c58300a9291e3c18777809a1d743bb4a458eb202a4521c75700112906004804d0eae218c3ba4a3f90ea1f7251ec3870e4528ee3368a3986aa1c1a51bc4010a0128d61ec89ac946711341e54a3180c61d6c4328782945f1e0c0314a2d8ed621b2515c4c3098a005a514c1e10c41289e06f8504944b079c3104a23837e0b3a510c0bd09c5) (q (ReplayFast.packedGroup 6 0x10544608adb118a22f432d88bd15b6045c20a88c10a16225417e8047110a000444083b5077229441a08355068a097443d8891113204843b682a10f3e1e8440987590eba20c43c180630886144c454889d0ea222e4242c28d15bd110e23a88a5117a231428588a114ce12e42ce817d0a0a0e9c1f78277067a1bf445385d1116a1d4422186950a2a22e424f84848903218c3cf4227822e089c240862f1189213e43087f68c5f073428582fd117a1ba4376859f0ee621cc31788b90e4a1c8c2ce868d14ce22c44508a710a262272317c6390c8e213c458459f803e00743dd87d10b3d120628582fd003e007445e848111822b5c1da87f50fee1da43b587d30f7e0ad444886e90dda18bc18a888c95cb1ce42db88a895c722c4324884f83a62232113c50b05fa008400e8adb118a22f457088c1044e196e3f987f50ee61da4439881d0e4a167453385031142130426b8567114d089e08b8047110a000444083b507720d041aa834504ba224444c8121044e0a843d083390eba1b6437e87830a06229c45a80630b3a1a54221872510ee1da441a884f0cb61c0c2a04ae18e9a22a256fc88d15bb19245464ad5914229d61fb88a884c3225417e8005003a006c08087950ee61f74130837514ea0b62569c17d074d29d63cc876b0fee1e543b9887302ba29d44608a5186ea221c4418047110a000444083b507720d1412e889902421e843ae878300c611d452888c5158f1c94241872284c31e543b987dd022e2b1c56a88c115ba2b4c3cc876b0fee1e5c3b487d3110e220c00f801d15ae0ad444883b506ee226437d82a10e6e1ce419f827904c12b765698adb917a2b663a388a895af0d041aa83451122226415086fb06712b5620a848115a72314568c38105b12b1e0ae82d714ea2b1c4604acf8e722b3636c8502958f1e643b587f70f2a1dcc4398117008e22140008881076a0ee41a08355068a0974448889902420a843d083390eba1bec3c188c5116a018c34a872294eb105445e87b514e92af603181230f062a5643287a094eb1e6c3b687c10f2e1da43e9801f003a1bb4374859f8c5e223418a859e8c5f189c00f801b03a60814458828d0c7222e2240c88711061bcc39b87390b92171c55e441591521d3445e40f589da1204390404b8ee621cc39240058c5e034444a800501ee03d4063804b075a0eac20a483983fa22323e7c361067110561ba88a9003e007400d88bd1586224415a87d3082a1da43a387bd118a07f41be888d11320c3c15382ea809720e4454862f01a2225400280f701ea0574063801f003a22f454a88c100962b14448841506aa0ad220ac01f00361f4c3ec87690ede1ef44108ab7114214ac37686e9061e189c110c2011119012e454804b008e221400087510e8e22e4462826b11222a04186822115920d141d78899024229d437e879f08ea229c45a87590b421a2c33088150e4a21cc43c87730ed6215441486b90d7613b420a84a284d7007c00e8355056a1f443e98ac70fa908863a388c50ea222e408b8047110a0004440829f15020c345648341068a0ebc44c812114ea0cf43d0847504421d743c180630d221c8c135887b10ba1f3a564c747118a1d4445c801f00362b2455b88a10a561bbc3138acb111a080414687c107661db43fc4acb83ce2a9a564c81b103a207c563c7730ed21dac43987f510da1c8c1d986b30e0d2a56063801f003a2a542cf874d158b008400f801d00362a0418686ed0dd614ac29a86271142227426a881d0ed21ef440282011537107444683f503ce22c241cc62f018e03d407b800501a222544548a9b118a05740258047110a008400f801d110222f45618891158a23041aa82b50fa21f4c3ea87d90ee61da43b5876f10e61fd443688210e461c941d987090b4e168412f84d500c615c43c0886310712b160638ac31122007c00e8a9505752a5e37b8338952b1d34010801d0fb21dbc4108a97111a0c3c54a86ec952f1f643b788210fa61da43de874d0042007c00e801b0402189c54b4ac3853e0c341754ac1868a1c2255fc76d0f812a6e00f801b117a1d1c55f86db0de61bec17588c111320c341878891111a29ac3e987d90ed21dbc3de882104022adc3138a9b11412afe3a3888711061ce439b85bb0b7a2af603886a7154d1ede2ff88b08c5f18bc45e88a50302031c443888311522aec46287b708552aee0ae8047000222041be8381024203643d088650f1d2abe247844e952721ac4344a7b8c221f42317c8a5117a001407a815d018e011c00088810c5e225406c878f0eba1e8409081fb111a2a4c458831d0302221c00f801d003622a43db8aaf11220aec3e987690f7a29ea557c5211106006414f8a81061a0bac0f781ed155d2a4e446860f15262314454801f003a006c2908ab911220aec3e887d30ee61da443987bd156a080431386e89573007c00d830d0dde1bb43138ab50402296652c88729527060444188a9085714843a385b70be6140c28384c309121ba4215840c83f70c3c0fd88b103ce19041768a93080e289255bc021003a135255ac7510e462ace34688b895631484187888300320a7c54082eb03c6077c557c3a5152328ac2dc8502950f146c37447b78a421d1c2db85f30a0e17bc244840108d21ba431c84b48c5f1edc446862f11622a1c00f801b14f729ec0fe462f9522189c316862f1172) (ReplayFast.packedGroup 6 0x3641538ac305d61e441788891061e1d840e6888d0f0a0ea4031877308ea011c43985151162006445445158d321c8215ec8a50f6a1f6c02582bd114222a43a888b9156e206c3b988730e461a2c45a4443861a1bba15ec8a50096031c25c8a670a0a16741f7879f113a22a43a888b90042006c39288730ee6200c20e8631115903de1868890809703dc15e804a863f04bc19f404b809622f207cc7710f89012e45280f901ee142c0638885000222040258895063e22a428a88c5109e0dd40b1838306fa036444c8791054e1d84178878500c611d45158019910e220c00c81ef03da110a28ac5151455213e28586ed061e2234553850b0dd2007c00d86270c7222e414683b9109e08123dfc8610f7d29c63928611108d28ae454850b102603bc44180190f1e227428988a10972299c28285b5081a004c1df84e309be162c060442b8f1e227218fc04b112a229407c80f7018e0004440831f02c603643c887610f0a1f6c1ba8ac31122142c442888107060df4031889908ea0a9c53f82eb039a0c3c44683a90ee621cc023842b0e41110e548807088571a3c55588b8808f16742d180470a050ea600f801d00361eec3e881fd07520ad218fc31f15b6231218fca71053e2a04186850b0dde189c0e68883003e006c00c831f111a08043dd87bf0ee61dac43987f70e4a0ed42ce83410a060b2c0cd8a2a80972294063842b00960e04221404b818e012c221c8c50a2a2a9a025c0f90a16031c025850b088510ae45280f901ee031c21583810fb510ae21587da909f213c3df442b885629c644888a90e9a1d44460826b117118be2a188a68857142c00f801b063e2234454875111720a341dc87f30fee1dcc3b588730f7e18bc102863711390c7e2858aa91519011e26088a68007000c45e40058cf610aa001c00500060af40688895018e011c1ba8ac3063e2242536ca2d0fa90c7e1ba81170606096c1a0831f06aa226446082a7152d2946565888c82bb28b440f4047818e0574002800301a2225415e80468f6f22b4336860c808f011c3d0c303060e22444468acb15011e562958ab7114108861fa84ec808f006c00e81010f361db43e088090f2a1dcc43987990ed61fdc023822111221e5c3b487d3003e0aea3aec1e70c390886010801f00362a0418681cd0dd6189c110820115362272275ca81039a2b12023c117076a0ee402388c50e7e230456b8345072a2262023c047110a000444087250e46169c2d0825f15790af60688895018e007c00e850b0a2213ac07c88bd115222743c7874d0ea21d1c3ae88c1117223141ba837d1586226444882a706aa0bac15e830f0fa622343b4828d0fea0eea3c7c6e90c7e2a9a3aec74d0ea21d1c46088b9118a1c9443987730fe60ed41dc8355051a2b7c44843798b8e089e35287348093100430d4003808e05740008881044e0b5406c878f0eba1e840908005018e22f40018375063e2b0c44880490606096e00f801d0036040415a879d0f2d01260638227117a000c1ba8ac311220004023815d11020b5406c878f0eba1e84090831f0f221d843c288a5110e220c442801f003a006c28580f9056a1f4c3b487bd00921bb4187888d06f22aec03188c508ea14544588a6d040208140e6828d05e222e436d8737155a1ce2024c003117a2aec3ed4003917a011c0ae80011102089c16a80d90f1e1d743d08121114a0014063800300921edc12d47e984f601c212dc30304b622423dbc049063a0c0c1838891111a1edc3edcad911891ede38e8ab11151012600e801b02021e5c3cc87690ed61f4c3fb8a7d1122012412dc7b5102501261da834515c22302001c04702ba0004440822705aa03643c7875d0f42048c09087910ec21e143e38005018e03e428588bd114a0124442800311021f6c409889114fa0d0c3e887d30ee61da43f488730fea0c8c1d8825b00c61edc11448318c721ba23dbc831118a14543db48318b461a543934813861a1bb23edcadb0fb623123eec79d0fe91f6e3ee8a7d0fb622440e68a808fbb221444087d10fa61dcc3b488730fea1c8c39283b90b46097c03147db8e3a142c18e8883003229f44488a8115860c3413d86ef074a05f428185071456185c0ef88b111522ae44464221803e006c313864904411e7e2008aa68f3b21ac3e947838b5a140a2cfc6110e4514562858a750a2912164358848885719f402a432190861e72130c725113a0c8443e4227912a229400280c704c2089c215837515760ddc46288990df62b6c572442b912a2294242842a8a2b228428988a9113a16dc2cf442b8a16221c44187830a2a231453a88bd1142144c37488a9113a18fc2db842b0a06141c0b786d914be1cd23c1c50b0a2a231445485b7159d145645e850b05fa110e22188a10a26145444e465b8c8a1ba228ac2d70e4a1c8c2ce850708021ba445886451565121644a82fd114a2b6c462850b117a145428988a90fb622743a888910c5e22e443987730fe612141dc4515914a22f44628515112918be55a8725116216742cfc4010a0d1456450844394ce167420ac72505af21e43b587e105b109763ee88750fe5089e4528261112a00140ae80c705ae089c12e84431179012e20a8a670dda1ba42ce804b0b3d10564508513113a105437444438a1618bc46286e9082a22742898ad4882b07345388ae284bb142c4528021003a))) (q (q (ReplayFast.packedGroup 6 0x1c1a59ec3fb0c3521a643588690e0d2cee34589c496730d043834b378cda1c1a59ac9c30bee2702340c6b90e0e2a4c42b467f8cfe014c3404b33813a1b7a598c1e705d12cbe3198880965b0e1c1924b2b83da0bc2594c051009e1a0a593c4bb0afe1c5c3c7855704ae051c52b8054874705e40be8a6687430e8c03583a0964b16a43924a7d94fa28f2591c0d10a2213c2590c28d06fa0eca58fc40b0912125c36945938b26164402a4b1d8b1a163c02a4b1b80a2014c1b54b1982fa0e9258bc7450dd12c5616782cb02a2030a589c345133d2c4623584b2961f0bec1bb82d89613191c4054a9d953a1072311cb011612111437987450d362b2c41886390e6e172427b86230fd300d43f44b0d8d462c2e1cb873696131bcc2e381d6960f0a4c35186d48cb7149432d4b05873a1ce2581c63916032bf45794aff8972146c270450982f2142257ac69b15fa2bd21e4c55b0aba0f242274afd8bee17e45034afb828e157a3c0c8630f012be61e0844e95ef00940a8800495eb1a6c579c9fb15e317fc4fe4aef804a00a42724aed872a0bc2575c73f10b92ba6333870495cf0a3435f4ae58cda0f64571c70502ba133a40fc861103d2b8615386de90972184425479990c21e6256fcabd05ea2b5a56dc355015e0c0c56ccabd156721b4554c8611551201e43088068a3314645594ad790da1f8416d47e78ffa1f9a56ac09b02612b3e0d982ba95971d0434d885c9593004c00a8ac585621b7a3fcc85b0ff12af61aa870890bb1bcc39a485b90ba216a54fc4b90a0120864108a9f05712aee1be872295731a341fa826184c21c8255bc0d105fa220c1c0889105b52ad6008801509951e163c280629133226416d4ab3897228da558c6610e092ab63fa83b49557004c09787d695531f5415c4aa78df21b7a54dc6fb0dbd2a5e25d86de95230d2c3844a8f836629fe4388763056d29f635b887390e621d442a4a7585420ce2537c0bd022929461d48708948f1c14521c3a90e4128b614f86de945702e4168491b8a520eb248ac4010c7e149421e48c58a4a1bba45ec0af057510561c08414913321e43f0c8610fc121f643e8aa5099d224641688430fc9221e1fa83d909da292426742018402134a442c28d0405209628780af09a62a84412488381a213ba412c2f305711dce40d80d10ee62094277484990920ae2440c28d0d71213e1878782909307f43e848398d161c82414c4c90261207618782ec90170c54375480983da18923fdc1ed0c411f6e37a85790e2d1f5e22785608ee31dc43fd47d38df61cda3e2ca2d10951f0e186829f05951f0606887b786ee0b6a3dac6670e0d1d6e432875a8f43291c03140ab81560ae23cfc0af09a91dd63ba804c8f3716742f84797815e134a3acc75914851e5605782b8888b246c2fc8914844b088c11285430a82046c08f8445088229021b7c3c108c20faa1b6c36f009e0db23c7c4bb0ab51e2e38b87150b2600123c1c1e7043d1dbe34f81eb0c390fde20483f68edb11c402a858f0d090496092855887cb11b41f2476b93da14844e847698ed226b429089a88ed3149429a89ce8ecf11b41f5462f8c5e1d9c4a38633135d1d9e31b863112a11d8634f86d48c5f18bc4ff469993ba146c4e5462f936a18d44ab45838b0a160a275c3ff0c35134634d861a894b1b5c13986ce88eb077c176442b90ba20221fbc69d0c350ebe0f682ec875b0c5c37643ab8e0a0ea63088866857b22b42fc88b484d70e043924261950613b212dc8611051080652484ec83fb21d441241fb851a0812000c0011179058e252847282032104001c0630ece1e2a000c00101a2225406387a1000503de25d804b8dfa1b7a001c04b018e00040688895019e03dc080801f003a22a429588a109d6000c4484101912a0404454818110262244010801f003a006c37686e90f1e0c3c313889d111a058c10287bd0f861da43b787d3103a202c15a842106aa127446085f50ac616242684163851a22e431c8aa68203006c00e81010f361db440487c1112a008400f86ed0dd21e3c1878627113a2234537841d0402081414283f5151d03de44a801f003622a43a687510e8e230445c88c501ee07ec4488ac315020c340b18375039a14ac4508ac9156e0ebc40e87690f7a07f452841fb803e007400d8355056a09ac3e9837506fa0eb43b488990f7a0a9c17582f1061e073441c41638ea222e43a688c10042007c00d8a81061a1bbc0e686271596223410087bd0ed221243db40f78e9a230400e801b02021e5c3cc879b0ed21dac3b6881d0fee1f040b188910f2a03da0b1c35504b503de00f801b15862a0414f830d06ea073437783b50c4e0d0410082cb04122232023c4c10f05000645280c700020bf4183889503f6223200cc2f30dd9000645287b50001000e15d87d90ede208455b4001818e000c02588a500020064450878f113a22a43748627156e008400e801b103620743b9876910661e5c4028101083a10840c083ef093a141c2fa859d0b5a158c3174019803e007400d84b914ce14142ce86ed01ee1db43cd87d7020222a41fb88c5008e0eac1c082b5003103de3748627097214141f780210036202420e842a808f0fbc02340d9877e1032023c6e90c4e008400d878f04c1006607b8894800322943da87db057a058c1ba88a5018e2214000888106fa0e041c18899112a) (ReplayFast.packedGroup 6 0x3d62d380f490831a2c4b747a98bfa17ec3ad448386020d0c1be87d10fb21e745428611154a1fd419283230e461c941da83b302c2098c241813505121e0400187a90eea210403a85ab015e143c269845909a92f3e4f9868b13e11e4e3ef887705b61c940638792979b0ddc4c84bcb9042134a5e4c529170d1e4650b80778d162842039c07300ee0812015c2db04ce1e440154bc790c221e25e2c3d90c192f0e2928b82978327fc34589fc868f0d1c5dfc1af056d2ef61a48bbb81620ae25dccb7d12a12ede007800b00690c9e54a87c704520c9c0438122976b00e42104bb3942217e45004b278366183257dc4910ead2bbe37a857f0e2e1c4c12b84bb15de2c9c57d815100aa295c2af808f11e12bee12b84bb0afe2bbc37a84e109ca14bc23783e700aa0f0457d46038c02180c5184bb1815e24825d7cb7113d92eb62ce80c714cd2eae5bf896a975317e44a84ba78bf228525d2c0df0a052e8e1a182b897430a341d9483781be0baa0edc2050406064c0ed42258fda20dc1128322973f05542cb4b9d937e14344d64b9b95061c825ccc77110fd2e5e146830107652e561c382da9727125c2054b918c0a08a25c7c38b07121e825c6c6390dd52e2e2fb8a0a971314cc5c3c3110dd92e1608f8a40970718fc3744845933a17e44cf47ff851a21121eec3dd00121ffa5c0c5f913a92dfe2fc896e96fb17e44aa4b6f96de27825bdc6f316f3280c2fc8a128f471d7c3d147918f221e125bbc1cd04052dd62fb89ee96e7295c1e5846f08da1c4a5b8c5f913e12dbe2fc89e494f70df442f8a7b0e49217e1a1885e96db27e44ef85a1139d2d2627183bf0a092cce245849508792cae1bb834507652c7e4c4866713092c4613c827d034d2be60f58624955718ec30d4a65806e00cc28248d9924e236449248fb92722b9c49048e591ca23de1be872491eb28543338a0491e305dc09848ed942a17e450248e9868a1ed2472c26b12f1237640685f904d923264648a0f0cce27fa46cc3870e49235e50285f71419173e03585d28b97173c03685ca91ab01a403285d291a305ec074407b85461b7a01fc07b007d2336466894305fa2482466c30705f62492464c6610cda27f2461c92f01a2260245fc4e302a6137a45dc2a5097e1b7a459c0e305d5221e00882a5110d22ae382866d12d5228e1a5866d111e227e5368706913701440984897806e00d4312489392460c444ae488f836629aa314c62912a5222e4c283111265221e05c8875859e0b3412981c490d714bc432c63f0ddd217e18081b3056d214e1bb82fb076521161bb82fb03a60b6412ec25d07651f3e37e87ce9087143444340179176005a41fc8a310bd20d644b88529067230c422482d9156210a408c8bf107d203645b88348ffb227c41947f1912620b23f7c88b10210f96459880c84db22bc3fe4187911e1fc203fc89b0fdd00c637b81868047008c0184027804e0f92038c26d00fd00fe011803e8077008c01d403d804600f2007c00f00e1003600680708017002c038401791ea005a42fc8dd002d214e46a8016908b23ec00b484391ca005a41fc8f7002d20d647880169067236400b482d91a2005a408c8c9002d203647680168ffb23a400b47f1919a005a3f7c8d7002d019e033801680cb019400b4037806e005a01ac035002d00c6018801680d301a400b40338066005a026c7f1009900263f8800880c720fc031477b90a61dea3b2c8530ec91d7e42f875e8f23217c3c847eb90ca20323e3c8650f8d1ec643287b08f4f21ac41a478d90d61faa3c4c875106505a63fe81688f0f1ff43f7408b9086022a3bfc84310591826422860888bb204422e41698f4e05a2045c78d0115018e3c480628ef71e1c031404d8efe01323bcc77900991d963bd804c80131d94004475f8ebe0022531c2f914c9075601681d494bf00dc58f4a5581362cca3e7c4c9155506e600f81b88ecf1bdc38b43f985522caa0c3c2a10f9d035e01b8a62805700ac06b407580ea061a0ddc01f037506de00f81b683b700b40ed402f805e0fe21eec02107b9128e03c84a283af1bcc0eb44b78db629521f2c247169101fe03f8b6c8103020458840d9806e0362014c02907c912d60148766881f00dc207440b806e102a206c03708190fa601483e8807f00c401f44b3810212ca14ec081096d030604084b4804b009406040c3804a030a062c02501890a5e03f8296853701fc14d418d80fe0a7203ec07d031900ee018803a832301f40c8403d806200f2431c03714bd039e01980e681d300cc07440eb806603aa0f8c03503e103b601980ec853301fc14c41cb804e072a0c7c07d031d07ce01a81f287d700a41f543e780520f9a1f6c02907d9072601381c8838b009c0e241c7804e071a3abc46115f10dbe014836e837317dc3008603001206e43ab88630f5d2db6122829896d70a9c5984b6982aa166c5b3c05306e52d96439872296c7126424586d496c31b4424686d696bf272c34989c496bb0be45264b5b877e1882430c2b70fab21843ea4b598b4226f25abc17706711e063c0806296ab092c1194b538b6e1ce2133c26904ce0b623bec04d107e1df25a8c5a109d92d3e3308706969b1b4423586d4969720e41d48ab096772cec4e3475b8eb600225a4c19d03912d1e0d181a1066d2d1643986b8968703444954b41938217e44e24b3f8752)) (q (ReplayFast.packedGroup 6 0x1f36068893e8f4b143c3cb46bf94961f7a2a3c33904920cfa279ca75067a09dc5aa448186aa0c0423cc1b310c111de1c08ad71471017e319866d051a21dc43d8a9310b6017c35f418586b206141dd405f8cda1c1c1ab8359068a1c143d2845700be11dc23c847d08f615c43ba8b2f0902216442b825b0f4e151c090808909e51e96383870506b20d5c22b881886931624389871704ae0d2402a846b0f0f17ac2fa817100f90d260a6815106911df61868a8105d202341c980e88ecb2444006800b105919e618682e883ab28fc16d82d90c02032406681d48cb30d2c2b38bca8caf05cc073416782ce28ba1f8c3f109e114fe0f3830f0439145605182b888b70034007803287e7168c28a43478a0a125406c432787b2280a131c5f9126509860d98aa2847706cc615413f8bfe270a091c5a113a101de046802480c3001c5dc405d8d1e0fcc1304007864e01dc11d826306fa0c044518913027e228c15e834b00ba0d1c09f82bd000e1fcc32c4007952215bc1a6856d0efa1f341a587070cc2159c54286110f4a0c8c1c480070451017602f805d00c2168c091413f857a04fc4518912827f228c1a5845b027e0d1e43688670faa2a143088a6b068e0c8c19283890e4606ac0b0868b04521f344738062827f0d2c548813f0b4214fc46d876511bd116e2d18ac7075204fa131c23b06fa247445c88f308b60c041a5865710da219c3ea8a850c2229ac15c834706460c943918ac7035602a40b082630f0a018c3af87cd1721195e1a58a910e0e15b42b78a890efa1ddc42886570cf2223c3e88a850c220c8c1928723158e05841318a2e8caf19543ea8605057202a45e846558fda21e432a445b8602116c5fd886c88b7271c48e88b906962a4409f85a10eca275a11dcc19069622e448e837d0e4a21e443b8a930f1a2a44383823b06460c94180813908b61df442887d5111e195c33c4077864e0df450b8bf110ce184403b87228a7f16942d1834b15220d3429f85690ad60c943bb8787145e21fc1c447a586962a14308832507122b1c0b087a497e30d2c5f84655864619543914bf18e0e19b45004bc990ce1e242a047958f0e21c2193c3271771120e181879486931d342c484e70bea17bc24584670dd210bc060432797662ebc5f9832711f2247c50c837d06860c0460443278b3a0c743a68349090614dc29585210a6a2f2419389bb125a0d0c18086590fba30125e4c5790dea1c4c38b8b1b04ae0dac0a3814d0aba17c424380c089070d243a6859d063a30e400c84830f3a1fd432cc37d182d120e193874d182a168c2d2848317e20df41a1885f182e0ae460288e7122627443fb87f3015224cc3f0861117921c8c015898489070d0c42f82b913a2028461043278b52169c2d088e1121a0df41a18301182e1fdc3fa87f30faa1e3430882b705720d1c19283890e4606ac09b8a2f0d160c9a1a4c8f3117224741a183490a6e14ac2908939138e275c60285a109050d26180834306fa2474479874d0b3a0c7461c89e70b46169461d87d10f3a2a1430887f506461c8c1d98263051228bc32c8199069130ee42f89fe987315e437a85ef0e261c5c0a6825706d530de57f84e30b0e2fa261ac3bf07cd30ce25d857509c130c649985ab8bf224da080c1010b5530be4c28c2d8bf226225f9cbf318330c0460c4c2b860a02bc551c3d9154530a650785f913fd309e40a84a2984b16e42da8bb69813302460b438987121a44391407380e606cc4894c23829617d2610c589183f12e42704c1d8152047c0454c1b8d161c8a40cc4a3009a2062522ca450ee919be1ed866f164d30661be8c1717321c92604c7f70fea1fcc3ea878d0c220d1c15b832518120c8a60bc3431741305642f89e0946f147c51b4c138c721bba1a6c34d182319d4383484192e221044bb4c0f878211841f34c0d97be139220cc803083113b61f884ec981712ec2bf84e08ef71dec03a47658ac614fc57f832501421d92604cac70e4606ac0b08263145e1a2c1a44c0795261f7a536ca6d15213016182879498072a4c3c94c0193a617dc4e84bff926a17dc4994bfd8c4e1bba557ca6715fe0234557480383fa200a349ca090d26283a5fdc7d5111e27fa5fcca090bee27fa5fbc9530bee25425fac55f0ab62bec26f4bf394f627fa432c53910c92fc642f89c097df149451b4bed86fa2e5e1a18b9697d7282c2fb8a0297d30efc21283e6955f146c25d8aff09be2f7c01283bf0ab2014455747ad8f5a155a5f3c4c905561b7a1c3c3871499198e25086630d6d2f965ef855e8f5b05dc2af477b8ef61eb25f1c2a90dbd2f860f7862497bf0514047802497bb0514047813117b70f04230806d089d1f1e22d877686931f1c11440ab869202aa11dc34d0e0e08ec191438b87160e245174bd992da2f5e2fb896a920b2414005800f001a1fc25eac9870bee261241dc3a90e4911fe23f83bd146104fe1a58a910e0e116c5448571027204fc192876585721f543f645718ae21d9441d4bd3801a061a07ec00d1021006e3e287068003007400d800101f92f4615b8347177b06ac5204b7589121b3a091c34b0f4a2b1c43c88770faa2a4c3c68bbd068e2a44192856d024612043ba47a586961dec3c087a516ea2a44383856d0ade1dd4544c34704762a243e84b7590da219c3ea8a85064a048e5de82b90152048a552cb7513d9) (ReplayFast.packedGroup 6 0x1a8439a4d6781c201926b2c50d15c9358e06085ea9ac3216c35c4d5f8e0a0ea41354a9d80722a726aecabb1ab70ea466b4d5983c208726abc5210a0135560f7861c95d3290c5744d5399ae0ea447b4d518cce25ba6a7c5f912d53536231844e9a970bd43db4d49933a06cc4a24d478ac2155c0a481309a8b013c2cd4d4380d61ab26a0c095026134fe22287391a5a1cd269ec66d157a25aa22dc4450016116a690c1b31a4134ee4df856713bd34e61b785610aae0524236859a9a6f078c1744d3582a20dca699c27f0d591afe35f8a4c9a631114006800f001620ca697c43b087a119c1f54d2d82f2218a695c27d176d34a60728502976f11145db4cd58902254a003c1f5000d22ce17e8cd48d570aac45946a9888a051402a45998d5201bc35545958b2a01442cc4c178602305a5dfc66d0d010186159806088ef0bd423b477d854e1df2424c2f910912d2625e8b488cdf0c045df463d8c6619ba0b3c69f0c7901e603c8166961b1bec5864cbd8dee32f2610c5171841195e04a86569a4f2b944bd44eb89d63492645c09519153496222800b001e003444b47e9888a1fa25dbc00d176d348e1aa8d2185ea0ada68fc4b90dbd347627a86e89a37066c3104d19854e0e541744d17853e037c18582ec9a2b00440124ab5956a1b7a689c34b18ad344605782f90571343e1a28852862702f418982ce9a1b0d5453f4d0b881628a2684c34b0e0d341e57f808d14cd34161c08c9e9a07068c0f8489f8366227c15b4d01833a071267fc3610e3133f61ab870699f7139c27084bd07cd33e6009802499ef29443914cf5853e19e2679c6f715c133c60cd81c496cb1a2c5b28b2e99df16841104ced86b215bc3844ceb8ada33a61ea84ce99cf0c443774ce58cea0a2c35c4ce3874e068419f4ce1898e1b7a66fc2fd015e0d5435f8cd4856b02bc15a4cdd819e16a427740f583fa184407a4cdb899204bc37e855a99b318dc0fdc039060e07ea66bc3450e0d33561c08a4c99a70b3c0468b1499a304bc19e4ccf86aa0ae2571c66115c533362b38704999717442814cc9825e157a663c115022602340764cc5817a1382661c43d081e10fa660c34512f132fe323830f0dd532f61b082a1066d32ee2ff899e997321fc3b883b28053054c0148cb78026030a659c2cf059605446594cb586ba0d7c02a4cb384ae015241ac2ad055e20d2658c64115190d3e38287090ce60d3c3ba4caf862a0c5c01d4cad8972146c26f4cab88e2055402a4ca98542285a653c5570ab21bf40b581430261329665186f70b1e2c7400283630e29328e37b87170e260d94002463d8c7a079430e490992120034005800f1069097e28c8a7302f6039a0acc723158e056412f8a2e9943187430d83fb03da00da551c0b9017e04ca468c4bb15461e3a04cc09911a123fe47f800d001e002c3f74c9f85ea0b6264ec151004922be167809316292146457885091bf22bc46f4369915e0da2612c8af1849116e457845a869322bc1a44bb7915e2eda033c8af00cd235645788d480cb22bc0324033915e00ca034c8af00d100d6457803494cb22bc5324037915e00da44bc8af112d164e4578592963b22bc58e4b15915e2c523c5c8af0f151db6457876c800b22bc0024583915e160a02ac8af00a9326e2fb826c993311bc1f34c978b421c82298c531021932560a3813088f70524099416788f6059a649c2cd05a20c540e24c9186aa1c32647c6450a6a1ba25c1c53517053236057826094db29b453547418e821cda645c17301d132262d08838990f1b0c2f84c858c7a1d72641cabd06f712044364169823a0dec0b44c818b4213ba63fc6f70dbd31f626086f50dbd31ee29587470dd931e62d087248a7f1bcc3a0873882b7190429f415982b2056c3924c7784e20a6263ac06b01d131ce14683550d0131c61d9870718df2a4c3fa4bb5912213c2520c3cf14811e6e01c87df0fc61f9454c842b06421dfc2678bb501fe13bc2b1849d03021e6a418c745106131b6287888298d7159c3844c698ace134a5dfc351177d319e1a882b7047b08f41d9423984722902632c7f515262af2631c27f074d31861aa838105ea21e443f81f78faa1f843b882b705b207dc5de483b8ace168441d8abc977b0d541d941af835e2ef25ddc3531775317e0b680ec98bb19043774c5b80d608ca62cc64706352086057850f10421e5a3b9c50f0f2e16843b94c5795661c1a1c7c1f10c4905961c782db02ca1c9262ac38f019a0b6a629c4bb09c911fe064847e98a315b43824c4f8db21cd2626c0af0cb104ee1dc813b0765312e3a1885c80bb169c02e4c498b621ce2623c17d02ee0cea622c5bb03ad310e30d86210d3e07c2620c0dd031d30fe2fd85fd0eb130f62948c3b86321bb261cc68d0d0130ae2f886e10bd9214e14688529093143c05788491105307e2878ab6982f06cc604c28d17f721843fb83b2972318fc5c84bf38c3a18945f8c63f08152f4632486ee95432a842674b918bee0f9256bc5f910192a8e248855e916f05d41cf48af915e17e445b45df832201f42ef816f0e712a460b8818e9513145c60f4a4b862e285e05e82cc8d0b014402786849223191421f436986ce0da402a48df86c60d942c9805508de1c4a428caef0afe1c5c389836306ca11bc02a482d8a1e1e7a40cc50f015e208426a47ed896210f2207c3bf081d)))) (q (q (q (ReplayFast.packedGroup 6 0x33841f4863f1722132464d83e497230a9c02548118dfa0dbc5278557098e0fa45c8826c81fb0dbc6fd80fd0dfa204207ec329001603f2408ca4f0aae131c4084b19801e002c46e489b81da384c58c836f1bf6192c1d2836f1c32226c6d34e198b86155c70bc4c7099201a26d3cda70ab2003c00587e90e6609b43128afc9633384c58c86f902ea0e9244dc00f0016226c1f54b199c261be41b78b190ab137ce0478df29c2b131c26480669c2709ec13f864b1c2318945804e0f91921c1a706c6f911d9382e1f483ed0026226a217c42f08ce0fb2702cca70bd93806028805306e1192e21283bf07d103b6076864b1c0916661aa896a81db03b46fe8599001937f60be81751bf31d5c2ac4599960209fc2cc842515f1166607687571bfa09fc0358e05002a00441ba83cd0c4e0f9c0288df9026206a46f085590dea167457c840b0b5a2ecc31c88ed0b3229c64648e011405166653885989bfb1be413f806b1c0a00540088de1026201441f384251bf9382611881a69c0f0e5c1cc800c9c0b0054701c3e91bff37fc5804e019426197c50c4dff8c7e2eca6fecaf9160137e66fc8dfb82fa05d42acc5590db215726fcc00d0fd237e413b86db034d37e6008800d0fd204c413b855f0dba069a6f6c39d07360032076c0ed1bda37de036806f074937ce0a28130955f2abc6d74ded9bda12ec076806d00221be42e1855711a2112409881451be637d621884e09be700541f34df18222044c0a580c49bdb03b4037806d06de004400a83eb00a204c41d28da78df2170c2ae40ed81da34e65818bb293b318ec580498d862a369a076c6fd055a2a5c07643f594120fd44da40ed81da005449dc3e90c9b18fc58040ed81da192e25d86038dfa083615686de81db0ca4076801507d20fac2188467041a27d43a985ea8b3318344f643298b5e27d2076c2ad0dfa2a5c00a85c3041a03b437e83eb06de0fa42338ded086218fc2cc8aa48423273c4df850f1261083637e820d08921d3c38c420d8dfa1574194871881db170c37e80ed06521574468836e81db170c1ca86fd00da0dd430182270c9a192c219842f041a10c42f5821101d9083615686fd11a20f8c198812700aa06f412c820d034d03b637e801500220fac69c80510982063c06280ed021a25cc49d8a1d119237ba49dc7df131a24ec5ae89d89bdf2a4c51c4211837e0ab437e836f0aba0cc41658211034d180e2e186fd002a1cac3018ded8aae12ec1f583e908ce109424d4603855a1bf454b836e8b3308f42f5872b0b310e361508bde847f08fc2b841d583aa0e343014deb84f60e9a6f4c173012a03b26f3ca0b0ace278a268c63909a1293e2648a4e9bcb119c23685f49bc70d9c33e87149bc312ec46887570abd35660df8d589bbf159c571451d817a14725c2c11b170936de2008db68b8f146453985c90b8e116a6eec2ab05522372124c177054e0cfc5ab824904652e5e6378b969bb71e5419247418de61a8c3a04dd987360e740074dd789c622fc0124dd58bba3752512c64307f628926eac5d909bd374e3218d989ba316ec6254d998d4a36626e7c407006d37361aa83b48513118c228423d893205f413f800c840b08f414482049b97060407f4dc98daa1b3c12882969b8f0a343404dc5880e1024005803686130a7c18481589ac319846b04dc3843e087412682989b830a7c1848d369b7b01440a58dbc9b7f05340aa8dbd818217b26ddcb15018636e602781c49b6f190c30f4db58912102a296c52d1af213823e3c1ef07360ba21fec3fd0a0d09060d1819f043505660f382ec827b0d543fb886d10f22ef41da8a39157a09040ac813d0f8d36ce1b186f70dba1c54125847b013a0cf21f2c4c709920f926d8c311061e00ea6d7c51b153d1d0e379874316a536b6324852f061e1bba58bc52f0c8a2c5a6d5c39b03de35bc36d82e89b53047c3d44da7837e0b2a33dc7170e2619ec1b44da58972368e4ea85f913a12e4e30e8b930c41368636e81c106ce0b426cfc6a70e6d329619e817502651d3e1b2836300a9090e3a78ca4847b090c11e4d9d85f6073c5684cab845e0cda222c445195532be2228cae996711146594ca5888a3292651c44519452146222885091bf111446f4369888a0da2612c44518490d26222834895df1114577400d888a0032005c4450015003e222800e8b2711142c94b1d888a2c7257bc44515ed1e2e222878a8edb11143b64005888a00122c1c4450b05035e22280d68077111401d403d888a00f2431c44510c50156222805488f70cf419b817508f5366e31d869d1b330ffc30f4d97888a2edc005800f001a00dc30f4d95888a16042be80548a3b12e428e84e29b2702f40a6814f142e1b742704d91888a0da438a8d8f84aa0b4207ec445001e03f26c6c66f0eed362e39b8d2b05e136261c08a1a9b0f17bc2f984690181361626280e68cb71d4432d4cb5888a32d26c1c25302aa0dc2169c25704aa0b4a643cc6f19ad1b063608c8697a711140078bd29a5b111417686211a5a18726c0c1491a8135fe6be8503097213140614d7d811a039a5abc17d16ad35ee310861b04fa07c220cc41909e1099629082649af311142c3858b00a935de2be855e9aeb1114006800b001e01fa6b9c6410c39200632188009ae3004c0744d6f8d4e1cf26a0c1731a8135b60a5807c9ad70d5c14583b29ad3) (ReplayFast.packedGroup 6 0x17e47194e9986ee267274bc38112b93a564b181b312913a4e65a83369c231c9424d88391b1124ee1358984893709ac4c444619276126c37e84611c2212dc36f4e918e8a2c32708c49b0dfa24ec2308afb0abe0cac36f4cab93122754424893688c324ec24d86fd01da38447128461055a32aa708c6fd15f61eb474882ad168e0cdc118800d092a12647084e9195f6332446e4e8f865e1c82230c6fd0aae156c230812700a93a361c089889d1704b419f4e8990721a2c5a24e87892a12643124e85855a2f6c0f5800c9d0708bc0d34e81855a39da73ec5f715e524ee5d984bb127539e631f83e89beb37d44ac4e7780ce01a40328e229b1336244c54e698702261a720c355169d382636e8e08962b1b9c29b8b149c1300340ee8bda9c0704b42d9855897b73824006449b9766126c37a8bdb0e261c643708e03163639dc1f54e039766126c37a8bdb0e261b8438c836908c2380c25d8e471815126e24d8bae883700e420d4ad59cd203a22e7c06f0b9d19e636d8ad489372ecc70184bb1cf203b41e68627093614ac6198b010c7e18e43208c0f07ce391c2338e411cfa16bc21286791cff18e43208e0d1cd621142fc8e5b80c225aa702ce7b19e307bc1744679897614ac6198e471c8216bc2d98e230b3a29c436d8679017238140338687162206a470688e510f221ec425885b0c1a396c4ff467980a60a7c186867919e238041654e7d8b5a39025eec4bb1c8e2f746f04811818201b424588109cf71b8c18887869cf32ecc37c8b010c7e303c1f383e900a211b425d8ad50dbd39de25d84308bff17fc4d94e75851a2efa5cecb9d139d312616882cb062e030a56ac6dd0abe1eb456a4b0f8df21d1c62441d383a62c3a739c709068a2af44af4e71868a0d544af4e6f97322aea736cbb708b60bba558c495081917be33086b888af35b42f7423f934201844b841418cc22d3c558868b0d721adc0a08457047d39ae4cf806112dd00ce04a8032979b2f344d24e6982f605cc2ac4e658b6639942ac4e679576266a732c16b0be1398e0a38ad49cc31be42ad855f0b861d5a72fc9d3110624d20f4c6dd05e22edc0f480348f3f26fc4b4879f126139764bd8221130d07a636e81e905e1385636e8b111c29396e30686b91a4b0a344a848979a4a2be444b4e59811a00ca728c5b31ca1395e4ce8a3d130939564e489750f3e24f2729c1bd034d39462ae85ed02d604c2727c1c3059539166848968886310c46f08e4509c1393624987569c0b225c57c8e050b6616bc0064df38df210c46f084e10b8a37ca725c38112f13926282808d14c9391e2ab855f1c8b05dc6f94e4383de0bc262fc115110e317c0884e418ab217b40b588109c7f0df44ce4e3d981e0f9c23685569c770df44d14e3386fa267a6fac1b312e92f6e2bf84b48d27002c098449b8aea12d2218c55717b637d2197c6930d1a1a2c50340ed81da1bf424d84c708620efc1e08015176638cc0078b010dfa2b841c786df09320cba71cc64d07d90cbe19785609c5b0a847164e3784ee09c412c4e358d4a2c02718c3970b86003a717c6df055e0ab4532443182fa10c2716c2ad038d38ae4ed8975131e2d7449e4e29854238a2709c17908b537fe2bd805493eb05f42df87e9001e09fc31249d9932a272c03089628ea722ac4b8464b8d0e18922c0c15302aa0b421d2c99701a2249a1b7c27f0e690ca61858d4881db2ecc3268bb30b0203b42368be90652136c1b7857f0aea2c0c1d283a10eaa01b437686af05c60c3c312864e8b0303b42368be91c65126e076846d1bfe0f9a1b7c36f02fa1ccc2e085c3084a38b21b7c6f9065212ec076836f00260f0424d436f865212ec37c843101da0dbc2c0839f0dbe0aa415580688b0310c43ab800b093738ac2b0443180da05d43ab856086df03b419486f90b0212ec037806b0eae158452a8130865303b41b7864b096a004c2638e2b06521bd42b08e2f02fa38cc1d2432981da11b41f684b50c9610c40be8e33001e1934194443181da11b41b7864b085e12d41f684311c2619347188563143a0dd44ec8a710e0a219c30888ed0e461a1c24d800f02de1d4c2f989f49c6709fc13d8e109c63004c71584c70df21584717c17d0e66170c716c7e91c2138ae0a48175026138a665a82d09c4f262c4ab8c6112e137d625d85570ab6303c6f98df49c4b1bf45278dfd0aad1246005849119931bf42648cc894570a945154e1f934a287c4bb8e1f1a11388e3578d249c43268c50f806112e902de05c80b706da096402a40018002222270fca150cc2286a70ec343064903f6037839e81db03f407686fd1bc20cbc07b4e1b801e23726fec757078201a26fdc6411601352614f82ce993735244af44038a2e100a408c4bb0ab237cc27044038a062a7c22d80e3080600da076c0ed19360e9413f827b10222ebc2d6806f1b4f3844212c4251631326e0368dfc902303b407e84bb00de01ac13d87570aae156436d8df309c237cc1d0881117652c661df840a90232bfc29986e705da025407440ed81fa12ec07686f91bc205d440885c30e661fa458c8c9b077e384264dc0670137026c36f489b86aa305a408c0fd0df237840ba8df30976155c23083c11bea0f9a1f2c1c704b103f6709889b06de37ec32580ed01fa20441f2893b001e1264580838f8c820e3a5c8c00b002d0f9607e86fd054e)) (q (ReplayFast.packedGroup 6 0xa8474944038972100a124c06b049136f60a98dbc9b23014c6c844f3854213ca003c2b3000d3ab613f8ede9cc315247564df38dfa39825eec0531be510c637c843089bb13745ee4bdb855a2f6a11dc5130475398e00a8d7a90a31bd44284d698df235a21e0c6f70781386637c8e188923124466d4e3182fa38c24c6c2a3131935de25d8d7691bf1bdc46f4e2d863a38b269fc5ad1a7d33fe2bf8ebc99a31bf466844fb8dee33fa014c4dd00510cae1958e62813313ec04c444584ae1112791c39d0fad397e72f89869e4326ec49587c112f93c7e29486ee87931bd42bc88290fb61c4c12b8b1b07920daa775ceeb12ed3c7636b8b6109652d0e5a189ba809b116402646bf815e0be435f4f1b8a6e3c5a78cc537062e1bc2673c53719cd3c5e18c86f09e130df47844f1585ea0bf44914f1386321baa788c0fd0e7934fe26085210a06355c37c87471a7d3c3e18b86ee9a970bd46a54f0d86960be440c423999ae219c542834506ee376c191808704713c2e18686ea9e130d1478247c185fa1f02783c16d00f9352e09e87e11a953c1618180af15532aa409e4f0385ea1e4a769c145059a0b3c7008ed29e03094c02a4145811e05140614eff86321bba77ecb1b04ae1a0a77dc96b0cbe25ba77cc96b165e25022aec01309923b5c2b043c9828e05341e4855d090e17c2732c34314c520a637a874d0af21f6c389836908ca11ac732882885a709541698ef90595378e37a874b1bc6160c33d4ef98122030a77bc2f7060a249212ec25d193d3bd633f80ec9de7002c1364af18bee2bc2778c23f14353bbe4ff868d1409043e29b810f0bd21bb2767cecf12793bb64dc8d6513b93bae4e589dd104224fa21bc03700d210da774ce5714092a9e14f8aa69dcf12ec2ba852b09bd3b964e58ee387b226e2770c24d049e0b4276fc39d1a56116c5404ecb80163b2a6a4c1a90142352262fc0bd062e14cc62f4b878a6e2e1a76ec50d0a2224aa76dc40d02f23b6600980e69b03155c6c085609bb70d1466b83771bb53b5e249844e9dab27545268936889b2ca438c40fd80da03f2098c06d0026113409885609da7094c0a380549da3125c24983cb00d134c639c827f1a6120a6028847110513b3e4e489db0f4a25d22cdc4c90b353b360b7839e88c7118c2b04ecb801a003c1364ead8a963ab2764c013089d3b1e036806f0d420e7c39d47d78d26003c3eb4ec587361cda698c39d1a613b0e66b899c91d3266c4f688e913e13b062bf84bb0dea1c5c389836106d211bc2328e4718a520f6129824f043110de14e84368ae70b4c6ca404d809a20f42b94e83855a3a0a13bc277067120a62ab88290ab91e2e37a857f0f161c4c0028af7028e37846294765801e1d9275fc01101853af625d84de9d770d740e182a10595166e157859a97a7002c5e94cfd86d21c6233bc67719f934061238d00828705ac0a1807c9ac32aec1468d6110f53ae605c8c529343268451e898a9d6f01b42d983c89b8f15bc2b68774981b0d146e34a21897628823c7c78f1b2a303275ac34b064539a639287211b121a34734478f9b2a1e3a6b4c5c31ad13ace1b185829d630e4c1c8800c99a30abc66843ab87561c8a527c4c70ab6155c093844b00a9166e0978a4f0a8e0ce42b08d951bfe0554231859a9d5f1b7419f4835854e20d26ffc5771bfd3ab62a38d949a8b014c6a24e9394ea0cf413b82329d1f246447788b5027a284a73fc25306e53986263800f025a158271dc06d1c7305b46c34e2d86fa2f32706c6fd0dba15342a34e0b996a0a846244e05957a25ba6a1c06d1a8537ce71482a1048e3a4a69cc63f07d9329e23683ec94a7255c50c89ff134225c449c81b3060a29b2408c5f9138103b65d78bb301da11b42ba8e3888c309e413a86248863170c2e28d9f001d0f061b18a5281db118400984c707822ecc0a080ed08622ebc653842f18551e7e1888ad488632c0c1e084c7002a38940098ca707be0f845d7852b102217b20a0c6f50e32157c3d686df06563252076c4611766131c00980ed0f3e05042e185c5001e193473088f100a21be41f68df30dc23aba0a0c79f1a7211845d980ed028238b41e084c7002a004c326806b07da382c028855f0cf237ec029864f038a01447008c491cfd05065d78e2d00de0f7c1f080c1098e14ac27084311bf6383436d852b14e213342ce853d0c9e39fc05f8e0510ee21ec549885b0282284c4ac8e3b14062d9450c41418c4e383c58985f9115a244c0a089fe9c5b2a445d74cc789321aba548c5af0b66003a3cfce8f08c20f0426386fd0abe049c3d68d39176603b45488ead0b8617040078e2d1bf60efc1e6864d14e22e74327803f0d4e367c31286e10dc61b7c0f78cc7054225a44fb8a3910da207c3cf4eaf9b3e2c02756ce8f08c2131c37e8d390b3a2ecc6fd8a71079a189c36f82a111da30a44f68ea5108e184441c89f09d1f11840768bb31a7237ec2638b0f079a189c7564e059d1e38147084ead8dfa167457086df05423aa4755ce1111d93aa6538887910ee212c5498ea514063aa44ff4ea59d4a2dfa754c9fd1c8225aa716c3bf07be0f8402a8dfb045a193c36f832b1c5a0964753c27304de1892752c5f9164e2552751c5f91d4326cc4aa89d512de271449b8e9d19193a7e74e89a90a2624b274ec50d0a1e24a274dc9af1382144c4994e339c7e) (ReplayFast.packedGroup 6 0xb146578577095a3a147288757087d0856538834105e60054757840b055a004410a81cb1d0a01ac3578e8b0c3a32841ba81cd18122cdc38388411c4e21b43f0855b993e30b210ac2ad03c235cc357827316223e2410a8f5e896f180c025433392121c8c713822d8bf23d62025cb011f1e2ebc5808463009603166e78d5680972ebc1b28b0108c639dc06286410dfa3dfc0e3867f14e218fc31384b700960a9c087822d025a0ccc711855b0ac637fc382825910e20a0c3b88a4f1b1225c44ab898b05f62ef2527c70510ce1844437885b10da212c35c8e271d4a3bb448483d91f2e26e22adc6fd149e155c12c83c51d4d08b62318e770c821bf47bf81c706ca19fc2b0855b078a37fc7bd822d1c6e0cea25bcbaf06ca2c0437e8f7f14e218fc32086270682012c15384b70ac6043c384886d10de219c425885b0c223e6c2bdcb371b121ae469285f91d1a2852087ca1f1bea263a062cbaf06ca1bf45808f8d1d5e3dfc2318dcf006e3e041e283fb0af637fc6f98561018a01ac7c58f9f175e0d9433f8b010c3a09cc3438dff045a158c37e8f8d1efe14f47ce833704b20a9c0d481c71bd2043c01e821f05e63a5c026859906aa2dfa026ca1f131e0e040264e979dd63d743848cf710da1f5415b8e969ebb3d744c7410f8632043a7cec06b0dfa3e727cfc22d00d63dfc13781e50cfe071c12c8f9d86561b7a7cdce271d4a3bb448483d913723e664da8f978d1626ca776cd891f223bb44e54f918e3e3842713cbc1140937d61c08ece982f17e44d94b37982e25dc59b896a982f37d459b8a1b182e256a59bc72310ee389c5498b369beb28144c28f9112a1302650c895912ea280c6fa8c0888c71bf4097846319b53e5643b8a931e9a27da5b3c05116cd3e4e4c18c9f12d13e4663087228f9f124c247880888c7118c3e74f8f898e132473b4f8d898e132401a4f8b9ee61fa4431861c9f1309fc3574f87898e39da7c2c4c9055e31fa7c1c4cf07b226a201ac035006e18827c0c6fd0aae156c0968f73078a00da519c40514653dfe15086de9efb3a0436f4f59978a26ca780c9cb137225dc4ad893f047628123cfc1ed10120fe417484930f3d3abe310861b04fa1aba70ac6fd16023a0473b83e90dbe3ddc3578eaf1eb238540938555066e11cc7804f7b8d5e0e3a5e7cbcf13f13de62fc8a0e9d171bf430e81eb03423a2c6cb4f778dfa189444b81a11d1531d60f6880907f20ba4357831118e93dd62fc89ec96d70c3c5b54f738c4234ac30d4f6d8c82102c5308f6c9ee3124c247861a9edf187424b86209edb102c01a86209e2f3c5478b4f6b862e29a27b4c7510c8e3c6a7b3c30f1a6d0c7e37e831e9ecb18b44404ecf943e280c50c895916ca284a72ac44b08e5380e2d9816f1c0523064e589dd132225dc49f83550d7d01364ed89c91182287c48f898f12ea24f47ae8b5d0a1e0d4c1a887df15323b3c0268e549ebb0e047ae4f5b92ee0d547ad4ea1947225744b28c6d12450c7e157831e99173a844fe47fd8b5e16cc3fe4bd385421bf453a8337024e04bc6808c48967f2cfc392490599160cfa47fc381163d20fe4e48a03136e25d44ac823b12791ff647f8bd31d961ff441f823b12093d8e12a81c89ec337fc5274eaf8dfa3d64757855a9ebf01ac03786fd04f234ac19f83370436049c73f4eb7895e178c75b4f5d93b627244ba86bf12793d6e4e589dd132225dc424893e9eb3336c118822d149e019a7abc5371876193c3744eb3865e1c8a701c12d0dfa3acc7014f5585ea2b62759c5ed08be3ada1b2c6fd0e9a15e43ed8eb306ca1d3c2358a570be217ac701853700f93d4e538868913fd2d7e5af89c28f4322d447789190f413cb645688e712261e8245ec2f911792f462928bd0906f037c1888f2d106d0a4e14981e3043d3d463238f3e84ef09dc19e4f4f8dae1b3c13982968b0b1d2c7598ca30b0a00127a6c7071e9727c47a4c66713d93d1e3a58cbe9e8b10f421d84670539074e4c281d312a13c7e18b8f1e9e870e0416d4f418c923cfe18c8f1e9e7b24ac17e897c9e772a043f48ac29e730c3c5e84f3793e627dc4f88e4112d135362b08d4d0ab534de15383911a6d3cd617a82fb12813bee77d89709e670bd416d41418dfa05022ffc5ff136105060a0871908961d3a0e5c253039539a65288e6886e7095c1b9447581be11d2798c46f07d93cb63f482ec85af0b5c3914bb7903e1e92576c6fd1e591a264fd8951140627f4316828d0d121a02484c9c1138e272c4e28b65129120d64f689f313e22d944a7445b976e003c22d8909106a2bb22a3c54704653cbe15382e89e5b17141cc87389dff1dc41dc4eb38dfa1c4c75987149de70e5c7038399001e3bca69ac5390c923bfa04fc2af16ae151c69a809e9e5724cc4c28f29910622443e044a58ea2191425884a49e4f120c49940818daa02043684f258016003c006880c907f002c007883e8ffb002c007800d0ff93c5e1818924907f003441f4f138686120c42f89209e0b1d2c3238f12847311ac14e401f803e08e276fc3551e090d3e1a6834e9ac31a2c6b04b658cbe2d9273dc6e71cf50d263a683489d030abc740424982fa0922527c6fd149d166e37e859a93eb101c4fa4ebd8c9214e478b479b8a1e1e6a6a5c3811a95384638e8e109ca3380c728425d85ea097221bc023086d0d2629583489d27))) (q (q (ReplayFast.packedGroup 6 0xd9601a83331f1635bc00743338d4a101430d4331809a1bf458087470b622c3c113832d872e381c007800b101a17e4779432b8fc23cca18fca5719910926106814180d60194157826e813f2944390404d8096167437e8b01009a18e42c28069013e0ab43b7800d0b6605f45ab8e8b06821a1c4768f950e41049e1c0898e813f2c0437e804d0c723e347bf85850096049c03585b3025a027c01a8141078a1eb46a28b690466311a0a0c6fd1602012c02681270492161431c8f8d1efe16cc2ce861b0c421a1c0e688ed0e4221e443b87e11526260c0a08f4d03832dc42cc41419a0a25d2093c63900d23e2c09380350016050c18f41278c7201a4009800f024e1a7c128875103961b52034c4950932186a026c04b0dfa2c04034804d1f0a050400a82ad0dbe31f42a8832d00d605f43578e8b17e23dda0a0cb01009a3e147c3804d009601a40a085b3175d050658086fd00963e1463f81c11cee388c19585d31b9e27d4230814107820cec2c183310e9d05065808f850a96154c0a083cb08de34e2195c6fd0e9a15e43ed874f06560cc6225855e838300d40938f730e9a15e41e287db0656157a026c06900961bf4580804d0dba131c260855103820cb4035817d067e06843578bf2865b0034118833f1f1609fc31f840b15f1070602684c9098e39dc580404d8dfa08340258b01009a190437e8f7f0b3a2b8408781c11c1e1664196897112ee25bc4ae894107022d92196c10f038229c451c41278ba6373c7b9409f82f605f404f404d809a01a40258b011d5e049c03585cf02863e2c18f8dce824f2c0437e806900961674711812d049205f44768e1110ee2a4c0938e8104df151c19f412794e20f145bc87ad0ac61c12026cb0100d2012c2d98f8b1ee61bf47bf8e2302860c7c01b83bf078a094402681c715c219fc538804b0b3a1bf40e0810f0e0a383c2b183410abe09640938055039611ca026cb01009616cc0348e231ece0132128c27304de18720e5c5db0bc21ba20e0c8670c223aaa0a1c27504f21872026c04b0b5a29c437e8f7f0b3a14f40a18f1b0099050e2d6859d0a7a17743778319009b01347ad8e1110f221dc12d8a931d4228e44b1406980961bf4580806f1d0e125424c861b0c82050c0348c7f15c2340a0a1c06f00da1bf436e8e170aa207b467140699602012c24c84950c3618fc3208e8700de01b437e8f7f00d207b41d384ac80d32c0437e8f7f0096125424c861b0b7e16bc037806d0cfe03b451988d5092235145b4823319a1012e5d78b01009601a431c87510d3a12ac7b886d50d9e09446ff85f10bd6156429b814282c727444c28b5d1265042e4ee897713222d7449f406987da01a4156801516022ebc025806f00da0d9408586411cf219fc1f481cb02c632d45e983a70f9e0c342ac82cb059a070435441638892058a0e5cb01175e012c036806f00d20fb41f4810b0c7e190431384c1055a0d940e581ed0f9e1564093832d06ea0cc40d381a91d9e153471388410666286c44d895a866715344208a71096e28e4436884b066515365bc8a710a9a286c4bb8c7312b5153639188771526383c2cc8b7f096f29c46f78876865b07b415680111e5e1e7c2448e7a83972c045d7804b00da01bc03483ed07d20d94085867f002a39e431f8641055a0e9c25684b70396069c1968559091e124c31244b7855a1bf419b8339045e049c2aa816300a912b637e81cd095a2d1a1f4c2ad0dfa37fc2a6822f1c1a0cf41d3825303da3a0a085c3ed00d20ab400a8b01175e012c037806d06ca1bf47b78f71039a07840f681a1074e0cfc5a3854d0cfe042c1f484ad02c632d2256c62f068229c4087870710ce184443687e11096156c2568e271f223b9475244ad8e0e21bc42d857a821714d41ff84a70dde34bc2f6810b00750fb63018068858b27fc49c8957047626d2148c4091aad01a658086fd0096385c5d7836500d219fc0768a331ef901a65d78b010dfa012c70b806f1ede3dc42ab85610aee04bc03484050796186c246829115c207c2148c3ed042b14d421e820f0ddd031679389c080972ebc37e8b01009618e43a880c500220054156876f001a04b46a684c10dd61ba429a85371d6e3db420586210ff6068419e833f02de0c6c2f88577196903165d78b01009618e47c68463006a3d847c082151be60f1406242158ea218e414882150ec10316580804b0c723e345d784631f02158c06283650dfa3dfc3a8853d0c363dcc31086870d3e04b40e686df054e340c37586e91ed20bcc2f3804d01d605fc1ba88c1058a0b5c4ae42c586aa33da10ac5e30dd1012e25b84c100960ab400a86fd1602085431f840b095a0b14742806b025a1abc19e81a10c490b16156819b033a0b1431244ad896e130402580151602085431f840b175e0d945388641055a00441a084ad1d0a01ac3578f770c4a20241ba81cd021e1c1c43687e10ab632d458a85771c05156e59b88410ab6389a256c341096e130402580151602085431f840b175e0d9433f8a710c82189c15680110352066c12986251bfe1a1c7c48e1518ea1274087870710da21bc433884b10b6184435b8a1b1b120cca10ac04b055a1bf45808215095a3a14035812d0d5e0cf40d0861c895b0ab40cd819d0c3a0b167c48336842b12dc5808baf0982012c00a8eaf081614d4377801106ca1bf410a8cb506be) (ReplayFast.packedGroup 6 0x5e5d98b01002e008c2e08518804700dc580801710d618fc37c806700461a942cd8d9905c61cf2011c067002e2c0425d852f0c7e1ba439f8b1714e200dc3a3886b0df201fc1ef8d4d013614bc25d863f10d629c403f84dd07be353405a87570046351c36f8be3034605ac1518621084e04343e74067802e2c0425d852f0c7e1ba439f8b1714e200dc3a3886b0df2170c2e287291b2e01fc1ef80b700ce1b7c0d1861c816f14bc25d863f10d629c403f84dd11822f9c31f886b1b2e1b7c7b9861d1176025c21381e50a620c6a03fc2f30a5e12ec26f84e30ac615f4050829d087e32bc39989f6806f005c2978b010c7e1ba43a38b1709761be4106807f07d200dc03686a509d500de25d8463004702dc1ef8023006e3d1205bc4bb09be15f421b829d07f610d203fc6f909762c0410680170a5e18fc37485c30b8a1cb43948d9708920abc0978e6117e9005e58084bb0df2005c2e08a671b5e1024203807f016b36042278d4d00a2350203fcb010b8236bc20384090a3612ec37c820d08c6299200bcb01016a02dc03f845b002e2c0425d86f901ae067c5108e3d0026005436f8e63062a0ac205bcb01016e20c403f8c0f08b62c0425d86f901ae067c1f48e3d066637ca0cfc45b00fe035c58085c30b8a1fba06bc6e301da214433f40b7960201fc22d86e50dce15ec57687ee80ff2c0403f80b58e8a18e434d80b680ff01fc22d8017160212ec37c80d719fe137c271867f1b2a071c2b98319016a0db456286df034a067c12c829b00de01ac25b41c781ae33fc03f8ee70ab904c60f2861e81af01fc773845b002e14cc3728aef09b502de2bd86f90e6a1cdc2e28f8a80ff2c0437c807f0e8a35a431c869b15da1e3a03fc6f909762c041068ee708b6005c05b83e901ae33fc26f84e314e2158c05081310ae60c640e381f10dc62de452781d900fd04c625d80b701ae116c00b86f905820c5409842c19efe0c6a06bcb010df212ec106845b0dca1b9c2bd8aed08c60d9205bc6f909762c041068ee708b60bcc00b80d719fe137c2718a710ac602841608573016a103c2188e31016e20ca218c43111b902de71880b70fe1103e2a5856314e217142e1845b05e62c0437c86e30e5a1ca46cb814306760d04207870d16f1103e43687d5057225a2160c4bb09be152c6ca84e316023b9c1608641062a1ba46eb872d055e3982160c6f906360b041ae8277081d035e2e285c30df22c0437286e70f1e035c7b9478f9616365a3b2c2a11c520d74123833c8ea70f1430d46938816186a2cdc6a51e21157600b84db94e220344fb445b98f62eba207c5c50b861d921f2c1e51ae508d634d8a5c838f2c0437c83e9097615ec57687391c0e118c70d41319bae0abc54d40b786aa27d203fcab310ae2a4c6488752802f005c58084bb0df201fc607840f016e170c2e28b19026201442be8d7710d21a4c37283e482630f9c52886a717c102de60786f9144238f40988dd90dbe1ce417086e30c4101fe186830f06221be45808ee700fe02dc372857b07ca071c2e28764838f1be458083e50af612ec3c7873900a6013c79140b78df212ec5808be3038e33fc26f84e31bae15f45ef82ab011a02dc2e185c500160e6c72140b7802612ec37c8d4d0aba01bc52e8235053619fc05b407f861a0c4416a8b010df20e54153807f0dca15ec57683e508b501fe25d8cff09be375c730859a802f1be425d8b0115c231ec5f18017181e137403f84db0aae1eb470c88a30fdf2c647b9407f98261bbc6058ef4802f1be425d8b0100fe2b8401e8c7b0fde005c2e185c511461bac39687291aaa39b2451c5c50b861be4370876507cb0e6c6cf40178df212ec5808be31b56005c375873f0e8a19fc451829b154e0db43c7823507c92ace31789f10d7217e469248a383ce370a00bcb010df2190431c86e10af61ce457787351bb237b41ce8ead1a62002c00b47ef89761be45f38a2d1bad01fe63d8b01097614cc5c4857318263174377873f14e219fc07684df09c6158c050840f16f2253c4b4830100fd103e25d86f915c109b64ac8a03134625d414681b306862fea0c3c40f1e8901fe6898c91133a0dec4a24017802e061c13687ef0fe201fc18388a294af0c04490478f89761e3a528c5c30b8a003a527c98b12e228ce1aa8f5494430efc71e49f59566324246ac5991ea523060c7814b029e1382434c4bb10d115ce29984bb198a02f418b85730a660c5c51080ed0ddd21a672384e0901b273c4c1899b12621f041a288690fbd1f3e4e78983133624c479b879f980e1f023b7c52f15b916fe43687d50b7e25a2399c73310da1f5466789688e67335c648895e8dab14cc61d46b7862a3aea301c6f9073e1ccc0ba8ac91a99173e4288cfe8b7f0d5415b4585897615fc760871710a2327427245838a5e1924374457b8df2170c1134577854a1b7a2adc40b1ee515560f3830f1a5a2cc22a9c74d0dd108567b783ff094e08522a8c68b13aa35944d943c98e9a0f222a3cf71078a3dca177c64103ce0c3c6b980351f1a188443183c516620bbc36d85471b0115366dd88748a8f1bac2ee86ee82930b644c541318ac2155c0a48130866301341988399161e2eba25bc015001a102c3538af8895b03144b54491862e2192239c3971b3d11263538b3d00cd0fb656b8eca87d30e5c6b7433186622eba1e0cd250765)) (q (ReplayFast.packedGroup 6 0xf6420c404b8c721d443748535101629dc08b804b1a3618e43a88f0b101629dc3748535022e310a0c4c33d066e05d4631414b86ea0cdc2f34117881636d403787cc809718e43a8880b1e16310c31c87510dd60bcc374852b10163c2c53b8f1900220a8c075861b0c421a1c34d869d1a5607340d08189058e0d7c2d9804b0742052c16883411c02113c1b881170996179e5e68e2d1c95132e26585e71322263c6ae89788bcf0b643ef8a930f1a0c944ce89a30f6a267a265c76106ce0b64257c7e110f21d921b8c5b30ab2179c0bf4367963e263a0a5c1450186052c0bf435f8c721d44374852b1e32202c375801105460b1c53b8f0b05e614d428584cb0dbe1bfc1b380a1028a030c1af837506e21d843918879103e1f8436184ae8ec323d450f471b93c227a433389e48d8713542698327163e159c16f88c313990dc64768b6f06e21c9c43c881f0fc212bc2c7cc6909aa0c9e19389b6895f25f45a182de86e316844ed89bb0ace0eaa1b3c2d11c520d741b842c7858e0b441b3836906e312bc7a742c7858e030c0a9871a83131a6c34386390ea21bac17986e90a5614d4285880b1e1629dc78c86c306e2090c002858f031217c42ce87611322277449f8f2913491d864228e2d0e4e21e43f08761185d0dc632e82a300221a14624834104ae0dc402688ed0fae26dc49e8959131e27241c089db140618d406883d90f360b7a3ebc70710da219c40f86110e461c843e785a10fae27447c189ba8faf159c5a047cf870226023e6c69d1b911ec643687e104b61d8449389931646265a3b0ce2d05b11d5e128876086bf0d7c19a470f8b72148428145d18c8e2a32195c35518ad043637b85890219081e1358381065621e2070cf431305036628d84b901b21384271846d07ce004c1df8b4901ce05ec28040d98a3612e406c859d1b5e299c0468dd7004a0efc02883e681b303643e8861113f209ac4c140d9812e146c37782f3014225a415c835513ed025e28d80d90e7e1d346fd86ef1e7e2a341878b0101c2081c2c8857f0e1e146c25c86df012e01a42e8817b0a0a101c1f384e30122375a04bc51b097236bc5338407012e0f9c6eb45838fe618443fb87e111ca2eb47a142079bf63cfc06c873f0a361bbc187874d1602038401e82f3151a1cf425c8cad15fe303c2c182070eae0efc20483e700a2014c0128d070b3a17440358299043607344768e1110f21f8456889828eaf12e4282850102f61d5a103c2070f1e2d6c1f3478f80a2014c012801103911d9655d8e4b0e451b564b4898307023cca2c1cc0b0afe1bd45f243478a3612e41a340d98a3612e42c18a870dda1b543208315061e097c06c8347868e299a06cc51b09721d5c036817b01b236ba3abcd7d01ce1384009859107cd1cf6323874b150d097e25c84e31bae02340098a6715621412070c25f14e6146404680e1181617445998499041e36da399c74d170e30ec4c88d2112b51c36057851309a91be61aa8343143e090c4d2469981be37c2157c52b0aa5019e15780668ccb133429987cd0d31180e69d89f68ba726b4289893087fb16d41fe43638dee0d8a2e6c6f70e9a0d8e38a871306c62c722e2c3551551170e32086ea8b6319042aa410798ba079c0ac8641020e370a2cdce271dd1113e7b8844e890f21e4392445f8b9a002c2e9442f885e0f2c22f848708a115f636d8b3103ce34b22bdc71308d617d2275c48d093217ca26ec0bf062e14cc6c9811488631d3438a87130b1a0da2177c355051a31941d941f786aa0e0455e813d03ee21c212cc30306aa159c410423586060e0445987e1027905264bc8d0912b902de37a84dc802f272c7718a0480171be45d98baf0b621d1c39a8687002e2c042bd854b046a0cc41e48b0f016e13ac69884311bda3c946958d750016218c330862105de189c2e040b7816e2ebc5d98b0f002e0cc437c85b10e8e2c042a5839f0afa166c39a868706ea15ec1e482351a7e29c412c84c709921bac37482f30a6a0194205862f0c42073466b85c110da1f840a44259975e005c5d983310b622c0405b8b0f0df21d1c2a588b70e6a15ec6a68259002a18840f8880b0c0502de5d78bb30df216c45808235185215f405b859a8b8330345dc40b7802e2ebc5d98b01066216c41e486f9046a1d1c39a86870c4e190453880b710ae1ae469285f9181a25522cdc0171766160619888448afb2ebc5d985b1002e0cc41e48b7882af0c9409ac157026a1dea2b9c3950e7115763398c5086df0dbc5a9454b8d4e1cd2298c34512bd13ae37c85c51609136e3518ec4896f265479e8a6d12c5123e320880a88c71604624445b937626544be8b43176a3c82224c12d1a990d3e1a68dc7069d10de0d081f085170a2c33286b888630e746f68dd91721103e74c8984801b002c00643ed83c23dba007c9bf146a27b2006c00f001a0fb21f4c5f9135d04c6321813086db1c5c77e871286cb004c06b87d684b309642b042e3920601cc48042c18606344a14ec9590cda255a14dc16312d5096624783c51a99071e67e83691b1d058e4c28e9902c506964b78971169e25d20cfc7b1145d05ae52a8c95089a23c2086c8df0e2d035e0958d4c80cb342c03240b794e22a4c5bc8e0f162617e476140b592f6214c4a3409b9c8a266a03fc0b90ec9019e15688dc806f284450086671439008e25d857f09c9) (ReplayFast.packedGroup 6 0x268450d44d98c363b4475744599b9e189422c87e8898f18747b786ae88c7132426388dc88b305f428442d396520b4c3414261815e144c17b826087bb14dc53c42238d3e1a74006413987fe2aaa004c459064a0c8c09c819907ba00243af82210ef2088c304443f811e24cc28789d087770e342fc8937183e368a1c6c98512fa25e41a185f919550d86496894b135226ec11d89d08613391c1c6855e85a3004c6eb42cd98461e1a163c5550bd5066e0cd81f084ef31e45418c8084d3162438b424b8e4209a439242478c721904030423985661d1c29086e90dda071e320831a833b3b346c3418793220d7c2f38cb90ec9054e3a386e8828b2f1c3b2412992aa0c3c4c440c58d660eea05dc5210aa502ce1ce800c812f0acc1a182b7018a3c4c74a4095982a2532047c9d11e56267203fc0fd0e6e126439c40318dee0d8415080bb0e9a1cfc3a581530022004c0ce860f0062023c25f80b9012a0b34649830d195e1b8c372805309c601fc1f38129030e01bc1d3408f8176023c0a980110e9a02cc04b8145038d08461ec8928838f0a841b086f7067a3a4c02781c6833b054c150819d098a31fa0e3c0530496165c27d4097811e054c00880bb0e9a0a841b086f71926014c0278597038d02560188153098a023c05d873f0e9a0a841b086f71456146c04b83a3145a34041d3833d00de0254665419d81761d340ce89ce83ff0c34166419d81761d3439f808f02a61d2c059836100620dd40ce89f8811f054c05d873f009a0e4c66d8cc915f63ae2018c15300220a841b086f70062023c5ee8c92833b2db415081ff04220c34166877d039a0672108c21113be24c4163898283ff0a8405c82cd062a20d20cec2a10422277c49889f313da27bc63c88790f7e096c2778883018e260c18683090596253c0d4828d0c660c1c0ff415381761d2c05982a106c2054c27d819d04720b3459480c2847302ec0ce833102a613ec3a582a106c20c5411c8b29189108e66808b291005067613b815309f602ec3a58239033a091c1688683017602cc237846b19fe1fc401d880d0dc610fa168c0bb09f61d2c341846f195a33fc26f87f1097a20343718b931601091e13a81a116a9067605d874b00e202cc15083610dca1b8429782cb007a0674680823304ea087a11cc0bb04ee054c27d874b0e7e1d3415083610dee32f419e817504720b341238aa284730a8419e8175061a32bc37186e503120e9c6f5806f04720b4425e84b9097618746618aa31932139a168c4df09c211bc354427782a613ec150804f0496200c123c4bb18fd054e05d873f01660a841b086f7072611ec0a98593048e0b4426c8c7e82a7118c0ce824702a6030c64940bb86c21bdc38b82770176002c1c9c57f009909de1b086f70e2a1c5c23882a10022054c02a84f3011e36420a9c04f02a6324a05dc3610dee1c5438b8471054211ec125859300aa118c0a9819d192502ce15083610dee0c5c65482cb059a0cc405d80b31006091c02a82770e2a11c438b427785420d8418b82cd01660b2c65483310176200c0ce82470dee1cfc1c98c5b054204cc13b83a714e9200e15083610dee200a1c9c2a106c20c5c16680bb059632a419880b30726091c0ce8d011ece08ca1c9c2a106c21bdc65e833d072604ca406c2a106c21bdc16582cd110e340405f8803994a32f23f8c2a106c21bdc18a898d1c9e0b3405c80bf09e604cc0358175046632f23f7c51b080218fc28c87ed96663d121b7c5b706dd1f662ae8776848b091410d45158e462e645de408b823e032c051851501161f623f3c0d10f823ca43f2859d0642372c6c347d7990216845cd47cd8b422ae2236c53508d912ce1c082f50b8910562d0841488db19143f643c389c611b457f433b86761b6c19a4027804e01c410c427d880234bc00a83c30c36188451b827d1849020604084b31b9118f60ae8abc86a7305c4d7435189fe05ec7b941cf86020a340d9838104d6105443c8bfb039e212c3ea835106a618f415d85fb1489045628d831709ba02f40888c41022910ae320842a8f8b321c59547b1932227744e5893f134a143c79446c38bd617cc2aac14f00f9153638287c5164d132e2958c32896712cc029829686e305741b8445b83360232215c29f0aa9023643a808d0a9900d626384c9006a07845c9441b8fc222ca20cc01517250226044802a86e326fc00785d3099d0c9e007887c858f220c12d887918f1090e0258bae838b1f84015404b8c721d4478c8a771e16202c37486eb0a1614d429582f30096005462183ef058e07141218de30bce116c5b78da311da310c1f785a116a2096c43c87270d0e18740e681f1064e12743ab4327905620bc21587e705b226144a1897b124a18d41ec841a838b18e43a88f0b1016012c00a82c7038a23b2163c7510c721a6c30e81f104f61d5c0e5873a838b18e453b87511e161c74374852b038a202c025801518860fbc00986eb05e614d42858f19057e0dc4343861d039a07c41288757169a1b4424e865d0d0a382c22d82c7185e1ec438342bf936e24f44ac898f1392276c501832700722c8c31a88030839071602586390ea23c2c40580151e3229dc37582f3057e0b240e28ee104aa1b44343869b11da0dc66178da307021c8c43c87e11daa22cc13142c786be0d14163435f9982263a163c99d1326265c4a283a50c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c002874b06ca1c5c6518cbf0852179c1d086e90dd60bcc782867b029a051c1a080eb0a76260c58083f702ce00341f687d1147e0b6c16c80c7039a05fc27b862087db2eac25685f9126e120c4e240eb801e00143a583650e2e328c65f842907423c1433d814d028e2bdc3c5873d08d2172c25e84bf11ba03ac0bf8b0107da156a214c74b06ca328c65f800f000a1c5c0a6845f085111a62728ac91931117e22f86c114b9117e19681cb160d10e63a0832d0a7d10a631183698e9601fc1b48af5082b1cdc0be885c86d3003422f86a314b9075e5b181d686cb003c33e876d175d0b8627489f1056317e43b5424f8bf23b520d1c2431601055609185f713a616844f1412382462782007c74b0e261c540aa86eb0dd2003c179805506d21d3c12786d70da22d842f186871e3a14e42978429082a2c0434f862106ca068c36f8f8d14c21fec18d41a385c2068c1584365839a002c5f384c906ca179c2ce88ed0e4e21e41b5c7e105b2260a007c74b02aa014c2c6859108d23d3c0078b0906d5080e4bb892312ce257c4b2895d0b423ca20f5c5250c7e10045f7849906a1067e327865104ca18bc4ff8933135e28140cf85070a0a16742da85b90dba050426184c5001a07ac44b827f16220bc40d484391275067e328862f0c9e26bc132820314061d343768a0513fe0fbc30b840909a61c3c281859d033e30842c48d6d09be107e6f28be8833f24cc18389af1d36067c4098cf312d626745f687f70faa025a0cfc933060e00e41468985063624ec1c082b310f21f84403841f18aa127c0cf44d38db21b7426284b909f2361c0a7807d018609bc18d8d910b25099613287470b6e313c3098506840724cc1838039008e2784502870113fe0a3453889fd1c4e17bc639885910ae21544b587bf152618441018ccd039a27045408a670b3a24ea108c957128e25444908949129a25644aa83d90a26377a0a7cd8700a2053c6b1420592aa199c4a841fb842224aa0ddc95b12ae25144aa868b1575034e19680d2833f00e448988e710f221fc3df87e10ee207ec1018d9d040a06ec0e8819e88ff034417f888311222e5223dc52102a511163f68f450a02141c0368d84887329640fd44158e262e7c38a433d85460a9446e432d8b760cf20cec6f317061d0c29085b706de0cb41bc819d0de61d1c5a985210b6e0e743768c4b05ca218c28343bd8c823cfa19ec5bd00190cce6fc84de864f1d4466c8a1a85a71d345c342b58e9a1c4a137c16f02da0bc2133cbc90e09075629a875483731fdc4368d6b19da1f620bacd5b0e45042e43688670fc21844393810a8283131426188dc81c30d5415a40d38de610c429b8c4b0e723ab42468b290bbe30ac222858d05a5009e62e874d1715003e1988595006225a406983310b2a003c39f856303ea26fc47189f9028224c418180af004e21e443f881f0faa1f843b884d30a16174c79c898301c20e0445e8ad10192319c0dc81cd100227ba013c3310b2a003c3a5873f01a6009c4fc84e9135a1da479c898307022f3c3914027937e158c1988595001e1d2c39f80d3028224c405789f913e61c4401886f70822144c01e84d310361a344c1830f054e0cc457084c3098a237423d81df004d050618c852918ba2a9206ac5f713c1034e1988595001e1cfc3a580310ac6034c4fc8969137e277c4e789310f4a206c3088bcf192d034e1988595006225a406a83310b2a003c39f874b0ac60c7406989be820f0cf419b8175074d03561988595001e1cfc3a582a71ece34d406a8b9d16da273c4f989f9135a2ae44f740d58632041a069cb6d11c622a44ef898313e6273c4fc820705ea1054346826b01aa034c0cb87d110ee2eec3d385430a8204841de87a2801f0cc42ca80310ac607540a08f47001e26fc4c189cf10460c6475e826e801f26fc32386e90a161bac1798623187a20347a388e31152243c4ef8983126227e41c0800f1036184451f87890e4e1b545688c550a82065c133847e82830504415898284df26b42e189ed108627ba0a0caa5137e0cc42ca80310dee158c32085c30dd20c64193853b0ee60ccc3e987391b3e1a9422f817702820ab455a41418b2a1bdc0a0826f07f61b745b985970e9e2ca438a433387320e5c0068dd3044e12542458333041e12d421c482392d2273c49887a5149231b23b9c33113f2277c4b489cf0ee624c2193c3310b2a1904374850b137e075437b8563101a0cb44fc8381064e1c92196c3790b920e6419645c986f21ce46cf85c9001907564df859d0662165437b81d510ba1ce413f83990d8b38d400641d593f20cc42ca8b6d105e203401886f70ac6277c2d285a311c622a448789691056260c1c082f5001e206c4118a3f0d1a1d8c7998c9f13e607347828647126200f445e8d11019206a41a081d504361c544f786c51ae5003e00784ce905f20342858c3b0ba51a361c08611147e1c8c64f86870d1a07346b989ee90570c3c2e18aa4901b192452d48039d3a13ba21acccd02bb057463442458a2631a42678ceb015a029452041bd837a091472943df87f60f7c21a47f183d62c4430e477d880e0cd628085b506a108be029822f196a0cd21a8c50506a21402354c00d0b722b340b685ec817f02fc2c584e08c1324fc34589368b272c742f5871308d61a0a2aac00d03e23a1a284c0691ee513ee36e88ae89e7) (q (ReplayFast.packedGroup 6 0x27020f4c2f7042e07a450f815d1409085e25c84c10db2270c5058de7141a0bbc2db874706ea1ce2101c3dd160107ee25c84c113ce22e4479891d138e282450c898b03d2159c0d38a1a83ef14a425c84c506221a620f4c3dd0a521b640eec1530b6e1d1c534826506f2040e0818d86834f0c040fb41a187022fea0aec30114760d54547414b8cda15320a2c14114c213d462e4097812e2eba075c09709721304000860312d224c44df89df13ee2af405785d302b9039e4ca89271326251411d899c8133133c0fd8932812f148407584b909821314261814101ce13e404c85b90b6a068453b80bb0a121bbc0a58145012d052e187814a8343039c2da85b9001a026429081410dba1b640d086410c8e077440e814b0e9a1bb410b81a71c1208ac58e836c83432c0c32780e70b6a16e404c84f9098a130c0a08897047a0fe4171414586363ac40f440e78a42080c0a281a101ce0c6c37687510c9d039e0d081450406148426284c30c8e052c3a682610a0e38ec073414b81d6235c5ea8bff17b212e459a84c1029506860758203028a12e42608a77017623b459a8bd917fe2f540a5c3811d6617fc28980af10f2298c40f83550b1e27a20a2c2030a4203ac25c84c1098a050436e86d9049e068453b80bb0dde0bcc18d81e11ae623b43438f890d5e050c3f881a9052e0cdc0a58145127a25d44d1898f1cca28f214bcb671b7e39fa0a2c14501660bb42b38e73052e219c30884f285db229c470890d1dbe259a0a2c96306aa051214bce73096e21b443380b310961f5430882971cae2584318866d1789068629082030c72190418d86ed0e9a068427e82e38a420c6c376874d01d612e4260826314e208440cf810f069221041aa889e8343190407584b91e0218e4262824f0982050436e86d90a0e039c32b806b02f21abc31281a1067e179c108834917823bc4163cb651cd509b61368a18849f01b412742038a4203ac25c84c102822c0416c82e30c720b1c1768eb10812202410186870e9a0d26538821117562de431383551c1e31cc436848113fd0b1e31c814103da148436e83f905d213f407286e3101201f4275848d058d0bb631c814103da148436e8df7064a1b8c17684fd01ca202413f800c864b01f4172c16f1b0d0b8e580814103da03ac53b87fb1ede187427e8f8907f10b864b88531128239d44b542d98dba16c214dc67506ae30e214bc3550905098e0a78a571245053e1818307128102ce4978923124e159c5364097812e248c49f8061124d025e4ec8e2104c639cc43687d517b202cc04b8cba80fb361c0a7807c84c7159c45388e1121a259c4f58f0913310986206848900da1b0a101c50705ca1bb20ebc6e918b21bb2075cb010db203ac2e48747175d03ae0a080eb0e56075c6f684091011075e075872b03ae1d1c26084b90e7e180c39684c5028227dc1018e070732093e20480e70a0d080e1b88e7283af1b8427a861a81d7050436c83791bda075c18d80eb0dd9075e0a086411a3a29820dac6390ea21484025831b0de106b6000834882cf24840a6c3d90e1902ce4fd89b112da254c11d8934812f0c0c04b409592ba250c4be8925047625ea002c0051301000658180008013368c2fc800e80031d2c37480010a562eba000c74b0dd202543a586e901d60002002c9e1135625344b3892f04c226f2000c0050e96000437582f30dd21bcc29d80b3001225dc4ee893f1396005c37c8818801302cc00086f50e961ba428586eb05e61bdc3798009197e080c0b38da3029a168455b838c829b27944c0814d1331059e37b86f5125624cc496892f0b420eea004c0b3000a1d2c37582f319160024131414d870e03443f2877f0bf232044f0408b86c22592004c74b0dd60bcc00280b319160fa400086f70e961bac17986e90a16001437a80b3029a059c45688e7122625ac4e089d11c7e278409180af0686025c5e58819011600220b3c74b0dd60bcc05980051d4505364af8995133a25146468992816700143a586e90a76012c58040058e960012007c989133e255423f893680031d2c0008005991e2eba000c0010e961ba4375800506ca19ec651800f016614dc294831106d223b2059c74b0636053429d8f01188a10e426d80b2829b148431189f8801f1d2c374800f01d71484170400f8e961ba400780958a6e2eba007c0950e961bac17983650e2e0d0433d800500021ba42858ca30636322c16a800f0bf222b4473891312d627844e0899d13a2048c44589af0116025c40c882100131f441e78a8503fa0022007c0010e961ba4007853a812b1d2c1b28ca31c65003e000800506ca19ec65183c916021ff40e5875680031d2c374850b0dd6001400783650e2e0d0433d8ca30cba1e2c28d852f0a5614cc04a8e3300010256002874b06ca19ec375800f0dd214cc18d852b0a5e19f404a8a0509b60a5c0eb8af50101025658085f9142a136c34d8acb00d20202000c71d16da1c94179887910ee1e643c6800112d227b404a89ad0c6a253a04ac7bf05c61f544258861193606b40da81b31d4a0c944d6809511960f5c1e88b84800b1d2c1b28717194632fc21485e70dd21bac1798f050cf60d0400285210a560fb43e88a3f01d630b414d40058e960d9438b8ca3197e10a42f386eb05e63c14374867b06820014292852f130603ac3e883ec81d728fc127829a800b) (ReplayFast.packedGroup 6 0x12ec06b85611bfa375a01ac12d0a9e00d2095c4bb09c22f7c1994091813619043748009001631740c887550d920244107861908790246320801701361ba4004800b18ba06443aa86c907be12ec0f586cb04461a74187807b13ee1a1c1798cb10c4207dc0fd820b0db606f446e80910256109c0f4821b0ac606a42df8e72837b12ec0088dd71c9a0f8c21381bd1b2a049402a420b89761b7c06b88dd1bae109c12041fb8dfa11220fbc641002e026c3748009001631743aa86c907be1b2c111830f00f627dc34382f3196212ec2ce817d02ee07a42b185490492042e2f3810b1ce507a600584bb09be13846f0842701421bf410d81a903ee399c4bb876103d107de43c87d5057625a20c8c09b0d0e005c32086e918ba0c3c1798009196201ec25d800b09963b9c2ba875101422f7c726855f0ab229c437e859d00d2331c2d985ad0a12179c0f282731632109c085821b1c3e06a470888790faa1f8415d81f71c55026e00b8c5d061e0bcc0048cb10c821ba403d84bb001607ec1f2823d001a187430d81cd03c2082c1fd88dd0256026c2ba85b30665026e46e800b0dd200244fb87550122108c369865d0d0a0dcc5aa8cd1013605fe2f3836b10d9024646e812b0976002c26f84e3117e396404881910dbe1bf42a483a102fd08f61ff861f041e10f425384a90ea907ee00b822b07ca07ea115cc5d061e32c403d8641001603642d68575155d07ee00b86410dd231740048cb100f6002c0fd89f70eaa0bcc25d861d0c36082c115806d081608d658c82d0845712ec006840514be197464c84e301420cac5d541fb89963b9c2ba8bdf181e156454880690b66156a03dc53306323172032c31900c9005e00b831916022ebc032c53718b900d601a806d01ae2b24032404d83d6012200bc1fb001601341158b0100f6005c26082070c8200246b9868714ee27e44fb88e910ce18443b2422b80160134580807b002e130410385e703f6190400481cd14ee27dc474886d0fc23e4a10bc59f10cd081e320830f0afa2f445f1803d02b7056c10b8782802f01ec5808641001601340048207007a005c18781e702b61e0c20c8217849a072200bc0171142242c46d89c9139626ec495822b12c5005e5d585e7042e269449f8a1f002e27747868990842f2de410b88a11216236c4dd892b045708d44be42179e2e30c40578217163e0caa10bc355015e120c66f832b0faa275432a8996840f07ec5808baf0a6a29e20fdc07b001601340048a7103f62de410381f7015e0c0c19541fb927207ec49e42079396265459d8d5c83f724fc3048d5d124d07de42089771aba257a06bc4c9002601b406b41e994720d5478b8a7e80f707a4004800b1602090c320880b0eaa0c545808cb10c82202c121800b009a00242ee85350bca148401e80351ab2237403d85590aae1b6c769407b8016112c03d41e9862a2c0465886411016090c005804d0012004c15281e90bba14d42f285211da615647b8840b1d5d07a6004800b1602090c32081dd8eaa202a011c535007900260048579175d002600080230016013437a8009175e1d3429b83ad06d905ae1878c5c801305ac00080230016002402686f506da13242bb4095812a2612061c5f91c4d00260058023009a1bd4000800902d60db2004c1dd0002008c005804d0dea07ec0618679001207a40fb41fb80a22ca467e400983ba008c005804d0dea19e400481f799c22372004c02301861bd40ee800b009a19e436f8da100aa31f456a8baf08621d34414846b0b3a16bc2d987871e76142c3d88009011d07a618a8a2283bb1bd40ee82b5175d077600086f508ca1a0c12b871702d71d345d7407b80f61d4c22740b7880e186a03dc4930d5e3b5c0358546804715fc25d81e90dea02dc0118e4703f61c642328cff0a66000403d8bdf02d607da03dc001016e33fc29981e915de1b842bf86f503f61c6425d80231c8e119434182550dca1d3475c8cb300f6077455241fb816e33fc29984bb03d21bd4011800103f60b0c36f41fb8afe12ec37a8e4717be07dc58d816b91a23b2205bc1e9016e302c297857f0dea378425d8001181e1eb40b5855683d31bd40e2874d03d227c20fcc0d1040d07de0128c9d089907a637a81c50e9a3dd20eec8dd0976002c01184d9078a0c220e2c00b07260cc42e787170a661d3c18f858483431ce4113854b073200320a5c97d07022422015caf1012e14a407784b90982050436e84e900563d4461d83bd063227ec4b689ef13c6270c50488b1122e23ac53484750e9a009c50689871bce0d547348a3b070212cc17a8cf70b46169443680a9038900ae5d7802b000230a404b803f03ee30bc5dc814b0e9a02ec000819d0c9d052e5d580970a521d3437682f309821d3400088ed0db20e04030814b06821c5c58e8db31089052e1468bfb076606cc3f98611183627f2015c097007e07dc5d7852901de12e426086d9005625744b3896d128225d417d83dd12e20a340ee89630ace233c481895d12ee22ac039c38110ce21c4308877104d62b1c39183b902761694348877a80572ee404b803f03ee080c0fd802b131e05744c2402b812e00fc0fb820303f600ac0f4402d8c6e0f640a5402b8e3a025c07784b907023b3c1c0828d05ee13a41aa815d18c22ef40d0825d158e1c8c3fb802d03f21efc3ea87e100e60ae40b2802b0152))) (q (q (ReplayFast.packedGroup 6 0x1c0401b870101ce0d2410280810ec2039406d8139119219741218639066a0d5408b8d55001a0504422837d175e1d4417686d105062fec01f81b30ca627f20a0c117119218e406d8139082203941b481410c360f1c1f78243066a1c04040876115c21bf438d85a11e960bb453c8ce706ca142c19980af0ace08020a0c6390d25045e464863901b6186c464863901ce039409c8411080a045c089c7511e95039e06d8c851191020606d88c90cba1c04040839d0736003401b86390e8a2dd4268408181b604e420888c90cba039c14986390e8a134436786d1092a072c1288c850101039e38080db11921cec3a2803681cb232438080e7022610240ad800d02e207b40a08f4b01ca0dc20b8c0db0c39056e06d81ef0c3a232438080e68227232406d87010c36039e31c803681b71c0401b88c90446036c1b480e50272104406f824301d61c3c7a540db9e9623241498243066a1c0434d876109d2088c34381390ea20bb41aa803f061e170a01fc411007e039c06d85370622062c08940e786ca08142088701066608ec1b980e706621c6c0918567013d04e6464836102b61a7409c415b86c2083c464817107f60a4c7a5846d02b600ea1bfc8c90e02090c01b417186c21c0446481711e9600dc0adc7510622056a149c701006d05c61b08f4b041e00ec464865d0e0212c41498037094a14d43a882ed001a24440b88de507d50a4e464820f00761c0401b84b10a6a1d441768911096a17aa107c7010cba2324107830f006d083e0f38d9b041e18ec598815902f200341118271052604c421686d286f7161c57f437996020de429b8f4a86f3232431c86f10ea227b21b9c2050e020d241b4850f13fa19a43358913115a239c626834b0e363014410800b0fa21f542b787610eee03d41c5865486e31c04387803681bb0dac282850101ba14221b5ca2902810da64ea866713a10d964e2866713810d864d98667135d0d265bc820514e20c0401b81a3066b35444b54333926e199c4994173865a1cea019c03302e60042019c03302e6004a195c9c5199a2792194c51708121402193c5a5070a1c9218fc35518d50c263a68b8285ef0c4443242078856081a177c5370aa50bb62958a78831f0dfc0c183b882230c34435829f00f614cc5c480bd02fa292c01f811104a6137453780db00aa063c3a68e0085a30c3414f81ed05a10b8e77386fe85bb0c1c44242d185d22a040bc80e8858718340d487c2856b14ac53c827c855b14ac25c8cad017e1e1c155c467049d0aa629b83ac854b100426085ad0a010a660d48cd8852f1bcc0d642958a661bba060c0c100da122c22b428f86f628e2143c6310ce206c45e2424d8282345c12681e3184909f62928add00762f0c48a863f0802110c21d844504fa178425c8d5684e70e14592426b8d220e0c39142618b3a13fc325872084af34243ca8eb484ab1b64200851f0669093e06084890b6a2a7a126c5231749092639f86f30e6d090616a8582847b1c7473441f789d207da0cec001033908d638088d4845f0c0417740e186060382115c2a908e908860a08e48843f118c712421d855a08ba109c4c30ef9083e5128ddc826712f409940b981722372071c0e311b904be09788dc813b027446e409381262372099c4bf11b9020e04188dc8027004c0994011802204ca074c01101d1082e3308c0c83f725342b38948824f049c50f4091812225720fbce5f1cba13bc11080d1125107ae14687c4816b02d44c941e98b420e044bf41dd92b22524666894c837b0c9c49f41919bce270a0c3c389050e2d120bfc4dd00a9045601f8c5f0972045448d417d817a0ca20bac6fb1a320e543a387390fa616f42dd8d2a82b714e431f86f0822b0c5c2948cc5022a17a4537413d827a0d5443041499a1a2af206fc31101be052436e83af028105261888529174a289c0ad86ab0291056e2948a2708122e940be883710c60aa415584588293373c27f83f8825705f47c541258c7e042e20087fb0282013204dc51b0ba100d65808025802e00240058641006a14ac012824303b9006e00d860c804b005c03d80350a5e00f4295851b0c820024005812b083204b404d86e5004a05244fc8025007a086c14a8d9513ee05d432e815b11fe365400584bb00aa18745c986210d0e088c1e287230f5a049443b86fd0b3a2a4c08589ed13e21c0c3da4175807a086c14a8d95050612ec005861d172618843438223078a1eb437e85e701ae061c0ba83a508ee257a0adc61d17261b341f08e548293084c7b181c900a63c72012c419007a052410d81c9009e002c4fb861d172618843438013077e0094629856311da29c41d58f751d1905260a4825105310526005828f098d026e32085c301361d52096c641061e056a095c035002e01ec0e681e70a5625a4004852b13ee035c617852b0012002c09587df0fc22a4c1aa812d0e0e0e047a48e8e82570b74568866481af3c54492830312b9026e10f821d08320a540e44091870225da01ac09b0d0e005c32086e918ba0c3c1798cb100f612ec004800b032227dc3aa869d0446024411580350c4208d45c94035801612ec0e680350b3a05dc09580d70ac6137c6f086fd0bce04b416b8367029104b64bb8761147104ae43386110e4227e206bc7050e1238143b08ae90b3100d60f081cd001604ac2b1803501ae1bf40bf8e7281af) (ReplayFast.packedGroup 6 0x190423d8f1b02c5004e009809383422bca009c0131406001404a89ff01261d1c376831512a2204c4c28f6b1266211407e83451a1e1ffc3fb89fb0fc22e0c3e083250b6e274204ac00514f22bca049c01314061d1c00286ed062a054c3138813130a00fc04987390e761bec3438845012a27fc53c8b00812b25446928d0f0ff21ae2049c01314061d1c00286ed062a254440989851ed624cc0a9859d0b6e274404586fb108a023c3e085110fc226bc3fb86451a1e27fa045c20f1601004e3a3800510263dac379829700622704009874301161ce2009cf6b052e270401886f30e8e0014409801304fe0dbc575808b8b3a10fa009c0310e8e001440986f300fe00047b5832d10ba0c9418486ac800b1d1c005850b0a4214ac29b853500260dd45808005091e022c379809501a602744d7876b130a24cc4a8803901a20bfc16d87e506421dfc07f8b23110606041f7859d1af6152c11380ab0dce024a069c08b1602001402580130a561d1c1cd8f0b061a034a04ec7470a4214ac0098375160200142478b41009614d40a3808d970218bc61780d10bf226cc4aa83d905fe1e6c526408b9602001402585350e8e123c00f85210a5614dc285800b01160c3414f82d1011a21d454080a1039a2dbc538862f108a02744e489a71256271c4a4803901661ef416e409d8b1e207c4368b79013a2112045c00b0e8e142c290852b0a6e14d40098375003e2c04002804b091e05041f780fd0116066c2de80d4833703f41cf87e90d4e18920a0c8cd14e2211415f8345185202cc10887f517410356009816f00d61b9c5808747000a123c29a85370a56148400580ab01260254398862503360b2c16781511d7d024e1c78731012502ae36e833d085e17c465382890795024e36f887509f6024c6dc8cb6812b0a8c55a408b81fa002c7c5806b0116188430d8d7b1a061cc455a408b94e218bc42283ef08160afc00a8c2903e207642e040059602007c42280130a6a14dc29585210a1600141cd839d065a00343528aeb0282098c005883f1916022c2fc89c113c231344b5408b925e09744954005803e2c04422801306ea148429585350a6e1d1c00580d50b8600140a3809501160bfc17c89408117022c0688c8b149a1f7c3f28bab0bf2181454c879d057a270448988e712a21e9405588bd183a15940d740d5803e004c290852b0a6e051c6d182f301aa21120a3c537186103566178375149a1f7c5d5879d06860fb2059ca9319ad02762b38ac0803f068458040138a4214ac29a85370a161d1c0058201003e1bec0d087d3040a1ce46a1832d0b76175c13c819901660a8419f8337028e004c008809d0dbd02ce37d87390b3a07dc4138a99166a02cc5ec8beb17fe1d9c4168af306820f64424897a816707dc4138a99166a002c0598bd717fe1e942b380d483331bec15389051b1502ce380800b141225b450389c3126a06443d2881f10da390200fcb0104120a4c1478845040214ac29a85370a42142c3a3800b0416007c2e182e105622ea477b892305fe257200fc7010d622114285800b05e61b9c18582e904a239c4059801f12461e7c0d240b3938a3c846038b4e803f0ddc35f893711fa231c49780b30cc2159c32c825715c602c4302819907aa007a174c00b03ea0b840fa82b1800a204412ec5f912d63134499420b84120a4c380828f108a080429585350a6e142c3a3800b05620bcc373825d05d21a1c185830f0c6e082c170430b935625844d38c4d12510ba66aa81728563083c36d87470dd60ba43e382b085c327944e2893712de25541828c4c84130a4c29585350a16002c1048a9905c227944d989c50ace133c1ec89fc85c30a3c104884505262a4c3308cd6841314dc61887df0e8e14ac29b82010412211417087c113110b863ef87470a5614dc1008209108a17e43e08984841333d4785830d053e2b0c669820908b50ac630a8172848b159c122429396022dec107c747041d0a3e6148b010e8e1a6c0b9873b0c72176c3ab425d861a0c3c4a08959129a252412c892084a3263c492898112fa250c626880b12b908163a386fb1d220812107cd9f040b0cb439c42018a420ac44ea407d8e8e3d5c03e41ed92e20e6c0f5895c83431d1c37d81a108e60cb20b8c96b12e219b466b897310e21dc44b8894102e2343c4ae417190e21dc418e897117b2250406f8e7104c62c820a7c23f108a1c747108e5b0cda053c66b415b903e13540528c3e829f211411f8e5b00c225043198903119e219c4388611150a1dc41c48e7105c20df4146868f07660edc0a78156828319043ae4139910221cc64b411781de0c6418b8943051e224a089c9af128e0a3c4b040e7908a1bf46f040e58b7234a206dc30b142d03660768ee68137191c04d8f5101b100fe580803781ce1c0401b80e5004a081446480db0d361d8401f836706fe318419a40e78e0200fc46480db0d361d8434388ff0e450396380871b0e0200fc1b388c901b61a6c3b08687006e0e04391887715260dfc19a835518c231ac531820506ca01ec19940db8e0200dc46481131e961c0401b88c90c72197436882830e0200dc464804b066a00fc1b380db0ec218e447f861d06aa073412e40db9e96232438080370c721d14005871b05da012c23d808106ca0cd41b488450ace0d2c1ee8b8d104a0cca040c7490df62c341968734807f)) (q (ReplayFast.packedGroup 6 0x3c7c3208005003230a4077803702960cc403981fb0ace1f3c5b289e480e719b41988c2f0e0a219c3088381183625544f2891911de0a3417d8072806f0cc418b80ef1226239c6928951130a27044f082fb0ace01cc1bc8704804f006419880131e3e14841d6874d062e00143278b35006e2f5446b8381004e02244fd89e11dde159c1bc83aa81130e041988c290bee19b40c8832f0755006600c8b00806f08ac12640278e9a14840138a02803321142908013075a1d3478f8c29000a190406f8019143e28144c8895b010231bc687401980263c7c29083ad062e001406f85e70c821d344228627185203bc2748019006e26144a1835f120e234c4c7828d01022efc43388710d1e1a44542877102ae0eda01bc2fb12a2223448088cb12b20a746ed8d531aba05843478691145e36a4080401981be1904422874d1852001400c8d25140626141bc87c48033006414689590102219c30881ba8033179c07784e900320d14767401987661fdc3fa87f30fc22a4c3c68611010223e448f898f172a2cb40b280891479004e6148521000a00ac00c862700261d3416986ed1eae30f401b808b011a179c049896b058e2502044cac70111024e1238844811b1d34290836300121bdc7988e2f080e14045b9808c811714843a68c3d0056001450289b912ee256c0d989cb01162f1442687630e66217c1a089a50fb60d8c37b8f311c5e1c5c20384710a0202361e585b508a1022e002865f142900de3a685211842162408485f5055632b2009c0191bf6001400c864f01be00ac614810f011602342908f35070229c4009803712d502364c2894302ba2572045c0050032193c06f810f185228144bb807d82ba256a01bc0751281006600280bb1e7e339c08780050a4203bc01580bb0dde339c6148f3f14e2006417988ed022e00dc4a0809100eb2d944b7403794e2004a00cc2f3140a222c4b58a0300270e046018a38800b00143a380130d0e022c01b8f6b02a61bb431383151602068402586a70d4a0cb419287390de6006453888450b8230a200cc74700262c04353832d006e3dac04580050d4a012c19287390de6068442286ed062a0bcc4098019136e25644ed898f127a00e428887e6806f2c043a38005006e1bb40a980130e5e1b6c045869b0d4e1a9430a86411b0e0034137818b063500de0458013000a1d1c580869b0d4e1a94107832d001a01b4172401f84fe384a00cc0190c9a11ea00cc747000a004c23d80190b6e007c35386a504ca38e4006401f8e8e0014009847b00321bb42db864f062a00ac6ab84971a8601f200cc5b70d461a84363800d0be605bc0b68acd16a5004e0028747003e00647b588130116004c2db873b0e6a313c6ab80751d8e2b340258eda802700643a380051026004c61680130e8e007c00280191ed6204c376831501162c04025884506ee00dc049892d13b60a5c0468b40812700647b58747003e211400288130116004c580804b00ea167404940378e8e001400f80191026022c7b580130dda0c541798b01009601d42ce8845006e024c4a581eb13ad024e2d58f290bf214444d9408b800a19340a940818cda335a03ac73b01fa0c9200cc0191601007e37d87d30e6a0e5c1964019802600143a38019003e29e403a808b010225bc509815d141d022e3798dd1082a3b1400640818bf2004a03ac019185a004a00fc0050e8e1bb42fc81288033004c00c800502a619045be401985aa004c0028747003e01d400c808117021d1c5c1800514f21bb40a982650b6e00ac1488103047102060d08845000a1d1c4b2815314f22e0c13285b700563bec0bc8aeb052225d40f6800c80eb2eac00f81a1108a004c3a380750de60004184836d0ac616242fc89b3138a0f642868aa110bd01d61ba8013000a29e45bc85f91136283a00fc005049229e45d58013185205745bc4013802625ac0028747003e27f403a884501020dd41cd839d065a00340458aeb14061bb45c3830f12a2024c4ff84ab0d85024e5cb8e408117007c040839b073a1b12040c01312d6007c03a884506861d1c002808100de16ec0b987390d421a9437989ff14e21bb418786888103007c3a3808102e6022c0f78b0081171d1c040873b0b6e2744009896b003e002c4f0824914060b5400287370dda222c12c89c1170e054c36d86d902e601ac1788d7101d239646d384e28103022c343801f00ea21143a380050de6054c3768a030c4e0c3c01f8951181a2bd44ff40758e8e1bec1ca81750ae61f4c5a983110b7a0cb42dd82790331007e00f8075040a02043508ef280eb103c4228013003e0004501859912d6261417a800b13c222b44738913000a1d1c0a981d714f2191c07789fb12a2074c3ef87e115261e743c686010fee348c3378eb51c3a06545c2811b023a047c2b4875b0ebe1c2c3d587c90cd201d41148285076101fe084857a803f024c00589e1003e025450186f3002625ac45688e7122600143a38845081e01fc1a189fd06da158c112859d0e72217413f8d33073e0c24172401f803e1f843ea881f012a280c379801312d6261417a88ad11ce244c0028747108a0d0c15c82b7013a30ec4a881d313f60c240ce89fd06da26bc4e885630b12270405480b10c0a143467481ae813b004c14b84ac812b27fc009896b130a0bd43a38599003e211458080371c1e1f144368d250fc2) (ReplayFast.packedGroup 6 0x1d3437685890dee043413481ad09ce01fc3a7407d93ce1a2c4f2402780e62cec38e832f1c4e18fc3208003001201f442080830116283c47788b5123227944aa89b3126e0f642898027090a2a6414384d50bf617f4052875f099e02b42b28778804f01cc197864112aa18fc4d98083126e00e4289871d1c4e0f6450786270f7a2014210841d07de0c1c013408b80e61c740614083800601cc38e808301131d345e7408380e61c741548bce80fb01cc19786410c7e2cec614868b12aa1c7471389b3047624dc03e8013179d01f661482b300e62cec38e832f1c4e18fc320800300121a2c47788b5123227944ea89550b420c040e78c8b13120b4c5e7407380e6002e00289ed000a2dc2001c0030016389c2fc8b010006002c7138a710cfe19343208627141e284c4d98955142a1a4434789f101b22cec19883d9108a01f449b801313aa15442b6856f1626354c00d85a903621e8203ec331108a26cc1ec800b142a255448c88b511de00e4289807d13aa13042d68d5707de1074059880480fb144c1ec8d650ada15bc03e886d1096056c143877480fb0d3c1a6878102b62e3c2d4848680eb0f6428984ce80072c045d780051c4e189c32686410bf200147138a71141e284c4aa89e5142a0574146868f0d2225bc001870501021c1c33b832b0ad615a44228341002a1e8415089d5070a292c139860910fe0c1c0c18efe8007283c0028a15136621b443788671096096c42d86110f122b9c25080750c1a06c4001856b00ef0c9c3d040038bf6246445a88ef064e1e840018a2f101e1ea422381190a8901d60028a1513660f6420b8413138a2d4400a89d480e72e9c71340718a560364377406d81420d04014405586020a141c186970a29013e150803381ee0cc2014c29f03fd009e34386b516ee189200cc97306362f644ae89411e6a009c4b28029003225da013c923004e258c0148977012225a4176897100ea25aa013c95d004e258428880d1007213340148977012209dc4b38331108a1edc3f187e50fc22afc3bf887909e21c8c1f786870c4a186c0e686270c7222144b84029800a25a2013c63f0dde14d44b4401997b225bc38e8091128200644b88b6512d500660da8968802b12e400985210032009c00a85d90b0e162c5338daf00ee30d427140158032009c3a684b9002600f42908005195a2a240508bdf002a0efc1f3805100a61e3c5b38d151cb2299c1a3870f0b3a3714014864102d6079406b8a71043631dc038833b108a00cc708887910ee1f545498cd7174625d2019ca1f1a2625da014ccad002a0efc544801300320f9c0288d151cb2009c3a680050106114c3178029006625da014c26314ce16743a68a89014232b41e6806c802b004c00c8a89195a009c3a684b90a4200146ab850500aa16d42dc8051009e05440068d7d07ce00540e480290dde0d441878b7915fa08d201bc5f702ba254a019ca1f140a01f450d4029814200f437180290c8234dc0f1821917b22ffc422828314e200cc1608a1e80670d0c1be830305721f741d9402997be0284131864f17c211847c4833b16f229c401b8844804f12e40098521004e355c28285b9005200cc6be837a805312e40138d570b7214842828a870c4e1bb400c8013000a0c3c173864f0052162c2c4805509c60f34754826111d9015667c8d15044100a60098521195a2a246b685f51bca093a013c5210dda0bcc54380190972004c0028055014200a418780e50c9e35b420484070c2e361c0068ddd09fe0bc41ba8391108a009c20f8cac804f158c2c4826d004e294c336803680ab12e42908c3680531484543801300aa00a45f4805108ce1e1a036ca7117722de4002806d1226239c456896b13fa389c62b835b0e4221e43ea8605035e0aea036cea5109a1d8c5678baa80ab14843768a870032004c0e3825e806f344c0b88976803312e40098521000a006454386ed055a204c18a85871af21624327803317d2101c30b84e3067a02e416486df1d060b8a019c4b90a42355c28285b9003f35f476c83e709c5006629084b9017e004c01e80191aae14142da85b90bb237540068a891afa0c3414f84430066193c0f78cf1003e1892019c1e31b8209c410c81c3037e01541f080e280332c0429080190dde12e41098409067a00cc6568a8907ce0b2405c84670fe21aa436f40338a42084c19e84430e9a12e405f8013000a15d42ec85871af2299c1f3803309c602e46bf86df074600da00cc74d0a4212e405f8013007a001437180191baa138c77384df14ce35e4019806d01ca02243278329145a0034039839105c5022614f8e4f107a078c0ef840280db3b9c29084b9017e299c01980c71af21d3400286e3007a35fc036806b074601cc3278bff081a1adc0e18015108a07cc10c828317aa29c40448a1f05fa1f12044c32f05fa12bc5ca40739af21d3425c8005080e0cf405c86df006f087417140198c4e1d3429084b9002600141e68be9077e014c2c3846708de0cf454480d9017200642ce85b50b7213fc206800d0dbe19043098617031a1bfc1188bdb14e20a040d48375004e1834423884d0c2203e43928005137206f44ad4027833e254200cc521097202fc5338f071855004e2908013075a3c7c00c84b9198a14742ec858717d236ba00cc0131e3e14841d6874d000a009c32080df021e23b401380df0026)))) (q (q (q (ReplayFast.packedGroup 6 0x9d421b413188021d140028daf0b8e1fbc3948131007505e6348818682eb19b41468c70825b2f8c096415f8c820c3c16c857d17c6057a0b9c30f0c8215f20b7c7e1070d05b629587511025059618b829507c610cc0bf4163945a0b44099416193a2252c5b289d482bf04b46d6803c82b7056c319862882b7255c3158a0882af252c31989d682a305440994153935218dc4eb415183c21062097c3f70446355400640b3825e02ca0a5c0270f21051e01f8704828b35944fd4109821203f20a0c5a1183d04f64ff8001140504d61c080d119be09dc4b340d5820203f2039c8a513b604744b2404181aa0104039412b8082035409e4127808206e208fc0d50082091208ec0d5008212ca08dc0d50082171208cc0d5008204d208bc0d50082352a03cc0d500f1045606a87a8821f03543ad410d81aa1d7a084c0d50eb1041e06a8041145d040e06a80410f09040602080d50f0103fe020877681fb01043ba40f98082035445289651296276c0d3897e81ef010406a896b130a22b44a881a7140503ce0bb833a81d3279c2b389c68157010406a85670cda099c38288670c221e2441c80aa81cf1004321836b146d037632184010a4e037206ac8e70bf223ba022c045131d034e02b80b710ed016e02c8a3b0185016669e870480af02541988764808b349c4c2404380860c4c0df8132808702f418981c30a590106021805b008a016402080570f4217e448940cf8e9a1baa065c51f054903161e684e6818727042b389e0817f01a409540b986960ae453582b3111e2ec474a40b7952600fc51c406780ce1b7a059c4630dfa087c57d855e81632aec52c8cd880bf30a447680031602124413e863f011a104447680b10166025405b890b114225244dd805f1381025639080950e4502de43c887710f6096c549885b016e19b459781dc816f048c499898518da2742059c8ed0162233419888450bce1d9443b887f15261dc40408345078102c64e4893d024e263c4ed872301a2143c43c87d70fc227a43e085808157150c336870510ce1844436881f0e421c94125868f02be28bc3f580ab08aa0f4c22340ab89ae021c3d440a9938e2d2c4e2409d8752333204ac1e90f9d02465ac89ba811b3c2c0ea8442809b18fc25c804c80db31ac0368c68803f12e428d8daf0a0a05ec00f4089866e0624083827b0c39020e3a88c8e80fb01bc03585d480ef0e0410b8e4080e7033c0658a3080c7124408a404f9352276c4dd8ae513a1009e00580c30006285400289f0801f0a9c68f400398520cbc345800f1426013c0318b3b00f614cc4aa80270005018e027868b001e284c38e807312aa018c001815d1c4d000e38e80031e1e2102039c04f0d160cbc0018687063201cc05b8529028a03741f284090c3a00340f08d670e1e27c2039c4cd0d16003c509832f13aa018c0b58a71006a0cac03e88670b42184424d4063809e1c7429b8bce809f1a2c0078a13065e1c744f8804f167601cc0318955196214d42908e27006a15442b3807c80c7000c197868b13e201cc0278b3b0e3a18240078a13123222d4477868f0d22183c146830700ee0b54221850b0a6a14847cc89d50c6e00e4044806301061ee41ba871f03b62b0c3dd80c703fa200a044c27315063372041c28d00c628bc3dc81b90f7e076a03bc68b0e3a1824183804f1676003c5098919116a23bc347869113123a3403b87e101061fd43f98a930c2233b42ae849b011202343d040898b4a03344f28b950b01020e197868b00e62624348868f11de22d448c800f14261c74304804f16763a3403b87e11b3a207c183828d031e343c0c28d6b108a1e8419886730ada01f46af82450b4226cc13e89d480ef0c1c14687f70372063c5174073809e2cec345871d0c12003c5098841015e01cc2b389e50662211453880351a260c144aa40738e3a21040278b3b0e3a1824345800f15b6284a027c68b13e21c74304800f1426246445a88ef000614ac37782f3009e01cc4208e0510e21dc403b8129070212cc56f80f11b9901de345800f14261c740398027108101ce001832f0d1627c429586ef062a2554146830d13123a3402782f30e3a18240078a130d0e18740e68a711c4e1c14319886d10e21efc3f08771110a0b7c07983b8809f000c34589f10a561bbc17984cd0e3a18240078a130d1e1a44039830d062a26247468955051a020c3fa87f315261844027808900ee02361ab8c1081130d647074077923222d403b8570809f19cc2b4870713ca013c58940839ad60ecc0c2818f0f422c4c2b482a100662792039c56300061a2c4f8852b0dde0bcc38e8609001e284c48c88b511de1a3c348884106aa01cc43688710faa1dc4041808900fa15a4045856b0f4228bc6b583811b1a04a2045c38503063732044cee7099602845ef8d1301cd020e35986730cea03140c281830f4101ce345800f14260d54707402782ba2f02007c71d0006003c1578bce801f1c74001800f05de2f3a007c71d01121c74304800900fa1a2c19780030dd61ba4285802713aa16844f88309001e07d4247812903f22102007c9d505e6322c018830d001d009e00186e90e3a14845e7400380e61c7471385f900e60cbc3208955004e000c004807d0e3a389c31f89f10e9a14ac00a86ed13aa0bcc2d0807f108a29ec47b884110f20c5c40987e1126e0e1c4c4407f8a56) (ReplayFast.packedGroup 6 0x1c04003802d0662053a01ec03f00061702016c021000e00b44da89af0cda044a016cb6f0ace001c02f8021099a00f474d8513124624840168c28807b2dbc2b3800700be008401e856712d62b944b8403d899a0b1402d8ae510da24cc40f8796800f008402f803d0032133400b800716de2ffc2ff8bd9015e144c01f843480bf006401084cd175e00144768537170e1d44614801300be005c0b58b6f0bfe30042b3850d0f9a051202fc021175e00645c38751002630a400288ed0e02037c0a7405996de00ae2b3814680332eac00c8021099a2ebc00288ed0056004c00180d280572ebc1018019899a2ebc00288ed0056017c5b78b010662005c42280190636018412387510dd500ae5d7800511da133429080970056159c5b78331002e2114030801880572eac5d78005185223b402c8a93004200ac29080bb185d025e3a881d680cf206c40f8611024e2b1c1358327020d017e29e805f12ca248c4ae850f0269017e02f892d124a0e0441d405f8ace02bc18f8a3310da2edc4bf4021975e020c5d780050042211447680e100c200840708baf099a019c0658b6f0e02001429a805f1ce231ac433861110da1f5404b8535000a23b407380dd02d6167424188d881c32ebc266806701962dbc38080050a6a017c0108e7111da31ac549884502e22f641de864902d610041be80d712ba0dac3c940678e0213345d780050a6a017c010884511da019c4b589710cda024e0018d5c80cf13345d780050a6a008405b803710ee019c5804037908a018447640218e0213345d780050a6a0084041805f06622dbc2b388ed006e30a402c88670c22019c0aa800880cf23b40b58057804e015a01bcbaf000a23b438084cd010614d402f833116de159c2088067006e2f62033cbaf000a1c042668021010614d402f833116de159c04980df04c6019c4b840df975e001447684cd06622dbc2b380c1019f03344b24093975e00144768701099a0084041853500be0cc45b78c2905ee024a066c9d102ba252a064c8ed0183168400440938ace0164436881f003a1c0407c80f70b4202aa02fcadd00bd019e55e835510da207c3ea80670f4a03844e881b31295019e4908479126500865d7865b0e0213345d7802106622dbc2b385350126019c5ec8abd06aa21b43ea809681770e0478140979e723d045ea8d1117fd019e32485350802084c12a836b00cd00de01b89ff1906255a049c701099a2ebc0108b010a6a001431f8401021623141098eaf063634bc08283fc806f2af4433861110de216c5fb828d006e08bc4fd8eef070a0e0c3168f6507e6040435e8673184d008629a800515ba196c02f401d8042007426b408f85b2037c1034087810e04dc090402f903e21b40a34009804e290c0a3400785b205cc096400196f200043a680cd0126025c00380cf001206b42c4852b0db2137c27082cd08ce0302004c35317562114017874d1e160014000802711da0df40478879001227044e28b651bf62522047cabb11d900263a688130a4200140048b6f11da368c63c887304b6207c3a68f0b0c4e204c290850b053e0c34002800916de0004013809311da2d446fd864f05a221d405084d507b2104c69286bc805f00143a68001004e23b4049802f0dda148402b8879185e30c420d8da2805f30bc18a82f3000a00245b78001004e23b4422837d012628f416b887910f621fc3f0885b0ee21edc15e862f1862106c06481610176193c307808f13fa27144aa83d9005d023e302828b0cc617e4692819702760422003c097108a0d0c00288ed06fa2de406680930e9a00040678007001206b400a85890a562dbc36c86ed09c20bcc050808f05721f443088c791701023e4768845126626bc4e881230a22023c60c830f12a1001e00288ed108a0d0c049874d000e26bc4e08e9b1e4e1f443ce86110fea2fb44a888ed000200242cd818316dd001e4228b01000a00245b788ed06fa024c3a68001028231e403080070bf221e42e18937083604a20a0c00511da368c12380ba827b059c4a340cf96f20004614409796f20334049800511da1d3400080310dee17340e2807f004e19745b78097185e035c5d58c2907021c8c43c881f0faa2a2c06789fd136624dc0a689c4819f0e0443c87e11e6621fc3b887d518ce18444088605177617e43038933135e03240a08108812f2de401880cd06a6033c04b8baa819f01fc5a04097800a2de437b874d038a2dbc06680cf0b9a1974000802700fe00c404988ed02fe04f474d818312a204e44e8809715c1060e18785c30dda27ec3e6876a82ff1d3416a85ab047617e458089550252170a067c0010c4e18bc18780ce82d3148400288ed1aae14142ce80c711321c9a0a0c56507aa1284220845c812700240008c29000a23b4049874d1eae14dc00982ef0c4e30ec1548b6f02821734013865d1b4604e45be4141800a23b442282471755024e3a68537000a000400982ef0c4e30ec61482a911da3d5c692896b01260014476874d0dee17340e289fd0cba048c74440cd96f20c2458040b1864e092c083402f85fa05040bf80b1005e16941938183019a05a443f40b18d1e127c058860b14f905fe34881d105ad00be08381030f9617ec08a802f014a05fa0c5c04d002906263f78519122a18fc0e54187854200cc01387d716dd05fe2898a9d09a9032e0658b0082f7)) (q (ReplayFast.packedGroup 6 0x11601c807f175d00e601c8b408083126424685ec8027146c1e1400f8a5617b2005c00b054e1bf454b80128017002c007402d80f6057a007c00f005500760e08706801f2ebc4768b6f002614ac007801d02d60bb401f895113fe0104186886b17fa005401689d0808327fc0b58951051a00fc5b7801312d628e4437886710b618444fe8027008217bc6d88bfc808327fc4a8828d13fa009c2f78c890c5e0624066401d95e6003e0098b6f001e2c0401f86d90a5623b40b982ed004e007401e8b81004e00fc2d08c97001221e443b856310962a4c26f8707079a0d041618ea4807b0bb40c5401d8e0223b4313862f011a042c0ab801b992e007443b8def12e1003e009800f00360bb4614401b80422f64007801302da3de2007c0130a56003c0b58b00801f19b447685f70d62003c5b7801b13a62fdc0ad802d829604e200dc66d002614ac153802d0886058c31380db02fa02f41a0835d0352006c6bc80c4805b1ac45b780cf0296007664b887710f62a4c42d8a391df1003e0078013805a2de40098007000a26fa009c03d005a2de40038949054e23b400e80450a42011c0208012808f001c3a88a791026000c4b14013800e269c4e289c71676004c3308637051a24ac4408c730d0221644b183410f7e0c3414c82ca808b2de400389be8083049459a401d863a0cc401e802d16f223b40038091003a01044e285f90185010600389bb11da27144a488a101521d446478b87134e24ac76e8307008a258c02a8abd10da219c12d80f509da13bc0a481ab008101164e2804b027d00765bc800711da02444e2894916de180c054801d12c6090c5af8ae91381007655e83550602219c04f86110039006600c8c78807b011401e830f06622dbc153808f02d6079c5b581590a1634641ba80c711da09dc01c89ba808b2de40038b40807b1c040008aa48073001c015402d8e0200ae0008bae80530cec0a18232803b1a5400e40218006000200ecabd10ce1e24392838506aa02c454a8543010e2b6200cca8316a1000e73e803f147221b44fd8cd5002e14ac15980030ea23da465f8096800700d45b78a07000a23b401f8a3910ce18440018a09192e01dc6008bd51b5a005200bcb35000f006400380210e0213345d7800511da005c2908013003a2dbc5808331008e16b42608cb1108a1404148862f080e000c19e802b005a21b443c8e0f147a0d041af80e3005236f475f402d807e031c0038021175e001447684cd10961f8411681a919a60bcc1868b95185d00ae01f862f0b8227fa00ec007004200645d780170026148438084cd000a23b42b3802b10da21bc4338871103e1efc42d86110ee200b44d789ff1d3624cc267858f19d60f3c05280ad003a32c454689fb0c4e3bbc1f9832704d63394796401d93fe26bc2b3801d0c5e25446928307007233644428193023e043c14d8ce51ad61ecc348838103b500b60108019000e2ebc00288ed0ace00f4658862f003a00b449489b5128e19b41468307165e2b9c0c286910d1e01141ed84a3102a205c08080ff070a35aa022c307051a159c00e84cf09ae029407d8115077201e4055402d8ace00641ec802d099e144c49c403d97fe01d42ff402d87b2159c00c8007175e00144768ae50cda18c42898ccd11122ffc436886f10ce32c4425881f10b6184449084d711f609ac1938287165e128423e8101020e03f40538114802f00640038021008a0c3401689d713a226a400b866d0c620f645b78ccd0ace21b4425881f178a352426b402d803213345d7800511da00b402d8b6f01d20302016c007008a0c3414f803d06ea0bac063802d002e2dba016cbaf000a23b401085a1005a143444e80ab135d00b65d7800511da32040168826807b01140108baf000a23b402789af0a1a005c5b78c79005a21da00bc01900422ebc00288ed099a0cc400b88450c5e00f2027cbaf000a23b4266866d00ae2dbc198804f1089015e04e8c78809f00645d78005012623b2022c00700421c042668baf000a23b402c804501de14dc18b86ef0c4e013c580833118ba21142f3805f00ae261444a897b06be250c33683d90a1a359402e81790ade15b40334057899a2ebc0028331108a179c02f8019000e0acc01088ed00c2254468787f30c22015a033cb3f003616a40d880d480c319b41a280811aa635746ed886d10ce21c42d385a90d2204644258a850bfa1dc408083231a1e0edc05a87af046e06dc5e2405f93a225fc4a5834505f605d2027cbaf0a6e001c18b8005004223b45b78567009e30044e8897f1352229462e83810cda0f644a58ccd0756357c17d886d0d221a3c2d285fd0bf6019c3f08103021a135c04282da809f2dbc2b38baf000a0064064404580b22ebc00280210e0213344768e9f00b62dbc2b3804f008a16841c0872504ee21e4068881f0131016e5d78005003213344768331108a00fc0494059803230a2017cf8b02860cea016c00715322a4c03640198346001e01084cd0e02017c0168b6f0ace00bc00389331d3602bc31e858e800f00bc0168b6f0ace001c00c8baf0ea232fc02f802100b221b440f8c83027900be0168b6f0ace017c010896b12c2248c1ec8513005e133a016c00700322ebc3a88cbf00be00842668b01066229e45c688450a420bcc738803f1916335c43687d51a9e133405c8f26800f2ebc00288ed099a) (ReplayFast.packedGroup 5 0x30bc0a781111266052c5df400d8a5600043808009001a0044179886b17ee0bec1838c2f17fe0a7c0be80db017a360c129816509cd0046000800511da00444358009108a2fe41a2837d17ee05d414689fb07663bbc7374011801221140008c29068a0014004800d061a179c6178317108a00044768011001f003c02f401180122114006830d185e32bc000800511da06241208d0f17ed003e007892112a20e1c6038080801f05d4687893302de1fda006c001000a23b400488451ce208fc001886b05e600dc005c94112d60df40ba40038002000c5ec40099602002401f802a80132ebc01c803d00162dbc00288ed00720bb401380010012004c00d8da2801700e4176807f000a1bf425d85751dce083410f80b30cfe16bc1df80ed1d5d002601882a116f200fc00e8039175e0bb4614800b185e2ebc00288ed002600c45bc803905da009c00f8e1110f6216c5238381001218bc29e8563001a21fc3b88063119a003c4408024801b00c401c8baf05da0014476800b1c2221dc5498b791672002c5d7800500720bb400a807d15a6331c2958013001a05dc2aa8aa30022014467d400d80722ebc29582a10026002c19c833b0db205ec26f861d0c4a3a1c2124009806200e45d782ed000a23b4005801f1c2221dc549853d0026018c5bc82b50c7e1c1c1a0800900fa02fc03484c7001a05ec079400980722ebc1768c2900622de401c8baf05da0014476800b185e007c708801300c623341c080090ac621fc3b8887b10b6009c007828d004b2df4692400f8d760ee424e8181001d007e29e8baf000a23b401c800b0026018c2d0802510f6216c00f82b51702048a00fc039175e0bb40138013003e252c4eb81531101007e01c801f175d00960058baf000a23b401c82ed004e004c031803b012a062400a401d80662dba009c0390c82004c1508cb10ede146c0a8801d153623b200ec039002632c4295851b0486142c03d800b185e273c49880d1030d004e01c8045004a004c0268039003a007e1768014803b00e43208a870016026c3aa4013807219040128a87008a2de403d800b01ae0014098803f003a21b43ea89690026028466740138a3612e400984e307ce0efc00f402580162ebc00288ed00720bb40138025012a21dc549804516f200fc38383410c8200a436c86dd026602240f08231098d00a60058baf000a23b401c82ed004e009404a8877152601145bc803f0e0e0d040a3856310f21f84295807b01ae190461784e109be2f7c0178d6d00520efc30d80411ee500be03584c7039a2b42014c641005201bc017402980720bb400286410016131c00683a703c20854014805307cd))) (q (q (ReplayFast.packedGroup 4 0x6ac05180f107e20432007c63901061d4429080eb0de20c6c072812e8017000c000800712920024422800511da002c17d8307185e24ac6738b870c4e1d444e38d611389002e0008007000625240048845068a0014476837d001e090c005400f8006003600b80008017271c0ba89c08007000c1768b008007002c006800f0a5600240028003005a317403d8641185e179c1798da50022005420080490d0e05a2008c001001239c4380800511da21144528965125a01cc05b811701e22ab2007c52b19621dbc00a8c00801b002c01a8009108a000400288ed0a56002c0068cb1068a1dbc2ff84e916de0554007851117fe010c05e86dd053e13842b1823c801f0df463c8877152621e412d85ff003233bc1fa808113f50036005852b000a23b40008009000600b462e807b185e179c179803516de31e443c88770fc202dc5268922801730a4008800d002a00244228001000a23b41be834500162dbc007894b02ea2742007c34506fa168463c8d5310fe19b43b883c0801700244228005000223b40088c29068a0df400680150a561c0461980a1007e19fc68980d900e2002c2218317001e30ba008cc29001a0004380800511da0024422801112a20a74009c14b1ab90046004884500020d1400288ed0a560bcc377864f0c5e1c0417d8307051a) (ReplayFast.packedGroup 2 0x30bc0b58023109d003e1818b9501e20472005c009108a00144768001000e000c4a4800b12c6008405b87f517da271c00783dd1255003e00080070006002442289490016258c00288ed016e1fd45f689c70106269c1be834506020ecc14283b510ee209c01088a101de022c00789bb158e04ac08d85110206)) (q (ReplayFast.packedGroup 1 0x271c4e0866d0025002e0058001000e000c4508021001e0194495400f80020024422800511da02dc3fa87df0c820d141be80ef06060ecc1da8283001e) (ReplayFast.packedGroup 0 0x2ecc00089ed16e200060008007000a23b400488450006002c4b1800d0486))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866941 : (runProg 6 (evenMask 217) (s1866941,get4 s1866941 0) p1866941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h49 h60 h64 h114 h117 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u113 := (R u49 Z2488 49)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u49 Z2916 49) 57)
  have u59 := (R u57 (R u49 Z2920 49) 57)
  have u61 := (R u57 (R u49 Z2923 49) 57)
  have u41 := (R u57 (R u49 Z2926 49) 57)
  have u25 := (R u57 (R u49 Z2927 49) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866941 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z975,(R (R Z4150 u60 60) u114 114),Z975,Z975⟩,Z1780,(R u57 (R u49 Z2502 49) 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3895,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1158,(R u7 Z1977 7),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨Z553,Z3981,Z553,Z553⟩,(R u32 Z1386 32),(R Z2217 u123 123),Z3158⟩,⟨⟨Z739,Z4068,Z739,Z739⟩,(R u32 Z1541 32),Z2362,Z3382⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3713,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1004,Z1825,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z421,Z3917,Z421,Z421⟩,(R u121 Z1249 121),Z2023,Z2840⟩,⟨⟨(R Z601 u5 5),Z4015,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1436,Z2255,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4086,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1582 u96 96),Z2394,Z3443⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3757,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1073 6),Z1860,Z2682⟩,⟨⟨Z468,Z3935,Z468,Z468⟩,Z1298,(R u121 Z2102 121),Z2887⟩,⟨⟨(R u6 Z653 6),Z4032,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1481,(R (R Z2297 u41 41) u61 61),Z3292⟩,⟨⟨Z876,(R Z4116 u114 114),Z876,Z876⟩,(R u65 Z1673 65),Z2420,Z3512⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3861,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1122 7),(R u70 Z1938 70),Z2755⟩,⟨⟨Z513,Z3961,Z513,Z513⟩,Z1350,(R Z2166 u122 122),Z3095⟩,⟨⟨(R u7 Z701 7),Z4051,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1514,Z2328,Z3322⟩,⟨⟨Z928,(R Z4133 u114 114),Z928,Z928⟩,Z1724,Z2469,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3656,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z981,Z4154,Z981,Z981⟩,Z1789,(R u49 Z2511 49)⟩,⟨⟨(R u1 Z379 1),Z3903,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1174 32),(R u71 Z1991 71),Z2807⟩,⟨⟨Z565,Z3986,Z565,Z565⟩,Z1403,(R Z2222 u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z769,(R Z4072 u117 117),Z769,Z769⟩,Z1549,Z2367,Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3719,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1027 u5 5),Z1830,Z2648⟩,⟨⟨Z431,(R Z3923 u48 48),Z431,Z431⟩,(R u121 Z1257 121),Z2043,(R Z2853 u117 117)⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,Z1457,Z2259,Z3245⟩,⟨⟨Z845,Z4103,Z845,Z845⟩,(R u32 Z1589 32),Z2401,Z3469⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3776,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1091 70),Z1880,Z2693⟩,⟨⟨Z477,Z3944,Z477,Z477⟩,Z1309,(R u121 Z2109 121),Z2893⟩,⟨⟨(R u70 Z668 70),Z4037,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,Z2305,Z3298⟩,⟨⟨(R Z896 u114 114),Z4121,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u65 Z1684 65),Z2427,Z3521⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3874,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1130 7),(R u70 Z1946 70),Z2761⟩,⟨⟨Z522,(R Z3966 u114 114),Z522,Z522⟩,(R Z1370 u123 123),Z2170,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z709,(R Z4055 u48 48),Z709,Z709⟩,Z1526,Z2337,Z3331⟩,⟨⟨Z935,Z4138,Z935,Z935⟩,(R Z1743 u114 114),Z2477,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,(R (R Z4159 u60 60) u117 117),Z986,Z986⟩,Z1799,(R u49 Z2598 49)⟩,⟨⟨(R u65 Z402 65),Z3907,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1193,(R u71 Z1999 71),Z2815⟩,⟨⟨Z577,(R Z4000 u48 48),Z577,Z577⟩,Z1411,Z2232,Z3200⟩,⟨⟨(R Z791 u96 96),Z4076,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1571,Z2372,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3725,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1041,Z1839,Z2659⟩,⟨⟨Z440,Z3927,Z440,Z440⟩,Z1263,Z2054,Z2859⟩,⟨⟨(R Z627 u69 69),(R Z4024 u48 48),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1468,Z2264,Z3252⟩,⟨⟨Z858,Z4107,Z858,Z858⟩,(R u32 Z1608 32),Z2411,Z3489⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3816,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),(R (R Z1902 u69 69) u117 117),(R Z2699 u114 114)⟩,⟨⟨Z484,Z3948,Z484,Z484⟩,(R Z1320 u122 122),(R Z2139 u41 41),Z2907⟩,⟨⟨(R u70 Z676 70),(R Z4041 u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1492 32),Z2315,Z3307⟩,⟨⟨Z903,(R Z4125 u114 114),Z903,Z903⟩,Z1696,Z2432,Z3563⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3879,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1144 71),(R u70 Z1951 70),Z2766⟩,⟨⟨Z528,(R Z3970 u117 117),Z528,Z528⟩,(R Z1374 u123 123),(R (R Z2194 u41 41) u59 59),(R Z3103 u123 123)⟩,⟨⟨(R u71 Z721 71),Z4059,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1531 u96 96),(R Z2351 u48 48),Z3339⟩,⟨⟨Z945,(R (R Z4142 u48 48) u117 117),Z945,Z945⟩,Z1748,Z2485,Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3696,Z35,Z35⟩,⟨Z998,Z4163,Z998,Z998⟩,Z1820,Z2639⟩,⟨⟨(R u65 Z409 65),Z3911,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1213 u96 96),(R u71 Z2004 71),Z2823⟩,⟨⟨Z587,(R Z4005 u117 117),Z587,Z587⟩,Z1421,Z2251,(R Z3209 u122 122)⟩,⟨⟨(R u49 (R u1 Z811 1) 49),Z4081,(R u49 (R u1 Z811 1) 49),(R u49 (R u1 Z811 1) 49)⟩,Z1576,Z2378,Z3434⟩⟩,⟨⟨⟨Z161,Z3742,Z161,Z161⟩,(R u6 Z1063 6),Z1848,Z2678⟩,⟨⟨Z457,Z3931,Z457,Z457⟩,(R (R Z1292 u25 25) u58 58),(R u121 Z2093 121),(R Z2881 u64 64)⟩,⟨⟨(R u6 Z642 6),Z4028,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1477,Z2269,(R Z3260 u123 123)⟩,⟨⟨Z868,Z4112,Z868,Z868⟩,(R (R u32 Z1612 32) u64 64),Z2415,Z3505⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3828,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1105,(R u6 Z1923 6),(R u49 Z2713 49)⟩,⟨⟨Z500,Z3956,Z500,Z500⟩,(R (R Z1344 u25 25) u59 59),Z2150,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z694 7),Z4046,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1497 32),Z2324,Z3318⟩,⟨⟨Z919,(R Z4129 u60 60),Z919,Z919⟩,Z1707,Z2464,Z3569⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3883,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1152 71),(R u7 Z1965 7),Z2776⟩,⟨⟨Z537,Z3975,Z537,Z537⟩,Z1378,Z2207,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z729 71),Z4063,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1536 32),Z2358,Z3375⟩,⟨⟨Z955,(R Z4146 u48 48),Z955,Z955⟩,Z1772,(R u57 (R u49 Z2493 49) 57),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3652,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,(R Z4151 u114 114),Z976,Z976⟩,Z1783,(R u57 (R u49 Z2503 49) 57)⟩,⟨⟨Z368,Z3896,Z368,Z368⟩,Z1163,(R u7 Z1978 7),(R (R Z2802 u114 114) u117 117)⟩,⟨⟨Z559,Z3983,Z559,Z559⟩,(R u32 Z1387 32),(R Z2219 u123 123),Z3178⟩,⟨⟨(R u32 Z745 32),(R Z4069 u48 48),(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1543 32),Z2363,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3715,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1013,Z1826,(R Z2645 u123 123)⟩,⟨⟨Z424,Z3918,Z424,Z424⟩,(R u121 Z1251 121),(R Z2033 u48 48),Z2841⟩,⟨⟨(R Z602 u5 5),Z4016,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1450 u25 25) u61 61),Z2256,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4088,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1583 u96 96),Z2396,Z3445⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3763,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1074 6),Z1866,Z2683⟩,⟨⟨Z469,Z3936,Z469,Z469⟩,Z1301,(R u121 Z2104 121),Z2888⟩,⟨⟨(R u70 Z661 70),Z4033,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1482 32),(R (R Z2299 u41 41) u61 61),Z3293⟩,⟨⟨Z882,Z4117,Z882,Z882⟩,(R u65 Z1675 65),Z2422,Z3514⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3866,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1126 7),(R u70 Z1940 70),Z2756⟩,⟨⟨Z516,(R Z3963 u48 48),Z516,Z516⟩,Z1353,(R Z2167 u122 122),Z3096⟩,⟨⟨(R u7 Z703 7),Z4052,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1516,Z2329,Z3324⟩,⟨⟨Z929,Z4134,Z929,Z929⟩,Z1730,Z2472,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,Z4156,Z982,Z982⟩,Z1794,(R u49 Z2548 49)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3904,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u32 Z1178 32),(R u71 Z1993 71),Z2808⟩,⟨⟨Z570,Z3993,Z570,Z570⟩,Z1404,Z2223,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z772,Z4073,Z772,Z772⟩,Z1550,Z2368,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3721,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1031,Z1831,Z2651⟩,⟨⟨Z433,(R Z3924 u48 48),Z433,Z433⟩,(R u121 Z1258 121),Z2045,(R Z2854 u117 117)⟩,⟨⟨Z619,Z4021,Z619,Z619⟩,Z1460,Z2261,Z3246⟩,⟨⟨Z847,Z4104,Z847,Z847⟩,(R u32 Z1590 32),(R Z2404 u48 48),Z3470⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3778,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u70 Z1093 70),Z1883,(R Z2694 u114 114)⟩,⟨⟨Z478,Z3945,Z478,Z478⟩,(R Z1317 u122 122),Z2112,Z2894⟩,⟨⟨(R u70 Z670 70),Z4038,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,Z2306,Z3301⟩,⟨⟨(R Z897 u114 114),Z4122,(R Z897 u114 114),(R Z897 u114 114)⟩,(R Z1687 u113 113),Z2429,Z3522⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3875,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1132,(R u70 Z1947 70),Z2762⟩,⟨⟨Z524,Z3967,Z524,Z524⟩,(R Z1371 u123 123),Z2177,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),(R Z4056 u114 114),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1528 u96 96),Z2339,Z3333⟩,⟨⟨Z937,Z4139,Z937,Z937⟩,(R Z1744 u114 114),Z2482,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,(R Z4160 u117 117),Z988,Z988⟩,Z1800,Z2626⟩,⟨⟨(R u65 Z403 65),Z3908,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1196,(R u71 Z2000 71),Z2817⟩,⟨⟨Z578,(R Z4001 u114 114),Z578,Z578⟩,Z1415,Z2238,(R Z3205 u122 122)⟩,⟨⟨(R u1 Z795 1),Z4078,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1572,Z2374,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1053 u69 69) u117 117),Z1841,Z2660⟩,⟨⟨Z450,Z3928,Z450,Z450⟩,Z1269,Z2059,Z2863⟩,⟨⟨(R Z628 u69 69),(R Z4025 u114 114),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1471,Z2265,Z3257⟩,⟨⟨Z860,(R Z4108 u117 117),Z860,Z860⟩,(R (R u32 Z1609 32) u64 64),Z2412,Z3500⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3823,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),Z1905,(R u49 Z2701 49)⟩,⟨⟨Z490,Z3949,Z490,Z490⟩,(R Z1321 u122 122),(R (R Z2140 u41 41) u58 58),Z2908⟩,⟨⟨(R u70 Z677 70),Z4042,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1493 32),Z2317,(R Z3312 u96 96)⟩,⟨⟨Z907,Z4126,Z907,Z907⟩,Z1701,Z2433,Z3564⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3880,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1146 71),Z1952,Z2767⟩,⟨⟨Z532,Z3971,Z532,Z532⟩,Z1375,(R (R Z2196 u41 41) u59 59),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z723 71),(R Z4060 u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1533 u96 96),(R Z2353 u48 48),Z3341⟩,⟨⟨Z950,(R Z4143 u48 48),Z950,Z950⟩,Z1751,Z2486,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3707,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1000,Z4164,Z1000,Z1000⟩,Z1822,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u65 Z411 65),Z3912,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1214 u96 96),Z2005,Z2837⟩,⟨⟨Z590,(R Z4006 u117 117),Z590,Z590⟩,(R Z1422 u96 96),Z2252,(R Z3210 u122 122)⟩,⟨⟨(R u65 Z821 65),(R Z4082 u48 48),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1578,Z2381,Z3436⟩⟩,⟨⟨⟨Z188,Z3746,Z188,Z188⟩,(R u6 Z1067 6),Z1849,Z2679⟩,⟨⟨Z459,Z3932,Z459,Z459⟩,(R (R Z1293 u25 25) u58 58),(R u121 Z2096 121),(R Z2883 u64 64)⟩,⟨⟨(R u6 Z647 6),(R Z4029 u60 60),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1478,Z2271,(R Z3262 u123 123)⟩,⟨⟨Z870,Z4113,Z870,Z870⟩,(R (R u32 Z1613 32) u64 64),Z2416,Z3508⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3829,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1113 7),(R u6 Z1925 6),(R Z2724 u61 61)⟩,⟨⟨Z506,Z3957,Z506,Z506⟩,(R (R Z1345 u25 25) u59 59),Z2154,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z695 7),Z4047,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1500,Z2325,Z3319⟩,⟨⟨Z924,Z4130,Z924,Z924⟩,Z1710,Z2466,Z3570⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3884,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1153 71),(R u7 Z1967 7),Z2793⟩,⟨⟨Z540,Z3976,Z540,Z540⟩,(R u32 Z1380 32),Z2209,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z730 71),Z4065,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1537 32),Z2359,Z3376⟩,⟨⟨Z958,(R Z4147 u114 114),Z958,Z958⟩,Z1775,(R u57 (R u49 Z2496 49) 57),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3653,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z977,(R Z4152 u114 114),Z977,Z977⟩,Z1784,(R u57 (R u49 Z2505 49) 57)⟩,⟨⟨(R u1 Z370 1),Z3899,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1168 32),Z1979,(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z561,Z3984,Z561,Z561⟩,Z1389,(R Z2220 u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u32 Z751 32),(R Z4070 u114 114),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1544 32),Z2365,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3716,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1022,Z1828,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z425,Z3919,Z425,Z425⟩,(R u121 Z1252 121),Z2039,Z2849⟩,⟨⟨Z610,Z4017,Z610,Z610⟩,(R (R Z1451 u25 25) u61 61),Z2257,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z835 65),Z4089,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1584 u96 96),Z2398,Z3446⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3774,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1086 70),Z1869,Z2690⟩,⟨⟨Z472,Z3937,Z472,Z472⟩,Z1306,(R u121 Z2106 121),Z2889⟩,⟨⟨(R u70 Z664 70),Z4034,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1485 32),(R (R Z2301 u41 41) u61 61),Z3295⟩,⟨⟨(R Z894 u114 114),(R Z4118 u117 117),(R Z894 u114 114),(R Z894 u114 114)⟩,(R u65 Z1679 65),Z2424,Z3515⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3868,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1127 7),(R u70 Z1941 70),Z2757⟩,⟨⟨Z519,(R Z3964 u48 48),Z519,Z519⟩,Z1354,(R Z2168 u122 122),Z3097⟩,⟨⟨(R u7 Z704 7),Z4053,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1517,Z2334,Z3327⟩,⟨⟨Z931,(R Z4135 u117 117),Z931,Z931⟩,Z1741,Z2473,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,Z4157,Z984,Z984⟩,Z1795,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z396 65),Z3905,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1181 32),(R u71 Z1994 71),Z2811⟩,⟨⟨Z575,Z3997,Z575,Z575⟩,Z1405,Z2225,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z786 u96 96),(R Z4074 u60 60),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1552,Z2369,Z3408⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3722,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,Z1832,Z2654⟩,⟨⟨Z434,(R Z3925 u114 114),Z434,Z434⟩,(R u121 Z1260 121),Z2048,(R Z2855 u117 117)⟩,⟨⟨Z622,Z4022,Z622,Z622⟩,Z1462,Z2262,Z3247⟩,⟨⟨Z854,(R Z4105 u48 48),Z854,Z854⟩,(R u32 Z1595 32),Z2409,Z3472⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3783,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1095 70),Z1889,(R Z2695 u114 114)⟩,⟨⟨Z480,Z3946,Z480,Z480⟩,(R Z1318 u122 122),Z2117,Z2895⟩,⟨⟨(R u70 Z673 70),Z4039,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,Z2309,Z3302⟩,⟨⟨Z898,Z4123,Z898,Z898⟩,Z1693,Z2430,Z3524⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3876,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1139 71),(R u70 Z1949 70),Z2764⟩,⟨⟨Z526,Z3968,Z526,Z526⟩,(R Z1372 u123 123),(R (R Z2191 u41 41) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z717 71),Z4057,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1529 u96 96),Z2346,Z3335⟩,⟨⟨Z939,(R (R Z4140 u48 48) u114 114),Z939,Z939⟩,(R Z1745 u114 114),Z2483,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z991,(R Z4161 u117 117),Z991,Z991⟩,Z1805,Z2627⟩,⟨⟨(R u65 Z405 65),Z3909,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1202,(R u71 Z2002 71),Z2820⟩,⟨⟨Z579,(R Z4002 u114 114),Z579,Z579⟩,Z1416,(R (R Z2244 u48 48) u60 60),(R Z3206 u122 122)⟩,⟨⟨(R u1 Z798 1),Z4079,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1573,Z2376,Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1056 u69 69) u117 117),Z1846,Z2663⟩,⟨⟨Z451,(R Z3929 u117 117),Z451,Z451⟩,(R Z1290 u25 25),Z2060,Z2869⟩,⟨⟨(R u6 Z635 6),Z4026,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1475,Z2266,(R Z3258 u123 123)⟩,⟨⟨Z863,Z4109,Z863,Z863⟩,(R (R u32 Z1610 32) u64 64),Z2413,Z3501⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3826,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),(R u6 Z1912 6),Z2704⟩,⟨⟨Z493,Z3950,Z493,Z493⟩,Z1322,(R (R Z2141 u41 41) u58 58),Z2910⟩,⟨⟨(R u70 Z679 70),(R Z4043 u117 117),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1494 32),Z2320,(R Z3314 u96 96)⟩,⟨⟨Z913,(R Z4127 u117 117),Z913,Z913⟩,Z1704,Z2434,Z3566⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3881,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1148 71),Z1958,Z2768⟩,⟨⟨Z533,Z3972,Z533,Z533⟩,(R u32 Z1376 32),Z2198,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z726 71),Z4061,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2356,Z3372⟩,⟨⟨Z951,(R (R Z4144 u48 48) u60 60),Z951,Z951⟩,Z1754,Z2487,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3708,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1001,(R Z4165 u60 60),Z1001,Z1001⟩,Z1823,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u65 Z412 65),Z3915,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1215 u96 96),Z2011,Z2838⟩,⟨⟨Z596,Z4007,Z596,Z596⟩,Z1428,Z2253,Z3211⟩,⟨⟨(R u65 Z824 65),(R Z4083 u114 114),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1579,Z2382,Z3437⟩⟩,⟨⟨⟨Z189,Z3749,Z189,Z189⟩,(R u6 Z1069 6),Z1850,Z2680⟩,⟨⟨Z463,(R Z3933 u60 60),Z463,Z463⟩,(R Z1295 u58 58),(R u121 Z2098 121),(R Z2884 u64 64)⟩,⟨⟨(R u6 Z648 6),Z4030,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1479,Z2276,(R Z3263 u123 123)⟩,⟨⟨Z872,Z4114,Z872,Z872⟩,(R u49 (R u1 Z1659 1) 49),Z2418,Z3509⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3830,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1116 7),Z1926,Z2753⟩,⟨⟨Z507,Z3958,Z507,Z507⟩,(R (R Z1346 u25 25) u59 59),Z2161,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z697 7),Z4048,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1512,Z2326,Z3320⟩,⟨⟨Z925,Z4131,Z925,Z925⟩,Z1716,Z2467,Z3572⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3885,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1155 71),(R u7 Z1968 7),Z2794⟩,⟨⟨Z551,Z3979,Z551,Z551⟩,(R u32 Z1381 32),Z2211,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z732 71),Z4066,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1538 32),Z2360,Z3378⟩,⟨⟨Z972,(R (R Z4148 u114 114) u117 117),Z972,Z972⟩,Z1777,(R u57 (R u49 Z2497 49) 57),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3654,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z979,(R Z4153 u117 117),Z979,Z979⟩,Z1786,(R u57 (R u49 Z2506 49) 57)⟩,⟨⟨(R u1 Z373 1),Z3900,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1170,(R u71 Z1988 71),Z2806⟩,⟨⟨Z562,Z3985,Z562,Z562⟩,(R u32 Z1392 32),(R Z2221 u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z761 u48 48),Z4071,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1547,Z2366,Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3718,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1025 u5 5),Z1829,Z2647⟩,⟨⟨Z428,Z3921,Z428,Z428⟩,(R u121 Z1255 121),Z2042,Z2850⟩,⟨⟨Z616,Z4018,Z616,Z616⟩,(R (R Z1453 u25 25) u61 61),Z2258,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z840 u113 113),Z4102,(R Z840 u113 113),(R Z840 u113 113)⟩,(R Z1585 u96 96),Z2399,Z3467⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3775,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1089 70),(R Z1875 u5 5),Z2691⟩,⟨⟨Z474,Z3943,Z474,Z474⟩,Z1307,(R u121 Z2107 121),Z2891⟩,⟨⟨(R u70 Z667 70),Z4036,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,(R (R Z2302 u41 41) u61 61),Z3296⟩,⟨⟨(R Z895 u114 114),Z4119,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u65 Z1681 65),Z2425,Z3519⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3873,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1129 7),(R u70 Z1944 70),Z2758⟩,⟨⟨Z521,(R Z3965 u114 114),Z521,Z521⟩,Z1356,(R Z2169 u122 122),Z3098⟩,⟨⟨(R u7 Z706 7),Z4054,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1525,Z2335,Z3328⟩,⟨⟨Z933,Z4136,Z933,Z933⟩,(R Z1742 u114 114),Z2474,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,(R Z4158 u117 117),Z985,Z985⟩,Z1798,Z2594⟩,⟨⟨(R u65 Z399 65),Z3906,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1190,(R u71 Z1997 71),Z2814⟩,⟨⟨Z576,(R Z3999 u48 48),Z576,Z576⟩,Z1410,Z2227,Z3187⟩,⟨⟨(R Z789 u96 96),Z4075,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1553,Z2371,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3724,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1035,Z1837,Z2657⟩,⟨⟨Z437,(R Z3926 u114 114),Z437,Z437⟩,(R u121 Z1261 121),Z2051,(R Z2856 u117 117)⟩,⟨⟨Z625,Z4023,Z625,Z625⟩,Z1466,Z2263,Z3251⟩,⟨⟨Z856,(R Z4106 u114 114),Z856,Z856⟩,(R u32 Z1601 32),Z2410,Z3488⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3803,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),(R (R Z1901 u69 69) u117 117),(R Z2696 u114 114)⟩,⟨⟨Z481,Z3947,Z481,Z481⟩,(R Z1319 u122 122),(R (R Z2138 u41 41) u58 58),Z2906⟩,⟨⟨(R u70 Z674 70),(R Z4040 u48 48),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,Z2312,Z3304⟩,⟨⟨Z900,(R Z4124 u48 48),Z900,Z900⟩,Z1695,Z2431,Z3540⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3877,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1142 71),(R u70 Z1950 70),Z2765⟩,⟨⟨Z527,(R Z3969 u117 117),Z527,Z527⟩,(R Z1373 u123 123),(R (R Z2193 u41 41) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z720 71),(R Z4058 u117 117),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1530 u96 96),Z2348,Z3337⟩,⟨⟨Z942,(R Z4141 u48 48),Z942,Z942⟩,Z1746,Z2484,Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3690,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z992,(R Z4162 u60 60),Z992,Z992⟩,Z1810,Z2630⟩,⟨⟨(R u65 Z408 65),Z3910,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1210 u96 96),(R u71 Z2003 71),Z2821⟩,⟨⟨Z580,Z4003,Z580,Z580⟩,Z1417,Z2250,(R Z3207 u122 122)⟩,⟨⟨(R u49 (R u1 Z808 1) 49),Z4080,(R u49 (R u1 Z808 1) 49),(R u49 (R u1 Z808 1) 49)⟩,Z1575,Z2377,Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3737,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1060 6),Z1847,Z2666⟩,⟨⟨Z454,(R Z3930 u117 117),Z454,Z454⟩,(R (R Z1291 u25 25) u58 58),Z2061,(R Z2880 u64 64)⟩,⟨⟨(R u6 Z638 6),(R Z4027 u117 117),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1476,Z2268,(R Z3259 u123 123)⟩,⟨⟨Z866,Z4111,Z866,Z866⟩,(R (R u32 Z1611 32) u64 64),Z2414,Z3503⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3827,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1103 70),(R u6 Z1920 6),(R u49 Z2707 49)⟩,⟨⟨Z496,Z3952,Z496,Z496⟩,Z1339,(R (R Z2142 u41 41) u58 58),Z2911⟩,⟨⟨(R u7 Z688 7),Z4044,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1496 32),Z2323,Z3317⟩,⟨⟨Z916,Z4128,Z916,Z916⟩,Z1705,Z2462,Z3568⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3882,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1150 71),(R u7 Z1962 7),Z2771⟩,⟨⟨Z534,(R Z3974 u60 60),Z534,Z534⟩,Z1377,Z2201,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z727 71),Z4062,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1535 32),Z2357,Z3373⟩,⟨⟨Z952,(R Z4145 u48 48),Z952,Z952⟩,Z1763,(R u57 (R u49 Z2490 49) 57),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3710,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1002,Z4167,Z1002,Z1002⟩,Z1824,(R Z2643 u113 113)⟩,⟨⟨Z417,Z3916,Z417,Z417⟩,(R u121 Z1246 121),Z2017,Z2839⟩,⟨⟨Z599,Z4011,Z599,Z599⟩,Z1431,Z2254,Z3231⟩,⟨⟨(R u65 Z826 65),(R Z4085 u117 117),(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1581 u96 96),Z2393,Z3441⟩⟩,⟨⟨⟨Z190,Z3756,Z190,Z190⟩,(R u6 Z1071 6),Z1851,Z2681⟩,⟨⟨Z466,(R Z3934 u60 60),Z466,Z466⟩,Z1297,(R u121 Z2100 121),(R Z2885 u64 64)⟩,⟨⟨(R u6 Z651 6),Z4031,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1480,Z2280,Z3291⟩,⟨⟨Z873,(R Z4115 u48 48),Z873,Z873⟩,(R u65 Z1670 65),Z2419,Z3510⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3854,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1120 7),(R u70 Z1935 70),Z2754⟩,⟨⟨Z510,Z3959,Z510,Z510⟩,(R Z1347 u59 59),(R Z2164 u122 122),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z700 7),Z4049,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1513,Z2327,Z3321⟩,⟨⟨Z926,(R Z4132 u48 48),Z926,Z926⟩,Z1721,Z2468,Z3574⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3886,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1156 71),(R u7 Z1974 7),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨Z552,Z3980,Z552,Z552⟩,Z1383,Z2214,(R Z3155 u117 117)⟩,⟨⟨Z735,Z4067,Z735,Z735⟩,(R u32 Z1540 32),Z2361,Z3380⟩,⟨⟨Z973,(R Z4149 u114 114),Z973,Z973⟩,Z1778,(R u57 (R u49 Z2499 49) 57),Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866941 ok1866941)
