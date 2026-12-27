import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2475463 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12214255633) (lf 286739) (lf 286739)) (lf 103366241058964) (lf 15101272265) (lf 140754603065566)) (node (node (lf 1204243) (lf 109963377180726) (lf 1204243) (lf 1204243)) (lf 1135012671898615964) (lf 69825498701903) (lf 3522845)) (node (node (lf 10805829783) (lf 139654889193596) (lf 10805829783) (lf 10805829783)) (lf 13893181639) (lf 15638012073) (lf 3277145)) (node (lf 10994736874783114616866) (lf 1712209) (lf 132506789224625) (lf 11274616837))) (node (node (node (lf 581639) (lf 16107044881) (lf 581639) (lf 581639)) (lf 3691323417) (lf 104576584825608357357895706) (lf 141304224751841)) (node (node (lf 117110136283283) (lf 131954281152576) (lf 117110136283283) (lf 117110136283283)) (lf 140200686117023) (lf 140202699612319) (lf 3178801)) (node (lf 123708011454623) (lf 8560226109437932765320) (lf 62129722712109) (lf 3457381)) (node (lf 15906218149) (lf 8265082710607389065360) (lf 2039929) (lf 868357))) (node (node (node (lf 1286289) (lf 819224) (lf 1286289) (lf 1286289)) (lf 4094058523) (lf 53332555767885) (lf 3195139)) (node (node (lf 1269787) (lf 14227947604) (lf 1269787) (lf 1269787)) (lf 141300197728433) (lf 141302345490653) (lf 3522875)) (node (lf 99517413531813) (lf 5436448837) (lf 1135039063399170220) (lf 3359091)) (node (lf 62126769446959) (lf 12544200348022960848916) (lf 1007723) (lf 12080021511))) (node (node (node (lf 1302663) (lf 136350717116456) (lf 1302663) (lf 1302663)) (lf 4094074925) (lf 123709890928845) (lf 3293453)) (node (node (lf 6241361941) (lf 138553498501216) (lf 6241361941) (lf 6241361941)) (lf 55531042021443) (lf 1603340847750348836) (lf 3457353)) (node (lf 26940786647049) (lf 6376005711) (lf 17114718415) (lf 3416479)) (node (lf 8855234388183685070992) (lf 14899789974) (lf 2089087) (lf 868359)))) (node (node (node (node (lf 9798992004) (lf 13422362641) (lf 9798992004) (lf 9798992004)) (lf 12752183462) (lf 136904298930389) (lf 140203706269886)) (node (node (lf 10403094675) (lf 12214632502) (lf 10403094675) (lf 10403094675)) (lf 4362592287) (lf 12913153249393756454942) (lf 3424547)) (node (lf 12819095707) (lf 12101460473106039095364) (lf 136904835670185) (lf 3490139)) (node (lf 3020251173) (lf 62128917192781) (lf 9445818464107209818288) (lf 12214255621))) (node (node (node (lf 1630343) (lf 16912449553) (lf 1630343) (lf 1630343)) (lf 4362510361) (lf 122060556427418) (lf 141304224555201)) (node (node (lf 954862087519248516) (lf 116561655005256) (lf 954862087519248516) (lf 954862087519248516)) (lf 1144019871287656622) (lf 1843297) (lf 3424565)) (node (lf 2885984291) (lf 1663051) (lf 68727060930661) (lf 3391851)) (node (lf 4228259887) (lf 6107603027) (lf 17181909224) (lf 16643981317))) (node (node (node (lf 1417373) (lf 16912449560) (lf 1417373) (lf 1417373)) (lf 4228210715) (lf 68725987057693) (lf 3350935)) (node (node (lf 6107160603) (lf 139652204838996) (lf 6107160603) (lf 6107160603)) (lf 1153027620231151776) (lf 123709890896033) (lf 3473729)) (node (lf 1368103) (lf 13758980293) (lf 62129856929871) (lf 3539315)) (node (lf 91880723694654925561987088) (lf 119311307415701) (lf 1711436586065690684) (lf 12885426183))) (node (node (node (lf 1695903) (lf 105565196386356) (lf 1695903) (lf 1695903)) (lf 8389107741) (lf 139103322218653) (lf 3244303)) (node (node (lf 14832345243) (lf 16643981412) (lf 14832345243) (lf 14832345243)) (lf 55531042086981) (lf 16040927399) (lf 3244363)) (node (lf 92919941079177) (lf 7449731143) (lf 62129856946257) (lf 3539325)) (node (lf 3691405347) (lf 53332287332377) (lf 69826975096895) (lf 16643981319)))) (node (node (node (node (lf 565253) (lf 14630469649) (lf 565253) (lf 565253)) (lf 104465886920854) (lf 1794139) (lf 141304359002305)) (node (node (lf 15944596496403) (lf 138550679928886) (lf 15944596496403) (lf 15944596496403)) (lf 8523341879) (lf 17114603743) (lf 3211559)) (node (lf 14966841503) (lf 12101460473106039078920) (lf 59930564976683) (lf 3408225)) (node (lf 7315267629) (lf 114912858317001) (lf 974931) (lf 13422362629))) (node (node (node (lf 900799099506311300) (lf 11274616856) (lf 900799099506311300) (lf 900799099506311300)) (lf 8120606745) (lf 53332555817045) (lf 141303419248833)) (node (node (lf 100615985488019) (lf 13422641224) (lf 100615985488019) (lf 100615985488019)) (lf 1581121) (lf 53332689952801) (lf 3424567)) (node (lf 55528088969251) (lf 12175256455500821782594) (lf 68727060930605) (lf 3285391)) (node (lf 11879702695) (lf 6107586579) (lf 8523849851) (lf 17046683653))) (node (node (node (lf 253969) (lf 105564391079976) (lf 253969) (lf 253969)) (lf 11585104751533024952346) (lf 123709890977997) (lf 3514795)) (node (node (lf 86871888846994) (lf 131956025983066) (lf 86871888846994) (lf 86871888846994)) (lf 4765294659) (lf 9445746397716005126304) (lf 3178821)) (node (lf 10846928735012479320070) (lf 14832771277) (lf 69826438324303) (lf 3424633)) (node (lf 106114751783081) (lf 118761551593620) (lf 1711436585126035516) (lf 14227767303))) (node (node (node (lf 139273) (lf 123157382692916) (lf 139273) (lf 139273)) (lf 106115557138605) (lf 8265136760400524181660) (lf 3211543)) (node (node (lf 12684861589) (lf 16643981418) (lf 12684861589) (lf 12684861589)) (lf 954875284611965060) (lf 1630375) (lf 3342673)) (node (lf 1044928033423917192) (lf 14966989007) (lf 13577312605488510795824) (lf 3441023)) (node (lf 1482805) (lf 66526963769417) (lf 14093884496544902398014) (lf 17046683655)))) (node (node (node (node (lf 1613957) (lf 819217) (lf 1613957) (lf 1613957)) (lf 8120623157) (lf 52232909905995) (lf 141304358904033)) (node (node (lf 46731190542357) (lf 119859653066816) (lf 46731190542357) (lf 46731190542357)) (lf 106115691372719) (lf 14967070927) (lf 3506473)) (node (lf 53328528777241) (lf 128107132035269) (lf 13355992209000575352874) (lf 3514795)) (node (lf 11879686309) (lf 123709085556937) (lf 1666398940255895602) (lf 14630821978))) (node (node (node (lf 368669) (lf 13422362648) (lf 368669) (lf 368669)) (lf 8120508441) (lf 51133398294605) (lf 9482770504547611443392)) (node (node (lf 819742003734659206) (lf 139651399532616) (lf 819742003734659206) (lf 819742003734659206)) (lf 141300197744829) (lf 12986944728738332016672) (lf 3391803)) (node (lf 55528894308389) (lf 14631403723) (lf 139104396091565) (lf 3441009)) (node (lf 16040452263) (lf 46734814781461) (lf 8523833451) (lf 196615))) (node (node (node (lf 9961593105864873607174) (lf 123156577386536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4362575925) (lf 139103053766869) (lf 3178765)) (node (node (lf 1946378261) (lf 15033204832) (lf 1946378261) (lf 1946378261)) (lf 1613893) (lf 195720318328900) (lf 3227975)) (node (lf 12282355879) (lf 15906611405) (lf 16175194319) (lf 3187075)) (node (lf 132503030833321) (lf 14564253847) (lf 140754468831420) (lf 15033171975))) (node (node (node (lf 1187977) (lf 136351522422836) (lf 1187977) (lf 1187977)) (lf 139101174472861) (lf 9298167940976408625308) (lf 3195163)) (node (node (lf 4228128799) (lf 138554572243056) (lf 4228128799) (lf 4228128799)) (lf 1630279) (lf 16175145161) (lf 3473749)) (node (lf 3020251171) (lf 14966972615) (lf 132507192107217) (lf 1187845)) (node (lf 12617949348) (lf 12691900403601361141784) (lf 141304358887647) (lf 11274616849))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12215001142) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1499191) (lf 16711950553) (lf 140754603065534)) (node (node (lf 1812111379) (lf 116560447045686) (lf 1812111379) (lf 1812111379)) (lf 1135011022027194524) (lf 69825498701855) (lf 3178785)) (node (lf 12819112095) (lf 1646791) (lf 136905372803273) (lf 3359067)) (node (lf 1425579) (lf 53331750412361) (lf 9445818464107210014928) (lf 11275378728))) (node (node (node (lf 1122439) (lf 16107315312) (lf 1122439) (lf 1122439)) (lf 8120623145) (lf 104576584825607806998102042) (lf 141304224751809)) (node (node (lf 117110136348821) (lf 136352327729216) (lf 117110136348821) (lf 117110136348821)) (lf 140200551833775) (lf 17114587343) (lf 3211569)) (node (lf 123708011454621) (lf 8560262138234951729288) (lf 68726792478821) (lf 3506533)) (node (lf 15906349229) (lf 8855378520966094717072) (lf 206716307161176) (lf 1089642))) (node (node (node (lf 1417361) (lf 868376) (lf 1417361) (lf 1417361)) (lf 4093992987) (lf 68725987057749) (lf 3219847)) (node (node (lf 2080612379) (lf 131955623329876) (lf 2080612379) (lf 2080612379)) (lf 141300197728417) (lf 123710025212065) (lf 3350935)) (node (lf 94569275629700) (lf 7315529805) (lf 138554371571884) (lf 3391859)) (node (lf 62125695672361) (lf 12544200349672429617172) (lf 1007707) (lf 12080701492))) (node (node (node (lf 1433735) (lf 138549740404776) (lf 1433735) (lf 1433735)) (lf 4094074909) (lf 139103322218709) (lf 3326221)) (node (node (lf 85837127663781805736280084) (lf 139653010145376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 46734412161093) (lf 1908935) (lf 3490121)) (node (lf 2751766537) (lf 7449747535) (lf 17114718383) (lf 3441021)) (node (lf 8855301943827497320592) (lf 1777753) (lf 69827243532351) (lf 1106026)))) (node (node (node (node (lf 73733) (lf 13422960712) (lf 73733) (lf 73733)) (lf 12752183446) (lf 136903762026697) (lf 141304359002361)) (node (node (lf 10403111059) (lf 12214681654) (lf 10403111059) (lf 10403111059)) (lf 8523358271) (lf 15101321435) (lf 3457315)) (node (lf 14966579355) (lf 99135164195684672269221896) (lf 1117024664621220008) (lf 3318163)) (node (lf 7315234859) (lf 62128917192777) (lf 9445818464106941382832) (lf 12214902838))) (node (node (node (lf 40134926082057) (lf 16912621692) (lf 40134926082057) (lf 40134926082057)) (lf 8120705077) (lf 120960977551514) (lf 141303956250849)) (node (node (lf 1237015) (lf 119860189937736) (lf 1237015) (lf 1237015)) (lf 1144019871287656606) (lf 53332690051161) (lf 3473717)) (node (lf 10699336765825203077155) (lf 58829979623499) (lf 62129722662989) (lf 3441003)) (node (lf 7449485359) (lf 5704933443) (lf 17181909208) (lf 16644087928))) (node (node (node (lf 1679517) (lf 17046683672) (lf 1679517) (lf 1679517)) (lf 3422904347) (lf 68725718556749) (lf 3416479)) (node (node (lf 6107127827) (lf 123159932829786) (lf 6107127827) (lf 6107127827)) (lf 9445602264933595480224) (lf 9445746397716005191888) (lf 3522881)) (node (lf 30239321546787) (lf 14832738507) (lf 62129856929839) (lf 3252619)) (node (lf 91882494582086001678942224) (lf 121510330671253) (lf 1711436586065559612) (lf 12886007872))) (node (node (node (lf 1695919) (lf 109963242962996) (lf 1695919) (lf 1695919)) (lf 68723839311925) (lf 139103053717709) (lf 3260687)) (node (node (lf 10805813397) (lf 16912449636) (lf 10805813397) (lf 10805813397)) (lf 97926681079912863791333380) (lf 15637995687) (lf 3342667)) (node (lf 128104984289445) (lf 7449862223) (lf 1657386792662171728) (lf 3359103)) (node (lf 3691405331) (lf 66526426865737) (lf 69826438225983) (lf 16644104312)))) (node (node (node (node (lf 1122437) (lf 14630920282) (lf 1122437) (lf 1122437)) (lf 4362526773) (lf 52233044189259) (lf 141304358969585)) (node (node (lf 46730922074131) (lf 139650191573046) (lf 46730922074131) (lf 46730922074131)) (lf 8523341871) (lf 15101321375) (lf 3227943)) (node (lf 1318945) (lf 128106595147973) (lf 13355992209000642732106) (lf 3440993)) (node (lf 7315234853) (lf 132505178595533) (lf 974899) (lf 13422862408))) (node (node (node (lf 237585) (lf 12080021528) (lf 237585) (lf 237585)) (lf 4362412057) (lf 53332555817037) (lf 9482770506747171700928)) (node (node (lf 10671546515) (lf 131954818023496) (lf 10671546515) (lf 10671546515)) (lf 4362477601) (lf 12986944728738600517712) (lf 3178809)) (node (lf 55528894275619) (lf 12175328513094859710530) (lf 68726792429645) (lf 3309935)) (node (lf 12819243183) (lf 1744981) (lf 8389615723) (lf 17046741118))) (node (node (node (lf 385041) (lf 109962437656616) (lf 385041) (lf 385041)) (lf 11585104750432842235930) (lf 139103322218715) (lf 3547567)) (node (node (lf 119857371906203) (lf 136354072559706) (lf 119857371906203) (lf 119857371906203)) (lf 5033730115) (lf 9445746397715736690848) (lf 3227973)) (node (lf 100617059377319) (lf 15906513101) (lf 69826438324271) (lf 3449251)) (node (lf 132503030849705) (lf 120960574849172) (lf 141304224653533) (lf 14228185172))) (node (node (node (lf 270353) (lf 12080414772) (lf 270353) (lf 270353)) (lf 106115557138589) (lf 9298167940976811344028) (lf 3227927)) (node (node (lf 14832345237) (lf 16912449642) (lf 14832345237) (lf 14832345237)) (lf 112163609419908) (lf 16040648871) (lf 3375445)) (node (lf 1044931881915957384) (lf 13893198023) (lf 1657386792661942320) (lf 3473791)) (node (lf 11363464594523139899412) (lf 53332287234073) (lf 14093884496544365527102) (lf 17046757502)))) (node (node (node (node (lf 73735) (lf 1187940) (lf 73735) (lf 73735)) (lf 4362526761) (lf 50033349713947) (lf 141304358904001)) (node (node (lf 46732801155093) (lf 123158187999296) (lf 46732801155093) (lf 46732801155093)) (lf 106115691372703) (lf 17114587355) (lf 3195179)) (node (lf 53330676293661) (lf 128107668906181) (lf 1941613) (lf 3375461)) (node (lf 12685025453) (lf 132505178579145) (lf 8523817079) (lf 15033475168))) (node (node (node (lf 630813) (lf 14227767320) (lf 630813) (lf 630813)) (lf 11511308769138040963096) (lf 68725718605909) (lf 9482761497348356702400)) (node (node (lf 18143619751945) (lf 119860995244116) (lf 18143619751945) (lf 18143619751945)) (lf 141300197744817) (lf 12986944727638820388896) (lf 3440955)) (node (lf 55528894341157) (lf 14631420107) (lf 138554573168844) (lf 3457393)) (node (lf 16040583343) (lf 12544200349672429731908) (lf 8523833435) (lf 1105944))) (node (node (node (lf 1302673) (lf 11275108392) (lf 1302673) (lf 1302673)) (lf 4362575917) (lf 121510733455517) (lf 3195149)) (node (node (lf 4093878299) (lf 15033253984) (lf 4093878299) (lf 4093878299)) (lf 46734143692867) (lf 195720318328868) (lf 3342663)) (node (lf 1384489) (lf 8707854109071898132676) (lf 16175194287) (lf 3219847)) (node (lf 132504104607917) (lf 14899937478) (lf 140754468700348) (lf 15033491552))) (node (node (node (lf 1319057) (lf 138550545711156) (lf 1319057) (lf 1319057)) (lf 139100905971885) (lf 1826911) (lf 3244315)) (node (node (lf 6375612447) (lf 139654083887216) (lf 6375612447) (lf 6375612447)) (lf 43435608825923) (lf 16175145129) (lf 3490133)) (node (lf 7181017131) (lf 16040714439) (lf 132507192107185) (lf 1187973)) (node (lf 12617949332) (lf 15101272277) (lf 141304358887615) (lf 11275477032))))) (node (node (node (node (node (lf 1204357) (lf 12885426193) (lf 1204357) (lf 1204357)) (lf 93696104730988573316399126) (lf 16711885001) (lf 140754602934462)) (node (node (lf 1812127763) (lf 119858981978166) (lf 1812127763) (lf 1812127763)) (lf 1564735) (lf 69825364451407) (lf 3277089)) (node (lf 14966595743) (lf 1695943) (lf 136905372803241) (lf 3391835)) (node (lf 1417261) (lf 62128917192783) (lf 9445818464107210014896) (lf 12080021509))) (node (node (node (lf 1237127) (lf 16643981329) (lf 1237127) (lf 1237127)) (lf 8120623129) (lf 122060556427466) (lf 141304224686305)) (node (node (lf 810733704834072708) (lf 138551351017536) (lf 810733704834072708) (lf 810733704834072708)) (lf 140200551833759) (lf 17114587295) (lf 3309873)) (node (lf 864779649745649808) (lf 8560262142083443769480) (lf 59930565189709) (lf 3539301)) (node (lf 8707709976289488486564) (lf 8855446076609906966672) (lf 141303956185305) (lf 16107044869))) (node (node (node (lf 1679505) (lf 16107044888) (lf 1679505) (lf 1679505)) (lf 4228276267) (lf 53332555767837) (lf 3227907)) (node (node (lf 50029725442067) (lf 136353669906516) (lf 50029725442067) (lf 50029725442067)) (lf 869299194305052832) (lf 123709890961617) (lf 3408193)) (node (lf 98967322140804) (lf 6241755205) (lf 1957999) (lf 3424627)) (node (lf 62126769446957) (lf 121510599237829) (lf 2072701) (lf 12214255623))) (node (node (node (lf 1695879) (lf 139649252048936) (lf 1695879) (lf 1695879)) (lf 8389107765) (lf 123709890928797) (lf 3162383)) (node (node (lf 10537361557) (lf 868452) (lf 10537361557) (lf 10537361557)) (lf 55530505183301) (lf 1908903) (lf 3162443)) (node (lf 10920688686960707141640) (lf 5302214727) (lf 1144046262788145326) (lf 3473789)) (node (lf 434227) (lf 53332287332425) (lf 69826975227999) (lf 16107044871)))) (node (node (node (node (lf 172037) (lf 14227767313) (lf 172037) (lf 172037)) (lf 12282282134) (lf 136904298930377) (lf 141304359002353)) (node (node (lf 84672462880915) (lf 131953610063926) (lf 84672462880915) (lf 84672462880915)) (lf 69823350956087) (lf 140202833862875) (lf 3227941)) (node (lf 12819095703) (lf 12101460469257547055112) (lf 61030211084363) (lf 3342687)) (node (lf 3288703013) (lf 101553310987325458780586000) (lf 9445818463007429755056) (lf 12885426181))) (node (node (node (lf 79791760533807327459983364) (lf 17046683665) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3557105689) (lf 122060489179290) (lf 141303956250817)) (node (node (lf 10256524826167014998022) (lf 123158724870216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1144019871287591070) (lf 53332690051153) (lf 3522869)) (node (lf 1351717) (lf 58829979639883) (lf 62129722662957) (lf 3457387)) (node (lf 7449468971) (lf 5704933395) (lf 16712007896) (lf 16912449541))) (node (node (node (lf 1679533) (lf 98967321215016) (lf 1679533) (lf 1679533)) (lf 11585104751533025017898) (lf 68725718556701) (lf 3449251)) (node (node (lf 10404368998033204142098) (lf 14630551642) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1153027620231053472) (lf 8302034753247350751392) (lf 3547567)) (node (lf 10846892702916925472774) (lf 15906480331) (lf 69826572574799) (lf 3375481)) (node (lf 91882494649641645356941328) (lf 120960776315076) (lf 14020088513050138345532) (lf 13422362631))) (node (node (node (lf 927837191354318982) (lf 116560312827956) (lf 927837191354318982) (lf 927837191354318982)) (lf 68723839311901) (lf 139103053717661) (lf 3293455)) (node (node (lf 12684894365) (lf 17046683748) (lf 12684894365) (lf 12684894365)) (lf 97926681115943859833552900) (lf 1958087) (lf 3178833)) (node (lf 792726454291169416) (lf 14027448523) (lf 1657386792662171696) (lf 3383707)) (node (lf 417827) (lf 48933972287513) (lf 14093884496544902529118) (lf 16912449543)))) (node (node (node (node (lf 1220741) (lf 15033171985) (lf 1220741) (lf 1220741)) (lf 3691421737) (lf 51133398278219) (lf 141304358969569)) (node (node (lf 46731190509587) (lf 109964048269376) (lf 46731190509587) (lf 46731190509587)) (lf 8523341855) (lf 140202833862863) (lf 3408169)) (node (lf 53328528793625) (lf 114912455614601) (lf 13355992209000642732074) (lf 3473761)) (node (lf 7315365933) (lf 132505178595529) (lf 1007699) (lf 14228168788))) (node (node (node (lf 368657) (lf 12214255640) (lf 368657) (lf 368657)) (lf 8120705065) (lf 68725987057755) (lf 9482770506747171569856)) (node (node (lf 12282159251) (lf 136352864600136) (lf 12282159251) (lf 12282159251)) (lf 11806208975238779502624) (lf 12986944728738600517664) (lf 3227961)) (node (lf 29140078370853) (lf 120410416455883) (lf 68726792429613) (lf 3375473)) (node (lf 16040468655) (lf 48933972369429) (lf 8389615707) (lf 1187847))) (node (node (node (lf 647185) (lf 116559507521576) (lf 647185) (lf 647185)) (lf 11585104751532353863706) (lf 123709890977949) (lf 3383707)) (node (node (lf 1286173) (lf 138553095848026) (lf 1286173) (lf 1286173)) (lf 5570650179) (lf 9445746396616225063072) (lf 3162439)) (node (lf 11745435815) (lf 14832738501) (lf 13503521126143666798638) (lf 3473785)) (node (lf 132504104607919) (lf 14967054535) (lf 139104127525053) (lf 14630469639))) (node (node (node (lf 401425) (lf 12080463924) (lf 401425) (lf 401425)) (lf 139101174472885) (lf 9298167940976811278492) (lf 3424537)) (node (node (lf 14832607389) (lf 17046683754) (lf 14832607389) (lf 14832607389)) (lf 116561655931012) (lf 130857454583974) (lf 3391829)) (node (lf 1044931881915941000) (lf 14966972619) (lf 1657386792527724592) (lf 3506559)) (node (lf 103915996881045) (lf 66526963769369) (lf 14093884494345342271550) (lf 196625)))) (node (node (node (node (lf 188423) (lf 868369) (lf 188423) (lf 188423)) (lf 4362526745) (lf 104576584825608357357961290) (lf 141304358772929)) (node (node (lf 46732801187861) (lf 12885721152) (lf 46732801187861) (lf 46732801187861)) (lf 140200686117047) (lf 14967070879) (lf 3309867)) (node (lf 53330676293657) (lf 8560262142083443769540) (lf 62129722712165) (lf 3391845)) (node (lf 15906250925) (lf 132506252353741) (lf 8121147447) (lf 819205))) (node (node (node (lf 630829) (lf 14630469656) (lf 630829) (lf 630829)) (lf 4228358187) (lf 51133398294557) (lf 3162371)) (node (node (lf 2214797333) (lf 123159530176596) (lf 2214797333) (lf 2214797333)) (lf 141300197744801) (lf 123710025212121) (lf 3473723)) (node (lf 88253503491431971867082756) (lf 6241755211) (lf 138554573168812) (lf 3482023)) (node (lf 1450033) (lf 12544200349672429731860) (lf 1040507) (lf 11274616839))) (node (node (node (lf 1433745) (lf 11275157544) (lf 1433745) (lf 1433745)) (lf 4362575901) (lf 139103053766861) (lf 3244301)) (node (node (lf 2214830101) (lf 131956428636256) (lf 2214830101) (lf 2214830101)) (lf 55530236715075) (lf 195719848296484) (lf 3408201)) (node (lf 2751782921) (lf 1695823) (lf 140203907735759) (lf 3375485)) (node (lf 132504104607913) (lf 14899937430) (lf 139104060407996) (lf 819207))) (node (node (node (lf 1450129) (lf 139650057355316) (lf 1450129) (lf 1450129)) (lf 139100905971869) (lf 69825498701915) (lf 3277083)) (node (node (lf 6375596059) (lf 138555109113976) (lf 6375596059) (lf 6375596059)) (lf 1468216364241534982) (lf 16712016073) (lf 3539285)) (node (lf 7181033515) (lf 16040845519) (lf 132507057856689) (lf 196613)) (node (lf 12148048020) (lf 14564368585) (lf 141304358756543) (lf 12080021521))))) (node (node (node (node (node (lf 1204359) (lf 12886089792) (lf 1204359) (lf 1204359)) (lf 105015642742935) (lf 123709622493385) (lf 1153061708313116862)) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (lf 4362592311) (lf 69825364451359) (lf 3391779)) (node (lf 10671579287) (lf 1646665) (lf 132506789159081) (lf 3440987)) (node (lf 3288703019) (lf 53331750395977) (lf 8892402629997261095088) (lf 12080685108))) (node (node (node (lf 1368199) (lf 16644186232) (lf 1368199) (lf 1368199)) (lf 4362510377) (lf 999920078253801626) (lf 141304224686273)) (node (node (lf 954848892909928580) (lf 139650862661696) (lf 954848892909928580) (lf 954848892909928580)) (lf 864796144030826654) (lf 9371954918371161129118) (lf 3326257)) (node (lf 1008894837821505680) (lf 8560262142083443753096) (lf 59930565189677) (lf 3359083)) (node (lf 3288719403) (lf 8855446076609772716176) (lf 140754200363224) (lf 16107217008))) (node (node (node (lf 1417349) (lf 16643981336) (lf 1417349) (lf 1417349)) (lf 4228276251) (lf 68725987057741) (lf 3326211)) (node (node (lf 6107144219) (lf 138552693194836) (lf 6107144219) (lf 6107144219)) (lf 1153027620231151792) (lf 141302345474265) (lf 3440961)) (node (lf 98967590576260) (lf 14027432139) (lf 69826572574827) (lf 3473779)) (node (lf 62126769446953) (lf 121510599237781) (lf 1711436586065690716) (lf 12214919222))) (node (node (node (lf 1433759) (lf 100067638165556) (lf 1433759) (lf 1433759)) (lf 8389107757) (lf 139103322218701) (lf 3211535)) (node (node (lf 12684861595) (lf 16107044964) (lf 12684861595) (lf 12684861595)) (lf 55531042054213) (lf 16040927431) (lf 3195211)) (node (lf 97318121824421) (lf 7449731147) (lf 1974385) (lf 3506557)) (node (lf 450611) (lf 66526963769429) (lf 69826975227967) (lf 16107233392)))) (node (node (node (node (lf 303109) (lf 14228267092) (lf 303109) (lf 303109)) (lf 104465886920854) (lf 1117015867454554312) (lf 141304359002337)) (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (lf 69823350956063) (lf 15101321423) (lf 3326245)) (node (lf 14966579351) (lf 12101460473106039095304) (lf 61030211084331) (lf 3375457)) (node (lf 4094042157) (lf 101553901283135817486237712) (lf 1007735) (lf 12885991488))) (node (node (node (lf 756683911430455428) (lf 17046839422) (lf 756683911430455428) (lf 756683911430455428)) (lf 8120606761) (lf 1810525) (lf 141303956119745)) (node (node (lf 10256632915856606773254) (lf 13422592072) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1144019320927797406) (lf 53332690018385) (lf 3359031)) (node (lf 29139809902627) (lf 58829979607107) (lf 68727060930637) (lf 3539307)) (node (lf 7449600047) (lf 6107586627) (lf 140754200363224) (lf 16912523388))) (node (node (node (lf 918828892453732484) (lf 100066832859176) (lf 918828892453732484) (lf 918828892453732484)) (lf 11585104751533025017882) (lf 123709890978005) (lf 3482023)) (node (node (lf 120407194820755) (lf 14630600794) (lf 120407194820755) (lf 120407194820755)) (lf 1153027620096835744) (lf 9445746397716005191840) (lf 3424579)) (node (lf 10846928735012546469894) (lf 14027432133) (lf 69826572574767) (lf 3408249)) (node (lf 132503030849709) (lf 120960776315028) (lf 14020088513050138345532) (lf 13422878792))) (node (node (node (lf 1187857) (lf 119858847760436) (lf 1187857) (lf 1187857)) (lf 68723570810909) (lf 9298167940976811344076) (lf 3326223)) (node (node (lf 14832378013) (lf 16107044970) (lf 14832378013) (lf 14832378013)) (lf 117111747322053) (lf 1958055) (lf 3211601)) (node (lf 1044931881915957412) (lf 14027448519) (lf 13577312605488510795824) (lf 3408255)) (node (lf 417811) (lf 66526426865689) (lf 14093884496544902529086) (lf 16912539772)))) (node (node (node (node (lf 1351813) (lf 15033573472) (lf 1351813) (lf 1351813)) (lf 3691421721) (lf 51133398212635) (lf 141304358969537)) (node (node (lf 46732801122323) (lf 116561118134336) (lf 46732801122323) (lf 46732801122323)) (lf 69823216672799) (lf 140202833862815) (lf 3424553)) (node (lf 35736342732825) (lf 119311039013061) (lf 13355992207901063725098) (lf 3490145)) (node (lf 90673421238059478307651620) (lf 132506252353743) (lf 679987) (lf 14630469637))) (node (node (node (lf 630801) (lf 12885426200) (lf 630801) (lf 630801)) (lf 8120705049) (lf 53332555816989) (lf 9482770506746634698944)) (node (node (lf 12282224791) (lf 138551887888456) (lf 12282224791) (lf 12282224791)) (lf 106115691421857) (lf 12986944728738600452128) (lf 3359035)) (node (lf 55528357437477) (lf 13826097355) (lf 139104396091597) (lf 3408241)) (node (lf 12819226791) (lf 51132995625029) (lf 1024123) (lf 1187975))) (node (node (node (lf 385055) (lf 119858042454056) (lf 385055) (lf 385055)) (lf 1548349) (lf 121510733455565) (lf 3227913)) (node (node (lf 2214830107) (lf 139652607492186) (lf 2214830107) (lf 2214830107)) (lf 11880072519325024026691) (lf 59930162274341) (lf 3211591)) (node (lf 12282306727) (lf 15906480325) (lf 17114734831) (lf 3506553)) (node (lf 106114751766697) (lf 14967054487) (lf 140754468831452) (lf 14630838362))) (node (node (node (lf 663569) (lf 131953475846196) (lf 663569) (lf 663569)) (lf 139101174472877) (lf 9298154428528259072156) (lf 3162395)) (node (node (lf 1302559) (lf 136355548954736) (lf 1302559) (lf 1302559)) (lf 116561924366468) (lf 16712081641) (lf 3424597)) (node (lf 3154485291) (lf 16040714443) (lf 141303419363565) (lf 3539327)) (node (lf 103366241058964) (lf 66526426767385) (lf 115457101795695841518534718) (lf 1187864)))) (node (node (node (node (lf 319495) (lf 1187946) (lf 319495) (lf 319495)) (lf 8120705079) (lf 104576584825608357357961242) (lf 141304224751857)) (node (node (lf 99516339626131) (lf 12885770304) (lf 99516339626131) (lf 99516339626131)) (lf 140200686117039) (lf 140202699612367) (lf 3457325)) (node (lf 87045020344130017658339344) (lf 7969930299079227113608) (lf 68727060930667) (lf 3424613)) (node (lf 12684992677) (lf 132506252353737) (lf 8523800631) (lf 1089636))) (node (node (node (lf 9887797121271134814212) (lf 15033171992) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094058539) (lf 68725718605853) (lf 3187075)) (node (node (lf 84628054144109948558278664) (lf 14227898452) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106115557105825) (lf 123710025212113) (lf 3506491)) (node (lf 88255274378863047984037892) (lf 7315497035) (lf 131957301805228) (lf 3506545)) (node (lf 62125695688745) (lf 12544182333624451366932) (lf 8255266907) (lf 11275395112))) (node (node (node (lf 1695889) (lf 131952670539816) (lf 1695889) (lf 1695889)) (lf 8389140541) (lf 139103053766813) (lf 3260685)) (node (node (lf 4093911069) (lf 136354475212896) (lf 4093911069) (lf 4093911069)) (lf 46734412128323) (lf 1603340847750348836) (lf 3424585)) (node (lf 3288670245) (lf 5436465227) (lf 140203907735727) (lf 3391869)) (node (lf 7084346957107568115856) (lf 14497136790) (lf 1153060608667254972) (lf 1106020))) (node (node (node (lf 1712273) (lf 105565330604086) (lf 1712273) (lf 1712273)) (lf 864795044384964764) (lf 53332690034719) (lf 3490077)) (node (node (lf 6375858207) (lf 139654620758136) (lf 6375858207) (lf 6375858207)) (lf 13893181639) (lf 16712016041) (lf 3178841)) (node (lf 7181000739) (lf 8781650092566125297862) (lf 132507057660081) (lf 1089560)) (node (lf 103366241058964) (lf 16711885013) (lf 140203773386943) (lf 12080783412))))))
set_option maxRecDepth 524288 in
private def p2475463 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x295651586cb147e295404783e30bb610bc1e3880f14ae209c51484df12ae0f0a327c3bd0c9e1be252cc76b0caa1c6c26d4a558d960114021804114b2296c52a853f0bba0f1c2384a5b808a010c2638a5a94b31b2c022804314b2114c52dc6250a7e177252cc81f105e16e436583e300be011402180410ef6205c52b88270c3e188c411853f100e151c2ee811d085e0f1c0538089066e10b423d84b5133227ca52bc82f07c6166c4e58a3f1456136a51fc81f0a4614744158823147e295630f8627145e209a526c337085928fe365851b103e148c2ec882a8e4318342ec46cb903e1b2c4138a3f0a4620ac526872094a7155c2c44a518c1a175a390c6cb0e42209a51fc6cb104e28ac51f872184621ffa327c64f0e42136a51fc25709b61c7c3268763147e293613a8a2f846e201a4acca0905ce2562365c08f14560f8c02f804500821dec1ff8a29101e029c04483370d96137c390864f0df20efc1e183a9085e10ac40946cb945e207a329c6530d9528ae5118827149a04b451587fb100e293e11987f6949b207c512864b1446209c39b8a4d0b5218bc30b8817105e293c3168822949f14742a3856b07162922526c81f025a28943258a23104e28ac3fd81390ffe1cdc03e807b0b4a0b3c16682751056148c27b88231496151c417829d100608843fb4a4b82be15b2515c07d00f228aa481c9030e3d2926202880a948f0e2c2b54a45871615d2511c3e3144a192c3a78a22944301f403c8a20944704b45118a3b94761fea511c07d00f2168c2ce8a2294870b9426c4a3f947e207a520c6250bbd28fe4158a3d8b66148c2e44a3b84721fda512ca250fed28de1d583ad1221289651287fb146e08e44134a398a4a0ba426c4a378e3a207c51484d9145f146c291851d105628bc4114a3589ee187c2d44a3387fe203a4ffc07f00fa146c28e89fe946313dc49c4a2f80fe01f430f84f70b1928b630585d6944b04b403e8079144a209c515c4ff02e928a620283ff10160b9c4074a278a3a1362512c12d00fa01e450f8a23900628860ab816c8c831d6c3204a1980fe01e42808a18943f08943fb49139226016249cc07f00fa01140218557127228762a18586867f146428a833f0661280603e807b045608645008806927301fc03e860d1271286e28e8a0894330c0c1904a178a02202a50ac659007d281e23d847d140d24164828750942709942e54a11853a283e0ab8208941b026c1de4a0b84721fea504c2e709b1281e2128812940b09942e44a0392b2136231ec63f0c7928064fe880293ff163441149fd853a0b324fdc26b0b9527e62d9852305ce27de26c89050e3d1cce26c89570775155602c85550cda1c2c39949f582f605fc20f841d018e032c197832b122127ce14585f293e30d2417b49738c4e27bc4ae853712e527be2ed85d908da268a4f6c5b10b961d7432a876b121d27ae0ab817292bb09e44ae49e986b2013c234854285e30d5417849e7880a100c45649e586aa0bda4f1c07b00fe205c20184d293c3277429c8537122a013c4efc2790bb527762eb85d904ee24524edc3ff11912766216842507c2022c22f80d093af040408682ca922b117c48a49d5853e157c30349d3853a18124e8c27503f5273e2cd85a2939b13ec2c6498781de0d644c349cb9236168a4e4c5bb1379271e3b889c592fe168a370c73d0dc1270e4a9874e9383171c4dfc94f0eb926f62cf828d0be1263e1b0898e9367004400689b28cdf0a442f8464980b2192433749bb84ca093a4dcc9af0bd926de4c58310932b26541e149b58dea1d8438849b388860f0a4d8c2750bb51a5e3a98696935f253c38d49ad836e0ab24d5c4ff0b5926a64ac892e934f12042fa49a58a6e16324d1c537130d268648186f6933f128c4cec5610c01266e0ab820c9333253c3874997836e01b24cac6f70976264e3268712932313dc2d3498f86c617b24c6c48b07b9262e36e89898ec21c724c3c539009d261627e85a69307140c2d3498188c20bbc1e6497f8c9a1d4233bc7590ced142628485ac86d717c41b585ee8ccf016406686670cf31d6c33c497d84ea0b224bdc25f0b9525e630b897789fe16a24bac5570c0525ce23585d692e31d3c4b7c7610ebd25b6201862f0b4d25ae1ff85ac92d30ffc2d5496788fa17c24b2c29d041d258e1fd849107b9258624e83e092bf077416746ad8ca61ab24aec277009d1bee32886fa92b718842d54959877e255e390873d0df1255636e89538ec21bd24a8c74d129f1db43b5494d8ea21d4c39c494b89360f824a4c6e10e7a1d52349c74b0d25251e31185a88d6f195435b49458c4616aa4a1c30312751b8e32886e2928318b42d4493f80b20bf449ec6690db31d2c36c493b87fa0f7a49cc5570b1524de13a82ce926b100c27b862b0b4d24ce27c84f4926309d42ec492f85ce137248fc34b123d24b61ff83dc8dcb1b943ac86d092430dec490492b8ac60dec03649298a3a1452493c59b0bdd2496291851292471d74393c76d0e4d24860dd806c923f0d342eb491d8aba1834300491b8e3a1d843a749099212000a48cc08f0779245e3278720922b117402749138cce196e01f86438c86196a31ec63d00052446001803f0c7a1d6432c46af8eda1aba487c59f052217ba486c30307b5242e17388ac92130164320875b0ccd241e3338058920b171c481c64d0ec5) (q (ReplayFast.packedGroup 6 0x155c304829d14dd1dee3bd85a28e3b11dc21789ff0e3a1164415881f14261d8c3a9871f144527e62dc85ee8e3b27fc1f189f9100616742d1874f0ec21c74511ca231035285e2a3881e93f311dc4fc845313fe1684037840f060627141f049f9901e27fc0208045085e20ac23c84011016206c4fc881e93ff27fc03783dd138b02d453247b58ec22a4a23bc06f00fe01ec0208045138a1ed4238847709a62a1c3148a948f6b285c217806f102627142318817153e209c53088230f6a299c41747b588fa166c3da890d1015298654f8827142e118c40b89c5102601bc551882f0b76166c23e83db0606202c1f885a30ea21d4c53087f6954718345354aa18b76168c4a885ec953f27140378a4f87b6287e27185ac942f2714037807f00f60104022847509a6285c413862f100e16b427f8a4f0ff5285e415806f00fe271403d8041008a11d4269881b085e204c2da8a9d104614a42e387630ea61d4403e807914c6287c40388030c3a20bc3fb859b0472168c3fd83f7142e27aa54ec6310c562a5254dc523103d2a663258806952f1d843af864a952b29bc4134a938ebe171a548c61114dd2a3e2a38a53147d2a363b9857315171cf439d4a878c42134a53ec38b061129ee2d189c3077528be11a87fa938b01bc0208045138a12a426389e307f6209c517847694e70a2c2f74a23903e147451184da9403280453987fe8cd319a402c4905920a168a52bca1312e2168a4e2c81300820114238847514ae2714417806f14cd29ae2ab8600938b1fdc40b83e307fa202c2cd847d0b762714530c59b00fe01f403d842f0e261dc437a84b50bda17c4411811d0a8a0a14403862714c128be3fb82310ffe29ac5174a6194c216224ccc9990969299e50f8a631006201c30889d28e2f1c6438b4a138b66147c2e349fd8a3a136a4bdc9230a2919662db8a128cab02ac046464b8b6e25ea037c06f0c9629ec4b488268c97192c32c89fd14ce11ec2178a7b0caa209a529c56b0ed71dac3b687348cab200c41586550c5a20bc41585b114a6171c53e875c94a7294c4114655900620bc2d88807137a1dac32a875d12f529ee4ff864b8cb220bc4fe882b14ce11ec2178a7b104e192c531880715162a1c2d14a8b8b6201f403d82cd059e0a1412b85f1137e172a544c9bf0bd92a1e53d88270982205c3bdc3f50fed192e3bd88230cb227f44158a7b105e16c4533847b085e01fc03e807b0e9a1d3c32a864b0ed61d7c2f685f10b96171c2a2828504ae146c2c484c1058a18d23bdc65913fa20ac4178a6708f610bc3bd84c10b6201f403d8a870ed619543ae85cb04ae0b3c12f8806950f01f403d85f1050a0b3414588068ef729ec4138a6700de11ec21788170f6a1dec4054a7b8cb220bc4fe882b0b62299c037847b085e0ffc3fb85ad0b56130453d88230c6e2a1c5448257103e147c51f89bf0b992a262d881f9025a206c4dc881e950f20ac2d887ff150e1dac32a875d14252a1e41585b100fa01ec02180410be20a1414182c494f7141431687fb0466201a533c65913fa20bc037847b085e163c2cd882707fe29ec40587f714ce13042d54a67902e0fcc5338a8589ee16b253fc96f0e21299e415881710460e2c25987110c961d7c2e38a538a52206a4fec06f00be016c22c8463094d196602080450922126c23a806f0cb2209c4fe89ff943e200a4feca6f132701f403d861113f91dee3db877b128602d400447b587e2264c37a477986060c9237ac38b07e212ca32cc60b12d1194632887168c9b02840ff44bd80fe01f4529406f808a01040378491093611c2037ca67101e11ec25e881714fe208c417863f00de207a31fc59b146a209a0c9c4f70b5101be41785b9085e1ed43bc806f13fe17b42f88545035e1544512882707ce2a043a787510c96193437a871d0e2612d407c80590cca18fc32c8a8309f2206c4058a3905ce24bc50483c30326037401f4a8380fe01f42c585d30b0d289603f807d0c3e13dc2c549ff8ed61dbc32a864b0e361d3454088270c3e206c27b89ff0b4e289451484de95030f9c2d14a7f905e12f440b842f08f6203c53f880b14f6209c2cd83e70b461d3432a876b103e28fe2dc8a3e94ff0f94538870f0e221954325876b0dea207c2dc85470bda16441dd82e7103524f649e80589327264c2d14a7d8caa1dac3374a7b80fe01e453cc30309fa10141924a77880a16b253ac3e9023a12d2538c3e5071612ca25ec4bd098229c42d588268d631d4c3584a7194e21ffc11887f694e313045388a6694e701f403d821f126e201a538ca6b14df298c4034a6d80821dec05a80a694d701f403d893694d30a2c2f84a67808a010423c848b08ed194652286510e7d29963db877b0011298e11b87f694c31754165499393261d4252fc1fb0ffd297628e89ff1045296e0e3856c94ab0b9c1dd4a3f8a8e17b2519c459084926e628e85471372136a4ffc52313fe187c41546cb8d961fda518c5910b451b2e51583e30d9628fc5188a55104e207c5158403102e20ac2d984db0e3e19343b185c7088628ca52aca55105e166c4e5c9cb09b5295603e807b09b61c74325874f0b46167411b8803100e0a741624a318d962954518882714b618445174a5b8d9629545188045008617642ed853f078e24e42ab84f90c0212f42074a31808a010c30585d9146214fa52bc3ff104d) (ReplayFast.packedGroup 6 0x10d446747d785160a4443f47d38be219bc55847c38f861f3e47a852311d91f2e337888d147e222a3e3c10b01a11f0e26c88ec8f7f1b2c40d47bb8a4613623cac79511de148c473466f8b3e19ba3d7c017002a07f23d1c7a30f5e0fc41fb883e8f5f22b41fa88388f47237c42383f311691e663cc884f043a20c23ccc233043620d23cac51f0a5223923c9c0b504151db62db86590b8e1d8629488728eb702843a9c1fd03f6067c0a1474b88161d2627e85ac80131e9c00447478f2a1d223a2c78f0e8d1d0e3c587448e831ebc3a1473d8f361d02398c7ab0e791c663d987308e171e8c38c47098f261c2a382c7870e111c0e3bf87048dcf1e7c38146c38f061b9a036c7990d85008e0098022805f004c0174031802600c2005c0710036002a003c00700d900263f380088e931f4c00447478f9600223a2c7c700111d0e3f780088e831f6c004473d8fd60022398c7f300111c663f180088e171f3c00447098f860022382c7bb00111c0e3ef80088dcf1efc00446c38fae0022031c063001101860308008805300a40044027804e0022011c023001101960328008804b0094004403f8d8600fa001c6c300051a9e36186a68d1f1b0c34740598e16016232fc7310cbd191e39886468c8b1d2c32246b58e961ad2346c74b0d1919ce3a586728caf1d2c32b46cf8eb61b9a34dc75b0d351a1e3a9868685af1d4c16b466b8ea619aa366c7610e8519b63b0866c8d831d8438246b98ec21ae2340c76d0d011a7e3b6870281c71b34071468b8d9a1b02331c7190cc51a2638c8708832f1cf40cb412b8e7a04aa2ccc7490b311a1e3a285988d031d042cc467f8e8e166216bc6cf05ad065e34f819682571a2c095466d8d0e04aa335c6890255038e34080e28cc719fc07140598cda016232fc66b00b100fe331803e8cbb197401f46478cbe00fa001c64700051916322800293eb17044fa49b98b7226e238ec5290e39261e03d898693e7166c55049e18c4e278214bc59f052d27562de89f29257186c4ea490f805224aa056c01d0159072e03a81ca839b01d40e6411f80e6047a1c6c5bd121d072603a81c8827b003c09e413f801e04fa057c01d015d053600f814c829f007c0a74151803e054217ec02105f90bae00882ea85db0044176402d80ee0e32005c00b00590e3e03b838e924b16cc49242f180fe2a1a00cc01905e1279600c89e485eb006417a43a780fe0e9a1d0c07f07410e9603f83a4874701fc1d140a5802a0292053c015014d078603e81e083bf01f40ef412580f60492017c023005d00c60118030824f01ec09349218052248205cc025017102a600a80a883c701f40f142f780320bda179c01905e5051e00b81468287005c0a14145802e051256dc349066d27c600c89f095b31dac2f7472d8e7a1cb218ec30308020c72354c7530d511ca63b0872895af0e7426849878bb2261c2ed437f860a0dfa332c66500b12b5624a860695a71244302426f889209bc2e54297852e2b4624185f08cc300fc3858660959f147c2e44acd886a22ea39dc73b0e7a1c5255bcab70ad52b2e51f89bf14252b2609182ca958f16c42e446418c82000a351c4351425190e0e4803f0c861a8a369c74b0da52b1628e88c0958716d421a85c6958315143044aa188fa2a8255fc2d909b92af624d8608957718c41cf858a957315b455bc5c90a7b25bc39b453b8a76013429e47598b6624a236ac7590da92ad60f38291049d2ace48785ef15630a2c43f4aaf8096012429f4aad88b2176c155c429084a068c073891f009d0aa6155806705512aae3b187130892172c06f84b494a7294c4874aa988da11ac0274aa788ce11a40274aa58096013413f4a9f82220ab254cc1fd03f203c40534a9384be227a543c35307412a0e28285a88e670ea41f287328e871d0c2cc4955877625541864997804e265a536c01500320f42533c3e5075229524c1c4051305298e0cd827e94c30ffc1e74a4f8fd601b251dc10d07c119963ac86649453005400c83d29403184450089939326200a511c3bb12ae13724ffc60b0c01278e2d985230b8d27162d885c68f6b071c2ba475f8a520b9c2e389a107751bde3a986f68e3f16c43da471d8b8e240c26d44778ea61c7a020c06f08ee01041f0805f008a288c53240418e3a209c3af840510160f8c23b804108a6205c17c8a611046207c40d838b14521474184898b09b119d63a986748ebf01bc38e8a4f104d01063af871d104e010402283ff080611e23dbc6170b551d7e23b806f07ba1d7c02d87b700be011451180b8924f18b42d5475f8e3a209c23b806f0ebe12a4227840313c60f743178a6d0fee201c021804104521ffc14081fa8ebf1c74413806f0082011423c89c512591b7e3a986de8e3b27fc417859b14ce2a0c38e85a28ea30ff4486471d93fe20bc415871d104610bc2d8874f0ec21d7c2e582570b8e146c3a887530ee201fc03e807b14c6201c1628285124e15142c384fb14752a0e23b87f707ea0fbc40b844f101d29ae05081fa926f01f403d893694cf1c74411807d00f6299c4018937843e086440387ff0c4e24da533c71d104601bc4e283e114c3138c2768a8293ff1c74411806f154627fc38e882300de186453549ff8e3a208c2ab89fe9447022c52649ff80de1c74411882b102e27fc3a787610ebe10bc300861b153127fe3bd859d1006))) (q (ReplayFast.packedGroup 6 0x27842d588730a3621dc43a83e30a8e15f42f689b90ee61dd409b8a8b0e2e2a3c2b68445037a2bec25a457d8f0e1ffc4ee847b0afa0aaa5b1cb2310992d86173830c96bf026404982df942a0b7c3204b5d8ffe1e1c4398b4b13b904ee09d8b368e1b089c44d44898c921c342444b5b91ba151c46d413b82762d665948862815f0eac1d68640810b021405742798cca241c3348645142a110416f413b84f2053c09d8b578b7a170447a413b82762b9a5a8c8a7050e224a09dc13b16a22d564308b53846220c25a8c13b165b08bc5964b4f969a0f8424c8b32969b0c145994b478cca241c50a844105d20f0a16fc3ab05be0eea2eac98f096504ee09d8227045a20dc09d822d0fee04ec2ea822d0efe27845a34b498e2229c22eac22d16922d3423d87f7108204e45a5871b129e17bc142877f0556175448a819d058d2d361168b490bda1dc423b8b4d045a04e44204b4d90822d2e28d84da969317642eb827700821dfc48a4b47908a2d162a3884296870b9c2704b4191ce151c4724b3d913e151c4504b0b85ce0f0a2becb0b0baa0b24163819d0afa078403381269617117c4ef4a8f8ada15ac0df8a86932304e426d46b587561a1a09dc7fb0f0604ec23d82ab085e11742d583e3080a20c4429809b045221444f086b512ba216c42f85d905ce0e2c28d83c30ad62a2c37c413b82762c3435ac7830ff6278442f867b8a8e217209dc1e50bda1dbc35c813b052a26441308a8f049904ee2f6876f0d721dc435485a103ca10444c8803904c204ec0f9809701362a3c129824d019a0a44145867b0d6a08ea547c17b10b904ee09d885a932317b43ba87170f061fec5478445161621444f0885f14e2214c20289909617046c25a8ae587c616aa547c7830ff62b94547885113c2216c42f89b910b92b962f6877315161dc40f28b0d0f7a1e0c3c087fb0ff2278442d885f02662cf450a8b2f0d0d09e60a78ae504f22c2a59fc10505952cce0038026945300ac188427984f22ccc432427984f228a44624b3d8a560e242b54af3823e12da514c22f10a909e622c8a2904f208bc1138827114623c415589e108f623a447b8139137109e622c85db0bae28a43fd886105562b7c123c27912ba247c1ab842b048e0f4a572c96915de2152333c0d9035a199a155c5db0556175a570c227112d2ab61ba8ada848311642ed85d7034628a4556824101e2013c48f842b048f02243e3424188b20f3c1e9840b06ae0bca0a7caf3029e2b9443e886d109a21c4437824110f210c41d4847d15021d3c3a686c1129e107c2f8824715c10906438886d167a21b4438886f048221ca59ec3e307ca169c27e886a848310c41d4847d0ffa1f043c28b3d048217c4123841f0e0e16ac37b840507760b9c435424183de07b421883a90ee21dbc3b987750dee1b0438b83bb083e107425982e105d20b9c12580c704820d7c31e86ed142a0e3c09b852d0386065a59ec431075216ac202886b05ce2cee1dd86810de52b965728b37966e216259cc54707191dde3458776966f08b441f4ae595ca2b9a599c22f11fd2b9e432822d10952b960a78af315ca08bc5734441888a110432d43b987721372594c22d10912b9e5798b2916662b9a598c40513092b9e5988ae7165b08b44234ae795e617c41458293052a2bbc1d48431165a16ac1f18405045a2b9c41c871305ce1bdc1dd4b298ee2079459488c511a62cd61d48686966711f45984b2996522cc6116883c965f0eac1d6863c96532ca4596c22d10812cae538884496531dc437b822d0b560f8c202883b10720ea42188a54964f0e2c1f984b295df08b441d4ae583ca215442b8aef10c20f9c1d48ae4962b25fc5404aef90ae11f442a83a915de2172506c3e9141926464c8898510be29c44294aef83ca2bbc51f819310bd053e0a7885910e225a458a414f829e21344b48b2590f22c8e11c883296270ec4322414f829e2c4c117896911e11b661f9802b0cd20c3c18886d916430b4417e4b13829e2172586c851151f08a4418414f961a2bcc58c885b10ae11f40a7886107fe26144c8885310be19b628e838b151d053e3de87810ff22b741018b2313e6168c59085530d26053c3a781e50d9a2c4c1d88645026605fc3364b2387ea20c2590c47d13e6168c2a985510e9a19a44a782950be12c7e28e8b1d8716151c2b54b1b87fe169a58cc22f045a25a44234b0d90fa2c344b488fe962f13f445c4b15845e237a589c3af0d992c4608f84ba961f0e042594b0d845e2192585c863045e23f2584c38709652c1e477838b11612c163b785ec9607071c5224b01837e15ca57fc2950526244a57ec0cb12212bee08982cc95f30e2c1874af780ee01cc25c48139026001c0364af58d3e1c9c4fa851495e716f42e188d695e319bc577c6cd0edd2bb608f86470d092bae22082e907752b9e3dc87f5107e2b9c41e4ae98d06047a573c3a9086212cc25a898f0cbe1a1408f80d701ba107c1de86f70e0d2b962cd8ae38b462b86366874e95bf2b7c11a822b10992b7e428822f10d12b7656e8223045e219a56ec84d0432213a558c5bd0fa52a8646f843511a50de61b8837906492a1e1c4838512250c5e18b831b0b0d1fce051827303f51fbe3f7884f047220d23f7c225044620c23f5c88b0a4622223f3c5a30b36167444947e391c610d446b47df805200941ef47db91b6) (q (ReplayFast.packedGroup 6 0x17bc3b887730d522a2c0f9815f0ae51c0613285bd03ca153c48387010b921d8c3ae87670d52253c38b800d04c2292a380c5310a521e7432d43f987fe17ac42287b907f219643b28a8b160215ac1c5874b10711aae0e185310ad90036006800f03e50fe63be84ad0892111c3fa85eb090202fc57f83f916311a6e03a857287f3070c29886ab151615c206bc65f017e1c0434d83f901ae047a588c07700e612da543c65914fe12ca06ec15d007618b451b822d01ba1dbc4b788450b7a2c4237fc077150d03763dc85bd0be217b431682b10b42211451f854d07fe2c443b1875d0ece1aa435b87170fea0a4c14a83b304ca16f405f86650d361bfc590844907f2035e01c81e501ba035c0f98253025e0602590c6650dfe0ecc08f8b1907f312dc25a838b07f12c662178447079e1df404782610cb52c4613285c9160314a44204a37946e00ec0ae88630c462c32141c9070cbe1104342828295f30e2c2b94af3844e2292550c115122528de594815d0076188c4f0c2270bab08b441b426183ca09842ea498394c2091c214431186221092362c38b14511ace21b80c7083d19d61878b21145119ce17c866b80560c321a1c10b01190c46085842a85072a1c579411f823e197c342424985b228a2123c0e50112029211dc6b90d89065e015830f16420c420c5c02100362be43e64163844e228a0aec15d045a08c4430415d93c220c209dca871621044e13385c903160932071c54f160102fe14a8293120d00ee11d813b0b6e21f405f803b12d221b205fc23b010b2d8c43c403b90e2110c4268b6310f220cc1f4822110ce00ec3b8876f0eea11dc37b896f0e2e172c2e386b31306095c1338269048d00ee5b18879109a20cc43883e908861ff43e08785146e1d8c3b287670ed211dc37b8717048202142f785f108f6120c1a188731632241c33282830dda00ec04c8119077a0f0c25d80af05ce04c41c7852909b5021622183e904821bdc11988690ffa1f043c28285052a0a4c483808516be12d41338873022602f409b8535059a0ef40de80af02f2065a042c7c1052a1ff414986690ce6241c33a86f708ee08841f484430f0a11ec5a38aa104d2026408c83bd01c6165c0578249010a02fc0b1815d0cd528de426883310e20fa45b188790d66260c2f8428390e2120c221884d05061ff43e08785146e0d0e2a7819310ed091e3c287fd088612cc1a1865b0dde12d4089864b10d21f04164829905362d941ae88730eda091c1c74b658ffe001c382428390e2120424187fd0f821e145b289070506196a4c1c8710902120c22185c70b9609a413387fd0f821e14141865b120e2d942f7877108ee1bdc3fe87c10f0a21cc3b68247130621da5b2c55310e92d7e22183e9096a046425987c10ffa09044838785150e196c43b8b091307260c4354b4790e62c6609b892f10d62b96202890c95431f043fe890708861e1432d8283146f21cc483865b0cca0fa45a382e916be04c426f46b3851621a41498295050a110c3fe87c10f0a172c2e3825704ce09a4164811310660fa4141865b120e120425a870f129e17b42a88874850714cc4394247925e0b9c2998131146e0eea11dcae7050604ec2db85c5154221643fc87bd10ae10d458a8659050a0a54148829305161d8c3ae876710a21bdc34f894f0e2e2d9423e85ed0752283420e824706ce0f9c33286b304752a86141813b045a2a8441f85b7162a20f2550c22d107e08b4113822f050604ec58c8293052a0a142db85c515422b3432c87630eba1d9c4a78717107a11f45b3880d0fa22b9444b4b6783ca2cd2572cae5048d2b362218acc9543079446288d315420ea41b1865895d32bdc12084b50cca03745744b15886a11f432c89bf0be10a0e1418b1516cb21545a9896910c12d763b3871709692c262238b08962b0a0c596896915dd2bb604781f29497196c155890693c308bc423468383b616322eac13503e50aae2408241131e111c57684b885072b9c09d85b705060aac59b43b983ca0d8e34387628557079413284430cb21d7435b894f049e09342f785f1035a0ee457284430cb21d744a785f10902120c2f7826503ca1adc12681ad049e1d8c35486f7082226cc15583630ff21ef432f89070cfa033404e81f3077a04a405743638dee0aac2f88481090617bc0d686a90822079411687f50f720d8a2bec09d03e50d8e32f89070cfa0d8a1dcc48109062d5420883b907ce0fa442343b9888619643b186a90dee079413289b3045e1fa441289070cf20aac1b1c0cd013a07cc1de812f015d0aae1d6809707790a0e09d85b705062cdc145829305220a5413284430cb21d8c3ae87670dee1aa44a7871705562b9416fc7bd0f021fe42d081e50482199448386b30476026c50681f3015e04cc42d42ab845a110c32c87630d5211dc0f28265108204e40f983b90d0d0a0e596885910c2110c32c8b150ec5091e25a85ed0966044c1b182c9059a19940cd86830506035408f4241890217520a7c66505be241a09dc14f027621f442687870ffe21ec2be886d048221e4123823510d1091e22c85d70bb6091c155457d90f616f44268b6310f215f44dc87ff0f0e27744f0851b10ee21d42a385ef0ee21dcc23b8a8b14962d7257dc8750a8e21da4dcc869046620ca2bec5bd0ffa1f043ff87850f0e21c44268285052a0a2c43485a913ba) (ReplayFast.packedGroup 6 0x140c193490d84f609f4027467b8cf613623bec54709b2296c3b0c9890e6d1c064ea876b14b5041608281248db7205c003873c8da7158430446ab8c3a2b4a34ec10701711a6e0ab81708d2f0bbc02b46938ec61962342c4090b5519ee16c83cc890b12142f6415d8752107a01ec00b02ba19ec42f86850b7a00f4132876f12de1724294885a8d0b0a2c42882df16a919ee0058b2d0806089c11683b5106d19d611688448cc314a42b546578eba1a7c20e44af8d161da20aec00b02ba12bc25b886284ff068c13f45d587da2d822bec31305e512be0ae800b095e2bcc25bc40312b512be0ae82df00150ee609c89fc876b18bc2d542df8c5e0aae20185aa850710344c2426f944e26bc51f4261951615aa129c0770d3506fe03d807f0082134209dc5bd052604be2a785ee80df04bc03d807f00de135209ac463079d04be03d807f09a5047e0f282630af9035e200890c801700ec00580d7025e18b408f412f81ae04d4005887d0b7a1ff43e0878510e2213443b812f08f6120c2408ae510d60e2c129813b0cca19240c086db0ec61b7c419819787e6065a09dc54f037e04ea129c38b0902120c2de87fd0f821e1414985eb0cca06043b28a8b0ec215aa0c0c151027e2854223852f0b8d04fe22482690b9504be09a800b10ee035c43e85bd0ffa1e14438884d027e0e2c09785f10ee21dbc3b987750dbe25bc545871702a206042de88770be21dbc4b781510eea1c5c438813f0ffa1f043c2854f0a9a20cc0c2c38b07e62c9c58484b908922a82097c00b10fa2134438813501ae21dc09f838b0b7a1ff43c2812f0bda1dc43b787730eea1b7c4b78a8b0e2e05440c0c56b0a5e14a4419838b07e600ac5148b27061e0b44224844302f30bb4369865c825f002c43e8293052a2134438813501ae21dc09f838b0ffa1f042a686490db620cc1f9802b02f204bc3b141798b7a054414987c10ffa0a542a686650f0a0fcc0c086df02f106062de81510a9a0e2c3fe87c10f0a28a4439876d05ca112457f41798e262aac5848a1482a3099c29885c8827f16f4435813f0be21dbc4b7874b10da110c3b6413f8b7a1ff43e08785052a04fc2f6876f0ee625bc54586ab0eda11243b08a8e827f151c43a4135801600ec43d813501ad04ee54685ee826b213431189b8825f1b7c33a411f93722132089c1ef049d03761a482f281af0214005c00b15cd029653f84ba812f0ea41dd405787fa0f3201cc459079d002e0058b36801b08b442c400b82ba16f401d8a3704ca002c0068855088619643b1875d0ece1bdc354894f0e2e00e42f7867b00ad00e62de829505220a4c145883107d20b7a006c00b146e057401d800d0072015e42f862d161900e62de8b15007200f633d85ee80731e043fc826503ca1dc43b786a912de1ae432c826f0b92093c1268113085e111c28f85290cba191c330868d0cfa1a7401c80cd0002020c09f81f28073015c0c08a6102522bb2006c00b1062002c0ae803b05162144316885f0522213c14982950f7a1e0c3fd87f9146e003423d847d090217ac42b86650d420ffc1ed892d0b5a260c05a842f08ae116c32c804f014a1d940c283d11516072418985730716214a006c85f04ca003432c87670e2e2c9c3a58852801b217c1458293052a1ef43c087f90b7a111c224800d0ede1dcc4b78a8b0b9214c457f86ff0cc2153435281c90ae5003642f8a3f10b9002e51b826502ba16f40f2803b01ba002c58a80390c5a08b457084430cb21d7435b894f049e17c41b585ef01fa003201cc5bd162a099411680390906120457784430cb21d744a785ef001b1ee43fa81e50eba1adc12681ad049e1d8c354800d0cbe241c33e83b9075a02bc066812f0af900e613285bd0be21dbc4b7870080170a2c2ea862d001608b4525883b0fea1ee423e884503ca099432c87630d5200343ae86b70eca2a2c37b85eb09020a542de80bf0cf200e404b809d019a094c01e8179055500f60f286590b7a099414a809d09020a4c32f86850ec61aa400687670e2e0a2c1da813a807300340f9815f025e04e405783bd095e15cc473400b84ca08b43be875d0ece253c38b8b11001610d401c87e5147e1f8201cc5bd0eba253c0f287630ece1c5c35b85a1166a16f42f686a905160a4c14a88c3147e153406b400b8f721df43b38717162216f43ae894f0bda1adc3b186a90d2e0a2c1498291052a09940f28283007200f409a826114962ba441d809707ca2c0405f86490cd2047c33c86f10cae1a4c25b80cd00160e3c12981c302f205440b24b018a9a2112525c44310750a0e3be87670e2e2c442de875d129e17b40f282650ec61aa40068a4b10760a0c04e81f3025e04e41558b01017d0aae0578686850716f42f681e504ca1aa4006828b05260a541558283027207cc1dac3b50d0d0aae155811f09690a0e580828311cd292e2248a4a962320342218b10960315344734a4b888e110c57f854d11851df613285bd0e031964255c5c90886230c29488be81bb03744f043f989ee25aa06ec15d146e00ec06e862d045a0fe44228481090611f415882650b7a07943fa87b9095619643b1875d0d521adc4a7824f049a17bc2a7854700b2197c34e867d0e02033401c80d9030204bc0f947018002020c130818089570ffc3dc87f50902120c13285bd03ca10bc2238449095612b41e7808f0e02)))) (q (q (ReplayFast.packedGroup 6 0x11ec02e805b00be122c0378813064e0f3416c881b097a2a7441144bd8b3609ba193c06f103e13b4413859b101e10ec19386311596208a193c4ed152901f62e2807d008601142a1407d89da209c31f8327104601f425e861b100e13ec517432780fe01e449c83cd101e27dc193880a93ef27dc02e805b00be110c21d8817091a204a49cc939101627dc02e805b00be126c2488813086a205a4fbc4ed104e11ec4fb87670e2e1bd4248881693ef284c40f493987c611ec02e805b00be015c24d8491101e204c40b87f7088616d440d85290b8e1d8c3b386f70e2e2d8405ec0bd096918fe02e805b00be126c2488813102e18fc41184350b6a0b6440d87fb8a5227da31fc04500fa140e27c82f280fb01fc03e85870bf21632276c81b0ff6208c28183e3008201fc03c805f008a13dc40f87bf145624e44fe833714ba2dd4417854509da203c17b85b90642202c26d82e70e36100c4a78817140e17b42c8863f1446110c41549fd80fe01f40218045144a28723fdc7fb0ffe159c28180410086011420283ff0806202c4078817103e14fc3df89fd0a3a07ec48b8b7304ae1d9450b8a3d105e28b441547fb8a061fec4fec81f145627f23fdc50314921fdc02280410a061fec5ba880f05ce1c9435687230df60f8c04d83bf0b2e2dbc51581f296eb102c17983d28ff71efc281c041008a140c40783cd0e960bca281c5ab008201fc03c80450766206c17b87fb1046187c309862b0a0620ac41788171016110c5bb83e505ce2dd25bdc11d13312dd641585b1103601fc03e8043008a13dc40f854314ba161c4e285450ec61d7437b894f077616442f647fb903616ac5ba8b7b10160b9c26c89170eca207c3fd881716e6285c417860b10562df62218a128ff716ac40d8b7516f6202c40f82e70c5e1854403882f0efa26ac3fd4b7b808a0ecc5bcc2f700fe01e4193c32709c60c7a5bbc07f00f6017c022847b099a205c19b8a0696eb206c28e881e96e70e2c173856b0ec213620dfc491037d2dbe021804104ae0114132882b0bb6177429f862704b2201a5b4c51b0b0d2d3e0ee858483531474289412f835204ba5a6c49d019e10a2599c3ff07992c4e1d78b129613021c1e74a43873e101c26543838a66290a06fcb09096612d41c180df12252c06308899f15a22a6457ac4a515c30a843024ad18c222aa62b18aa7853e180a550c5bf15e92a6640180070e852a3e293817b0a2e0944345872e951b113c4dc4a6d873e18c426a4a378022003c27049ef946e10a24f4c7f7000e1c0a08dc11b088a12d200cc31b003124360e28912800b001448649dd800a27724e1c0051699268e0028b32930f00145a74063800a018a030c00500c10096002802480cb00140324027800a009a014c00500511f7e00287de92e700144c3495d800a2aa2497c005154d24560028a98922300144f747b3800a27a23d7c00513451eae00289728f4f00144ae479f800a2452027c005009d098613087548bff17fc1f0406d800a009c012820d00da188c3988743044a1c0a036c79f0d9209d44d88005085e009c012802900c6008c53281f903f6066407981e1154e2454554804f02d61cf4036874713ca0d4437383a9064208342d487090e861cc417383e50b3a29ea3cfc2750bb6001413a82cf0f3e1b2403085d906b214fc0d08201024e118c053479f84ea0b3c3cdc27501de176a3c7c0ef024d1b2613a86c903ba076c0a181f88d9300143138275130e0b3a2e8ca8d0d9109ae13585d08eff04dc09889108b5f270c1df40158a0a16ba002c00515a1004e3178684800b004c00280150f1e1cc41f7877e8f1f0054009879f0f1e1e6a3cfc3e90efd1e3e00983e30b5a2a3c2d54015800a00523c5c60d0c051e1e2bc84d08f072624497469b816e0842023c3970b05005e3068604802b1d1c53687310f5e2c02009c005002a1d8c4bf804700261eaa00ac0150f560014009c7af0e0a004c55086c280271e2c009801703ef13fc34d4015802a011e3c580470026005c3c3878f0f06055c0b68171036613ec0f181f70b451e3e3c3878b000a08d42d187450b362da23c3c78b000a283c5b941f78f16166c50887b2802b1d3400a87a70f16004c00b81f70f1e08d43c184fb0d3507de5b78ae0802b1e7c3c58015000a005c2b3878716ea283c361822f03ed2dd62b38787129e1e2c0028285053a1ecc2cd85bd0bde2c862a3870a8f0f1e2c0238013002e1e3c11a878302ae283c5ba816c83ef1e1c59081f70e82095c2948b7081f303e407d85f096eb06cc0f14b7396de1b0a5b8c5b70b912dae30d8b6a96df08bc5684b6d824213325b5c29d0c052da614e87b296cf07ac1d686cc96c710ec2da85ca96c30ea421d83bc95f3071c57c4b5f8a8e27e25aac5f106d61222585c3ed16152d1e2a38758966b15443324a6d87fe29b2594c44b0b8d1e2e3c5800516512cb6250842496531dfc3d782170e092c8600a801704ea07fa568c7af0f0d0a562de829515a12c661d483bc934f15344d34b158606103a588c5bd0be12c065808704961b18a42ed4b0184621dfa579c5b70b8d29ce2de8a7295df046425d4aed8b6227ea574c55d09461802570c78309f6004c00b81dd02e92a86116877e951f0014317878f09fe089c3614a8d95162912525c2e905c2244251bc375085526e61fd83ce930b012c02485428a07) (q (ReplayFast.packedGroup 6 0x181a55cc1c715712ede182800700512ed6076812497672e0c27183e08da72ea4369820d1056128c5d84ad582b21dfc2b08ad48da72ea410886d302b2128c3bf46d3975208440ac86d30efd2ec60ac89c307c12ebe07980a6975b00bc19241e382e605c40cc81e2975302d40124915922a029c0248142974f2e9c5d44bab92de2b0a5d4c851046e20c25d3c239046a20da5d2c19903c12e8e28084f4974305641518208973f15842b18a0a973b0fec4434b9b8362078259ac55316692e66150860284e709cc138804e972f0ffc1ed4b958c1e2b4a5c9cb91106e087c41a4b91846e089443f44d5908608dc44f410589aa04142654b8d92222e342ec85d708d600125c7c5db0bae2e3629b8004847f1dc43b787290d0e08fc28a4b8b8ac6180a5c4c32b122525ee51e852312f52e1e3b786b9121900ee46f843111a5001601d800493bb00ec4ee49c38076270a4c3c03b130d001e01d800692bb00ec4ae492f807624ba488c03b12211ece01d87b28f5f00ec3d747ab80761eaa3d3c03b0f4d1e7e01d879e921f00ec487402f807600ba018c03b0061013e01d804e970b13e42ac830109e92e0e01d877f000e00a427a4b818076116c22b804e96ff1974061866896f318645694a4f8076127c2508a4e96ef00ec39884a50946001a2a0c03b12ba15025bac3eb0b452dbe47d828d1141133e26784d306a20e8a07ac0f505011e1e22189e2817302e41f045778aee1e1a588c51f14262b6629e856a959b0ddc565c42d12961094074c0e914412ad604380b8956700ec2308465009d2a7610680870ea52a6e22b842a952b2a5448085b511ad2a562d885bb11a9005631680148687043c1a14a91816a0842547c5630c1128860838a2094fb10ec4e242ff85fe0f6a537c22510cd29a60de81728abb15743004a658a0e1632261c4c30595297e01d85850b06076c1ce892f0f4e177a059c0b300c1297614881e70409292653989bf00b528c63b1847709b11d6605980cf011912c620183da834f0a440c4c6cd0ede17da04ac44313c61d943968759124a1d7434f8a8b0ec611dc3b385230b661fec51c84db0ad615b4170812903120e140d386ff120e1b3c05786410662032c04a86b304d212c43314555937e24e21b3c94f0d3e17c42f6841d035e0d9c2aa4a2f82b208221a5c34b066d0d8e1b185c6945b04341534a2b885a109407480d0944b012423c4a2181160342490c03b0c0a24843004a1d90d2219c50cc21d1065285e17383e514f9282e01d80070049281e56688bd0876232a1a3c36d068e0e92502c1530411280601d80070e8127f61918325069e0bda4fbc1b302e524860868920939306e43bf49a3816e0f723bfc03b13451df656685c6830316dc0c044738a3a1df201ec5e1007911be237804b08e5003e007877e807b07c401e47cb8b7a1f2a4cbc5c1151d19ee1f5867a932716f455949398b7a29a209fc5b7027d05462db81508d67170c35949378b6e2812337c5bd0cdd24362de8ab4826b0fec09a469d81161a723a2c03b000e1d12482c10f042120be0ab8860905700ec4cb4827845e2d92411c47d086a12ca40fc59f0015206e36f824984922cca40bc98909b1203e17384430ff5202e14e8208900f023c401c25703f51ffe28e89ca8fef057c52247bf888627123bdc523147a1de626d871f84ae04b40fc46cb8a8e2b6452d46358b1213dc31a44ed88fa2722193c3ff13550ace22582e3077506fe0e0890c80f31244266406f8a52241202ec9a116c1016e2db825f0b9101162a38a728087166c53940418b362c4201dc4ed104e016c415881b00ba203c40f81bf064e011440582e7007601bc312860f104612f4417403b89da209c53784ed104e205c159882300b620ac49b88030082010c500862700f220bc0a3859b144200ea159c4ed104e017440783e71036011440582e7064e207c02d882b0a3a28241c58723122e262438b87550e6e12e42d182b3097a16744038993105d0ace1598a44808b06fc022805d16f10c9e0df804500b620ac02084ed104e010c23d8b77105e2a8c29f8a910bad06fe0df83268cf70b9c02f41bf903628ac1f1805d101e016c41584ed104e100440582e700be166c417860f037d0c9e3fb804500ba0bdc2768827081e2864505407f83fa021c48a407b822a12d203cc6271361017603d804500ba0bcc03f80790ef2010403d83cf008a017417983131276021c532407b808a01741fe82f280bf168c48d84dc80bb010440d83d30d960f3202dc04109da209c03f807b00b6017c2668817064e0f9c02e8751101d0c9e022805f064e203c1e6805b0ea20bca193c05b00f601fc02f84cd102e110c193808f09da209c40d863f0ec61c7c1de89530e9e168c2c7867a8e3f13b44138327011e016c03d807f00be133440b8443103618fc3b185950cf72a6c2e3463f8dee25fc51883bc864f016c03d807f00be133440b84ed104e0f3c40784430fee08c43ff81fb03fa095c096881b0b6e172c3b1881f08ee01f629184da80bf206c40f87bf1456148c26d89170eca28f412b8b6f14bd016e276882700fa20bc2cd805b07c6206c40f8a2b0a46272a02ec80b09da209c1fb87f680b7206c02d8817103e13b4413807d105e166c291805d0cf6203c54084430e3e1d3a02ec4ed104e01f4417859b122e1d543bd405b903e13b4413807d105e) (ReplayFast.packedGroup 6 0x2b6a5ddc0391775306e28185cb13c62a4a60cc8b11452210a1e2c49b07b500661e280189823232401e886c8cb3196443b8a1310e92fd60868109011a01825f9c26504be21a2281c64b113900e6281803906aa13f41794b0984e607ea281cbf308f62fd401c8b0908b23004217828505b2140c59684bd0b8e1d8c3ae8477129e1f0c2f8859b17d9140e01c83550a052f260dd8bc897eb126c5f9cb0900720f141aa82f306260f6a5f6c8e911fa1fec47b4b1183b63012584c9e500712bee212842901ba2f8c18d83ce948722241128840895712ac2e54a278d3a0f824dbcc010e9e1d344b7894f0be2240443e82af126d24ee2cd8bf111fd17f657d887c884f23fc01e8878863321e40f2824e855f23d428f88fa8553079412c824e836f01ac153403997f62fe415785dd0b3a175c5f180e7057200e4510831b01ba10942fe82ad055206dc10642af97f62fe46078319084e2fb41578c1109162fe45f682af144e298449d828505b20ffc23d8b2d180213fc52189b717ea002c2cf84d9111126de4768865136e04e443e4a2797f22fb4157847b036606dc60082d9097a289c1f1831b0792142c01882f309c201340a3816c944f2fe45f682af05b2289c0318b091285289e25e82af036606dc60082850a16289c5f885f10ee21dbc23b896f14862fcc0968a8d806205b2521c3cf156a028401483de944f238c45c88ff144e0fc448dc91b0fcd262e4c58a288c6b0fec60944278c6a122c5fd83190c6a18c45fc8a4301ba109c5f18a8c8c6b0c646078bfb17f23064157806b037606cc31a83c9162118d65fc863492770c4c49d808700c5306618c8bed97da12645e04c17893230565db8a0b07bd2fb65fc829917d9304e1ee83db016a00a25f6cbb7177d0c666078bfb17f20ab415481bb036e304418c848b0c6e25a431a831b07aa0f5c4cd8bec8c6b16745f183ce86332fe460782ad182206cc0dd806b09160c6431a4c1180d62b6c21244e183f607f412b812d0f2a2ffc3b1847712fe13843f388e896230f8c16c83190b12169415c81fb09f62c445f8800a981f126c5e2431986320d3c1d04bc5884a2b6c1a48373178a0bca606c1450349302e00380089813225c10f8882980f23b446488b9120223ec40788e2980b189c2c44a2791da23d451388fa97c702245f14bfb85ea0c6c4f8842b17f60f7c601c08b004930062db85c111e52f860f28be097ff1e542e447c38f8624025fec04b009a0a025fdc31305e92fe6088810908512fde0e3889c965b1e5459688ea97eb1c6c4c4894f0e6e17c42cf88811116221c58e888c936f23b447a88b91202238c432884b11f601f41c5802b07e626da5f9c79509c21724132887297e3166c2cf888e965b23cc28e88f895832b04596890097cb18c42c44be381ca03425e2c31b07b52e764758b9d11f126ee0f289ba973b289c47945af8b5e168a5ccc8a110ee08a44224b9184e607e252eca5d117d2cb62d885b911e52c4643e88ff10ca23b42cd813900bd2b062d885b311e9271e4e385f094bb110c46c44bd91f2240447e88f3097a23aa4f7c59f14b91bd62cd852913951aae0ee84fb02e518fe13d85390bb116764f78adb0855166e5e2859d173222345f288910b36224c37a86ab16222e445f182a11116147c31f88830ea222042c78b9d158218245618a130e6e1514442842f0e52144c1948b2c97231bd42cd88930d5618fc5c8888297df18745c94b9d96222e6444686f50b36224c355863f11061d44440876515162b045c8c887173a258c49088350c3a2e42560cbe307160a84560856a96232e64446859b11261bd4355863f11062a641828b9d17c62c0444883e1111214a434e888b16221d8c4f18ac3085e27bc4424b11973222342cd88930dea1aac54c830517c62c0444883e1111214a455a883508ee136c1188bee8d57128c2528a988c7f1bd431f83051532166c44986ab05422e4a355c63f060622045cc888d0b36224c5f28891172618243558545110e222c221838b16212f962cd889316022f8a31fc3db07c22e64446859b11262f8c5808891111214a41f1858f106a1a745f285c70ec611dc31f84db011e026c5f7c12d03fa219a5f2c42f087610a44424b9d978a166c2ce8893110e12445ce83da945b28b41f042018282080237acbc5172616745e28b99111a166c449856317de05544448b01112214a45d1888117ca2af444286090d5611ec4438435158629fc37a4bef978a1fba5f6c50b09e92bf60638afc97cb16745e2859b11260a7c5c94ba386062e8a5ccc59b0b3a2f14449855717ca21fc30d899f0c062e6414f8a9897d727c41904be98ea2250c25284a3141529562c88a5497cf00944a54be585622f8e5e28b9297c3099449b8bdf895e093a5eec43114191e2e2af878a97b70ff417f4bd9846e27a25eac1d102d92f4e5e384a517a902c615280b1042117fe2808157060613d45e985ff17af02dc5cf4bd5978e128c0034bd384222a440124bd187de0fac41c469b854a1a6a5e7c29b05322eda5e6c87d0462212a5e5cba912852f260d98588977b2ef44254719800e1c625e2c6d30b362f1411c884a978f02d41f04bc58da6166c4328bc39752266a5e0c29b10560a64505820c977f2ea41f04bbd84722192369c6d3054a02dc105468d8d1a1972279c4a5016e13cc1f04bbb8aae2af25dcc5570c36))) (q (q (ReplayFast.packedGroup 6 0x269211fc51f047d1b2e28e86ca95ef127460b49678b36259a31fc6250c7e24bc5c743678b760d9a06fcaf701bd08fe2e0823e96df17845b74a578b36295a365c5b90d952ae62db8ab8980f2b046034c1b8b6e2a4a5d9c5b71835294e2de8a528eef16f43bb40e18b3603824e5ca0b1765017e2cd805e8b3b166c4e543cb879616724bdc5b312f5259e2dd896696eb166c5ba4acb89362b2a52fc63114bd1ffe2cd87fe80df166c037467b8b3619ea566c49715992f760eb8c6e962314e458844bd87f612f24ddc5b713751e6e1d48bdc8a830d642a042bd857a1e6a4e1c15913852a062cd8a808b47166c2d14a1985622862654c48b195132e644a886b045220e23bbc28b14e61ddc154453f869a14fa65bc89b113e32cc44a4cb5908a08b442f4cb38a3a2dca658c677019932be1608174995b185c2d44a19994e2862655c1b70c1132a620183dd096218544904ca78426085c41b4c83843a220a5fec8a7194e21f2072c0a703f607f45fe8c82814f022407280a698cb319412749198b2e24640fd4ca78452212a652c45d0f3e00140d085d895cf2b9c43e4ca3913a328643982291081327e1c5809b023a265264ec215193708b441a4c998466212264bc849114a08a443d42f785ee23b2227c44f08120f3264ac2770ea5324e17388b895b32b642e346e7800e1b9a648c1e71101323e096808f03f926a617381fb03f2023c09689a88ef726244b7877a991b0b9c518ca310f0d1e0e3c186dc9917085443c40e9884a03a421647358e4e1cd25efc29f05422d42143c1e70b6e097c02d828717bd0dde1bb83369913236c08e8842990f116463f41b780d206da642c5c10351320e0cf80e7009d2b3630e8ae086f70dec5664a25944a10a210fc21f0e892bee57d8c7e97c316dc5f0414f82fe053a132c26516c92c8e2db8b22990310a41e9810917c531fe2148be307a531c62e08c70983f0bd44794a4d983e293263ec2a30c0531ee6008c1b14ba0bd4291805b112e1e1c44d4c7982461342631cbf316e1312e45b8c4b18c531de24d860098eb192c44d4c7387ea0fbc45e416d833e066c0b640eb81d603b40fd4b3f82222cfa638c1e50d0131be0a0816c98db01dc03984ba98d707743188273058d31a62238533138927b62a289ec8a6b14d41338ac698cf019419b4c6581fa1222631c64b11291cf63a384430e79318600285da98bf001c3614c5d87360d6a62dc0050bb92b3e376838e85d30ba429984d8924b04e403e44cd8e5225bc4f18acf124908fe3b7823f09992f465e8883b07ee22a262ccbc10415315e11c884298ab02841e94c5394e6225a628c8ef11b62c1c2b54c4f871a2232626c72d0ee52ae612f8ab8964709940f2824c845f08bc591428d851a23fa625c8b71152110c456455d893e15724e0c9c10bdd2b3e2178329084913364b78ace8587132c16184cc96a3001c3984a25809a28923ebc7d716a1312645e838b1151311e26482ca94af002452b870a988b0d541794c43871622da5f6c8af17da236233ac85f0cea21da4eec62313b93106481807c96b32d6443d4c23965a308c47c4c3f910e110c4414c2391e622dc46388eb1846238217ac2f511b530f628e8c238a8e2dca5b7c5f1183a28fc5b7428d911e0a3445149bd913a26f44444c2186e20df42c44c1d913e26f44454c0f9846218a5fdc8f90a8e24025b7cb6f11192f165e288c297ef2274291889e85eb110c460401980320bd427e80dd05e60d541ff8c35079d2fb658e88e485eb006427e82f48b3b30d42ce8adb17cb01a45f14bc591f2110c46e45558aaa192a549c5cb0b8e2a4c28f864b11412a6e245842494f7227c4f8c85d0466210a4dbc28b1129083e3bf8a0b041d26be28f856c923700f443b47c7807a21d2157c901114e0abc02d468d820e0f82013c025004e083a31cc573032215aa2d7c83b10aa08cc44b457d95ee2052285c68d027903862d780e114f50f165fb885a8637079c4474277810e009200cc01918422f14245801918421f1c1e2857d0bba27c42eb831b0c72142c13a82770582051c01884e502d915f600c8c2117f50f1600c8c21181d0c4e10c823110690bde1c68888807314a449b40198f8e00e417b801906aa1404179401980320b641898c1d0b3a27c423d83e306360f24179804b14422f941e2891a89c305040fc44bd89160f6a1e2c4bd127626bc1e285a30e9e2a6c4db43c59802138200ccbed06aa00642be83c497db0c4c24d8c1c8627140417a42f78f8e0b64285831b06260bdc4f8842f18022fb41ef87df187702d43f749f1983a167461483ce93cb0ddc56d42f78a160c4c18d89e505ee27c4025842b14420f7a558c7d7156216f43bb825094db04845364c398eee093261bc3df010e1f7a61ac425185210aa617c291110530a60858be297cb139410847c79852122c3e34bbb8ab607545f249af91d223c447e888f0a4619bc4d784d89537262461747c798522eec01c84f901ba0bcc17a804b15361f1c510810b09f630d449d875b001530d6108898782b2261a619c8df108e0fa44624c3190c2223c1108846985f0a4461747c391da23d448087c31206278a617cc2f1111246e47f891b0f8530be3f584d8985b0fec4c64c2b85162272614c4f9184f037417983550849309614588a4984704e443d4c2188b2279260fc00701a130762128afb00d2) (ReplayFast.packedGroup 6 0x2b7c47b8b7d0ece1c5c3b2872d0ec61bdc23b851f06f62af414e832907b60f8c4a5828506ba110c2db88250fd21ea447481a90172145c2a580810116211c0bf817b085211e406a8279022a12ec25a838901fa01f45188be114de142a279c305162902c624d80b106f61804308863a81630c4c074849b16a2042455e869d09e602c4398469d8626126c0748b5102121814308869b9146223c10e8846899b13cc34d4313893613341bd8abd06260a7424fc069060a138c19a8aca8627133424d837b0c0232ac30d896107b60f8c4a58abd0572127c034869d156a10a421781fb0b461d3c4b783130cb221ea4b0c305099918ee034830509c60cd44ec449f899a03a4182849f17a62f9a24fc49b099a127c3088caa89cf31cc41d83e7107d133624d8b8101d22d340848b7302c618ec2668bb918022af42a28bd706062b2c4b08329020e10a421784e713ed2f5e5968bd711f2237447788e7191a22ca5ebcb2d0b461d3c3aa898912de2a2c39a8c510ad62df46214109821a04242ae894a96e7126c0748b4d157a2dcc548cbd709e6252c548802896e7126c302861117252d36003870295d7225c436822910752b8e2cd8ae28e8f22dc65988ea899b058c46388c1093603a43a382a10c1222fc2a285a3099a1d3a56fc5570c36180231dc6090c0a155c31d41c5838a14842b64a8f95d6255c51c49f78e9e168a4ddcadf113d242e08e88388e1732fc5b94709916a0b9c47446e7917a242c46c45a58e8e1b6c38486e70e1632cc00440e9969a126c0b18ae500ce158c547860113fe0a8c14f828500d603a41a583dd01822f8c2d2803113ee1d4c5ac8c7b0eba1adc4dd8a1c981b23e4143888c97d7158c6794b8391c2221c46d889b11b2148c1434b8187c603a41ee4b4d80d62c5624d816301d2252c57dcb1507b92b7e44a8a1b11390d1e1a38bea951b096c32d4a57800e159c52b4a6f85c2003c03e4a4d8a0233ea499c8b31412239a491cc49118506962ed81a50bad1cd666388bc8abb1574216468d8aae24ca326c8630a52217a2d9c31314de20ca2aec3730695139e596896f0e52171c68241639a02058a068c04b00c2034222dc5b30a26248c5ff4345822a1bfa1a0c345068212ca1e3caa50bb909fe0ec814102e90696557827e83071cd42b541638936060c2ab875b0936060c2ab8abd034a115c5c08c770c360f1c67f84e3139620ac1d0845b03661c0c2c381a103461934546816289c7126c1828cab178e319a22dc45709c60cdc56541838936060c2b08563034a116c22b8a4d0e0612f6067834a834b126c21280dd18fe2d343814183878e060c24d8abd0eb612f418283db184e0f8c6408c87085e06945c044bd89361d6c1e38cff1396341c22c8d0c878f126c6168cfd0979060e24d8cff0aba10bc22c8b2d1802060c2a284e707b60f8c675418388b2300467f849b1a0e14ec5c0842f157a31dc31d82a105720aec4e5830507b60f8c1e381fb0305157624d8425085203742ae84e70d1a2bea2aec49b0ab9058e56f81628eb701a467c41a58c12180467f853b1a0e18ec15082b905762e0c0d280650eb630320d2c53b180213840c1c183034a04b468488f711d21c7447e4d099a121964687c7631a1725fc2d14ceb9a16168c45a88df11ee33ac47e4d0b8e9e1d544b78a8b1a153436212806b00ce2b6c63f4d0b8b8e23e44708a47116d342647c88f30ffe23aa683c563151e180414f863a9a0b23e447981a911d51576640860882c71574430816310f1098628e82610b45340e47888e90a4623f2680c49b0ea133fe24d892d172e33f618280e981d20cdc1a5804b144133ee0aa84f499f31824084834a995715846554cf78c26064a606c1831819319e6338a2a99eb13941064cf38546182265ec22710612726003802283c7078c4e48cbc93ef06dc153882b13ed33be00c85ac893f127c4ce4ae189ee33ba250c61709422b82678c6210b4d245648a875299df155c5c147b58a7a1ed264cc8a51932218a676c83f107230f44214ceb87162b62674c8c911f623d4673c8ed143622e266dccdb1185339618284b0968701f45a14ce39166151c4584ce1968223b22b2c1bb0ac931362a385b90a3a144c62689f8971f236c4778b8f11c9337e0aa81d102dd3376311897696872d0c4584cdb8a8e23025adcb5b11c5336665b889696e7220c443888116e622225c7ca171161286650c8b8e937f16c42f889bf158d27062d889c083e7026c0f94cd78f421f8440e89128e0b1e743ee881912251c0e014802507c11b0e3618703045a1c12541c62d150533562028508841f0ab41074cd383a6054c0b94cd18a4621d2667c0b7141533360e981729997332c45483e91071332e1f283f310750c8e1928323069e0e92664c89b107e08a44384c83912e320c41d4cc5998a227a663c8d911ba22b450d88da83c71dfc0f1434b885a0d2c2144cc591b6322458384b8998708cc42e4cc18a3a296a65bc8a1196e227265fc889111614744464cbd836a05ca60bc61315052bc644b88bf1186232446086cb10a90296052826a888b111408cc119096907060e0856c949f16f40f38af08abb186c65e855d149e2f7c60b4cbd8c3618142ae8bde96bb04745ae42f18b160bc42c24cbb9342171a637c29f18dd1d1e003874698df184c60bc55f0c051c260038708971f08a441a49a58736)) (q (ReplayFast.packedGroup 6 0x1d8c23b86f709be323c58540f589ee25045378cf7146a0fe449a8a850a060dac202803114d211ec2b384830902199c45288eb109222dc4ec88f3184a04740c8838701ea194c64c40f5984a212445287ed105216f41f18a5516160eec53980f50b2e1dbc48386b902fa0932329c6f30dfa253c329838d056a279c448438781ca22dc3f688290b7a0f8c12b8387120e05f40fd808f07861bcc3938519065210b21c3c8a504b60974424811d0f5a20a41f1865b070e12ec4ca871316ba03d20c8c8a51092047461288b70fda1eb4414848109060f8c2f28553166a241c35080f5132a0f0c1c386f90dfa245c3298c9902b6064415a81cb84ba2a320c8c1cb0322063426f40f58cf22294424811d184a1fb43d688290b7a10441f1808f0126026406687bb1676079c07281fb03fa22440cf80f515a632623ddc6cf0b2e0eac057817f04aa1afc38b84bb070e196c198825b132d199e51a84f7128229bc67b83f9126a2a14281836b080a00c45348bb30ec611dc333889d112a227c17387ba8ccf28d42de84f7128224d45378a8519ee0fe4281836b0902120c202803114d210441f1864b0516097c3b1875d0ece1bdc4a786b70e2e31b43b487b9108220e41738a5507760f0c5398597075a093c333824c8ed328d41fc84f714de192c3b486530ece1c5c3ae894f0ec61bdc23b825f0516250467b8935150a140c1b58405006229a41f1811d0466087425d82b5070206f454b8abd111222040ba82e714aa04b4539854516d2137a54bc9eb10a6216c585808f0ea529a644b88c9118e320c41d864b0516097c08e87690466194c42a82b513cf055c534436b9136238c47085b718ea1d8c3ae825f0dee253c35b8a9708221bdc14588bd11b220543ec83e3080a279c5158a550b2e29cc1b5824d035a319254bc8bd119610141d48a2a8aab240423e88d48a0728d41fc84f7150a0f8c53789351282140c45e8897118e2a5c41d4503946a13dc54283e319ee29bc49a89411652140c44d88d911c6279c63a87630aaa2d7637b8a548a0713dc4a0893514de2a1467b8a3516520f8c28188a710962a5e08e84b5152e1c42281c4f7128224d45378a8519ee28d459485030dee1d8c5d9450389ee250449a8a6f150a33dc51a83f9165216c41f184050a060f0c5c1808f0ede25bc40185ca8a07140c173889510722d746254503913a21045ae850297070eec2c885f1050a1f4c5c0ca0f16e71e4c48a4b2987c62384452890111d6101442488b7023a12d4389870f0dee253c52a893894df13dc2d683ff126a29bc51a869d09ee16b459483d7093a261e4c3820c965313dc49a842f146a1a744a08b28962b1d4c043891495a7266c1eb842894df24d427b8941157a305c2d68a3507fe2b4c58a8b7318f61d744a7866f14de238a5b9c69d085e11ec594c0e508512c5649a8a3509ee16b41ff8ad312822124578c21d11492b4e61f889095971b7c5144a79823a0ea432588c90ec61d9c37b8717077612ec19a838114f1266642488a51122231c48088d5023a0fa423e899909d92af627b894115231e6441b887f04422142537c443190528ae45e86e70d1e0eea50ec87f04be22423f5c7eb11211f3e3e789009433233446a8523119d0efe5b083bf13b322dc17388ea9393229421d88968b9b097c2e649618d6227ba1e4c3c917e9256e0a9880a9297221c23e8884921f2dbc60e859f111a21fc2a389d48eb710bc599474789c2013a398c8ed143623d2385c3ed10951a9e10988a6823310dc08c403b8076231234eca0711aa238421888c68d1f332c45683ed107d18ee64783be85ef23246178af083af338417b417182e605c40eb814686430e6c190855906ae161a2fdc35908e115765ee804e872305540e8817286430c041c883208a2f09cc100c201009d13ce1d488d689c709d431185d8898f22e446483e307d60f9447f895b11c512860d0804e893f24dc433449b844a20fa246cd0b0ee10dee4498225109504f6016813d0d1e1bc219ac8c9192623b2143c7091189033e02d8ab90ec6217442d885308ee286a058c0b11952033a084ca0b0efe0832083c51f147229bc26c40cf81621234067810706f61802083c0cf050e02c42468ad302122d32067c287066a02c430e848d093e2d3408380cf0052252a23cc52f16510a1e058848d050e0d1e2b186008627072435386f0850f02c424686190c3a183c18988f111fa23dc451851f066a03041438beb111d0cd6058848d0852157426383da862702c42468beb17de02c20b1c55f18f902e605c887f01a3329c43440b994322872058c49b01a204243ad8a910172058c058849b01a21d6c2ab8b2d0a8a2b942508335085e10a418880c106520c4c0c1433582c602c424d80d10eb6155c05c8b2d15ca15142508069180209e418980c106950c4e65b8b83165a3034596870b050e1d1c4794279918e03a6461892315b1034605880e9093609e406886170bf6127c4e540d181d2126c4ce8007069628ac00380d1066d09e6058816301d2126c30286090c2615142b0890f04f102e6058849b0c16181408480b88307230446188bf124617040c181a8817302e40b180b1093627fc2a2860b133a2a8c0748279800e27242d284fd068e28aa05cc0b1093627fc30586050212243a058c1630626231405888df11fa23c424d8b1509e62b2c19a806909c6) (ReplayFast.packedGroup 6 0x13cc4644a4190d6286c436454386b206842a1497d841625f408080ea92570a744958497177124ae248892a892b058c24a4a3b90ba148c42d4a3796a621324e9c59b007912564e98acd092916962d2883a936f22cc45889b716bd282e2318a409403151c52946518ca201b21a2c4b5068a12ca4fec27513db18a42ef45fb8bb617ec2ec47bb84fa1eea24ac495000d0c8e19183da9217242c44a49e991422dec49c4497892a125a30ac6150555279e036811d082612e24e5caf90ed629ca24bc497000d26fe56587129333199c5d149978a0a25aa4c5c233114d1e0e08181010421195e32b85c6861310c446b83b310fa212c1f4842f0ace13fc2d68cd5178622e4018838b03c610a451380a705f207f409688b9076623b419a87830611078e24c849d07aa078c67d8006855b01a403582ac8e631cc429688b88e63229c425806d0e2611dc39849658862235a413c3271191204e2ca83a91196234446a88ab101e23323f9c8d104b623323efc8b314ce239a3ddcaaf0bb11eb64cf86051716129625280068e771cec259479d91c6229c47d806d871601b23b4c717164d1c0e46488bd1176248c411405d80ba29f2075c0eb024d139e3188c78856f0adc5da446589262db21ccc0a308ca0f3a087cb451095009618e876907c60f7c1ed848b021e009218ec4e71865043e3a3810f0a020f8c3b483df016a30c43a3810f0a020f8c3b48c3b07bd043e1f187690e8e0f6c1ef810f010e1e7405a847b13fa00bc409816903f62e8c12b837d173e24ec25387ad063a09cc00287d7165a1fcc3ef431d96ae095c1cc831d05b21eec4e887030ee21dbc23b896f17fe2e72409c76907c601fc1ef47f387de30223efc84b137e21223ddcb930f5b24ec46288ff11a6223c1d48a4e8f3b13e433389fd09ea00bc0b481fc8eff06840a1476986061d1e5e88847118a0fb445a47458b8e24023a1c47d11791d06456847d1171027e51b879c8077027c01d827506ae26c45d781fa813f00ec13a89d103f2027c0d0804f06b226c239ecbd10b451c664428431110d174e4468225108900ee13a85d30c52189c3088cdd06ae146c4e881f9011e04b40d0853f04ee30d44cd86ff08f61c0c3b884770dee1c6446f88470076234c46283e916311c6626d8a428e0724ec3e5837b11fd1bfe57d83e08dfb044451d46db8a8e23da36bc8cd119e1ffc468435780ca0d5c1ac86cf98aa018a361c4ff195e16a2350cbc1141d018e030806280cb1fcc139874680c7019403180068ccf156c2ac80068ca71874554464f89461294181862b949a001a06fc1af01bd0d8e1d483628c3f0fc42d141af8bda06bc2f845f589ee13fc01e45f3871610d456c45d1880633c2152c2a5000d17361ab83cc8b4b0b9c41c458f936a0ef21bcc5f50b1e17ca191c37906450bc62188b27043f26d453342199116286c444420f95ea083a084c529158501b608e83f3097500a623e8938804f22bc28e88b080472b1445f4007800e00a438c4007800e008c1428291004e1d0a011c20f16a217440118a010b461d344a785b10b99008e0118c5f041e2d4400381090e8a01b44134109841e2f645a840298046317c1078b5114161dfc00382350e8a088c4b287428047001c01181090e85008e1078b51043e00261078b5100121c642e885a30e9a253c0148a99071a008c3374029841e2d440048719000e009c14285bd0b99008e2a2847b13950026505877f12ca2a64058881300461b6c003802905e200242d2874100da08622d2c20f16a2174421a8a568433083c5a8821916c90bc60ee868d0c3613ec2ab82f080471694605800700461dfc35545a5841e2d442cd85d1000e16944e78b210e9a253c5a6847b091617b42dd88128b4b083c5a88a0b0efe1c644b28a99044a27a2132c1dd0a0e2aea107c0070c9e083c27f89150d85083e60a8403080a001c327820f00521dfc27a85450b49083e003864f09ee001c1078a9900521dfc2d4861f0c56184c50087190e7a13d407a826513d9083e10781938c5a064a327c3ff0fbd083e570820e8ba30f8c60a45cd8b36001c2f8847b0e0514b627e8a768a43238434e89988a072324221890085c7276404b88d485b708cc429411588620ea45988ccb12ee04543ce8819115e23b4420885b071616ec23e802b164e1c4c38887150dee1b7c3608a8b14520c3c20e82e305b60d9417e86d70d9e0ccc58e85210cb6137e04c83bc822b10c41d48b311996045417384df0776212c4a9847d1691045659884310752332c41c88b90f221f3442985bb08fa14b425a84b30232045408e8895044222045b982850b9a1dc43b786f712de0ef404785028b9b17cc2a785690dfe1d4c09b808f0c9d14b621883a90e261c4437b896f077a023c11988950a0727440fd88b704ae2d8a26fc3e908620ea4173838b07761be44a986e10e2228a4432847d14e10fe617383e90716262c50d425b9176232c46a8a95101d06fe14589a7052a04ec0df8665142a096c29685d105690e1e45d82e711aa1a741b5c5b70ff503be26584d301de04920c8c811016220b207aca6f126a13dc4a08a8519ee28d41f183f90a060dac07a8555080a00c4534819108fa20f43b488988323229c46b8a79109503d627b8941126a29bc5428cf7146a0fe4281836b080a00c453480f515821f3c45388ed1202212c45c83350b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc46e82bb12a61d3c54042bb8b2e0f9c1de40f384ea26c42ec80f3194a06841ac87b30a8211c20b3c16704e208245078b9a82cf082416381b103f2059c5d242b98b2a171c15ac3b709b107de13a803b0bb1060e0d98ba482e7246c05ac18303ee02d44618173116621141f688fb0b3e22342cd88f70b222f0c15a823b11ce16a415c89a8856b211447d859f111a2f0c0e8c1d110bd07de47d859f111a07d63c9806283a308cc45041838b3623dc47d88770b3e22340548cb4816b23ec0c180630b3623dc1ff859f111a02d41ef84eb0419060e2cd896b11ed05ce2cd852d11ed05c621882e70e65051e193802281e329ac03140ab93d60aec50740a78cce13d2024c4ff014d008e0248a83004602e4054c4ff19aa00c4053c1f713d606640a340498092008c043808b165a02c431b8b9917fa325c5988c7b0ec61d9423b8a8b0e6a32e41c5856b0bfa043c1148b3c8093018c27f80a7015601240ba8cdf0062001c24e8ae48093008c27f8147009202a466a803107221d6400340ab814e018c01184ff011612641828ae519ca2f1c513803102ea28940a340a780c6008c27f80b1011607444bb862f0576283c66a80a7180e00c46118183000e2edc0b8849907c2289c0a480ab085210bc32c89610ec5029e24e80690979008e0118062810f100c4d540239356100c04580f50162008c66a8c068047029c0fd80871336008c07a8cd50305008e05381fb010e266c04789ab01ea33541f1808b165a170461180230ec61dc42e3838d178a151c17a40238116308c59680b10b8211dc39a80f10ede25bc2e387bf00462f12078c4770e6a1bdc148859f03ae1f2c1c6847b19b60f8422183c305f20b9c2ed88b2814f022c05880f509fe16a431b80a7165a170412b81f505820ae45078cd5180e00c461181730b9205243b1875d0d621adc0c1890d13de030432a40a7814e022c0fc81fd01e20a043618cd50061029e4d584ff0b5203d4058808b009a05040fc8273033618dc0ba840d0061022e045879f056a09ec27080a6847724542728a9c83c71cc447140a7946a0f2c053852d0116114c058823b05ed029e0f183cb056a08ec0588753122a1e4c05382ad0695078e29683cb01160ad411d8453085e28d405885c108f6127424c800703c6056454e891483c70dcc48787710eea11dc38b87351996331425a81e31142047442242b58476022c229842f07960ad41888a3501622e644d588c9114e238c4258cd5117221f419a83e3193d0c4618882b50476022c2298a350796328c5cc8cd506862bac2a38cb9196633221a1c843045221d2188ca35079608ec0458453167a14b466c42b58476022c22980b1146a0f2c651852d06e60d0c33a423b81161174229879f13ba188c3d3819d059e0b1c081878e8307060c44541e38476078c011423b8fae1c6c4c4894f0e6e075c28e81e70306167c5af41e7914e238c4328b031171078e3eb8ce713761cd40c183c70a8e167c50d853e8047008c53041a583ce060e4448883111a221c61e888081170fe466a8a3507960c441fc89ab09fe022c48f80b100c60694310834d0fae07c40188acb03c6109421483e10652030404482f909e207ec0b98257037a060c47d88dd108a223408e890d04760ad20c1c7d7146a060c46488e304330c2439841838432008c66d8182843308640eb8ced0bb61b1c15a821d023a221a2edc4770dbe1cd45c78a1716be167c44042198ee21dbc23b86b9121a08621fcc3cb00c6247c0d2862106220d3405883cb146a14b417bc2f70f32228217bc3730fae0f1c2ed83f905ed176e2cf887f109e08cc41a43f987f2227446c8ce10a7f272c42d43f999da0fe442e8c3d10b10fe61fc8233113d0fe62a386cb196d0f1e44a88af11622204429859f0d95022e03183110116021c21483d713561d4a10cc21911010dce46488f507f223ea1a6c34d162a022c27f8ad30b590d36058820b041a2fe44d64311834a188448f8063069a10ac18884250116261c1b9434386862bec676437388f628d41e580b117fa14b45cc8ca30b82243c3b887730eea11dc54587170e6a332c65c8b1f19890d3648f8063069a0cdc1ba83730852022c1f0434d869a0f1a0d2ca35123e06944bb85d70bb6068c29f8c350ea50fe6471884b117223b41fc886494c3230c46489231106336c529491f946a02c44ee862312ee2abc2ed89b10f4e247c2158a2114c22a6c573800b14d3167c5344a6199ea16a21e5c45916a60f2c5304b5388b22cca2e0c5c101622d5a5a8c89f0b72229a2fac59f0be91d863b084da969b20e41168852969320f41168856968b08cc42c4a0d999628341dd8b298b4a2102267c0690242124c2674b2195f620dc65e883295f72bec116822910a12bee434823310992be647c88a51092238403688b695c32b8446d45f38b6a17ca520c877148221ca570cae1118125964b288c895c3210c467879b10e92b2e51a887f1596229c3b78b3d07192b2e4c48405146a22844d3c9bb112d1b663b786dd0716269c36c4ac5865a2e2255ec4670f4d2a661d982e70b4a22ac3cd886a952f075460247438e8622ea546c8ab075222a2542c8570752215253ccc2f119129a64338c9b109d0d0e4368897044e2152046c08d00c501861a180608f171e2c24b801694af180c08886008e1b21c438688588b8317042e188ce89e7) (q (ReplayFast.packedGroup 6 0x27c0c580bb0b4a01ec0a78cdb04f1053e17388b10a8e025207dc85f108a08cc3c988a0817731b40ca80bb0f9a1e4445c88a9107201ec2a383bb078616441d680990a2a090409d817b029d02ee636838b096612ec07d82d30f7a219441888550a8e12041dd83c30ae216441d580bb025e24fc18542d387162c74514884a832b21745838c1882f3171459685c6817b02f420288ab080617141ff87f2817b08ec04483ff080610141f182eb06822ca41f183ff080a100c044823b05d6171454a817911f6230c23e80df0dee2d84363808f03f6095c5b187670e2e02f206fc7130ec61dc42e585c7032a037a0bcc3e307fe1014201808904760bac1a085c5152a0cd41c5847d10461c4c388870f0dee1b7c4b786c1129e172c2e38a130212065429781790b220ebc54283a90bda0bb42a686d10daa065a0bcc2570022107c20e80db05a60ccc406817886670e2c3cd8b61011e07ec3fe884d007e00ac375830f06ca0cca175c5c508de2a54459874111722a344548839069a0bac38987110dee25bc3cd8b610b96201c43542eb896a047444a84b3070220243c887cd05b211e437b879b16c221ac04781fb03fa095c139812d16c61d7434f841d06520d6c28d82eb0a8e2a82175c47908ee136c17544798e0e1d8c509810905d50d362e28a9506821f3445987410f22202445c8a8d11520eec37989530dee253c34f87110ec62aac20e84b30b96171c23c835f0ad2065457f837886830d0441d892310aa26fc38143418b8a2a541d483bb0de61be44a986f7129e1b843888763069a172c2e3819501be219436288fa81bf01ec23e8b270fca1e9405a80de85d711f420e8823164e0d04169835f05d61b94199423b8806237411d851f11b508ee20185b707fe02242e3876308ee101439a40898b8a0ffc20184050696281c3b6870d178a0bd428f85470476022442c8ab911361e4e3c98069016e31623c9c79317821e5651780068f2712643c7c305177d08ee3b68c3f0476110c41f822110b11e1641f8859045a21c2386c3ff080629bc3b6878507fe100c27b8a6f0eda02244a0870c8f0b17141a5881f187d1db60a38a06847717141a58c3f0b3e002c07a88c305ea147c53040898b8a100c1ff8a07085e2f0c3b6823b01ea2f0c2d4863716e62f043a9849901111db6221875b90aa20ec116886c8113022421447598b72151c0d4418384ea060c0fc4485851e199459a84848e6715ac2ba818d0356190a37eca29061e0b6417c8c3707a11b1e46888450f3621da155c2ab0c5e2c82361c4030b56100c36184b107be130413b89b88d87100c50f44cb809e2acc265834f07991a3e294805a892f180463e84968d0b1584003449f92de262402d89a686873274419822110cd0b26116885c83c3048416482cd04e20782042c5e110e621dc294868f18c60d0c0428685093e167c1da800a868721cc29485e107c60d0c43c859b0b46002c3a783fb080226244368a0910d50d0e1ff8403068621c2347c8730bc21d8c37b897f0d1e0f8c2d1887907fe1014201886d10d6002c438844314a91a3e4268b2510661a3c1da8b208d1f1d9c38b876515161d8c23b887310ee213429485e10ffa1f043c2800b10e21d2443584db148e04dc2a7854d0bca0612342c8730a52318c3b6842f05be21c421a834310de260c1ff849915ee2f0451746758bc205ca32ac47b172d176e4c4896f09b2171c16c875a8a83124c4d1444f8032113a281c3ff124d129625184a4842318c40ee839f14c9083e6378ae9041d005600a85410b8a084468189350f2900562e287950422340c00a850289d7125c30042118b8a08443f5822509d516561ca800684231714108815709e1084610883050b2a001c05b820c8b2b0564283cba90419084610887950b8a13c4282c4fb02ae13d218ac0b707c108462e287950cce02dc4cd84f08367055c0d980b706061bf410841b382ae2662086c157170a13e4507899b021a001c33381b319a6293418a8586802b171427880150b2a2fda00ac5c50bb61f3c3ca85050a36077431680150b1a2c6c1f183810a0e008c2218a1908fa2a1a2edc7950c26141428d859517ee155c5a74595845213aa023c6310cce011c333800703aa16122a0c8d90a46236a29fc2ef07a1141e4608523117d140e07a850289e313c451d84eb04662fdc27884eb147608e468181931659140e668887289e32cb44318849045a08e443d80f51a0513ae421852310811396318827305920b1c09181db009d12f624b8606895f123c1fd830507b50a3e243828f0be10a0e310828288e31884342444592422e5a004c1dd073e141c132858d0a721ebc3d984e702460df459f82cb03760022206c08f011903e624180f9096901ee241807a87f324dc2578b2287470484268436f87460dbc24783da879723841c588f8822b0ecc08a43c78b3e293a050c3e90889018e05080628113022403140818102018a1a6c84b107220fc1a68b2a876f332c34788bc8723291c52d8894869b20fc23e883c83070b3c0c182c88697140c4714343926e1efc436431192fe168418e85a2858300f441942bb83ca21dc13a82bb161a237447b81e510ee09d442283f5057607e409685dd0a36167447342bb83ca21dc13a88f705820aec4ae84e105ef211411c885e8583274413a81f90c5203ca15dc8c303ca21dc4e8842f011e) (ReplayFast.packedGroup 6 0x2f0c10b888a82f3151c2f0810f01560b242fe40c5802625aa055c547018a23cc00985ad07c60654583817910ba02ac4118147119d02ae2a3881d0a9e1f842a680c511e617042f0810f04da2cf40098195006216a40bc885d0156222c387894f052e1994388896f0f4206020cac01314ed05e60ad8013032a1b744b7896b02f1070e0e18531148905e62548547018a23cc2e08c1f02f106562a38ce3002617842d683e3032a1d4c670806305ce336a136c5471986178406284a90562071e31b8976818b004c4b580c4826f17840e3810e818b022c0f38cdb018a2cf42a385e10b82043c09b862116b6322423e843107d212d4387894f183a2f0c66141378bc2043c66d80130b4e022c0f385e108062cc45ad8ce308fa0bc45a040c5928e004e062826d026e004c147827916790a3e06284ff051e151c42f823310890a3e27f89f084db004c04580c503ce13fc1d48cdb04da29ec13cc3ff128909b60628547018a004c04581e70bc213f41d48cdb0d862d6c23e884519c60fcc1ff84ff10be20843f283af076216446708945167a27a4014842f086e10cc3b88b33001e11dc55f41e791a2151c4674137818a336c09b826d108504de0628cdb0026178409b85fd19c213f467184ff0a8e211442f83ed03cd065e4c489530c76137209bc0c519b6065c09b426d818a178467084fd116213fc42e801307da08b42fe81e7935209d40e3c2331679065e06285e119c213f4009808b016a17942a388cf1162043c17884b711b5060e13a81f8826f13fc0f88cb5018a151c27f87c6820f10c43ef40c58026151406289ff094a2b44083811789fe2a42083c545018a004c30589ff18fa1292062c013096e23d447d8ce10a3a13f445c84ff10ca004c04588d716b60e2c0b888c910960fcc4ed8945114e079c0e386510e7210bc40d409192fa060c14d80ea8033100c42583b51315004e00980b105d6004c0588ce101222fec59684ff09fa151c459885f0032249426c887705ce0b4c46140198122151c00980b117f614ec00c8b2d0e46245c3718765018a27142178b331789031600980910a8e13fc42f84fd1166211401580b119c214ec227848b0962336c17c85d48123004c0588ce1165a14ec27e84ff11de23cc47a809111b6113c66d884311620b9c42e802b07da100c24584b105f20c3436e83b5093d024600988f309fe13f4458853b00322cb42548091085e2ccc17a409191de02c447a854f10ba20743f085c10b8e1d9c4b78717021e0fcc593807b0bd6179436c4013965a13f4048801311e6210c47288ef119e22c406288f5020e0b7c46d4107886a271423e87690ecd031646785c10c2a1edc3ed88db0b8e1d8c37b8a6707fe2302009c091165a13f400988d511d622dc5fd861511c205c417688c6802702441588b2d09fe13f42e080130c2a03143c087f910be215c429885b10b204241c584350eca1d9c38e87fb15161c5c17288310e660fcc57740c58122004c30a84fd018a1f3445988ab101222b445781090ec611dc37b87b707c620e408383ff1151041e5b080930132041a062c0910026185459684fd018a20fc41e884102e20bb441d40c58a8a185c30a80c50a92152c08b88cd12d20e1a08bc11707c61eda08bc61701be045c08ccaa90949045e30a86170c0e0a74110888681bf00ac1c5843514261d8c3b386df0e2e0c3c514818b164e31b4168834105f9031647388d10c2a23740b882ed1185004e0488b2d09fe13f42e08ce10026151c2a98551108a22cc42f88d1018a037c48b876506b5037e26c82e7076a102446140c590421e943f28ce1165a2d6c21a8ac308fa0fcc06f82790ece11dc09b8717070601ec08c8912802733840488b2d09fa13fc2e088fb10ca22e400987e316b6278c38e876515161fda009c8d71172338400987230df61b0c46484f3066a10ec38583ba802723ec50d80131191024627e81970c2a0c2c5fd8091167a229a048c1970c2a338427e84ff06162cb42e0834d0fca1e9441088451166217c46888fb016a154c2a883650ec61d743b38477129e01f426c8383051e1214098813705ba19a450a864504da10fc08b80c50122198a1b2c61511f60d6e53e86c311850d360cb861509fa0c2c2a382ea861718546708b2d11de23cc44f868f0ec611dc26c88b105ce1b0c4604197965a13fc27e819711de23cc47288b110ba233c44f830b11b5065e27f819703a30744422419789fa13fc2a4854b032e226c41f84ff1689065e0cb886310ae214c42d8851086a04243b3871700da20c20cbcb2d1932065c21a8333913208cc41e41978666227444c8895100a1f24084838b0ec61d9c36f8717106e2c9c0cb834188fe24f2199c233108220f441c830b82120e2c3da42ed87fe1eda175c2ed11f6338427e84ff10ca24042e08c0705d61f8c38e8139029e17f2176cce109fa22e447a88fb05be1b0c4648a1b122e1d9415742eb85d6022c29d801916650bae21780b109fa022c6708b2d0a76051c17583350f850bae21780b111f613f447a8865011624042e0844f08ae278c38e8765025a04e454585fd1722079a169c147029d09e659688ef11f623e403e823b920627120a7c0630ea503ee44388e316b60e3205dc089017a0ffc2db81790ece1c5c3ae894f0eca1cb454587630dbe1bdc23b8403047610141f180fb18da1714603801517da))) (q (ReplayFast.packedGroup 6 0x1fe43188495029220b441485a300e316c431881dd0e9e1d344b7894f0bde0a141638257002a2b1a02ac0330ff20154410854504ca202403880770b461d54370830f05f214120a4c63103ba060c13a8141059e24bc09187af13f9015601987f90a8a0154029882c828b1d542d140558c3a0a744ad84bc80a7151c40e4035806a014640282370fe900d601a8364806f200411287f4806b1fd41f180330ff208c41f787fd101a26040324033868200d402a803700a600cc0288cd70e0a0c24096807500ee051427b8821002614743b0856e828b00d401b805100a601540198705061204b466b85a90b5a0d2c1f18815028a1a5434c89890e2e15f403e88290116182c408847d10590516184812d02b601d403881650292051464a820d0fea0884400434b869a18bc402430986120d2c3fe4309861220941b9838701ea20821c3c5670026094a1b9c7f5006a015401b80530066014466b873712de08cc0fc880504ae09d44148a3d0e090d9640483f70fe906ae03a807703550d6e1fa87f4869b08cc3fa434b845a1fd21a0c825061308e43fa41c9825e0722164c3ef10950066164808700310b2600c89ab0592101418441c781ea071a184c3090032337418488c91582240445c88e3003223b4541880f11f50c2647188a706820d34388896f061224041a5864a8613232400c8a3511f60c2451a88fb0e6223221a6c8b90032212c011887d11c6259407a879c868300643538bc311250cd6333858a86172ea4046422b845608c441b42fd8462210a175c23110890ba62ab8619092d0b963f487a912110b4e301829f09d50b46118883c85930ecc4ed428f83e20d0c427821710610a0e4b78015126d06ae29482ae830313ec5a7416184621fd2093c8fb120223b4294828f0e9e25bc093834b0b6e1d12093c90111f623b429481e7051e1d5454588ff050622e409388e3148a1d3c4b786e1131206ac47d838b07e2240429482b1105a1ec437a84d90706063416e813f0302190c36a8161061e0da417e428391f623b4147874f131223fc14189010a520ff426c82d9079a10bc15ec5b700dd0a3e47f828f11c50abe2d1894d0ae90a0e47f828311c50a3e2d1828387ea212a11dc1ed0d01079e0f388a684330e142a4826083cf23fc0f1c23710950696299823b05d106563dd85fa81570a145b940198a5a0062049c76308ee264200cc019146a024a00cc0ab066a02ac00c834b1202232445c884b11c60fcc0d2819510f9069604d83c30dee1a4a0cac0f5012502ae049850301ea2c82052c39d0149006600c8864814b1184082409381261d94545876308ee23d447d80130156219447680a5120205c603e815f135d029647a88ed11f6024c3b18477014a05c445c8a1b0d8623220b8c283014b23d447d88ed0116235c28e88e3014a05c421888b9080a2514398412791f6291c47140ab81261d8c23b88f511f623b466a88b91436209a049c127012623240558409076a0aba093c093119211c4055c8f511f6024c052890111c6232400988ed0a7604244f188d7085e051c43280ab1172102c67783cc8157147c52387390e6e11dc1dc877b10f9029646480ab0149043e3118275058e0b3c08182bd024d02ae4ed8944814b25ac27f810e812723d404980ab014a06541d988e312ca23ec4a381e2832b238c47d8b7d1201029604988e311ea23ec5be80a48157024c1d980ab011613f460340ab91ea024c47188d711da23ec28e8171162d024e1d980ab014a240446b84f30ba223ec009809311d905e61f68178812723d42e08b170a3a0ecc41687b10fe20c1c50d82e7098e1c6c3918a030e4e1bec49481a9077605ec0bf833d065e10f450a863d0126212a055c5c505be0aba052c0b101162402009c0a5002629dc4b6801312d602944a380ab195a301a087c8a7109608cc43240a5802625ac2e085a90b5a100c20281950162182c34e8b2d014a1c8c48b87170eca079a052c5c1002625ac2d485ad080610140ca80b10c162cb434e826d021e02940d283e30e6a086446088e51162203c47942198d3a0864463883b112e22fc454877b0e2201b210cc26d1376204c17183bd0b8e023c3b381fd0e2e04b410c807d115d0866407806d1081069659681a514822b82052cb2d0d3a09b40f881a50149065600985ad080a100c4b580ab180e022c201810f0156004c47a884b19c22d6c0ca8403002625ac08780ab11920dcc10c8b5a814b1cd40528813141909b64a986f70e221d8c0f3c5c715f102961db88c71076225c624811d0149069634e8723122e1bec3b285c711aa238443d88490f36231a0cac51d11720fcc4b588c909e605e604d8958826f193c3a8410f802616b405588fb0c2a237465680c511f202c4468843512d610144618c1b0ec61bdc08340c58c1616a2055c01312d6004c05580bb11f2251c04581e70bc202d44228cdb0b5216b431083e316b610c423e89e8817702ac47785e119c202ec0628cdb016a21142e0852d19c60fb4173810f028e26ac0f3840301120ea40d28b3a821f178467080c519b602ac2968ce305ce21141f685c5165a02ec05a80130b82217c01584d90e361c8c48b894f0dc61d9418687bf05f223744b68b6f08f612c205dc5e1002616b45e180ba8157151c05588db021e021c42e410f8026151c05588db12da04da055c5470bc202ac2fe810f02f2) (q (ReplayFast.packedGroup 6 0x22aa0dfc83d00a2215c1198898824b026c2548125113202444a34125907a0144092409b90de2d24028cbc300a212c444c405199ba0c9c028869d0c2a235404489aa80a3014419388ba80a320f404d88d500a212dc4654051813623542d0805104d623343cb89771356337430588990032026420288aa81330474173838b00da265438987110e1e026437b8817129e295429581be813712f404d886f04b612ee07a88d084b723341738529102e1c444d585c50766100c465825b00da25e444c426b87c60fb428488aa813712ec466809b19aa22ac5858cdd11aa13fc37b876304d62a0c44c8aed182e0062135c8cd11a214a44e2826b003232b444c44bd99aa22aa258c4b1107912ee11488988963087444241258466215a082c61115a2267c5bb8bdf0c0901e6082812500f218ca256c7a713d905ae0be817b070d024651a81830c46043c0b580908947147444e44958c461252222c4451259127e1c589e6892f128c5ed4495821e26c40ce895c8913018c1e7448587161cec523447984ea2c32238c46b0a6e0bbc62e42a591be11ec23e8a3311a50a8e15182a488df2a2c523444f9742129221fc013087d11061f78842887f1b6c478440b8846108418684370291102656e88611916223a1fbccb101e50f7611880f285cb0654079403380660b9200dc01b00662d521d8c01b006612121c3c03300362b120e5c03303950d1600d8344837f00cc00d81be86e7006c0198a4a86cf00cc28543658066190a1adc033003612221a9c01b00662bf21a6c01b00662cd21a5c03300362dfa04ac033003602521a3c01b00660d9a1a0c01b00662a82186c01b1625003e00d8033001d061600d8033030902be00d80ae8613006c59742cf8066110205fc01b006602fa147c03300362bfa001c01b0005099600d864084a7006c3224231803618f20d5c01b0066241a0cac033003619920c5c01b006619220b2c01b0066197a02cc01b006601620b0c0330c8d00fe019803e829300cc32e41458066196a079c033142903c600d803313e901de00a85c680eb235447588b71092231c1d489d907da288a023c0b104ea18440ca402191061d0c337401f891e124c003401b803603cc3f487b9044a007c3e2401d967e134a00dc165003605143e4801d06ae094a00dc0f30fd21f3402380770fb200741fd80750fe2008400d87b90dc20fdc3aa89ce80431f34023801d00ee1f640b087c1028a1f24230827301e1006e00e80f30fd2006c01083cd05b21ee41fb830c80eb1f3403b87d900ea00741fd8567028a1f2430e89630922133c5cf860700ab0a7c00340478fca1f3402a87d9003a0fec023849301660f7203ac4af0039011e3e680550fb205143e4804709f6094a02ac7dd01e61fa402a87ed0c3e1d3c4b780750fe202c43ea8015158501d607987e907e2187c3a6801b00421d54370830f0702253c3a7896f035605240c58074835701543f685b101e61fa42cd85450bda1f8425689e2829305143e480f30fd2161c0ee807480ab03cc3f4805500eb01d43de40558f7205143e480f30fd2089411887c50f8209d402a401f979600763e880f30fd21ee41f781ab0f7a05243f8801f003a168c3a686af178627bc3e241498292094e3de81ab81e601d43f441918922035a03bc0f300ee1fa20c5c0f30fd213ec28087e500ee1f320a4c14902cb1f040b0c0f30fd208c43dc4149829217fc3e280f30fd208943dc41498fa2058405887d5075203cc3f4801b00421f341f5814912a9058605887d5085e10c421d87d90fda12443078b950bae0d1c4cf8c61000e0d4c08184d082930b9c3ee40f381e625dc3dc80f316621f343ee801b00421ef40a483e307fe1f44173822d061a1f0436e80f513121f9450d87e0829316ac079c0f30c461f240a2c7b904661ef410e8bc30f8903ce07987d90fba1fb40a283e307fe10143e887b90f9a110c0a480b119ee1f5440987e50b6a1d7a0a4c7ed0fa22b0440787e50c5a03d43e482290f8105160a287e5029218b43e480f5044e1f020a4c9ab0f7905163a487b90f9a1fb43ee85290ace03cc3ec83f303161b7c39c8013148d03ce31784030f9226ac3de82330f71031628f85f280ef0c1c1f8861f1292062a03ac2390f7101ce147887680ab266c13b81fa80a716dc2e188d480a3234451a88d2806b203c4404033806a209401987f900a2021c40a405180a2014c41485b100661fe401a882509fe0154402896b101a01cc202880915062084407881880e700d4412803313561fe202ac053056212a402885e1006a209401987f90fea071c11487fc80a700cc3fc8035104a13fc4a388051786200410e87f480a300cc3fc8035104a13fc4168051018a20a2028c82d006a209467b8035104a00cc3fc84ff00a229dc4044051832200d4412882d0c2a205421a8053101a0144039807707ca12ec388896f1835014e01a882500660c9c3fc4051905a00d4412803312f21fe2004c211001214dc3d340378b7217c201ac051006e208403a882900aa1844416803500a6051201ac03506b62052029ca8b00a501d601b8821006a20541ad81ab1031015601b81610ffa09d44e880f303f1014e0298252806f00cc3fc81dd0fea089440081570d4213ec4f58b85006100d601b803500ea01dc3fa8231046e1ff44028055029220842b98d0b0e71052602a859b0066) (ReplayFast.packedGroup 6 0x64534803d001a18540428018806b24d4006c035016201442da83a90b8a0ecc006844300aa00540398ccb00ea25e467b826d01060ef44d5808f07b2039404640838766332c22185c504da020c1dd8a99194101d601a807500aa13fc2ab8073002a02a405880510b6a003422183b30b8a32b4136808300ee041c0a3876308ee08740df883880eb015427f8035015225e427a8155094a28b430440739662101418183db0bf2193a02ac03502ee01d430b802f02ca01cc02a85610ac62bd400340558f6e185c02a8119192a0f8202ac30507aa181c150805480eb185c1074073802a00341d980a9006a02c4028801300e601d42f98839035b085c435417781522a420b2c4fd1662101418186130645034627f801300ee14f400a8170815300d422780d102ca02a430b860682cb0ecc01a80ab01b32f0c59040d18ac2158c266800681572e842528b8101531e3c1514083914222744078894806b00d4054808303262c8201acbc3006902a607a808381060ecc2e2852d076e003400c8ac10886004c03b80d1002a1d943b380b5090a2a2c38b8bed0f2220e4458807b0129020e01a83b30b8a14b41db80a91786003400c8ac1088601dc3b180ab0dee164404140ab802a004c01a800d0032110c1d980ab1381020e4d983b30026120c240847d08860ef404781fb04ae12ac3ae894f0d6e020c2f7828503e9020e2c985e9049a093c06c8083019a19f433b816502fa05dc45882b301e502a600c80a9035a1d8c37b800b0b2202141d9852d001a110c50641ad801a110c32c40a9815200d20a3c88114ce2222068c013151201da01ac52d001a00642e28ac1028e06b406880f50026313c1c6803481a303440a381c30a5a00342e28ac10326071c440880f1119071e00685c51582085c422880f1071070e296800d00321714560886710d6167c407800b150621da0d6c00d0b8a2b0422181ac828f00342e28ac10886051c0d6c76f12de01da0a3c889028e21cc10b8840828f03d40eb40d18a5a17140a380d11112227410d821310b6071c43941478b8a220444a821b0426214c0e3886a81a3003422180190a5a051c0e187670e2e1d7435b87630dee1f5c0f985c51582203c1f28a5505ce09044c9829507760f0c2cb83ad01a2097c127824d01b206b406686790355034643f88a101ea03420a3c1f300321714560844308fa26f410f8a670dee1d8c0a3421f910213b444a41478032171456084430212278c10f81471119087e23e83a90b3e0a5c2768347112a1bcc53341f388861dbc4b781c2828f03d40a341c38b8a2b042e58bf301ea2a4a0a3c86713f621fa006c52d038607cc02883b3001a051c42c88db0b2202c400c88dd076e20fc45685b711b21b9c39a87fb04de1c8c044847b0dc619cc1ed400d8386237446c8529115a0ecc0f98051016200640068871076e1cd448b89590eca023c4018ac683e7070c1d983a908761cd44ab8a2a8387003407a8870801b20fc10b8887178600320dfc8431076286c420417983ca16f453987770ee21dbc34387290752106c3ac88c080eb219c4448835110201d444140bf896e008a05ec5bd0a261454196832f065605f40bf817b017a1a0437980bf028a10f426f40bf8b7a02fc0d58487031102f62de81ef048a09942fb8487035501d61d48178804714b40e180231786218a011c8eb02b601d40968c0f03fa023c0f988c7037e008c05e83a913b222dc47580f5165a21241f68a0280eb07cc0ad802300ea1a7416f8c98804707cc0118b5903e6008c10f81f301ea23e446389d911d606fc480886305be229423988f2843f07cc10f41c38492100c0f988910386218c10a887b043f06fc48080f51845070e45b81f311d606fc10f825b017a148454181c311f1096e0f98022843f100c12441c3918e238434e821f03850926448884915e2249c0f981bf12020ed46114227869a03ca0cac98f032a2b3a0f9c327029e2d620e1c8e1118e1a742aa8a70837f14b467b80b100a6070c0df88f9116e23ac30a88e110920fcc1e580b100a207cc45288f300262cb42b587370e7e1ca438b849f035107ce479861511f20f2c475897910c61854470842f10920fcc0f987230dc609220f9c51d09b20b6459941c391f222dc30a88e100262cb423781bf0c2a1c541768af8837f23e445b88eb0c2a238442483f301621a7446382e30df2245c50d88f282e30e445238852827309d401d85dc824b11b43d740e386020e54192409b8e9a253c2cd893880a3014442b8333017a038c46a860b01362aa42528444813702f407188d50c16026c30a88bb024a095c2ec8aaf0bf50496466809b11a2014405e80e311aa04944378857119e0ee439286ad03ca04e40f9883c824b18542718495008d038e04d88d1119a14a402888570026038c55c889881c7026c00988cf0b8223444668529017a1854465805110ae038c3be87630eca11dc545817081c70bb405e409b81ea026a05ec0bd11960b7c0df40bd803216f4028885701c621bc05e82271131038e07184ba817b02f445d80e30a062342071c0bd11761d2c4558019024a235405e88bb119a14a402888570f2e20f42ed83f300560e2c36e87110e6e0c3c52381c301c60be41b486550309049605e88bb04f206fa05ec05110ae02f44428221107902f625483b3024a06fc0c988d500a202f43f985ad09fa)))) (q (q (ReplayFast.packedGroup 6 0x4c0748107810a008a074c093005602fc18380d90b8a03a2049c193004d00ae01383ff005625140114085828e041a015c02707fe1edc01383ff124e1b0c00c8327010a2cdc00c80bf004e0ffc49386c3064e002c04282830dba05cc1c5816b007221041f9802a807300e4294809280570ffc05f802b0df905ae05f838b05061cdc38885c50f0220c442d86610c9a153c2f285e70a9a0fe42ba8187030902fe29680bf10d605ac454800d0046009c66e8b4c817f05c4013816b0a5a22a400680230116014451a88b3017e22b4311811482e3009c0b5852d115200340118a35017e011c2968839035a009c0b5852d115200340118073053a188c3d6416b8a5a009c1ff87b70032045c435896b0bea01cc5e18b4c823b0b7c01340d98b42170c2de811c804f009c06c80b8823b014405881b481b3009c06c40ab86a6021a044c0b100a1009e0448027146a004a043c40b08661082013c089146a009c42288a1038e022451a81d0804f045c04485a10a5a022c028811d004e021c0da80ab1521021e0e185e102d5009e0458051146a070c043860b19b20064145847d06f21dac013411d8112022c0288a350a5a045c0e18ccb010e25dc5e1860b00e6336400c838d08fa1dd438b81f3037e0474218883a82d704542d74117864e053a013c171004e0e2c2b983c50a3a29ea068c51502d6144a044c20309fe045c044814f0155022629680f50406021c011800d0b6e070c31b85ab12d2022406888c2822f045c101c023001a080c4b58c82840703d404385a912d602ac31b41f3897212d42188c488387021c44d81f310b208cc0e141f38386021c44d81c79786087403941c3907e021e04386c3017e00342d740e9965a1a7400680e8838311f45d58b04837f12cc25a838b121506ee44b8431113506de1ac85cc836b006447f41a1865e0cac1ee40538a960702028c05111a6014c0db4035806a0cc20a3cad10949014e0298146820f184456881b480a7233c083805282cb0d341c641258c362b7c252855f154d041e083805111a605940dd81198c4e09d44b9895e820f041c46588d102ca046409281a100a6235c2528611036b1814150899d000d06860298107119623440b28119034204962f081250369068646b829f034106d610180510fce234a0d0c611034206d430141bb8446215a0d0c2750c220b1a075c20b058a02dc0754165910a06840ab81648343141c4424107820e06fa077c39f080203ba091c5790af618c429b87af0f4e11a409182cb09a206ec088837d000d05de3188ad70959058e31881630f4e119c1ce853709a20afc2c441638c6205440b187af0afe2b220b1c39d0c62297c2568581188d0546318803d0bbe139c3d7405380a62352092c9511671041e02888d3020e0492086c61d0ca62b3434282d2820f014c46a818311aa0406314893108f206843d9407f8ea2250c4dc8493156901c65e082c501d6040462c4053828e043402988bb00e2226402888d3107a08e442b88cd00fe0f8c0b185a280ff0194230848880e301440bb88d280a70144469807f020e23340df85c500a604340a3805111a620f411c815111a2012449588d710ae0774086863100a2234c2cd85a300e213ec2c540718a8a01c20a8c1f100a2234c2cd87970ace14a403785a3089611343a7874d131225bc0a882b904760d9c36b41bf80a2234c0dbc89902ef08dc41e416580a20594469410d80a2234c086816590ae08e441e410d919a232c028810d1176234c1f385a30e9e25bc3c388ce80ff01fc442410d828e232c02888d3021a22ac466861f02c71d3c3bd88ce821b051c02888d3107a08dc1128899110a058c46883570219058e02888d3028e20f446688cb07ea16dc2d185290e9e26244b787790b91051e02888d3024b0b44437411980a2234c1fa883c802f18340b184a5002e2474151410780a2234c1f7883c81330c0c1f040738132223441a810700e6220c0068891017e188c0458887110a2cc458088811126252c178888880e701cc427834300e6053a083c0731521026651a84f7112200344b5888280e70264449807319ee004c44688811116041c4438327110632cc44440998132223451a8891001a265c441409989fe25ac441800d1122026466e887e8133041c27f896b110600344488889110e20d41f487890a5a220404c808b0e31041e05f800d064e220a07cc97512ba066c0928b8d154a03e41518c21123903e609281b701f2001c0888aa281f3157c5e4858509f20e82072c3030d19033e1cb839d0c6231ac139895f0206048c415855c81771004054c30317520f7a041c883044a20ea03fc2251079016602c86a480eb0cac21c841c80ab1d5c38b874d129e03e2024c39d072e2f04272403d962224ba01ac2530dd1003600682df006a14b42e2800d0c2a2b0400c8403009201444c689ab0176015401e87630ee22ffc1c68ba9143900f600a803d0a5a0ecc23b8b43025a01fa02ac015113a033c4734049801a100c03a87630dee012442089ab113a08cc42d404988760ea401a852d0b8a003430a8ac100aa225445080490ebd015629689ab00aa0b6c41c405588760ea401a82e700aa0eec1f6884480eb10ec01a800d0b8a18545608a9280ab0b9c21d85c5001a185456087fa809320dc1f68894807b0034155852d0062012400680b90c5e25dc01a800d0c2a) (q (ReplayFast.packedGroup 6 0x135c08f4001836a16e42938525020e146c0b880d9052207b40458001001a05f428781890bee0eb405783090ee21dbc338869101e61ac435c8263121a085c10a80c3029a02b4102400d8002022c06c82910b72041c0f381ef0bee1514121800c83df1dc43b786b50d722d9c118824d04c603ca0f3c0d9052203d40f3826a8003022c06c82910b72041c000817f02660f1c1d481ef001a090c10980f48487189c0c041ef8a8a199c2fb80f70ee21dbc35486b9023e0fdc12a41ed81b216e429385250a3607b40bf8291021e02ac33780f50ede1dd435c8717049a095c2ee842f14ea01ca0f6c0d90522146c0f685510aa6143c1e38107075a0eac184825301e602ac1a580f504ba0a0a0f6c3b30b72043c08381890bee0c243ba80ab01e61c5c07a802b023507961168072832f070c2c983b3036a043c12180f504b21dbc3ba8717049603d40f2808b03da07bc2cb83b3004a046c008819684b324e4125c47b048f2ea40df424383ca022c055c6271261006617f818701560062073c68b04a902ae3d580908033061c04880e505fe146c00c82b90156014406383cd01ce0b140e5c063048d039e1ba82b3000e0f5c0138159041901461688c2900a1031e5568adb17ca0b12055c1b501ea0ae42ee825701d20f4c1e780c705a2014408580e70cce2884055817107aa01cc282814984660452055c2b900a203040e8828b0b7202ac01b80d90ede1ae40b5899b029d031e556834901ba27941628c5b062e039c53140ab857201440e880c1170e00da00cc0190121021e4f080299786045200cc10f01ca06d423e80f501d216e42938525020e0a2c00c876f00520de42c885930aa2154c287850d05ba093412a81cb05ad006607281b501ea0a2c087847d030e03a42dc85270a361ae436080190a220b941e380d9010e107c0608319049a096404580630615021e21784170bba095c128401981ca06d407a828b021e11f408380e90a4a149c00c83790ee21ca436086b9030e16e417f851b0a3202ac0be817f085e10dc04385dd028a0324125824303560a9c0a4835d000a02c4169847080331b0435c847d0b7215442a9850f0a1a031c21b81450356032400c859704a90bee08a823300e50b962cb841b04a902ae28c841d02fe0ebc05540c78b7215442a9850d0842032406382e485bb1afc34486b30032051416bc0c903550526292852702920514126824f0a2205f40bf80c906a60c340d582dd05f60b5a153c08b045303d407cc22900e5039617f81870a36183407280910f56244407c8a5081cb061c17f860d021e0a9c1f28ae90162155c3018a5710560392153c0e9030e0bfc2ab860d054e11ec30042a78c1a043c28d82a70c06180452b80890862183457484a510562f240728381016212cc4da8a54854f043c0448431075218342938525020e146c00b81250c06295c153830f17921c44587431983da004a187c5bf0d820c3c197841c861f1b04366815d03da0d4a180c8a10946227a17fc0e9018a147402340a782aa029a178c401003e0bfc00341cd8b36271a06fc3f301bd07260e481cc85db0ea41df40758b7e01d2171c41108e90b7e20884a685b7104419c42d388220cea069c41101a50146215805085a3109402842c58852014215fc45700a10aee22f80508573116402842b788ba0142159c49d00a10aae2458050854b115402842a188a6014214fc45100a1078624c805081a316fc068406780ce0782146c5b907610a1e2da8656850705cc55841c18b6a0702052c04b014909e61b783a684e7148c518426d82e61f2a135c1730fa501d61d4807484cb13e4190401180220dca12dc01f0c6909260b9899281c713e407140098c520022120c43114cd08ee235869684571ebc2a1421f89aa03a210dc103056d083e51b8114840708ac4348237106507ce216805083cf096461c400d801a10220e8c00d05490416006810480f3003403c41c7801a079a093c00d024d070e006831a837f003437f4033801a00ca0dec00d057500960068024835b00343a341a1801a0a1a0c9c00d0e11061e0068d02830b00341464173801a2fc20b8c00d127505ae0068318828f0034213411d801a20ba08bc00d0f4504560068860821f003446f4107801a1ea207ac00d114503a600688f081b3003444740c5801a23da05fc00d11f902c600688b4812700342074091801a2312045c00d10f101ce0068846808f0034474403980c6122462283d08057003418e4027801a2e4c34d4023801a23f4478897b11d100861a78317074100662dd8422802700343d488f10196031c0d0400d801a045c00c400d823a009c00c8013001a008c51a8047023a009c00c8013001a008c04580510c4628d401088e7022a2362010c019023a009c009800d0046022c02883a9017e0c1c13a83b71351004e00c80f5023a22f405f80270b42230c01081b50162014400988c1018a041a010c0bf060e047449188c30032009c01580230116251c0878091037a00843b98a8b002615ca015c11d017e0c1c49188c3117a006406c80131182147c58e8ad90e6e1dec52e4019823a024c01580bf004e03a400c803901163374028800b0cea16443c2875b08fa0c1c2188a710e261bdc5338a0d10e500e6011802b001a21b401c8bc31076085c0394039812600ac011800d118621b442a8039117d03a601380b10126) (ReplayFast.packedGroup 6 0x1400d8043036a03d4023843f01220314074806b0b820c1c25481f101ee06d407a843f018a01ac0b980fd022a038438040fd941e034c156856481ef0a2c5398c4d0d961dc43b7877308ee1ca45458a3901ee136a021c04301bb078c45340d38606034a021c0430405034e526801f01ad010e021804f81a62272021c5c1060e12a40218897167a227c4508301009e1dc43b7877308ee1ca45458a3909b61d64494856b0ada0d7c0be817b005a057c189404f8b3609245af8285174e082c50280b705e1010e2cd85c1060e12a405a808d008603743a6894f009d010e0f885470a3a010c3b8876f0ee611dc3948a8b1472136c11a875901ef24a42b581c506be04a409e40438a8e010a027c04f01c311ec06b40dd918211042d140d3846e210205ac2371075023611b88448037006c10f405f8652037200dc5c1000a006c02f80f500d602c40da80910326011c145843f09b21c6c391894f0e4e1bec5af89d503520ca40d68a550826037202fc59b0e7a1d3c4c48ce90e9a253c3a78989136e151c5af8c2b1436314a00dc5c1000a031405a88fb11421e9445988c3011a239c5ba83eb039a0b9c3a7874d00be262435c894f025a034c51c8a730a4e143c2a9801b07520a3407080f2803729cc23d85c109520a8400d82c501ee03f45f182a904a217f412b81fe81bb0aac15082d081a724cc46140c7886e2bba002c005054e0014101408d851623ea028c3cf00a2031c1e6404f92722cf42f6404b869e09e2002c0050476009c0b08ba7009603740318ba903ea02345fa80d2800b058400281fb03f2028c0278141174d058607a82fb02c2058e0b1895d02ca028c11d804e82cb07ec1e982ef000905860b0814f01bb0ae4013806307a603745d482d1041a054c0f7416384f613820b0c02700c607f40fd819f04fa25741e783d303ea2ea41e4813381a60232097c5bd039904763a88be90ac6193a089c0d90bc205c40e181a681a30c0c200855b09f20e7c5268bac808301044b3847b0ea20ae416282d101ba072c1e9401381d201ac28a817d0a26041c068832d002609740898032822300540da810f008e03a462087be81f310ec65d82ec81cb10ec1b140b981ca16cc05c406f871603e41f8861f055e153c037874f0892111c4b78365031e172207cc61f129a291a072c5b301b1016624184810bc617ac2b98639025e01640e4405787fa015c1818751005e0c7c1a88371074901ae03582fe81b710bc58c82a0814b28bc667820a80d7061c072851b000218942ef80a501b601ac0cf827b0336022c4f08115023a021e27d816e80d7146c07280010c4a036c2ef80a500d60e740028087011501ae28d80e500021894052806b0b12163433384e90f061344088890480d7146c00080db0c4a03942ef806b014a03e40e98007016e266a07cc51b0002036c31280a503be2f24517406b80d60e5c2ac85890b06066c27d81de81cb00040728397030e0a84233855900d6007c16d837e81cb000407284bf0982146c00f8493030e24bc0e786670b11039607280a50002146c0c3809105420ea44978625085e02ec05881a101f201cc0d680070cce0eec0e786f90b121614370838109f628a408a40f9816e02ec0588091085e15041f081ad00e6131417c83bb0df21b84335811503b22732072c00108c6061a06dc0f90a36000431880db0bbe061a06dc0f901b600040c380e502421324333815081cb00040c3892f03b6029407c8631059603945e0411f853e0a9402740f981f2000455e818681f3036c000851b030e05dc090821b0cce058a072c001072e156401e818681b70004052851b030e18c400f829903aa036c26185de81b71e9c1ce8bba819b07540dc8588814b02940c340b9819a022a052c0b900020bfc31881c30b82029404880d901d2146c02380f9013a03941d480da81f304940b840e5850a0a443c581b481b71a1c3b885990d16149c29281070a36039412a824d01b6032412b80f30e4205940da40e581ca04940da40e58d0e1dc407240e784420452072c50f071902e605c8001030e18fc17f40a58002146c0c382ff08c6282c05284ad073a0fec161801f0ab62a5a052ca0b07f6189405c80a5000903560878a7501e900060008046819b085c03940c381f2022a056c1e5011502ae11980f480070aec0014019871e12ca006c32905a1000e15b804e8003006407480e5036a16e417f81870a4e149408781070a36065c000847b08fa120c24080ab011602b406a86a902d600340d5817d00061a1c061817080070eb41d58003007e0584375867d067e0334073872e80070eac1d68263023e093409986bd00061cb4375833e801b1aa41678145001a047c09980ae82d71aa42dc85530bca1a1c35a83ad0401035604580e90b72041c35d872b01aa09341028263044d035604580e9020e05f40d5814501aa098c0b580c1058a07cc15b804f066e0ddc1b68b11054d081612a851901820ca40f94201820e06ac01981450266047a055c0ab0766092c013414d837e300c13b82c50ea60aec15b80050401000628d80e90a4e061c17f80e50032065c000814d011602ac5e182fb01e907be15981e1000d07b61d484310b1e29d20acc159040e2a7c0df41e7850a2e020c4c1e50229053600080c380e608b401440ad851603d4313809d8bb2175c15b87a6801b027437b86a90782))) (q (q (ReplayFast.packedGroup 6 0x244087800b075211f4089400f8b720014048810f0012045400580d9020e000c21883a908fa070c08986870cfe154c2a8870700ea1acc078841d083e0cbc06580c90066003c0a5812a800b003404e800b001a000c2b38009000a2164432884f10aa11f41d483c6800b017c11185bb110e222c0028889110611f421883a9150227cc54780550aa20d343768018808300040c182750c4e002416381db0285002e020800b002f1b24000400b8082005c004800a80830004042800d008e002400081b5018609d40c1812d087e01ac0748a5913f20a1407580410411030e0068009028d00de0068105000100260048001010a2f0c0b84009806e002408c8000813b04940004009806e00243d580008013002401b84fb00020774313809d060626943d380c30cce162c52685948187275c59f81be813b00dc27d800103ba030a001c0010c4e027429c87af0006277a004c0370002077427d8009018702e4052c03113d502860068047021e031405880b5148e074439b83290e521d6201bc037001a03a4061810f0002029408281b50142058c05ac047018a19b405840a1821e000423e80b4806f003400080a5020a030c08780c5008e06d421f8091005601cc07485b9020e2f0c06c81c316721dc43b787750d0e1ca438b83a9125200dc0be817b027211ec21780a10689030e05280010c5207da052cbc3017100360068011810a0002006c0a50022003447d88ed0002060c09688e310960fd43ff88f4816b0ae409c40af831a0d92052c00d1799028e41f823910b101665e080a4801b003402c82f6801b01640068071908208e442d404183622e92006c00d00b20004051818313a209d40088143033201c4182804107c630da020c00d0022028c0008275030601640a1819901d60a142e0812d0ffe168c0e688db0e9a11ec4a783e100822c52054c47b07b5028e008859b001601665e1800c80a308f45af400d8fde0044006802b0b461d344a7826d01f611f423d80b9006f000401b82bb056e145c13b81be806f04e4000400d8022003401b811680770ff4028400d801a00de0b180b8801b00dc3f3815b0022166c00082b10e9e1d543a687291516253c13681d701f6010423e8059160e0ae400640378022223445988dd0c3e1d344a7829100810046008803b006e0b244644011807600dc0088bc3004a166c60883ef0581026e117820e806f00dc008c03b0022009405c405f8446224a01dc03b00a62f3201dc03b00a621cc47388e50136166c2d1874d129e2d7c1428a0f13a5014e0008101030500ee02980a3095200ec02f85a30e9a253c3a787290b3602a41d482a1001a02ba054c5a30e9a253c3a78729015202be17e88748153166c2a385b916be24a41228ae280bf168c3a6894f0e9e1ca42cd88c119b6017c130875916be28fc1b0841901fe0a4c1ad403b8b461d3c4a9800113a2060c047812d0ffe230406d89fd00761dfa051c05311de16e4461859b01460bac43b40a3800202044e881830752023c09681bd0d021c6c37984db01b6146c4fe409b8136224c05c80010c52088c0fb8864813702e404d848d03ad026e02980810136166c3f3874f0e9a253c05183a9010216ec2cd89531312000413a86cd123207e4217812d169627f2051c8c114f22d7a04dc88d01720004314822303ee217a040c001054211e2006ca3f0eb211ec006405f8e9a2304638886c80a700dc008404587f604d4231800113fa060c05181b7094100de000801b895e2f041fd85410f29004605c83fb08c600044fe81b7079a01fc179400180021b4c013400591060f9c443400180360014015801b0022043c0028091000206d407485b9006e006c08781b508fa00140398043821e024421880f503da035404787110d820574060830a806f0ea40da847d078e0362000c01101ea030c0088005012200dc2c88047003600040da80f5008624e43b8877508ee1c5c03982b501a9010e00d847b000a053201bc011003600140da803702e6091c02f81e1056620ac28340378022006c00280e9008a06d42dc80f512721dc434381c300be0564283401181ba006c00280110086225c540889a802300dc2dd80450b3600442b3801b000a1d3c3a6875712a61b044a78717035e020444b889b113e22740dd807507ce09042598055032900663ab87170e9e254c21883e70482006201bc01b000a010c44b889b07ce168c0298043113e006c00280450b361d344a78037050a017a029c0430036226c002889707ce01142d18b510e9a253c135404380a6010c5408081808a026a02fc247145e07ba029c0050169010e00d8042808b11ec002801b048e009a021c237107d004600d81c7008603a421f806b000a031407a8047008a1dc43b787730eea11dc54587170b721ca428985150122043c26c84db038a014c2b582e102520d7c040802b00660044241811a808b010c00280e90036071c21f80f5008a092c4ea404582e206144fc4043800a006c0e38043008a17042cd878d11362cf444f88a1113a0f9c10c85a30e9e1d34394894f12520a5409d89f9048a05fc0d580af15c50116002801b0056123404681c70b36011410f40438b36336c62983110ee1006e02182290086006c31f808a8087080c31f801b80360014200804301ea03a40da80c5087e011c070808b00be02a40b9405f851631340bc805e81c3) (ReplayFast.packedGroup 6 0xbe00b80010112343c026402b8056016c0d64015802a005c027802f007100f600b8001004e17fc5d3402f802e009c5d3802f007a045a017c017004e000424b82a303e9006605e8017815a000400c87ef053a005c02880550c3a24ac0b380a5059a0b1c076825704e200bc1f1804b03590156028801900e2005c00080890146045c21a8125057a0bda028c00100321fbc028892b00cd014600c807100021fbc00b8089014610d409282f7057a00ac24b80588033000408680190002022402a80510056005405440518032290c00080350ba60154044811d021a045c06884350579012e24884ca807302b4017871f0b390066508800180022e9c000800b9786009a000c019001600043f7801f813202b2000c001001600642cd80a7003e005a00cc00b0fde006c00b8087022e2f2c3f7400b815a0ac4000859b02b6002c2548bc300720dec02a80830ba6009452185a3003214a415e874f0eaa1d34183802f089a112c4c48a8b129e099c04f813b06ca05142b682af0dde153401640198ba6020c02a8a430b4614a43a7898909b20b9c00c85a48073002c0008051015a00e402540519786002c056807f00731184032402f8b4625c45b8400b9786056c158800b022e01540688a430b461d3c3a6898912de253c00080a718d2166c045826d013e04fc29a82950902032c037400b97860004053859b00aa002c00fc02b0b461d3c3a6896f0e52253c028400b815a0ff4031853f00c900060058001004d00661128880800f02b40ee84fb06ae005403280ad07360bbc2c3854503820afc367400180161fbc05684fb03ba000431880b70062033c01781750b16163400f8667010208ac1d140018016015452181dd09f6006401880150d5600bc0ba812d0042024c0418039000e02cc00040398b360c141ed81ef0cf6324405a40018126045c0df83df03de2edc000810b08190086056835703ba13ec03284ef015a01842c3806300720d4401083d280c315641c985868033002c1bd81dd09f600640158083060601540ee806100d202cc0694069815a07740348b85156a07f4584816904c9018603081be80ab0154112804080c30c0c27d80150186034c159805d011e0182069c6670c55030e00a80690ab20e540f0858700ba020404781328153343c05c400b80162f0c5d3400b801601260568049001e026602c848f0185002e0078bbd001e005c056800b004a026404981f5050a2f3c054812e813302b400580251a1e0262005c0ad1796002c0a74017802e08e40204087815a168c3a780710ef6315c42e403d815a0fec1cc80bf03f200f40ec808702a6096a05ec0bd13ed034624d888680cf284403340cd86060acc18a40cb81e60a3c1a689f8801b18c4006404d809a2bca033c0ad0c3a0a74405806715a900d605683570069030e58a820d04160f8414d89c280df005447288ef116201bc46d40bd802a26244b78b7104be225444e8a09112d026e05683fb0071012e1fd80bf095e0f34018804b08ca001c0aa8bd480a301dc0428a5d01360bd40288b46816f035c068801e801b02b40068357042102862ab8b6a813302b45e1801501722c5404c81e118b1023604688a080f302b41fd8963016e0f341cc804b00f1016e24886190179013602d80a0809318c41fd80491782123c6094049815a01241fd83990412139402681b70996033400f40bf815a0504559848881732b0c579843b117902b605c8bc3041e08bc05640bd873e03bc05e810316f102f6249840109a500be0aa8ccc8033006401740438b82010a05ac5c101c9000600085c101f1004e2e0801280df170403740238002008a03bc5c100ed01e60008078814f000409340a5800213c2050c001139102762e08ab6813700045e2408b80022cb2042c5c117fd0206000898480eb170414b405f8b82093a02ac0011121014e00080be808b000445240418002212201ec001050100ee2e08514803b17042e740178002218a006c40709f20e7c00680171566068c0ce858b0cce048400e403789221d4201ac5570c360602017c4fb0ea20c0c4a180b3014e07ba00cc3fd00021d444a180b304ee0f3c1e8866705be0d541ca82e3130a161a008c01101a5005e31884f9001a0e7c3418ab28023250c0598666801f06cc005400d89f2101c536802f0cce038c55d81d5000d002e0ee84fb0149001622581a480070aac06b4001800a00044e88063001a000c0058005006e05c40f3800f0016000c2cd8047000a000401b8183025a06d4035843f14b20de2007c003001600dc1258170801b014c002400b802e0012004c22101b1000e0018005008a000c0028081001202441d4800b006e00040da843f01d201ac0238107030604b426d8a590e3601cc39380250179002e001863f000900260018005001a00243f780010016003c09189fc801f000413a804100920a6400f81508017000402080491782156401e4005800a022c0048188800b002404d4003800a003c0058003001a031403580e9036a151c05082b90075003e00087ab006d002e00580e9008e043c0048005036a11f400780c5016a09bc16c8056801f00043d580048017001400087ab00190016008800501d201ac0238091021e002408a800b01b2041c0da85b9001e031421f801903860a445008b39189a0e141c487710ede296435a8b67026200d200cc0050b72)) (q (ReplayFast.packedGroup 5 0x6d421f8059000a0d7404883a9087629f43b187650eba11dc3968341143600ec642848708fa05f40bd832b070e062c13486f1005a0272002c00100160104004801b1796043c2f980b08007002c0208007001e002400081b5087e011c008800301ea0a2c347825f14921d7422d8593129e1adc194805f13aa030423d81f28007000400580070082002400780450562024402381b5087e01640f0830507b6000c05880930342286c002836b0e36245c4c4844d0e4e1d9439b803b003e14d44d7817d02b60d92001c001000e0114004800f008201640f08073060a0f6c1f18047036a10fc001810f012a2df42218a7f00f50046020800f001200040038047036a10fc00880f50d1e1d945458cc10051004600080070012003c0208047036a10fc00d8059021e07843a880b10716198400b8736801f0004074400d8002010400480470122068421d836a8013001c00080c4800f001c0068026800f01040008011000e0244004843b003202dc0d0809700161bdc3b1801d04ae003c31884fb03ba257c0188121007a0cd200cc0410002043c005800d01b2001c048800908760ea4023812501d206d40b88787016a11f40e0875d03d607a414385530aa2253c1978075006500460038024801f045400680d9044201ca006c0410002001c023800900160034058800f0342024421d82e9036a27143b186f7004a025a007c0010082024408780b913420902006c001001a002400380bb00e600941258042801b00040058009001a02840da400d808200040038091004a0174047800f0055002e000806a80130024013800100e6002407a8bc302910026000800d00e6004408a800b0011004605b8031055618c427d81dd007a00642c6858b023e199c0908576801b01040008089001606d40038091021e110c03b875d129e0364088866f025a11ec0df82770029002e02480010082011c0038091021e002c0d0827301d1002e003800f00b203345c281e1005e2ec2003c0010016001c07a80d9043a01ca003c00100e6002c06c8007006a039a005c6d3000f0004039800b022a02ac003800d0135002e00380110135001e01c800b0002010408781b5001e05c4003803100421aaa025c04104be0a24064805e808b000408340418002014a01ec0cf015900e60a780ac804b0094056402f962a02b2015c7530159006613f80ac802f1dec056401583fa02b2000c0ad0032005c0278015000202342948025005d000605680170032013c00085a30e9e1dec10f4001815a005c0138ba70032005400083e3007a00c408b8079017e2acc0fc815702d9006600b8045046e010200ac001002e0054015803d0031) (ReplayFast.packedGroup 4 0x1601040048001000a000c0088007016217cc006810f021a005c07a400780820014005800f000601140008047000e024421d807700221d741d48341002606440874013801e01040228009000a11fc04a400780062fa42b1800680230014020800f000200440488047087601dc3b1847700fa04b437b802516c2023c00a40118002004407a8013002f000405880170136043a00bc00f000a010400480010d4610d43b3871700da01ca009c545000f000c0008009008200140238007006e0b64087843506d500460018001001e0104004800b000a011400887670e2e1d94545876308ee0ac42a585490a8a011c03e84d905b2001c03980b1021a0e0c08781170716037c52280c7015d001e0018007006e04dc02b4011800200240208005008e0424087810d000500160448003800e00040058041001e00240238005000605c406c81b5087e2ce4148823f1382105462640058082011400580090002003c0038047000605c406c81b5087e2ce4148876f047e2704626896f05aa0cf4042853504d200fc375833106be294a001c00900160104003800f0002000c0da843f008e001407a828b0d1e097c52487650eba008c22d85930e5a1adc0bf817b065e012c00940058002003c0228007001601040048003008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475463 : (runProg 6 (evenMask 217) (s2475463,get4 s2475463 0) p2475463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  intro h28 h29 h52 h58 h64 h76 h107 h113 h115 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have good : Claims4 f s2475463 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3985,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1321 u92 92) u122 122),(R u107 Z2254 107),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z368,Z4065,Z368,Z368⟩,(R Z1531 u93 93),Z2390,Z3458⟩,⟨⟨(R u71 Z717 71),Z4167,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u115 Z1778 115),(R u115 Z2683 115),Z3729⟩,⟨(R Z1027 u5 5),Z2011,Z2904,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4007,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 Z1383 28),Z2300,Z3302⟩,⟨⟨Z457,Z4098,Z457,Z457⟩,Z1570,Z2424,Z3545⟩,⟨Z775,Z1848,Z2757,Z3780⟩,⟨(R u70 Z1102 70),Z2059,Z3052,(R Z3929 u117 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z4025 u76 76) u114 114),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u29 Z1434 29),Z2340,Z3319⟩,⟨⟨Z580,(R Z4118 u117 117),Z580,Z580⟩,Z1628,Z2464,Z3596⟩,⟨Z882,(R u6 Z1918 6),(R Z2803 u117 117),Z3833⟩,⟨Z1172,(R Z2142 u58 58),(R u57 (R u29 Z3123 29) 57),Z3947⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4045,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u29 Z1486 29),Z2366,Z3378⟩,⟨⟨(R u6 Z651 6),Z4145,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1701,(R (R Z2567 u52 52) u58 58),Z3656⟩,⟨Z963,(R u7 Z1967 7),(R u115 Z2849 115),Z3875⟩,⟨Z1212,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3211,(R Z3969 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3991,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2261,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z399 65),(R Z4070 u114 114),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u29 Z1537 29),(R Z2404 u43 43),Z3481⟩,⟨(R u71 Z726 71),(R Z1820 u52 52),Z2693,Z3739⟩,⟨(R u6 Z1063 6),Z2025,Z2909,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4011,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 Z1387 28),(R (R Z2325 u105 105) u125 125),Z3306⟩,⟨⟨(R Z473 u76 76),Z4102,(R Z473 u76 76),(R Z473 u76 76)⟩,(R Z1582 u93 93),Z2435,Z3566⟩,⟨(R u1 Z798 1),Z1852,Z2764,Z3803⟩,⟨(R u7 Z1118 7),(R u57 Z2070 57),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3933⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4030 u76 76),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u29 Z1442 29),Z2345,Z3328⟩,⟨⟨(R u29 Z596 29),Z4122,(R u29 Z596 29),(R u29 Z596 29)⟩,(R Z1636 u92 92),Z2476,Z3617⟩,⟨Z898,(R u70 Z1938 70),Z2809,Z3841⟩,⟨Z1184,Z2158,(R (R Z3180 u58 58) u64 64),Z3953⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4050,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u29 Z1491 29),Z2371,Z3385⟩,⟨⟨(R u70 Z668 70),(R Z4150 u114 114),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1710,(R u115 Z2627 115),Z3665⟩,⟨Z980,(R u7 Z1977 7),Z2862,Z3879⟩,⟨(R u57 Z1231 57),Z2236,Z3230,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3997,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1374 u89 89) u123 123),Z2276,Z3294⟩,⟨⟨Z422,Z4075,Z422,Z422⟩,(R u29 Z1547 29),(R u107 Z2414 107),Z3500⟩,⟨(R u71 Z732 71),(R Z1825 u52 52),Z2710,Z3759⟩,⟨(R u6 Z1073 6),Z2038,(R u57 Z2921 57),Z3915⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4015 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u28 Z1391 28),Z2330,Z3310⟩,⟨⟨Z512,(R Z4108 u117 117),Z512,Z512⟩,Z1587,Z2444,Z3575⟩,⟨Z849,(R Z1874 u5 5),Z2768,Z3823⟩,⟨(R u71 Z1142 71),(R u57 Z2083 57),(R u57 Z3106 57),Z3937⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4035,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u29 Z1452 29),Z2357,Z3337⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z4136,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R u1 Z1644 1),Z2485,Z3632⟩,⟨(R Z924 u51 51),(R u70 Z1946 70),Z2820,Z3860⟩,⟨Z1194,(R (R Z2167 u105 105) u122 122),(R (R Z3184 u58 58) u64 64),Z3957⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4055,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1518,Z2377,Z3424⟩,⟨⟨(R u70 Z676 70),(R Z4159 u117 117),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1741 u97 97),(R u115 (R u113 Z2636 113) 115),Z3696⟩,⟨(R Z1001 u92 92),(R u71 Z1993 71),(R Z2883 u64 64),Z3883⟩,⟨Z1269,Z2240,(R Z3234 u64 64),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4001 u114 114),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u28 Z1379 28),Z2287,Z3298⟩,⟨⟨Z434,Z4093,Z434,Z434⟩,Z1565,(R u107 Z2419 107),Z3514⟩,⟨Z752,Z1837,(R Z2726 u49 49),Z3763⟩,⟨(R u70 Z1095 70),Z2048,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3922⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4020 u76 76),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u28 Z1395 28),Z2334,Z3315⟩,⟨⟨(R Z521 u76 76),Z4112,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1617,(R Z2460 u64 64),Z3591⟩,⟨Z860,(R (R (R Z1903 u69 69) u97 97) u117 117),Z2794,Z3828⟩,⟨(R u71 Z1155 71),Z2126,(R u57 Z3116 57),(R Z3943 u76 76)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4040,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u29 Z1482 29),Z2361,Z3372⟩,⟨⟨(R u6 Z638 6),(R Z4140 u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1693,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3645⟩,⟨(R u115 Z942 115),(R u70 Z1951 70),(R u115 Z2838 115),Z3866⟩,⟨Z1202,(R u107 Z2205 107),(R (R Z3206 u122 122) u125 125),Z3963⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4060,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1523,Z2381,Z3443⟩,⟨⟨(R u7 Z694 7),Z4163,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1746,(R u115 Z2679 115),Z3712⟩,⟨(R u29 Z1009 29),(R u71 Z2002 71),Z2888,Z3900⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),(R Z2247 u43 43),Z3245,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3986,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1322,(R u107 Z2255 107),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u1 Z373 1),Z4066,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1532 u93 93),Z2392,Z3469⟩,⟨(R u71 Z720 71),(R u115 (R u107 Z1780 107) 115),Z2690,Z3733⟩,⟨(R (R (R (R Z1056 u69 69) u81 81) u93 93) u117 117),Z2016,Z2906,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4008,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 Z1384 28),Z2302,Z3303⟩,⟨⟨Z466,Z4099,Z466,Z466⟩,Z1578,(R u107 Z2425 107),Z3546⟩,⟨Z781,Z1849,Z2758,Z3782⟩,⟨(R u70 Z1103 70),Z2060,(R (R (R Z3073 u52 52) u58 58) u64 64),(R Z3930 u117 117)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z4027 u76 76) u117 117),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u29 Z1436 29),Z2341,Z3320⟩,⟨⟨(R u29 Z583 29),Z4119,(R u29 Z583 29),(R u29 Z583 29)⟩,Z1629,Z2465,Z3613⟩,⟨(R (R Z894 u81 81) u114 114),(R u6 Z1921 6),(R (R Z2804 u114 114) u117 117),Z3835⟩,⟨Z1176,(R Z2143 u58 58),(R u57 (R u29 Z3124 29) 57),Z3948⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4046,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u29 Z1487 29),Z2367,Z3380⟩,⟨⟨Z656,Z4146,Z656,Z656⟩,Z1704,(R u115 (R u113 Z2623 113) 115),Z3658⟩,⟨(R u28 Z965 28),(R u7 Z1968 7),(R u115 Z2850 115),Z3876⟩,⟨Z1213,Z2223,Z3227,(R Z3970 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3992,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2263,Z3291⟩,⟨⟨(R u65 Z405 65),(R Z4072 u117 117),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u29 Z1538 29),(R u107 Z2409 107),Z3483⟩,⟨(R u71 Z727 71),Z1821,(R Z2699 u114 114),Z3756⟩,⟨(R u6 Z1067 6),Z2028,Z2910,Z3910⟩⟩,⟨⟨⟨Z161,Z4012,Z161,Z161⟩,(R u28 Z1388 28),(R (R Z2327 u105 105) u125 125),Z3307⟩,⟨⟨Z474,Z4104,Z474,Z474⟩,(R Z1583 u93 93),Z2436,Z3568⟩,⟨(R Z814 u49 49),Z1860,Z2765,Z3805⟩,⟨(R u7 Z1120 7),(R u57 Z2072 57),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3934⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4031 u76 76),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u29 Z1445 29),Z2346,Z3331⟩,⟨⟨(R u29 Z599 29),Z4132,(R u29 Z599 29),(R u29 Z599 29)⟩,Z1637,Z2482,Z3619⟩,⟨Z900,(R u70 Z1940 70),Z2810,Z3854⟩,⟨Z1186,Z2161,(R (R Z3181 u58 58) u64 64),Z3954⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4051,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1494,Z2372,Z3386⟩,⟨⟨(R u70 Z670 70),(R Z4151 u114 114),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1716,(R u115 Z2630 115),Z3670⟩,⟨Z990,(R u7 Z1978 7),(R (R Z2880 u52 52) u64 64),Z3880⟩,⟨(R u57 Z1232 57),Z2237,Z3231,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3998,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u28 Z1376 28),Z2278,Z3295⟩,⟨⟨Z425,Z4076,Z425,Z425⟩,(R u29 Z1549 29),(R u107 Z2415 107),Z3501⟩,⟨Z739,Z1828,(R Z2721 u49 49),Z3760⟩,⟨(R u6 Z1076 6),Z2040,(R u57 Z2922 57),Z3916⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4016 u76 76),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u28 Z1392 28),Z2331,Z3312⟩,⟨⟨(R u107 Z513 107),Z4109,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u28 Z1604 28),(R Z2456 u64 64),Z3581⟩,⟨Z854,(R Z1875 u5 5),Z2770,Z3824⟩,⟨(R u71 Z1144 71),Z2117,(R u57 Z3110 57),Z3938⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4036,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u29 Z1453 29),Z2358,Z3339⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z4137,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,(R u1 Z1647 1),Z2486,Z3635⟩,⟨Z929,(R u70 Z1947 70),Z2821,Z3861⟩,⟨Z1196,(R (R Z2168 u105 105) u122 122),Z3198,Z3958⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4056 u114 114),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1519,Z2378,Z3425⟩,⟨⟨(R u70 Z677 70),(R Z4160 u117 117),(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1742 u97 97) u114 114),(R u115 Z2639 115),Z3707⟩,⟨(R Z1002 u92 92),(R u71 Z1997 71),(R (R Z2884 u52 52) u64 64),Z3884⟩,⟨(R Z1294 u58 58),Z2241,(R Z3235 u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4002 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u28 Z1380 28),Z2294,Z3299⟩,⟨⟨Z437,Z4094,Z437,Z437⟩,Z1566,(R u107 Z2420 107),Z3519⟩,⟨Z755,Z1839,Z2753,Z3775⟩,⟨(R u70 Z1097 70),Z2049,(R u57 Z3000 57),Z3924⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4021 u76 76),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u28 Z1400 28),Z2335,Z3316⟩,⟨⟨Z538,Z4114,Z538,Z538⟩,Z1622,(R Z2461 u64 64),Z3593⟩,⟨Z863,(R (R (R Z1904 u69 69) u97 97) u117 117),(R (R Z2800 u114 114) u117 117),Z3829⟩,⟨(R u71 Z1156 71),(R Z2138 u58 58),(R u57 Z3117 57),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4041 u114 114),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u29 Z1483 29),Z2362,Z3373⟩,⟨⟨(R u6 Z641 6),(R Z4142 u117 117),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1695,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3651⟩,⟨Z951,Z1952,(R u115 Z2839 115),Z3868⟩,⟨Z1204,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z3207 u122 122) u125 125),Z3964⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4061,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1525,Z2382,Z3445⟩,⟨⟨(R u7 Z695 7),Z4164,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1747,(R u115 Z2680 115),Z3713⟩,⟨(R u29 Z1013 29),(R u71 Z2003 71),Z2889,Z3902⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),(R u107 Z2250 107),Z3246,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1348,(R u107 Z2257 107),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u1 Z379 1),Z4068,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1534,Z2396,Z3472⟩,⟨(R u71 Z721 71),(R u115 (R u107 Z1789 107) 115),Z2691,Z3735⟩,⟨Z1057,Z2019,Z2907,Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4009,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u28 Z1385 28),(R (R Z2323 u105 105) u125 125),Z3304⟩,⟨⟨(R Z468 u76 76),Z4100,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1579,(R u107 Z2427 107),Z3550⟩,⟨(R Z786 u76 76),Z1850,Z2759,Z3783⟩,⟨Z1105,Z2061,Z3095,Z3931⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4028 u76 76),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u29 Z1439 29),Z2342,Z3321⟩,⟨⟨Z587,Z4120,Z587,Z587⟩,(R Z1634 u92 92),Z2472,Z3615⟩,⟨(R (R Z895 u81 81) u114 114),(R u6 Z1923 6),Z2806,Z3837⟩,⟨Z1178,Z2154,Z3158,Z3949⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4047,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u29 Z1488 29),Z2368,Z3382⟩,⟨⟨(R u70 Z664 70),(R (R Z4148 u114 114) u117 117),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1705,(R u115 (R u113 Z2624 113) 115),Z3661⟩,⟨(R Z974 u52 52),(R u7 Z1971 7),(R Z2856 u117 117),Z3877⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2234,Z3228,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3993,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2266,Z3292⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4073,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1541,Z2411,Z3491⟩,⟨(R u71 Z729 71),(R Z1823 u52 52),Z2703,Z3757⟩,⟨(R u6 Z1069 6),Z2033,Z2911,Z3913⟩⟩,⟨⟨⟨Z163,Z4013,Z163,Z163⟩,(R u28 Z1389 28),(R (R Z2328 u105 105) u125 125),Z3308⟩,⟨⟨(R Z496 u43 43),Z4105,(R Z496 u43 43),(R Z496 u43 43)⟩,(R Z1584 u93 93),Z2437,Z3570⟩,⟨Z845,Z1866,Z2766,Z3806⟩,⟨(R u7 Z1126 7),(R u57 Z2074 57),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3935⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4032,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u29 Z1450 29),Z2348,Z3333⟩,⟨⟨(R Z602 u5 5),(R Z4133 u114 114),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1638 u92 92),Z2483,Z3620⟩,⟨(R Z921 u51 51),(R u70 Z1941 70),Z2814,Z3858⟩,⟨Z1189,(R (R Z2164 u105 105) u122 122),(R Z3182 u64 64),Z3955⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4052,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1497,Z2374,Z3388⟩,⟨⟨(R u70 Z673 70),(R Z4152 u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1718,(R u115 (R u113 Z2632 113) 115),Z3689⟩,⟨(R Z998 u92 92),(R u71 Z1988 71),(R (R Z2881 u52 52) u64 64),Z3881⟩,⟨(R u57 (R u29 Z1234 29) 57),Z2238,(R Z3232 u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3999,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u28 Z1377 28),Z2281,Z3296⟩,⟨⟨Z428,Z4090,Z428,Z428⟩,(R u29 Z1550 29),Z2416,Z3509⟩,⟨Z746,Z1832,(R Z2722 u49 49),Z3761⟩,⟨(R u6 Z1077 6),Z2043,(R u57 Z2924 57),Z3918⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4017 u76 76),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u28 Z1393 28),Z2332,Z3313⟩,⟨⟨(R u107 Z516 107),Z4110,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1611 u64 64),(R Z2458 u64 64),Z3583⟩,⟨Z856,Z1880,Z2771,Z3826⟩,⟨(R u71 Z1146 71),Z2121,(R u57 Z3111 57),Z3940⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4037,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u29 Z1454 29),Z2359,Z3341⟩,⟨⟨Z633,Z4138,Z633,Z633⟩,(R u1 Z1658 1),Z2487,Z3642⟩,⟨(R u115 Z931 115),(R u70 Z1949 70),(R Z2829 u51 51),Z3862⟩,⟨Z1198,(R u107 Z2201 107),Z3204,Z3961⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4058 u117 117),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1520,Z2379,Z3434⟩,⟨⟨(R u70 Z679 70),(R Z4161 u117 117),(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1743 u97 97) u114 114),(R (R u115 Z2645 115) u123 123),Z3708⟩,⟨(R Z1003 u92 92),(R u71 Z1999 71),(R (R Z2885 u52 52) u64 64),Z3885⟩,⟨Z1312,Z2242,(R Z3236 u64 64),(R Z3979 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4005 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u28 Z1381 28),Z2297,Z3300⟩,⟨⟨Z440,(R Z4095 u114 114),Z440,Z440⟩,Z1567,(R u107 Z2421 107),Z3524⟩,⟨Z758,Z1846,Z2754,Z3776⟩,⟨(R u70 Z1099 70),Z2051,(R u57 Z3003 57),(R Z3925 u114 114)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4023 u76 76),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u29 Z1430 29),Z2336,Z3317⟩,⟨⟨(R u28 Z539 28),Z4115,(R u28 Z539 28),(R u28 Z539 28)⟩,Z1623,Z2462,Z3594⟩,⟨Z866,(R u6 Z1914 6),(R (R Z2801 u114 114) u117 117),Z3830⟩,⟨Z1163,(R Z2140 u58 58),(R u57 (R u29 Z3118 29) 57),Z3945⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4043 u117 117),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u29 Z1484 29),Z2363,Z3375⟩,⟨⟨(R u6 Z644 6),Z4143,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1696,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3653⟩,⟨(R u28 Z959 28),Z1958,Z2840,Z3873⟩,⟨Z1207,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R Z3209 u122 122) u125 125),(R Z3965 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4062,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1526,Z2385,Z3446⟩,⟨⟨(R u7 Z701 7),Z4165,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1772 u43 43) u51 51),(R u115 Z2681 115),Z3715⟩,⟨(R u29 Z1019 29),(R u71 Z2004 71),Z2898,(R Z3903 u76 76)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),(R u107 Z2251 107),Z3247,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1365,Z2260,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z396 65),Z4069,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u29 Z1535 29),Z2398,Z3479⟩,⟨(R u71 Z723 71),Z1799,Z2692,Z3737⟩,⟨(R u6 Z1060 6),Z2022,Z2908,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 Z1386 28),(R Z2324 u105 105),Z3305⟩,⟨⟨(R Z469 u76 76),Z4101,(R Z469 u76 76),(R Z469 u76 76)⟩,(R Z1581 u93 93),Z2432,Z3551⟩,⟨(R Z787 u76 76),Z1851,Z2760,Z3801⟩,⟨(R u7 Z1113 7),Z2063,(R (R Z3099 u122 122) u123 123),Z3932⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4029 u76 76),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u29 Z1440 29),Z2343,Z3327⟩,⟨⟨(R u29 Z590 29),Z4121,(R u29 Z590 29),(R u29 Z590 29)⟩,(R Z1635 u92 92),Z2473,Z3616⟩,⟨(R (R Z896 u81 81) u114 114),(R u70 Z1935 70),Z2808,Z3839⟩,⟨Z1181,Z2156,(R (R Z3179 u58 58) u64 64),Z3950⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4048,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u29 Z1490 29),Z2369,Z3384⟩,⟨⟨(R u70 Z667 70),(R Z4149 u114 114),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1707,(R u115 Z2626 115),Z3663⟩,⟨Z978,(R u7 Z1974 7),Z2859,Z3878⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2235,Z3229,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3994,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1373 u92 92) u123 123),(R Z2275 u76 76),Z3293⟩,⟨⟨Z421,Z4074,Z421,Z421⟩,Z1544,(R u107 Z2413 107),Z3496⟩,⟨(R u71 Z730 71),(R Z1824 u52 52),Z2704,Z3758⟩,⟨(R u6 Z1071 6),Z2034,(R u57 Z2919 57),Z3914⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4014,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u28 Z1390 28),Z2329,Z3309⟩,⟨⟨(R Z500 u43 43),(R Z4106 u114 114),(R Z500 u43 43),(R Z500 u43 43)⟩,(R Z1586 u93 93),Z2440,Z3572⟩,⟨Z847,Z1869,Z2767,Z3809⟩,⟨(R u7 Z1130 7),(R u57 Z2081 57),(R (R Z3103 u92 92) u123 123),Z3936⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4033,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u29 Z1451 29),Z2356,Z3335⟩,⟨⟨Z619,(R Z4135 u117 117),Z619,Z619⟩,(R Z1639 u92 92),Z2484,Z3625⟩,⟨(R Z923 u51 51),(R u70 Z1944 70),Z2815,Z3859⟩,⟨Z1193,(R (R Z2166 u105 105) u122 122),(R Z3183 u58 58),Z3956⟩⟩,⟨⟨⟨Z315,Z4054,Z315,Z315⟩,Z1500,Z2376,Z3390⟩,⟨⟨(R u70 Z674 70),(R Z4158 u117 117),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1730,(R u115 (R u113 Z2633 113) 115),Z3690⟩,⟨(R Z999 u92 92),(R u71 Z1991 71),(R Z2882 u52 52),Z3882⟩,⟨(R u57 (R u29 Z1235 29) 57),Z2239,(R Z3233 u64 64),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4000,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u28 Z1378 28),Z2285,Z3297⟩,⟨⟨Z431,Z4091,Z431,Z431⟩,Z1553,Z2418,Z3510⟩,⟨Z751,Z1836,(R Z2725 u49 49),Z3762⟩,⟨Z1079,Z2045,(R u57 Z2928 57),Z3921⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4019 u76 76),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u28 Z1394 28),Z2333,Z3314⟩,⟨⟨(R u107 Z519 107),Z4111,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1616,(R Z2459 u64 64),Z3589⟩,⟨Z858,(R (R (R Z1901 u69 69) u97 97) u117 117),Z2793,Z3827⟩,⟨(R u71 Z1153 71),Z2122,(R u57 (R u29 Z3112 29) 57),Z3942⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4039,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1481,Z2360,Z3353⟩,⟨⟨(R u6 Z635 6),Z4139,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1661 u49 49),Z2560,Z3644⟩,⟨(R u115 Z933 115),(R u70 Z1950 70),(R u115 Z2837 115),Z3863⟩,⟨Z1200,(R u107 Z2203 107),(R (R Z3205 u122 122) u125 125),Z3962⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4059,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1522,Z2380,Z3441⟩,⟨⟨Z686,Z4162,Z686,Z686⟩,(R (R Z1744 u97 97) u114 114),(R u115 Z2678 115),Z3710⟩,⟨(R u29 Z1006 29),(R u71 Z2000 71),Z2887,Z3886⟩,⟨(R (R Z1316 u89 89) u92 92),Z2243,Z3237,(R Z3980 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4006 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u28 Z1382 28),Z2299,Z3301⟩,⟨⟨Z453,(R Z4097 u117 117),Z453,Z453⟩,Z1569,Z2422,Z3531⟩,⟨Z760,Z1847,Z2755,Z3778⟩,⟨(R u70 Z1100 70),Z2054,(R u57 Z3012 57),(R Z3926 u114 114)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4024 u76 76),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u29 Z1433 29),Z2339,Z3318⟩,⟨⟨Z549,(R Z4116 u114 114),Z549,Z549⟩,Z1627,Z2463,Z3595⟩,⟨Z868,(R u6 Z1915 6),(R (R Z2802 u114 114) u117 117),Z3831⟩,⟨Z1170,(R Z2141 u58 58),(R u57 Z3122 57),Z3946⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4044,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u29 Z1485 29),Z2365,Z3376⟩,⟨⟨(R u6 Z647 6),Z4144,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1698,(R (R Z2566 u49 49) u58 58),Z3654⟩,⟨(R u28 Z962 28),(R u7 Z1962 7),Z2841,Z3874⟩,⟨Z1210,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R Z3210 u122 122),(R Z3966 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4064,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1528 u93 93),Z2386,Z3456⟩,⟨⟨(R u7 Z706 7),Z4166,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u107 Z1777 107),(R u115 Z2682 115),Z3725⟩,⟨(R u29 Z1022 29),Z2005,Z2901,(R Z3904 u76 76)⟩,⟨(R (R Z1320 u89 89) u122 122),(R u107 Z2252 107),Z3257,Z3984⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475463 ok2475463)
