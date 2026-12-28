import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1866941 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109963242962996) (lf 155653) (lf 155653)) (lf 102815948431523) (lf 13758980293) (lf 210015244501054)) (node (node (lf 1450129) (lf 16644784218) (lf 1450129) (lf 1450129)) (lf 1387139475112755220) (lf 48934106603545) (lf 3211559)) (node (lf 119307280507017) (lf 1548349) (lf 778329) (lf 3424613)) (node (lf 11476967587) (lf 14161600707) (lf 110016382146554406048989228) (lf 12483354682))) (node (node (node (lf 1122437) (lf 12214632502) (lf 1122437) (lf 1122437)) (lf 8707709976289488486564) (lf 16040845519) (lf 141304291885304)) (node (node (lf 29139004497941) (lf 16912449642) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579666835849238) (lf 977398781112287384) (lf 3506485)) (node (lf 120409073868947) (lf 103916399665325) (lf 13134568226422339960868) (lf 3416479)) (node (lf 774711505958748292) (lf 47833655337027) (lf 69826438324303) (lf 10200743953))) (node (node (node (lf 110512261243017) (lf 139650460008506) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 14295916691) (lf 3383707)) (node (lf 7822230220957683957892) (lf 31339772813337) (lf 1024091) (lf 3473729)) (node (lf 6375612447) (lf 4228309023) (lf 62129454227529) (lf 10201636888)) (node (lf 127005338443943) (lf 8486466157489704943750) (lf 13577312605488510795824) (lf 17046683665))) (node (node (node (lf 385055) (lf 131955623329876) (lf 385055) (lf 385055)) (lf 1080961229026328720) (lf 1540282755513507862) (lf 3277077)) (node (lf 118209782145171) (lf 833265998702641304) (lf 69825364451415) (lf 3490133)) (node (lf 14966841503) (lf 1144019321196298414) (lf 7449976939) (lf 15435874309)) (node (lf 89464347826477860678565896) (lf 128107668906181) (lf 136904835801273) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 12080414772) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 15906480325) (lf 141304358887615)) (node (node (lf 1812127763) (lf 868452) (lf 1812127763) (lf 1812127763)) (lf 103915996995749) (lf 5973385289) (lf 3424553)) (node (lf 7969822186296669536392) (lf 8389107771) (lf 663585) (lf 3375473)) (node (lf 801734203301724323) (lf 55530236715075) (lf 138554573168812) (lf 14362402902))) (node (node (node (lf 73735) (lf 16644489270) (lf 73735) (lf 73735)) (lf 4228259887) (lf 7583965263) (lf 3187075)) (node (node (lf 83418980840616371454885892) (lf 139654083887216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11437260579666835849238) (lf 122610245066955) (lf 3424567)) (node (lf 1946378261) (lf 139100906021021) (lf 131407277777063) (lf 3539325)) (node (lf 1368103) (lf 56630687883331) (lf 132507192058063) (lf 12214255633))) (node (node (node (lf 237585) (lf 13422592072) (lf 237585) (lf 237585)) (lf 8781505959783715651750) (lf 14698569923) (lf 3195149)) (node (lf 47830836387863) (lf 3825639465) (lf 1024085) (lf 3342663)) (node (lf 4228112407) (lf 69823216705591) (lf 136905372803303) (lf 12214255621)) (node (lf 127005875298467) (lf 99135754527527676485877828) (lf 141303419363505) (lf 102264782405656))) (node (node (node (lf 1433735) (lf 119861129461846) (lf 1433735) (lf 1433735)) (lf 12148170915) (lf 122610110881991) (lf 3408153)) (node (lf 7896026202252887867526) (lf 1414163272302936090) (lf 122610245099727) (lf 3539287)) (node (lf 2214846489) (lf 4228358193) (lf 13355938164705535279146) (lf 16107044869)) (node (lf 101716168335497) (lf 8560262138234951729288) (lf 136904768684216) (lf 116559507521576)))) (node (node (node (node (lf 1597587) (lf 16644472884) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 14027448519) (lf 140754603065534)) (node (node (lf 12013707411) (lf 17046683748) (lf 12013707411) (lf 12013707411)) (lf 103916265447573) (lf 136903762043093) (lf 3195179)) (node (lf 50031738724379) (lf 68723570860077) (lf 876645) (lf 3482023)) (node (lf 29140078370853) (lf 117111478853827) (lf 62129856929895) (lf 15436144742))) (node (node (node (lf 1122439) (lf 116560715481146) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 132505178595529) (lf 3252619)) (node (lf 117108525670547) (lf 855785096552530086) (lf 122060489244874) (lf 3359035)) (node (lf 10805813403) (lf 1135011022429847708) (lf 130857454854310) (lf 3441023)) (node (lf 56628540153895) (lf 127007486189767) (lf 140203773452495) (lf 14630469649))) (node (node (node (lf 1286289) (lf 16644636744) (lf 1286289) (lf 1286289)) (lf 7583703087) (lf 119311307530389) (lf 3162383)) (node (lf 84022336846697872777953286) (lf 101717107974313) (lf 1826911) (lf 3490121)) (node (lf 10805829783) (lf 105015911309487) (lf 136904835915945) (lf 13422362629)) (node (lf 1384489) (lf 99135754527527676485861384) (lf 9445818464107209818288) (lf 119856968712216))) (node (node (node (lf 1695919) (lf 131955757547606) (lf 1695919) (lf 1695919)) (lf 12282388627) (lf 999917878962176198) (lf 3522841)) (node (lf 18143619768341) (lf 103916399583387) (lf 140202699612319) (lf 3408225)) (node (lf 88521290514576) (lf 1441185969377509408) (lf 62129722712141) (lf 17046683653)) (node (lf 8560081976655523119240) (lf 58829979639883) (lf 17181941996) (lf 126455112319016)))) (node (node (node (node (lf 73733) (lf 109963377180726) (lf 73733) (lf 73733)) (lf 15906250925) (lf 14966972619) (lf 141304359002361)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828761849185206420) (lf 136903762043033) (lf 3375413)) (node (lf 120409073885339) (lf 8389107757) (lf 876611) (lf 3187075)) (node (lf 95119098552483) (lf 954873085387358340) (lf 69826572574823) (lf 16107233392))) (node (node (node (lf 1122313) (lf 126456320278586) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 1080978823360086160) (lf 3449251)) (node (lf 117110136316053) (lf 855784546461073558) (lf 120410617757850) (lf 3350935)) (node (lf 12684894365) (lf 4228341807) (lf 130857387475110) (lf 57349)) (node (lf 88859811120685952352403462) (lf 127008023044291) (lf 1974385) (lf 1187946))) (node (node (node (lf 918828892453732484) (lf 119860995244116) (lf 918828892453732484) (lf 918828892453732484)) (lf 91882494582086001678942224) (lf 117112082825364) (lf 3293455)) (node (lf 100615985504407) (lf 136901614297241) (lf 8523604055) (lf 3375445)) (node (lf 12819095707) (lf 140200551866527) (lf 136904835670185) (lf 14362386518)) (node (lf 89462576903014139050622984) (lf 114912455614601) (lf 1720498) (lf 131951596797976))) (node (node (node (lf 401425) (lf 14630551642) (lf 401425) (lf 401425)) (lf 1482805) (lf 999917328870719638) (lf 3277083)) (node (lf 84628054252200188107210760) (lf 855787295844221082) (lf 1004422578034032798) (lf 3514795)) (node (lf 2886000675) (lf 581699) (lf 62129722662989) (lf 11275395112)) (node (lf 58827831894059) (lf 113263389532354) (lf 2089087) (lf 138549740404776))))) (node (node (node (node (node (lf 286725) (lf 116560312827956) (lf 286725) (lf 286725)) (lf 102816082649251) (lf 15906480331) (lf 1720444884026638398)) (node (node (lf 1712273) (lf 138553095848026) (lf 1712273) (lf 1712273)) (lf 1387141674136010772) (lf 5973401673) (lf 3227943)) (node (lf 6789122479188201341064) (lf 4094124085) (lf 778321) (lf 3457387)) (node (lf 12013838499) (lf 14161633475) (lf 139104396091597) (lf 13422878792))) (node (node (node (lf 1220741) (lf 126456051843126) (lf 1220741) (lf 1220741)) (lf 1433647) (lf 8781650092566125297862) (lf 141304291885296)) (node (node (lf 46732801155093) (lf 17046683754) (lf 46732801155093) (lf 46732801155093)) (lf 1396149973103861798) (lf 1794139) (lf 3522869)) (node (lf 837756402579759250) (lf 103916399665309) (lf 1892455) (lf 3441021)) (node (lf 810740302977712260) (lf 47834058006599) (lf 69826438324271) (lf 10201735192))) (node (node (node (lf 6198790635083801870468) (lf 116561655005256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 14698602707) (lf 3211529)) (node (lf 1237015) (lf 3825655849) (lf 745501) (lf 3506497)) (node (lf 2080595991) (lf 8523341879) (lf 62129454227497) (lf 11274616837)) (node (lf 127005875314855) (lf 1646665) (lf 13577312605488242360368) (lf 92369177608216))) (node (node (node (lf 647199) (lf 16644735060) (lf 647199) (lf 647199)) (lf 1080961228892078224) (lf 1540279456911376406) (lf 3211543)) (node (lf 118209782210711) (lf 1531963) (lf 52232909938719) (lf 3359063)) (node (lf 8191210140627843104918) (lf 1144019321196298398) (lf 7315742763) (lf 15436128358)) (node (lf 128104447402149) (lf 128106595131529) (lf 140754200363224) (lf 100066832859176)))) (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 1062963875027697860) (lf 141304358756543)) (node (node (lf 1234000593027235859) (lf 16107044964) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 103915996995733) (lf 5973385241) (lf 3457321)) (node (lf 7969822190145161576584) (lf 33539064504365) (lf 5973352481) (lf 3408241)) (node (lf 1351717) (lf 55530505150531) (lf 131957301805228) (lf 14630469639))) (node (node (node (lf 188423) (lf 138550679928886) (lf 188423) (lf 188423)) (lf 7449485359) (lf 7583965261) (lf 3195139)) (node (node (lf 83418980840616371656237060) (lf 16913465468) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 105015777091751) (lf 122610245066907) (lf 3473719)) (node (lf 4093911069) (lf 139100905971885) (lf 128108608413863) (lf 3359103)) (node (lf 30239321546787) (lf 56630687948871) (lf 132507192058031) (lf 12215001142))) (node (node (node (lf 368657) (lf 126457259802696) (lf 368657) (lf 368657)) (lf 1450033) (lf 14698569875) (lf 3244301)) (node (lf 47832447000599) (lf 3825639449) (lf 696349) (lf 3375433)) (node (lf 6375858207) (lf 69823216705583) (lf 132506789404873) (lf 12214902838)) (node (lf 127005875364007) (lf 99135164195684672269221896) (lf 9445818464107210014928) (lf 109961363914776))) (node (node (node (lf 1695879) (lf 14362116182) (lf 1695879) (lf 1695879)) (lf 12148170899) (lf 122610110881943) (lf 3424537)) (node (lf 7896026205551489900678) (lf 1414164371814563866) (lf 140202699612375) (lf 3440987)) (node (lf 270367) (lf 4228259873) (lf 1941613) (lf 16107217008)) (node (lf 128105521160359) (lf 8560262142083443769480) (lf 2072701) (lf 117659019165736)))) (node (node (node (node (lf 1597603) (lf 138550545711156) (lf 1597603) (lf 1597603)) (lf 15906218155) (lf 14966989007) (lf 140754602934462)) (node (node (lf 10403111059) (lf 15435907174) (lf 10403111059) (lf 10403111059)) (lf 103915996881045) (lf 119311441764505) (lf 3260715)) (node (lf 50031738740763) (lf 4094074925) (lf 827459) (lf 3539313)) (node (lf 55528894308389) (lf 117111747289283) (lf 69826572574827) (lf 868359))) (node (node (node (lf 1237127) (lf 117660227125306) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 132505178579145) (lf 3260675)) (node (lf 117110136283283) (lf 855785096552530070) (lf 999919527894007962) (lf 3391803)) (node (lf 10537361557) (lf 1135011022027194524) (lf 1071984270166769830) (lf 3473791)) (node (lf 56628540137507) (lf 127008023060679) (lf 140203773452463) (lf 819217))) (node (node (node (lf 1417373) (lf 138551887888456) (lf 1417373) (lf 1417373)) (lf 3288703017) (lf 118761551708356) (lf 3211535)) (node (lf 84023517438318590189256710) (lf 101717107974297) (lf 6376087639) (lf 3539273)) (node (lf 12819112095) (lf 105015911309471) (lf 128108608430249) (lf 13422862408)) (node (lf 26940786663461) (lf 114912455614661) (lf 9445818464106941382832) (lf 10201366552))) (node (node (node (lf 927837191354318982) (lf 16644751446) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550824099) (lf 999917878962176150) (lf 3162395)) (node (lf 84628054144109948558278664) (lf 105015911276699) (lf 140202699579599) (lf 3440993)) (node (lf 88521156264080) (lf 1441184869865881632) (lf 68726792478821) (lf 10200743943)) (node (lf 8560118005452542083208) (lf 120410416455883) (lf 140754468831420) (lf 11275157544)))) (node (node (node (node (lf 172037) (lf 116560447045686) (lf 172037) (lf 172037)) (lf 12684992677) (lf 16040714443) (lf 141304359002353)) (node (node (lf 1220629) (lf 139653412798566) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 136903762026697) (lf 3391797)) (node (lf 102815008776339) (lf 8389107741) (lf 876579) (lf 3219847)) (node (lf 99517145063587) (lf 954875284410613892) (lf 69826572574799) (lf 2031623))) (node (node (node (lf 40134926082057) (lf 12483117114) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 14430150867) (lf 3482023)) (node (lf 117110136348821) (lf 1515577) (lf 999919527894007962) (lf 3375425)) (node (lf 12684861589) (lf 4228341791) (lf 1908841) (lf 1105925)) (node (lf 100616656707747) (lf 127008023109831) (lf 62129856946225) (lf 16107044881))) (node (node (node (lf 253969) (lf 14227898452) (lf 253969) (lf 253969)) (lf 97318524526761) (lf 118761551593620) (lf 3424531)) (node (lf 118208171548823) (lf 136901614280873) (lf 6376054815) (lf 3391829)) (node (lf 14966579355) (lf 140200551833775) (lf 1117024664621465800) (lf 14630469637)) (node (lf 89464347826477860678582308) (lf 119310502125705) (lf 141303956185305) (lf 16644243480))) (node (node (node (lf 663569) (lf 126458467762266) (lf 663569) (lf 663569)) (lf 11363464596172608667668) (lf 1777753) (lf 3408159)) (node (lf 84628054252200188107194376) (lf 855787295844155546) (lf 1144036915530088606) (lf 3539297)) (node (lf 319523) (lf 13356277955) (lf 62129722662957) (lf 12080021511)) (node (lf 58827831861283) (lf 1679437) (lf 69826438225983) (lf 139649252048936))))) (node (node (node (node (node (lf 155655) (lf 117659824472116) (lf 155655) (lf 155655)) (lf 95669055742114) (lf 14027432133) (lf 1720444884026638398)) (node (node (lf 1543675923) (lf 139652607492186) (lf 1543675923) (lf 1543675923)) (lf 103916265447603) (lf 5973401625) (lf 3309863)) (node (lf 7969714099905612644488) (lf 4094124077) (lf 778273) (lf 3309933)) (node (lf 11476983971) (lf 945866985711370435) (lf 139104396091565) (lf 14227767303))) (node (node (node (lf 1351813) (lf 12214681654) (lf 1351813) (lf 1351813)) (lf 3288719403) (lf 1712209) (lf 141304291852528)) (node (node (lf 46732801187861) (lf 16644964464) (lf 46732801187861) (lf 46732801187861)) (lf 1396149973103861782) (lf 6376087579) (lf 3359031)) (node (lf 981871590655615122) (lf 139100906021045) (lf 6912794663) (lf 3473789)) (node (lf 810742502000967812) (lf 56630687899719) (lf 69826438291535) (lf 11274616849))) (node (node (node (lf 7379382255801213173892) (lf 117661166649416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 14430134467) (lf 3227913)) (node (lf 30238247673875) (lf 3825655833) (lf 8389353557) (lf 3522881)) (node (lf 4228112411) (lf 8523341871) (lf 57731139051561) (lf 11275378728)) (node (lf 100617059360931) (lf 40136939708425) (lf 13577312604388730732592) (lf 98966247473176))) (node (node (node (lf 9961593105864873607174) (lf 138552693194836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282405043) (lf 12617996333166656798742) (lf 3227927)) (node (lf 6715326495144419672198) (lf 1414164371881812010) (lf 69825364451407) (lf 3424599)) (node (lf 1318945) (lf 1144019321196232862) (lf 7449960523) (lf 868357)) (node (lf 101716705222823) (lf 8560262142083443769540) (lf 140754200363192) (lf 102265856147496)))) (node (node (node (node (lf 1597575) (lf 12080463924) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 7449862223) (lf 140203773386943)) (node (node (lf 10134659219) (lf 2031716) (lf 10134659219) (lf 10134659219)) (lf 99517816152213) (lf 5973286937) (lf 3506473)) (node (lf 7969822190145161560200) (lf 33539064504349) (lf 1585318751787155488) (lf 3441009)) (node (lf 29139809902627) (lf 55530505183301) (lf 138554371571884) (lf 819207))) (node (node (node (lf 319495) (lf 139650191573046) (lf 319495) (lf 319495)) (lf 3154468903) (lf 7583965257) (lf 3219847)) (node (node (lf 99516071190675) (lf 17047683198) (lf 99516071190675) (lf 99516071190675)) (lf 101717107859607) (lf 122610245001371) (lf 3506487)) (node (lf 270365) (lf 139100905971869) (lf 131407143297191) (lf 3383707)) (node (lf 30239724216359) (lf 98531217821735768159698950) (lf 140203907735759) (lf 14227767313))) (node (node (node (lf 630801) (lf 13422641224) (lf 630801) (lf 630801)) (lf 3288719401) (lf 1744981) (lf 3260685)) (node (lf 47832446984211) (lf 31339638497305) (lf 1024077) (lf 3424585)) (node (lf 86441664369572614550798358) (lf 69823216705567) (lf 132506789404841) (lf 12482723845)) (node (lf 6715398561535624495238) (lf 99135754527523827993837576) (lf 9445818464107210014896) (lf 116558433779736))) (node (node (node (lf 1433759) (lf 126458199326806) (lf 1433759) (lf 1433759)) (lf 12550856883) (lf 122609976631495) (lf 3473689)) (node (lf 7896026205551422750854) (lf 105016045559963) (lf 122610245099679) (lf 3318163)) (node (lf 270365) (lf 1441185969646010416) (lf 62129722712165) (lf 2031621)) (node (lf 128104447402121) (lf 8560262142083443753096) (lf 208915598770236) (lf 119858042454056)))) (node (node (node (node (lf 873787397950718084) (lf 139650057355316) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 16040730831) (lf 1153061708313116862)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 846777897163571364) (lf 136903762043081) (lf 3309867)) (node (lf 50031738707987) (lf 4094074909) (lf 827427) (lf 3252619)) (node (lf 55528894341157) (lf 117111747322053) (lf 62129856929871) (lf 1106026))) (node (node (node (lf 1368199) (lf 119859250413626) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 941365585509941392) (lf 3326211)) (node (lf 99516339658901) (lf 828762948696850582) (lf 122060489244826) (lf 3440955)) (node (lf 12684861595) (lf 1564735) (lf 127558852591782) (lf 3506559)) (node (lf 56628540203047) (lf 118211393151171) (lf 1080995317645164718) (lf 1187940))) (node (node (node (lf 1679517) (lf 139651399532616) (lf 1679517) (lf 1679517)) (lf 7583703085) (lf 118761551708308) (lf 3244303)) (node (lf 84023517546408279781031942) (lf 136901614297269) (lf 8523604059) (lf 3440975)) (node (lf 14966595743) (lf 140200551866551) (lf 136905372803273) (lf 14227767301)) (node (lf 26940786663433) (lf 128106595147973) (lf 9445818463007429755056) (lf 126454038577176))) (node (node (node (lf 139273) (lf 138552827412566) (lf 139273) (lf 139273)) (lf 12550824083) (lf 972895731106496662) (lf 3195163)) (node (lf 84628054252200188107210772) (lf 105015911211163) (lf 140202699579551) (lf 3473761)) (node (lf 1335331) (lf 1597507) (lf 68726792478765) (lf 10201653272)) (node (lf 8560118009301034123400) (lf 120410282221763) (lf 17181941948) (lf 131952670539816)))) (node (node (node (node (lf 303109) (lf 117659958689846) (lf 303109) (lf 303109)) (lf 15906218149) (lf 14966972615) (lf 141304358969585)) (node (node (lf 29138736029715) (lf 16107044970) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163456660) (lf 136903762026649) (lf 3424565)) (node (lf 120407194820755) (lf 68723570810925) (lf 6778560549) (lf 3375485)) (node (lf 99517413499043) (lf 954875284611965060) (lf 69826572574767) (lf 16912449543))) (node (node (node (lf 79791760533807327459983364) (lf 131953878499386) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745452199) (lf 14698586323) (lf 3514795)) (node (lf 6641530511650192507012) (lf 3825655861) (lf 745557) (lf 3408193)) (node (lf 2214846491) (lf 8523341883) (lf 57731273498665) (lf 139269)) (node (lf 127004935774371) (lf 7896134315035445444742) (lf 13577312605488510992464) (lf 2031633))) (node (node (node (lf 385041) (lf 126458065109076) (lf 385041) (lf 385041)) (lf 132503030849705) (lf 1761367) (lf 3178773)) (node (lf 118209782161559) (lf 136901614280857) (lf 8523604047) (lf 3424597)) (node (lf 12819095703) (lf 140200551833759) (lf 1117024664621465768) (lf 819205)) (node (lf 89464347826474012186542088) (lf 128106595147913) (lf 141303956185273) (lf 138548666662936))) (node (node (node (lf 1187977) (lf 14630600794) (lf 1187977) (lf 1187977)) (lf 1387141674337476644) (lf 5973401685) (lf 3522847)) (node (lf 101715094462613) (lf 846779546229620890) (lf 1144036915530023070) (lf 3375461)) (node (lf 352291) (lf 13624713411) (lf 68726792429645) (lf 12214255623)) (node (lf 10994736874783114616866) (lf 663629) (lf 210015244632158) (lf 100067638165556))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 119858847760436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020251173) (lf 15906513101) (lf 141304358887647)) (node (node (lf 1812111379) (lf 15435874404) (lf 1812111379) (lf 1812111379)) (lf 101716973740181) (lf 48934106505241) (lf 3375401)) (node (lf 7969822190145161576596) (lf 4094124061) (lf 6376005665) (lf 3285391)) (node (lf 12013854883) (lf 1613893) (lf 138554573168844) (lf 14362001415))) (node (node (node (lf 1613957) (lf 131953610063926) (lf 1613957) (lf 1613957)) (lf 3288719399) (lf 5436465225) (lf 3162371)) (node (node (lf 83418980732527781374738436) (lf 138554572243056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1396146674501730326) (lf 1558297154224209946) (lf 3408183)) (node (lf 2214830107) (lf 139100906021037) (lf 131407277777095) (lf 3506557)) (node (lf 810742502202318980) (lf 47834057990211) (lf 140203907735783) (lf 12080021521))) (node (node (node (lf 7379454313395251101828) (lf 119860189937736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040583343) (lf 14430134419) (lf 3178765)) (node (lf 30238650343447) (lf 31339772715033) (lf 696397) (lf 3547567)) (node (lf 6375596059) (lf 8523341855) (lf 62129453998121) (lf 12080021509)) (node (lf 127005338427555) (lf 57729259986953) (lf 141303419363537) (lf 100065759117336))) (node (node (node (lf 1302663) (lf 139652204838996) (lf 1302663) (lf 1302663)) (lf 12550840499) (lf 119311441748167) (lf 3375385)) (node (lf 7895918115861830975622) (lf 1414164371881811994) (lf 69825364418591) (lf 3490135)) (node (lf 2214846489) (lf 1144019320927797406) (lf 7449960491) (lf 1089642)) (node (lf 128104984289447) (lf 8560226109437932765320) (lf 140754200232120) (lf 109962437656616)))) (node (node (node (node (lf 1335443) (lf 131953475846196) (lf 1335443) (lf 1335443)) (lf 11611234469) (lf 100949364644900102929465414) (lf 140754603065566)) (node (node (lf 10403094675) (lf 16912449636) (lf 10403094675) (lf 10403094675)) (lf 103916265447589) (lf 119311441764553) (lf 3162411)) (node (lf 1269787) (lf 68723570860085) (lf 843877) (lf 3457393)) (node (lf 55528894275619) (lf 55531042054213) (lf 1957999) (lf 1106020))) (node (node (node (lf 581639) (lf 109963645616186) (lf 581639) (lf 581639)) (lf 4228243499) (lf 101553901283135817486237712) (lf 3227907)) (node (node (lf 117108257235091) (lf 139654889193596) (lf 117108257235091) (lf 117108257235091)) (lf 105015642742935) (lf 120410684874907) (lf 3522871)) (node (lf 4093878293) (lf 851282596235411612) (lf 130857454854342) (lf 3408255)) (node (lf 56628003282983) (lf 127007083520195) (lf 140203907735727) (lf 14362001425))) (node (node (node (lf 9887797121271134814212) (lf 131954818023496) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62125695688745) (lf 1531272257522401300) (lf 3293453)) (node (lf 47832447049751) (lf 3825541145) (lf 1024029) (lf 3457353)) (node (lf 10805829787) (lf 69823216672799) (lf 136904835915977) (lf 12483338298)) (node (lf 8486285992611741450374) (lf 99135754527527676485877768) (lf 8892402629997261095088) (lf 117657945423896))) (node (node (node (lf 1695903) (lf 14362165334) (lf 1695903) (lf 1695903)) (lf 12282388643) (lf 122609976533143) (lf 3490073)) (node (lf 1253401) (lf 103916399648923) (lf 140202699612367) (lf 3375457)) (node (lf 270361) (lf 1441185969646010400) (lf 68727060930667) (lf 16912449541)) (node (lf 8560118009301034123428) (lf 58829979623499) (lf 141304224653501) (lf 11275108392)))) (node (node (node (node (lf 1089541) (lf 102266795671606) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 13893198023) (lf 140203706269886)) (node (node (lf 14161240211) (lf 16644882534) (lf 14161240211) (lf 14161240211)) (lf 846777897163571348) (lf 119311441666201) (lf 3211569)) (node (lf 10404368998033204142098) (lf 8389107765) (lf 876647) (lf 3449251)) (node (lf 88255274378863047984037892) (lf 918844288368394372) (lf 62129856929839) (lf 16107044871))) (node (node (node (lf 1630343) (lf 12483067962) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 1080978823360118928) (lf 3416479)) (node (lf 117108525703317) (lf 855785096552431766) (lf 122060489179290) (lf 3277117)) (node (lf 10805813397) (lf 4228341815) (lf 1071984270166769830) (lf 3539327)) (node (lf 88859811084653856798556166) (lf 127007486173379) (lf 1144046262788145326) (lf 868369))) (node (node (node (lf 1679533) (lf 117661971955796) (lf 1679533) (lf 1679533)) (lf 7583703081) (lf 972894631594852500) (lf 3260687)) (node (lf 100615582834835) (lf 136901614297257) (lf 6376054863) (lf 3211601)) (node (lf 10671579287) (lf 140200551866543) (lf 136905372803241) (lf 14362001413)) (node (lf 57727649128485) (lf 110514274869385) (lf 1728691) (lf 10201415704))) (node (node (node (lf 270353) (lf 139652339056726) (lf 270353) (lf 270353)) (lf 6863008549520194945170) (lf 999917878962077846) (lf 3244315)) (node (lf 84628054252196339615170568) (lf 855787295844221098) (lf 1144036915530088654) (lf 3490145)) (node (lf 2885984291) (lf 4765294659) (lf 68727060930661) (lf 11274616839)) (node (lf 58827831877675) (lf 120410416439491) (lf 16980476092) (lf 16644374568)))) (node (node (node (node (lf 565253) (lf 119858981978166) (lf 565253) (lf 565253)) (lf 15906349229) (lf 16040714439) (lf 141304224751857)) (node (node (lf 46732801122323) (lf 2031722) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 136903761928345) (lf 3473717)) (node (lf 120409073901723) (lf 95509714816837451367415836) (lf 59930162274341) (lf 3391869)) (node (lf 99517413531813) (lf 1630279) (lf 69826438324327) (lf 17046683655))) (node (node (node (lf 79791760605864921497911300) (lf 138550948364346) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226795) (lf 14295916739) (lf 3547567)) (node (lf 7822122132367603810436) (lf 31339772813353) (lf 745549) (lf 3440961)) (node (lf 4228128799) (lf 4228309039) (lf 62129454243913) (lf 10200743941)) (node (lf 100617059377319) (lf 8486430125394151096454) (lf 13577312605488510992432) (lf 16912449553))) (node (node (node (lf 647185) (lf 14227947604) (lf 647185) (lf 647185)) (lf 797232803100295312) (lf 1540282755513507910) (lf 3227925)) (node (lf 118208171532435) (lf 136901614182553) (lf 8523603999) (lf 3473749)) (node (lf 14966579351) (lf 860289795624386718) (lf 1080992019110232232) (lf 1089636)) (node (lf 89464347826477860678582280) (lf 128107132035269) (lf 141303956054201) (lf 139648178307096))) (node (node (node (lf 1319057) (lf 131956025983066) (lf 1319057) (lf 1319057)) (lf 1387141674337476628) (lf 48934106603593) (lf 3227941)) (node (lf 119307280507029) (lf 855786745484361882) (lf 1144036915261587614) (lf 3391845)) (node (lf 11208532131) (lf 13624729795) (lf 68726792429613) (lf 12214919222)) (node (lf 102816082665643) (lf 893005) (lf 210015244632126) (lf 102266661453876))))))
set_option maxRecDepth 524288 in
private def p1866941 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ed63dc85110f69180e19e86028ea30df4200839a8e9b10f425a473d838607d239dc5ab038e14c2320c3bb0c811ce600983b90a5e14d42d581cc8d9f1b3c39c87e70a86212239cc5470a821fba367c6cf11151b96166803b01f51b4643b849110cd1b3e42785450fe910c62d684310ba51a2e1d8852e8d0f169c297468389262442332c7110d9d19062d4852e8c77072415a4639873e14e231bc34912ad18c647e871c8b4b1d74288876489cb13641e6c3430c010da626c8957068b23d422f41e38e2e1b920eec72d0dc507660b2810a800300043b6400386120b9a000c00101961d24061892500050356216850c802f10f42ec40038da2030c00080cb0e920324001816f0036006407d866d0c761a2c36789230e8e252c34383171295000e3a480030bbe05bc00c801b01f619ac31c86bf0cce1904395801712420acc3a3826d12960c0c3a64017866a0dbc4ab87710c320d543b783090e99000e0b78019003603ec336863b0d1619ac31c86f30d7e199c320872b0e92007400b874712960c5c181876f0e9a187c30c826d0ed21dc426c86010a1a17f419a834506d210a42cc82b3000624b200bc01d00322484477826505aa0cd40d485e906de14ec18081dd052a078c3a140018eae030c00082c5059e1d24341874280031d5c36880c30ea20004248875501aa0cd400b8335003a006c00c816f068603ec3a48669124218dc481874681ab12444ac40018ea21d5c36880c3079a1d544ad83350002005e3b884bd120e1d6a000c0c30da21d5c3a8895b02920cd439e80010e720d1419e83430e9a1d2406a826d0566250c16b82b90cca1d1c3a181a90c62076432a864100ca1cac27280170b4a1d8200bc26d05721cec00b81c9117211d429585e292b70f344acc755003600640b780fb0cd618e435f836f09921a1e18085f50edd0f3600d8019079a18ec336895a879b178c29d843b08ea0e7c00f80190d9e0f34343492986f60efa3a8c75701861d444ac84910bbe1d5419a84c90ede18643b8833d06861d34494874892b31d5c06189590ee218643b7895d11d213243aa495d89d613043ad49598ea2052419a875701861cec39e801700021ce419e8343068a1d343a480d504da2484159866505721d1c16b863103521d0c32a81d900ca1904272872b0b4a1d840e488b90bb116962d285fc8ea31d5c36880c3003e006c00c8959092212543aa875102de03ec335866d0c7218ec37986cf099212f43b7875b0c3e110c3b4842d0a1a0f2c268839f08f12566368801f003600644ac87710c3218743b7876902de03ec335866d0c7218ec35f86cf06e20dbc12b83170e861d1c47f89350a761d4421683d092b31d5c36880c312b225743aa495f85aa17a24aec01b003205bc07d86670c821cac25e875b088611cc268860092b31d5c36880c30036006447484d112b2256e0b780fa92b324bc33346d1890a1b424aac12105fd1a2638b86888d0f25543a844e589a213944ac847283b3007400d80190d0e1a640ec836904f524060b0824306c91b463ab80c30da224024acc4430eb524fe2c1893e917722ec34e492585960b3c3a38743124a23ba1d2c3a508bd249e0e185309247007c00e801911de0b540d485e50a76249c0ee89230ea1255e26c860092ab178c2a7890092a713cc4a8c5b10c1d253e1d9852e929b23f4377494b803a006c00c80fb04f6252634d8668928f090c03946d98db21caa4a2c5490bc5250e16a85e692831a6c35e4927803a006429d8559124d1a6e390869a8dff1c8437f493f8b0a0162337c6f90cdd1b46246848b0da124f6300893b8e6218e435482a292731a9449bc72d0d7519ce38c8672926b156447f440d8c0210342ff493386860a8a498c26705f1194e03281170ca619d638d8674925f19043958600925b0b5c0ec874292570c9417c492984da0aca493c1dd0e8524960e1890092470f343a183a503861d82490c26505aa0aca48fc63b0d1524762d386109237105c1fc471f8e421c7a48cc8fd0d31245e24885e8922b12442f348fb8a76178a341c2d711f61d840e18551056a1a0c1dc88b2922712442f14911887611d2487c4950bc52436465869892171354300490989a211ca351c63f0d45241e2758612920b1c84481c69b050124063ae850f0ec11b8622782810dc21be435046db8e421b6a47fc2db0bd123f6396872a91f7143c3ae46838e76005c138826f0029000e39e80030e7206e603281b90caa1c5434148f985ca1ac632086b091ef007400d82808da31d543a8868d876623c231ec68d0c7a1b4247ac6e50e2e1cc2479c39f0a6923c621d848f08e923be13282d5056923b633c86938e0e1a4a475c30f04f923a621d849108e503c639587310c8218e434c86bb0d5209fc1b780f10549238e20f88e291cf16cc20f807291cb06f42a8853491c7091c03948e18c3a183a46fc4030426016246ec4030be1236e2eb82ef096923662d6861b0c1d22fe45f800691af0d6427a861691ab048425a48d381960a92468c6370d3609fa36cc6410db1233e3298649809e18b631686488c4f189c00348cd800e013c31387190c8d232e39686a491930d242ff48c78aee231618b85ec91870ecc23848c187ee0e1245fc0650c561c6c32948bd8ca6019245dc6390e4522e62228447002922de0de8534916b037423a48b3838614d2458c19b0531) (ReplayFast.packedGroup 6 0x13ec03784f68f2301ac03384fe8f1f057c07347898a8622323c1c2690bb101f614b829d04d20682023c07d008d1e063c087e3058a1f0a3c0c2cf05861f1a3bfc56f0aee22223bcc7d10196207a3bac26b088217623b5c0e105651c6e007826b0e351d8e18785770e9622ec2f6427784ee00cc01a82b68eb301540914753806e00d429c474f8f8a0b643fe474b832623aa3a0c82105b21f4a390c48303c60e9238dc0b30e330a6414b821b03411c5e24d87158a9e17a2383c2c9032609f237cc33705860db2376c16f059e0dca373c337058606c415186d592720db200ac76b00291b1e3ac86ec8d731d2c37346b38ece1b52348c7530d8d1a3e3a086b88cff1d8c35942358ebe1a42040c7450d1d00c63a7867e804300840184073846a0202023c021008d010e0108042808b0084022403d80ea00f201fc075007d00f6014803c807f00a401f400d801a01ca005c00b00e500260048072802b1e6400a46ed8f120052373c77f00291b563ca80148d8f1e0c00a46b98eea0052359c79100291a463c780148d1f1de400a467f8f020052034c0690029019e0338014806f00dc00a4035806a0052018c031002901ae0358014806700cc00a40078d72001a032c6ed00c9192e383864a8c6b1c1c31a46338e0e18ca317c7150c5d19f638a867e8cbf1c5432f46458e2a191233dc71b0d2119c638c868e81171c5c045465b8e421aca0a6c6c70299196636386708caf1be4373440f8daa103a0a6c67d0299193633d814c8117196c04540658cb20192325c65700c9013e325804e8c6b193402740078c6a001a319c633000d18be317800681e30b040784739801a1ce2471c037139d025e04a8096887309bc4ec443785be27d2217c2671255096601b88e681a700ac06941b780f20962053c01b014d02a600d80a8832f00740cb40d180560342016c02d036d0eb601783ac807b006401e40ab803602aa106c07b085d00fe00c803e8103020410640838106271221ac03712510f060418438877f00dc1e043bd806e0ef21ccc037077d009e0138398808f00c40234263810610d205ec083086d008e01180bc817f008c05f40c18046030212fc08104bd05ce0408262808700c4021407f80fe05ca022c0310089098601b88e281cb00cc07240e78066039a075c03301d503a601980e8839b00d40e640ed806603b20d3c08104c1009601281a682e301fc0b841cf806a073a1cdc02707350e5e0138396873b009c1ce41a5804a06920d0c0250341068e01281a293f7008c4fd49ad880226b23a8c0270ea1285e0cd819f040908361068260942b09b44ef4a1382de0b2c1b74a1180ae0cca507c72b0bfd283621084130ba5282e2e684150ba91c4616088d28e071c443814a0984fa1a7638b869c940f056c17c46518ca20192502c2130409280e1a784df0c01193e02786ed0c9d2806270845e93ff15bc2f649e989822162396c42d0e5a2562387c70f0e221bd234bc9e910c118ae31580068c5b013c316869693fb026c13f49fb811e04cc06049f9830e061417b49f7873e14ba2dfc72b0b7d27d6020849f021527ce06587cc93e3216c4f7c51110bd27b631885ec93d70ebc29749e98b26217a4f3c59f0bf9279612581a903e9278e33380f893c32174287885a8b131c7c38545878b0e015c2c44097812e17624efc1c3056127762a1896893b70d2417349d983920ae24ebc05500a6162a4eac43d0bea1d3449bc4b1043e04d446e805886c705740b088e886c30d8c03683608dc70b140b7896b06de24dc37144e789ce18024e9c0cb090e118a4e8c16f01e9273e1de8411083e173a4e6c05500ae0cba4e5c16106c9272630e85e2938f0a6414a813b017d2716203843493870b0c4e0c337054526ee2ab89608a6f26dc4dd87b50c3a169c30d89450a92184427a84690a6e251e01a8946937f16bc4dec3570c2126ee27988d89293252413f49b98a9226de4d889a4936b10ec24884549367057423c49a78b4e26c44d34383896a12dc1c183f89363143c2888892935f04d425c46518e3219424d6c37d07f126ae440849b108d26a6011813b127d269e2d389a5910e268e28b88889343008c0138458933f0d5415c499d8c32183a4cdc2570b891b7638b86dc933309b42ec47018e2e1c02335c7170cd5265e17085e8930324e4152497f8e461c5c4bf46cd8e2e1b32247c48f13011abe36386ae932b0254091461b8c36169c30749938022004c13b85d89323262c360498f873e117a4c6c7330b86262e388870e931310b41e44987887611c24c2c33d0bfd260e06582c512d60d0c4b782a48cab195403246f78df21bda4c0c43b118525fe34e827e92fb0774377497b83261ca4351827c8e5b16f4395c72b0e5a1c224bcc0b9021925de13285d892eb0b64085497381660a6a341c0dd0d0524f61a1893c92e31cc4354c7170d5125be37386f90d5925b612b81de92d7032c230496792ce09fa4b4c2570b7d259e0ee869892cb164c2fe49638896048a4b0c2db0bc925760e4853892b7072429a40d582de0352485c33d12151b1630d85f08c7f18fc362495989b217f2496c42d0b79249621685c49247032c488c3370549241e2b985ec9207152430f85e48d4b1a9439686668c571c6c31548cf919e019245cc16b06820dc2050c0a104fd191e181836e8c53191c02746278c52189a3dcc0a304fd)) (q (ReplayFast.packedGroup 6 0x1432560c4d109b2124c4394abf892212743e740198ac607f2000c01b0032000407b4abd90361f34555885695771a743a5888c957309f454c818d11992ade0448460956b2a6413f8635010e19e408b4ab38e461a74558c74b11212abe2648050955b10442e548f99532082447c86988d2719e4349856703f92aae221849915012a9e052827f013e045a028c051114914f62c9880c844b136423040518a7a014411287f9115e2a9c3ee82cd067a2a92554c6a10cde1a7c33280a3091600ec1c786e50a120f42553c7f905921fe4455833d154e1c1c4474aa78d321a6c47e89570c0221d42688443093211cc48480dd10552426353872f054a18040618908844b014429e822513892a961818a9295470cdc416449781ba125a550c443153a072423c84e91515125e24b83b308e92a760e483bb15152a5e03a807903c1296e1528828945f19dc33c862f0d26296a112ca2f059228bc54b8225154217ec54e86bf0bea0c04282836e954328bc1128a9d0e6227d254fc38f0a412a6e24a8a4e844b08940c989f509a213643da875f10d6110c49b48ed822e23b40fe4225844a0d3454d4a7d9116164c4444225894629f426e8224952f2a5c4c28731153b1a74181827c952f26145178a9709ba137c112c33d0449146628c862e844b1cc434e80a50326128c39b863f06060dbc03b878d04492a5e2fe87370c7e2a5c1a68a9095371cdc31f8a9095330c2c0c8c19104f92a5e2518a2f0bfa29f6398872f0cb61cdc31f8a7c83af16f40eb85c0952b127c5274a7d8d3a029447b833d060624641b6827d04fe0b9c172824d04a6063404f81170cee19e434981fd0a3229f2549c0a31426250413f4a8d867a2a343004a9186062a3e0b5836e951b1cc434e80a50e5e196c19e830305ce09fc04381170cf2131c31a40a5861a029413f4a2f94821fba112c7370c7e1cbc32d87310d3a0cf418182e705ca09fc1b68087022e0894517405180a228f2545c00d001200d233dc6750cf607f41748a89810e045a53cc03b07a1299e2bc842b0b7928f644f8511111927560c9852080a314f402888650ff222bc4ea84d109b221d424888e90186223c2f382c9067a1c1c18186990d36232c35e82a5142620ac16c87dc93ab275444741278e6e18fc397865b0e621a7419e8303024d275648c87f880a301444f846538462194a49bc5f50be224dc25a49af810e299a028c2e300a22682197c419135901462fa85f1043e0b8c028832e934317d42f8821f087a26844ea89af0276016446e84b9011e273a4d7c21f087a268422a8459093610241cb805906fa26ba29ec53d147a14f43308885146712f443346618a7a19845198a789497132c26386489467292c4fa84d510b222045198878950f19943364a33832613543d8878b0eb614042828a870fa212642f382bb14660cf435e8646950f064c3d8878b0eb60b340518a330cd21b94423850f092a293c43d43b588ea11cc1dc83b509fa01b40e74a4b9496220426a89191119292e52584d51469292e51a8919149529f63c6862e94971cdc31f87310d521a7419e83030592284c1b6827d03a60a8c5258499097a1f3253cc7ed097a1fa2535c4d1018623a229ec53d114b290c404453d938a14f445288891232135443e43ad86ee0eb2452c7f30a7b14f428887ee8a7b271429e8660912f1444447453d8a7a1354428c51110f11e2621685930b7914f6535853b122622343c4853d0a8a21444528a7d112d29ae288888d092227d42f185e70e661cdc4c5863f150e21242aa854f1116221c5358a790e812a1e28b8887128a222c216859304ae170a53ec54b14f92a1628888a295071bb437c87df05b220b2249c43b09262a0606e847294ff0c0c13f4a7d891e1a344a7842102be13f253dc0dd056529e61818a7784ae1bb253ac89d085a2132539c47d0906210a538c8f50bf929be4ab8a1314db18fc39b4a6b8f320d2415f81b1127529a612b82c906d9049e13f82e714260dbc0938087027a299e08b80a70cbe19da532c3490549298e20f83bc94c325ac4134a5f8ce229763138a5b8a3207f2330ca2b147619843f78809112222344fa87310e6e1a74354863f067a0b241818a1304fa0db43e981d3093a0a8c525c7410bcd093e12785c28cc328ac5254633814e18cc3304a598a92179252bc49d14ab0b642f34a4b9496290a529c1151199292e5258a4094a3126c527c54f0bc5293603d80770a19292e28889191145292641b8a478a2220ea373c2570dcd28e651c885a948b14444374a438a222032520c5110fe528d651a8878947f223c28888a0947b200c25e8806947727c451bca37147312f443c4a37897a28d2364c56b0be1001e00386c8946b144443e4a338d360a0413e85130a2a029404f830b0c4e131c3144a3190b2134c42b4919867a1c1c48c8600945f19d445e470786061c1a515ca2b145b135426c8868945721dc2698884945313cc27a800c8827104c20e83ea944f10ac21488ce944b20942b98820944713044424a21848209140c44a1f838e14e250ec54b0a5d286e01b803308e903ae0af80ea9433130443e48e791ce27d619e860093b3228c2b98890939f056c09149c5914624ae28888909253228c44888eb8612241a473c3cd102d22ee359851104691dfe3bf889d0ae6222a3ccc3490c011e56448850f113513ee03684fe89ef) (q (ReplayFast.packedGroup 6 0x9fc13e82e705ca2a640b6824d010e0634053c0a714be197224bc019000628f430f8497067a0c0c16482570c020db426884d514561afc3e888e90d52124c06182a5103d125e485887e8033000c51e801907fb1cdc31f834a832f104405e4019859a187c19e86010bfe103426a84df0f161ec443f83030696065c2ce86bf0c961a7433c801904fe027408b40a9867a28f4251844d05c60ff4186843d0c02255c2688abf09621d3422a845303fa02dc05780a887fb128c226830d032e180408784d10e990f2e44c83b58a1e223a1d6c491087a26d422981fd00460dec259805512350a0e14184b0869b112c13885d886970cf41a4c30314250c4620e84fc861b0b2409342eb83fa12e2141c15b0971093e13785d8845f0ff42864209839614e20fec133011e008a0cbc30314260b9c0bbc65b0d7905a601d83cf075a0f420a4c133011e02a609180a186fa100403783f8813f09fc17382e5013e051c329405187fe192200cc30d0141000e0288019000601d626088068007006402888150992200c3d3877b0e8e1f84251843d029207f4398872f0e661cdc33586a90d9a078c38f865b13161334267819701521ff41a481690c5219cc3388003058e0a9415180c500ea06ac0d68a5d05d5000e1a481690f8a12740014169862217b410482e480070d2426784cd0f4e1d1c31486730bce0aec1528075000503ce03a89da815318fc40187a70ef61d1c52b87c502ee17942f3853b08f6124424d8805100200ec13b82830c92013c32f834b045e22f40648169029a03cc55b80a8845f14ec117880f085a1674127434b869a0d2c45e4283862217b42bf880884ef109c1d183ce845f1524106c80b0a1e20220fec01900a220542648803029210f44fa819789a2136428285030a02201424888e9122626d44c385e708a6030c29d809b073e0aec07e838707aa1f1440080f5150e0f220bbc2bb02970cf409e4149803220420a2c443092d04f618480f782de0dba00cc0510032288c00c8660811310ec06e82b7056609bc13883b504ed00ae26489e8805313043f64019955e00a43fd886700320afc166882d115a295c3ef4019955e00a4433843d0ff61f043b884a300a20c3c00c84cf115a2ac434f86990d421a8c33288cb0d6219bc39482e705ca17b410484cd0c6a19e403a82a5105a295c3ef802b08f6126c42a803b01f203dc0b48a8880eb050c044811680332abc01487fb00a22acc43387fb087a22b4251830f099e17b426680190d3e1a64350866503ba19bc03a8575114501d643387c10f3e1dc432480750fbe00ac23d86d10936215401d813d0672020445e83a308bd04f60a4813f01f102060a584d7117900ae22a84530056026c1c38855091a00ec372850911f60f4203ac49d14aa2a8a015ca4f0f2900663e0879f0ee209f454c827f031a193c04d8695136a115422c887708f6127424d83870fbe215404e803b15720e8400c802b05d21ad436681e30796140c22f402b828a2ad200cc22f003100a655784a300a20cf401487e9087a00ac15d87f700c60b2c3e14063893a179a030c00b010100ae3a187a5061e133c01586010e621cbc34e871f0cb609f413f82e705ca081c0bb8087099a013c32786350cfa1a5433c8197022e241c03081fc805713643f584d1061e140428187f7092226d44898453130e026c29d8387073e0f5413f87e70d3e19941e44029861e2b2c01482bb057e0b3401586010e621cbc39a869d03c6196c37b82e705ca1c7c251830f099e17b4266820900c6179c23d849d157e293439f86350cf22b3a031c76d0f7a013c32f888d03260a0c04380a6805713640158abf0bcd00ae4148ac10fb500a6565843d09460c3c267879b0d260016267830f0bda133447c80050c021cc439787350cd61a7432d86f711ee09f413f82e705ca063404d808708aa11ec5268649009e193c55a86d70cbe1a540308063028604f405381fd0ade0832002c30f09b200a42d280050f521ebc24889b51212026c468400589be0c3c2f688f9099a133c2c08635000a00ac3be8679054a045c353865b05cd00a6282850109b21344187894b005201d43d78493136a23a43d0809b0186252407c40298a0a140426c84df09a20c3c2f688f9099a133c2c08635000a00ac01487870cf2124c08b877305ce03e433586b48f37128c1878abb0d26128c18784cd0f7a1e6c30087310e5e1a74354865b11ee0b9c55a814314b51e6e3b6879a9577128c1878abb0d271c8c38e869d0d6223f413e8a9904fe0b9c17285ff0c020634043823109be1a4c08b4abb89461ef4568860115761cc2106c50d01f200ec1064ad1861e134426c85010a0a1e6c4a5c94b0eae124c39f479b8f361602565c86305922b2a567cab7022e050c2304acb9596206c2678acd8f5a1d54251830f159a1804398872f0d3a1aa432d82a505ce050c2668ab4959b1e143d68755094613642c0870510ae1c7c3e6844309322422565c7850f5a1d542518acd12ae180456584cf0e092b36398869d0e96216a382c4dd09be0c3c2c087230e3a1a7435888fd04fe0b9c17285ff013a194a2c0c4dd09be0c3c2f684cd11f2192432788bd0e0a16042ff87310e5e1a7432d8ab505cd160618785a30462167417285810d6a1a743a54acb853e128c55e84d11593049c3004ac789a2136424987ea958b02142304ac3884e) (ReplayFast.packedGroup 6 0x14c2c643a987520eac45f46d786560cb402c46cb934217d4358c5f1064e0ca42048058877f0dec1df46a381961f7a34dc8d10d4d1a5617c821105fd1a4e49882fd047e281233ec2a50cc20d04328467b85aa23bc158808d06a6039a33cc35505ed0c7618e857f0bd919ce16a82b08ce3055c0724661854a08cc153465d83860b5c0f9465380160034019459f88ea107421a4581871e223a186c193061914f607c850b8cb21ba2283c2cb0f7112ce3e984878a221f5a215c821075b1444412437983c6121c1d2430d871e1b820ecc89d035b144444540fd952e064c3d940818b2617fa01ec70710f1000e1718081102a00f40ec800306f2134426a84d9100e20140d684430992200c24889b511d2114c4c3808d014a036c05b80fd024608b42598417086906b6221833d035a12542ff847107660c321bcc33d035a1802188c48307490c36405859f101908b62a485e883bf0b3c0a541ad8e5e1c7c1848809120e20320b4c48d02d1000e001803d0bd6188a01ec081102a1f84001881303b2187c407833d04ae00f426884d509b2201c4028443035a20042a3842d03be26342ff41df8c3e06be407853d102906b624a84710766083201ec7e104ae0cf43008733131600f40d682bb067a095c30087370c7e081c3e288010c9e083201ec33d0c021ccc4c587e104ae00f40d6c547085a14f42e1403d867a180439b863f0fc2095c1b8816b06da0c1418382070f8a1ccc4c587310d121e9c3bd8747100208b418685c30856289c3248643007a077c0d681af0e9e193c405430d8a862022116c7a70ef61d1c3f0859d0b3622f403d88090c92150c2bc85c4840f0b3c0b7837083b30204408417d86fa10041cb414583fa116207bc33d01ed020600287fb01020b243fd88910e961a8c3948928810300143fd87c10f3e1dc400188af028a187c45483030592095c0be889103261c1c2a1869f0d36262c48f86bd03c2076c37c86ed06e62a0c1b68039046620b43ef816502da141c32985c510ee15e42bd8649010105f63fd861f1152095c16483030f821dc444881930e0e150c34f86990d36262c48f81dd0d7a07840ed86f90dda0dcc541836d007206a441687df02ca05b419a8653056e21dc06184610a16120c2e2803d0af215ec322804e828b001445641278742117a069c08501a5006621e8454800b0064002812709921fa2093c00500320c3c51e833d09821fb4093860112ae13443f588e9018605143e18ac70fc60af415288cb0a0a1aec1b741458922261c07780a4824f0c3c397871f0fde241c3f9410f885a1f9a002c019147a001419e84c9021e130442c82c9024e133c3008957159a134408a410f89920b342608ac9059a043c26784c10eaa1e143824115957a2162087c4c90f59001600c830f147a113408784d509be0cf40a181150592133c00287230e3a1a74358827f135e0b9a08ac4d5089a0b3408a8004828710ec21e8a2a822b0b34394863f0279043e226833d09820c3430040a790da143c43540a591d226d404683ac80f701ec513409f83ba1b2a044c8950b3e227200cca3d00321e943bb833d060602243f480a709a2135426e84d90fda1fac22180d10f86126455584730fc6030c15e8909054a1a6c32d86af014a027c39b85fe81a30b2c55240a7814e12f43f640a7867a180439b863f06961f0c181872f0cb60b9417387310eee1d0c3d284a3014e1fac087849905760af43f18aab01ba034427680470212042c09b8170821f0c0c19e86010e5e196c17287370c7e1cc434e827d1522081c54640d1828a1602053c1e30d3a0c0c23e845f156e11841bc814302fa18ac31786630cee034415e8aa6811328f400c82e30112134426a84d90fda1fac21e849111d212d422a8157012607f405b81228113113400c8003147a1fe419e861f0fea1ddc3a2874305c61804398872f0e6a1cdc34e81e30dee18fc1a587c3093a043c3f680a70fc60b6432e80470fce10b40ec87eb0876124c04480dd08ea0d8c18840a786060cf432d82e7022a044417282bd127a09f413f822d02f2081c053465d85b2193c2c0c7f10aeb143c3f7410f8e6e18fc1a587c3093a0c0c19e872f0cb60b9c0878501887a063625c84b5065e114a00cca3d000600640c68a3e892f153c4a7418d8c3e125c280833d06060b2412b836d0d7e1af435d869d0cb623f413f827d15320b9c30085ff081a04a40c6814709aa16742c9878b0f6219ec45e450190fe135448c888a892f128c24b85010e621cbc39b865b0c7e15d42c0465381ba1264085464f893e1c52325c0dd093225d22c0c69d10c21e5c3b4833d06060b24548836d04fe09f417382e515320934043818d145e2a9a280c4a30a0227d426f833d06060b2412b85ff06da16742c986bf0d7a1a7432d8a9904fe09f417382e5010e04a40c688ec8a03128c43087970f761f6419e8303059218044ab85ff081a134443884431556126441389090d36196c052809e892f0b3419e84970d3a2a94383885a892f1afc1a540a9892a230a00cc44d015200643ce876f1106135419e830305921804398872f0e6e1a7432d863f04fa09fc54c82e505ce0d2c1b6818d0222045412680a683b3120c230850d0186076200cc44d147a000c30f8019092e1cc439787370d3a18fc2808575867a14261818a688a03196c3cb8769067a0c0c164836f06da)))) (q (q (ReplayFast.packedGroup 6 0x14d25aac5b30c212d4e17e815902492d461948b4f864e01621f7c3ef119d2d3616181ab12652d2e10082f6955718443098241084200223dac7b515552ac63da8ab0956b1ed455a4aa18f6a2a82365c7b50d951ac63da86b08daf1ed436b49378f6a24da4d0c7b513412a263da8a88944f1ed4513400b8f6a002a004c7b5001100363da800c94531ed451449a98f6a26a249fc7b5127d09663da825891bf1ed446f40438f6a010a022c7b5008909863da826080b31ed402c4b498a9616a45a3c3b10a652d163da83a90012003400580370a652d0e26983a48b1b02e409c858d0bae11525a0c21d05352cfe3088a4b05712cf61a188a881cb111c0724ab38f6a2aca59dc21f043a0a720a5c14b04662b6a1f3c7b50a9e0f9c1f2849f008501863da800d00c12c1e3da82b50a6a2c1c2984b39811a0392503c161140d073629a852f048a073259bc3430c0900c63da800b001200340184b358aa214c2599c0e105712cc62d98616962b055c58a4b2f82c2056425a4b2d82320bf22d6c5ad0c1d2cae0b5807a8c6318c456d4b29837a07ca593c1cb0a612c960b085310a5e10744a34b2395b618c44fa4b218ae6203258fc51110112c7641b850f10712c6e41b81930fc92c6615e82c90fc52c5e03685b4962b024c0914b138ffa1f143ff8b11858a0cdc09e49898a820e3c24489888ca71ed400486529517203c545880a961f1d442584b0d837e0ac2585c13b06652c2615e847d0196028c0b788d30d4a03d234dc69b11a52c1e0ae8260960b01040fa4a4b848a0ea63da8a4a859b0b341d4400584f2001256ac2c515a91dae138876a8f5b1ed409980588edb0b243b646e3890a1b8a1d4c5450f5900be01783a8800b17e4002467b84da19ea3c2c2c10f0923b624188ec83230b240c84277890609da2a6c5ab0a9919e613686788ce3024c338468b8d162c0a527c093149d2c0e3da8009001a002c3a949478f6a251a525c00b14952c0643288af044a21d257fc2bd04f92bf621d85d895f717840824af989b2259257bc26d06aa0ac2169c26501ba0b4c15a4ad1801e008a4bfc265138e2b44007897e8f13151c3c44af586121e5245bc3bd116d0c3e18785ec95e70d0c54b4af1830e0732577c181034118d619285f6863f18d418f422983760ac20dbc36f06e608a40db4aed863217b2575c011004507862a2803b059e05bc12b842d0a1a1bcc37a86890d9a262c0f08a790a3e2492574c49d04592b0e26e8ac295cf00940c4467384ca19ca572c4431331089623e822495c705fc0d0457b8af618a2507c593141e2772570c4d5079925260f189488dcb09443724adf86ce061417f4add8892176233ec67d0c51235622588d495b70c242f64ad986320db256bc26705352b561a188d295a7095c1b94ad1853202344e345bb8ad616ec2fb830106d92b3e09082fc959b0c5c13f4acb89fa11ca564c12109712b1e086810b011a03b2560c3eb077e0fb255ec55705ae179255dc32504ce0bda4bfc2b512fe0aca37cc3370df22ae60bb82e495630a6414a813b15612ad6133829515670c8419180589563087c02c46b984e609d435c4aaf8aa223fa555c2db05ba010a554c43b0922114a553c2670b192a862fa85f1065224fa2a6c54d14bf070429847ab8f56002c004800d0d711036247868d02be0392115c26904d6297a09fc5ff081a04fc11588bc938320fc4e0882a803f007c00e8520953b14c429783af039200da54cc0b301760492382c43d0e0a1d323d1c7a300160034004868e952f0af41514a918bae0ac415a815d01cd2a3609d80229517164440646e584aa233a365c6e50d951ac637286b08daf1b9436b46538dca194a49bc6e5126d2a263728a9c94971b945454a278dca2a82034c6e500d11e46372879080cf1b9403340338dca00ca035c6e500d500d6372803494371b9450d40378dca00da3a9c6e50ea5271e37289c6927f1b9449f48df8dca237a02cc6e500b1190e051816f144e03ec5258643007d2a1e2878234950710241cb4a6989c217f252fc6e50bae124450d4a5d826a048a52dc29705360b6c0d04a55819603d2186c0a30619293e0ab80e6945f15344934a278626065413d414d82260cec0a649e981c60ae24edc4e108c126be22185d8931b1384300465d89a611820a0c5510cb904fe09f81410c0125fe12181ce92eb0db42f682338e3e1af2113c233044e0db24b3c48112d5252e30f894492931cc4272492984ae10b42e141918626064248dc61906652466123836683a70c5c1a182bd0e621cdc34e86a90c7e09f415181d311f70c5c1b648f9857a0d0406782a48c8f0af419b864682a3054407648f78aa217a2476c4d71585234603682048f5b028c3d648cd92fe17b22d0c1cd0a710d3e2d08650818f0d3c06382a48d6f10f422c46358c6a1ada461c0cf08c11fde19d8a9082570dc4095836c8f7b05840ad82fa8f7714bc29a85ab0399036e06d81708f73144c28a86268f5b064c55482808f370b7c2f347978a261454466479584ae1be23c2c4810146259c4b5477d8902260a3b6c19304ae1da650486bf06d91d9e086810902a205c20cbc3e9032e0fb23a2c54f0e891d7e29885390e9f153c1de474b8ab217a23a2c50f0cfd1d0e2eb8171029e1b8425a47158a221aca382c41909711b963af85110ecd1b860aa81708b1b02e414b43ab80aa) (q (ReplayFast.packedGroup 6 0x1f525ebc86f12d61f5a5eac7cd14ee1fa25e9cad30fe10ae640c83a5104507162eb81c5057128862eb8a2117652c0e19b881a8ea7095c3f741b59606287c3a9402f836a03340174bd1811a00ca464c837119220820ccc19903112f1e0cf8294814302845958bc708a92f3e0508b2b08aa13c45cc4bcd8686205a5e5c4b1178e12e25e4c86f177e255a5e3c15b17310546086871b02a204225e2c33d106d2f0e0be84b097830cf441f4bbf867a20ea4b9c0090245028625880a112e5166641f881306921f72044c0890b32164c44941a384ce068a5d8c4d910dd2eae2ec827504e6286a0d1c273034526c613389b0973725644194b7f92722d7a58dc00310812b260b084e9128e00341238538948f091c30749b195660a6a4b9c43d096212d40be8b99173523c646a836509611e462258ac88f1309ac4b9467188f211c424c86708eb316dc581475190660014402400180021cfa1afc30305cd07ae038835e83cf07ac0f38b2b05e6005a1f0c00d11750d964d6837d00d5079e0f58759087a079c2fb8b2b0be22e6409a801902460f8404a817d0962182c1b28071135e13fa310c551136d174613282988ab72c6c3ff43e38a420f7e42488890fde1e2444543d5887a12dc5cc845483cf0f8c0f5875903ce0d941b0875107be01c431184ff0ba20f542ad855f09220b5c2f343d587aa0e4447880e100d1174631184d1147a12444a18a570aa228fc3c88003148d0f7e3ac83e306ca091c11c807107be17444dc86208f2320dc44887ef0fa6077e0ef89f48eb301bc5d5475183d610f403889ad096118361bd83bc87c707ac21e81e7165605641f184ef0c1a251c4d8875106f62eba3a8c0690e8b02542ec455d901e202440087e103c21f121efc3df080a098a1f1c1eb165605645cc843d096210041be8b9b072d07ae3ac87510aba0f8c2f8860b03ce1d1422481eb09711d163a8802707c21d14221844b0f211d1625c81210cff286c3c8455d97621d643a88b9f16fe079c2ae87450cfe2e0c5dec00d08422a1e4db85a18aa2168233fc55d04da2b74013854f1332112c543867e8e8b1d4446a84b10892009c3a282349363003400488ba8eb3079c5d88751173e2dfc1b2875117761d644d84bbb89de12c45c6c449089601aa4d8cb8d096e003400489470c1a08d429c89b08eb30034004875907352ee60018a48976f144441b4b99811e2e625dac09301ce2e640864bb38892112c0344bb18486091c5bf8baf8a7226da5d6c77f0bd92e8e013839d00221d62198c05500ae0cc25bfc3d506f6009a0f3c1e716fe2e8a5d0c3171011079e0f38bab1742002a5d5c16102b226b425b41df94da077a5d2c77f174a223a5d0c24700da2e8c009800f1656048c02a839707aa2e825d4c20303112e9e1ab835900152e8e0098027174626da5d2c8a10ada229a5d1c54f14792e8650f89b6973f05840ac84b6971f0d741ad800a83cf079c5c78b9d80de01c41b24b1d80062c725ccc133024502960528986971f2e3c21e81e700de003c27784b10e0a0fcc091813317322e6e1f084549733004c1cb4b978212042c09b80c0972b20e440583490fa92e4e41e880f01a21f625c8c4c910b52e3e0f3807100de1d440078013073601540918365171b13bc25b41e783ce2e2e4dc8a3c96bb0b6c5ae41e784e6005c0f34b89915e136443a4b8789b221aa5c2c8a909b221c20f3c1e700262e0e0138b818a9e26da0f3c1e716ff10f4431c2730bb11cb626c88728c4b164c39641e783ce157431285f08abb22ac264886283cf09cc00b801309de15740f380270a9e2dec1e54b7d96fa11f424287cc96fb215c24587ce96f713244f847db9126144444346098992215a2aec3e307e62d442fb43e3896e07ae17685f683cf13bc0f382ed096e1c143a841e789de0d5403783350c1225442ae855b07c6079c1f081eb0fb5079e1398705072a0bd408c8059033208840f381888fb7004c007839b161e01542218171018203b408288110fb622ac3bf8b7a8fb71a9c41487db0e2221ca5bdc71f118907ae0cd82730ea212dc17a829503d60622304c4ef002618245bd84b1087a0e6c013840507aa108a5bdc273002e1d425bcc26703f92cb65598b2c96ef090c1b34b7582ae024c07646878a921a1a595c43d0e0a26b425c4b2983362ca2529cb2b06e104460888a5296cb0ecc5b24b6d84e209bc45d421182b609b417f8a0704220812119c2330a112cce27a84f31666072c5b6826f16e214e25b6c1cb05722db42378a1e966709c400481cb166506de0b78317118e06da514ca29037e0ada5b9c553075e22ca5a3c5b1168d2dc61dc803696df038c1a74b6d93d20ae4599834f16da00ca4f4c35d13d12db61dc85388433174c2e5821904bd082e27a80e306ba01b421c852d041611e4223806696d70034004800b0d8d0b4613282d102752da60fa81f3042a069a5b3c9c7017e014c0d04b658aa614ca47dc4110779168e0e5835b05610d3e2d885b30ca5082e514844508f1061e081813102e1060e0c3818303e104fe2d1834e8277070c15a412d936a2aa409d840900b1014618b86bf0e461cc447d836f118a082c09f812d00a119fe224844b0cfd261e248898696c7156424d82d70bd12d8624d855513912d7e12b820696bb066c14a4b5b8bea17c42c1c5830dad2d664378b578a2221aa531c53114c6) (ReplayFast.packedGroup 6 0x282e2ea8a0b04c51df626c877c987b30f44024aa590361ff455287c693e727cc42b469b90ce0b0626488ae8147028c160869a98bb0af416287c498b70b7c2f24c598f9a0cf462bc34b14da255a62ac1eb0c2d314e19b87c696072c0c40d87cd058a215c40d87cd027b04f449cc9391245314616e85e8989f0b542f24923858a248a625cb031896206a618c2bd12110cc6099829705320cc46184c3b84360162548c265089611245488c3b138d04ce0478133017d313616f85e898970b1409e4c3d9066215c06887ce8feb273410f858a83631fd441e88951116203c61e81b0989320242b6880c97272e4c4304c478bce040c25042cd902a21543fd82cd0fbd310641b88091122216c3e9833d01a12cee10e8b3b18820a52622c85f044a21ba621c61f16b5160e2c185f49883024405f46d58daa2a5a61fc58700f930f64868706846b002411a49a38a1e268a41fc83f10ca22bc3ee881317820342464c8c911210a6e5e88718842f085410b829a984f0024613415181720b7424e8150987705fc01a4c3988360fe20d8c82703621fd261bc86f11a61f5a61ac16f0fad30ce4eb85f683d701bc0f54c31843604d402c4c2f883e106c1c2806a985b054c0ae810a985723540334c298e9a1adc0ac8b98984f002c0068234984b00441fc4c2386b61842475cbe1172223ac5f64c2190ea04f44194c11887a17d42f883250dae10242018bcb0d6d2f9e22a8ba303fa2caa5eec12100d52f6e09b8139052d2f3e1398c10847f08fc17c49638962258c25b4bbd8bea17c449f89a9026a2cac35b4ba3887a114a596c4d9108908a61378228833f0c840cf8267052901e61338b2d00b101de03b807906e10186004806095db1b5c2fb457f8afe2bb256cc4dd09be22f42678648951f094c56c431f8c920c7c54788bc95df083c5774b8b81661ada06bc89d14ea16f2019c0d7006505160a2874c827f04fc3144829905222b25c1cb1b10a52c761fc87909637132442145ad89de16b258bc35306a2002a567c275159d2b1e22484b5096204641fa8058950f175c17f46b984da1ae21fbc3f700191d4649882fd047e0812028c7b70f261d9402888a08dfb086c19943df8e461c94380898b08fe0f7a312c3171021157619e8aa2880301bc58b43e38a1e224a1cec9b104ce083c5c143878a9e0e721bec241047a14e2177c4ef09e22d54006407d88020044224837d034601f425841e785b22f720e7cc231025068e2fb84b9050617641778a5c80fb100451e84490022079c0d1807d09de13c40068b8117b6273c02a839d179e176c5de407d83462e2c2008a3d03ce01f40e7837d08922e040368ba30971073e26880a100fa1894310853b00262a1c1c3854f039e19cc58e4387870e28fc5d289c50aba099416a83e317de25940d6462589d213b4006407d86fa1124008807c8abb2e9458d80030ea22f945f38625105d028621085b680fb12e41418bcb0142273c52e85e100a618844e2807d1809068e200837d089212e408c82831716134451e81e70dc21bf427784eb001a068c310837b070e2e045d2853b17f2157c02385b316aa14e42ed85dd0bb2072c56382670aba3084611c85310ca1fe444782cd0fb9308646287230e0211fc5c84bbd96aa26da37ec40108922e2c2688a3d177a18845d283870a76176413389c503b21bf451f4bc58992206a37ecb9108fe1bf447e896517d92a1e1bd8013150d2ef6200837d089212e408c8283171628f41bd8013034626645de4a4390c221c441387850fb1275659e89c484432e94398872f0e021c7c23f888f0442222a23fc47f148508864448c091011068e1bd83910726016431081ff0abe176417781a3044208ec11b853888ff14444ea87f2861b21343f9886f101a217c3eb830d08fe12043e54bbf978a14445df4c1f8a222fba60ec337106d2ffe40181930fd12d3e2fb8393169d2e0e55982f6967b180446d8965167920a61a1882896970f3441048db879a2092200cb8317fe10045a588db0bb126fe30e89be96972ffc5c18401065e12e417785d888032e0c5ff81e7183a23c42008273169530761978283183a09cc4fc82f70406002c20e8421175d307619787911175306e04485fc880312c425a84010232016260cc3431049305e08f82fe8b7f25942c985be982b107421085389827071c0054c1184020622607c27318152e0e51e843d170530362a78026981701a403580670eb1146628c8654967b2cf44134bf797ee2182604c31713fd2b4e44e8ad30fe5301e133819b037a2ea65d4800a980b000c5db8be4980710f45e5845487c71cc439787330e021c7c4c58bad07c60c040c5829497bb2f7407344fb80e213ea002cbe514921444002880898032b8c1988294829310f45e5814916552ffe51e89b70a9e05f41cb802700aa10f44ca85d897fb221c3f887071015145e28b884c97f70cdc4114bf994e6211424488568c13182443a4bf78992229a4e1c29b052a0b7405f49958bae12e41418994836306c44e14bf586120c5c3ff4bf396da17625f8c33d105d2fbe4508bed8992217a5f5c3a90ca60ada5f4c09b05352f9e41e8005101d2f9641d800510192f8e049803295472a8c4204be1907e13244184bdf867a20e25eec15f17b91cb639688ac97bb055c25b4b9b930a2e6a098c13113292f6e25a84b909de26b25ecc86d12d6))) (q (ReplayFast.packedGroup 6 0x664192837396ba32820ccc06f13ae05c41cf89fb033215442958047144217d42ed85dd021a31cc1b94529903a13646424199995206a40de89f903920c042f785e5057627145fc8199035e14a44388b8508be23d459e45298a520a3c60c876d0fe514a65c3893d104107fe46a802500d626dc47281ff064a32820ffc02500de23544db8bf100d6079c07681ff11ca011c4b28529083612dc08c89fb02e2288450a85f494430c9c1788ae692cb009403788d5136e2fc403581e701da07fc47280470a7206a44fc830116a20ca41f981710182108c20385f10bb6041418685050f020b34147c5930331079e0e4895d08720ac420d81e683ff26dc46a802500d62394023802700de32a4655852f12b606a44fc84b70b1e10540768325065232244fd81710bde311c15d89c5033307340cc83ac839b2e1c4b24025804a235431189b7039a153c2f28245075e2fc460585d9126e16dc5108a8703fe046417b828f0df9091629a852f048a16da0e6c1cd077a0f061bf8449096107361e080250b0e235431189b71486112456389990bb212d402982670e86047c5ba89fb001a2a4c02381cd06e62bec6234a938aa2070429a4a43936e2fc460580270bb21e142db8a8703fe288408c84af05ee102c61d4a158bb604141b949838b6e16821edc511113906661a1893a804b06644db88d507b6153c65685d70892302c49b85b703fe288417b83271576009249bc531038e061460b8b4487b726dc46a819907820f6c2eb8449077a009c60587850b6e2a1c0ff8a21095e322455d8c808f0b14e40da8185182d0f6e02388d5136e26642ec8937096a32b413385db02322dd42ee80c102120dca186c78106190dce3c0830d17f214444c14199936e285465383c30aa2074446a8cad0bae112460588e5037a0e7c298858f0b6e01b454381ff0476301c08c82f703322c1402c830107f60f6c15d83730a090d164358891068a20821b9cb7d13060dcc321c85710ce0d1440d437396fa0dca282cb851486203a1b9c3ad06e621dc40287cf06862a4a1b9c4cb068a1dc43cf87c10f0a205426d84d70a0a190c37286bf06e50d1626c8344930721ac4488b871042260c3e943db8bd20f6c0fa4cad8bb212c425a8cad17e1285616b8a14994f329c4db4b378a2220821a2c345166d26264c4884c994f154446a8ca7089212c425a8cad86fe047c525c535149614ba653c551077a23946534cab8836105c2974ca98a62107c29a4ca7877a00d429a4b058ab20b7c5824b0d85ae2c323f8c13305f90f8e39983e313161fc2652c8af111e229c3fc8a0f1141255613a8954861b0c344444ca395660bb420184b69943099c49882f70232048457789c293db27b43004c9f86862892543c1ff150e12d2051c877105a028c40a478590ce21dc41688150f0a1f7a0ffc8d5040607fc56380688147028c3ef4c9d978a20aa467c7650f261edc4674c7d892a1d2a12ec0dd05b231f453d41bf84ba06fc0fa4c9b8aae2da211fc23f05f917563f481d31005172e2ea85cb0476097a64cc61f1541325e2f68bef0ae62e421f4c3e91086122c3e543e9891212343e640bd87d60fa420280bc98bf0b7462f4c9586860a92649c0f70f8932462ac8b6985be317a068c0d1105d0ea61d48b68859b0b344334c8f986a29d4286494d911622243e9884902de10b44a64c8d913a21343eb81e10fe52596367888b111221243f789650e5624a2586c26d06a22c323f8c50f112a1fc42b689dc99170af416187e0991317dc2058b509893312440749e7857a0a924a6c50d129a279a643c5171095321641288270b7e1f8a0d1c1a30bee0fd45a84c8384360092640c21d004931fe10f833298fb251c15a493b927617fa50bca1715dd26ee30e89ba95a730d45694c2b8992223a4cfc85b10c2219c42f8a0f0fd11ae62788c2a8b7f095c2df46538752003432987ab0d72267a63dc0cd08c531e6189807a98ef1a541024c75867e09441b84c71885a31c2639c26d05612cde26c8b3698e31b942e14c6f89e20d643094c6d899e1334372436b8e621c34379836b0a1905ae0b5850c86d718141b585c28c871f043ef866b0d3a190a11ac357174e0d640068234989b127c2ac8c4c952f09d4503869516160262017c2bd0d52078c47c8a97054a00bc22f4c6b8aaa127c2f447b9823e12d2362c57310dd1a960b782c512461a9452a45838b061b12079c5150f7218bc3148677060a03ca634c82518ca1f5a112c73103c60892633c7d3104231964b5896f1245174e28387d28107174c04185cc95ff18742d786108d230024006800b0d2118ce15e8aff04fe063c3194c638606141c38387c298b7187c2ab8c5a981f101c05e4a0f8ada283a0f0c48d03c12a462218a9097e309d46074b3386b62cca108c16104212b261dc8ac8976b16cc59346438596190a18fc077063d0f7e36783de836f0b2c0db41879732061a59ec5f916792a4e1658a928dab0af436a475184ce1d425d4c15717692cce2d98b32842301b4108469384ce1a4a1cec0570739289e1398ba8839b004c0e641cb8396289a5aec26916b904b610f812c9687120c5a14a89887a12e22aec1cb1511053e171855c8263053c09840d197e2200406887ca97b320041a587ca94c32df443887d9170a2982411cbd910453186201858a97270cf45c94c5f893217a2166c2cd1121) (q (ReplayFast.packedGroup 6 0xa3e1478b1c84071aa44f341cd91ba1e4204fc73b0015009601284d1136e027c2a48c990346080c139873b001613b408f816102be281c17f893708720c040c2858f0a6a0e7c4e285fd0e5e1c7c64b81cd0829080e4db809f0a9208040f38c99004a080c08f843307be08ec4db8025013e080c1088c990a9208040f384d10a5e14d42c781a9138a17f439886a9193a2dec5798812840715240d180c104060f7c004824787ce2552101c5490346004421b41a3883a1084297409f804a26dc1c1839b013e004c13985d9135e12ac101806d02c216dc49b874f0f09027e4db839b0a5226dc04f839b070626640d1806d00ce16dc211823b0b41068e4db8025073610dc605875909fe2dc4564837d03460bec1238b50834726dc1cd84ad03460e141c3c409070d091e1fa84b8813f0e0c01289b7013e175c224844309560fdc101806d02c20bfc0c285b70ebd080e005820305fe0304123854f077a287a1fbc09f0896112460589b6813f218c01289b7084615440f384d11332027c1fb8bad174214144078815101a1ff43f08343141d141604f83f7174a231221bc4ff16e2292a219c15f02c22a5a211c383004a26dc122842300da13ec1f380c112aa2dc2211c9b7070600943ac811f02c208ec5f883fb98ee0bfa11dc37f050508de11d82370a610fde38e88fd13a90f9e11e82410a610e0e01289b700e2305420e84210a5e15441c185d913322bc21c1c07100de175c5c684ab03922b7a1b9c809063f21ac41087110fa50b8e43b8815105a1c443ef42538ba6216a04fc8af013e20aa0cdc84f0b262132051ca7d1121027e1a18ca4804f14444264025936e027c2a4802501461cec013806f195207241b34027936e027c2a480a30e7609cc0098c99004a0cd417180c1162e047c3dc8443004e0c7c1de819b06e62acc1908ca307f610cc12f82530a5a173a129c30104f205d4298858f04a50dce139800f05fa06041fb89c28337003c16d819b07cd0c7e13c827302ea1524171852f11ca14d42c7818505fa0c0455983fb04a727142ff87310e5e1cdc0f1871f0c7e325c5c488750ede1efc3ce886510561fe458081cd0996117c161836d019a0934129831f0c520e9c31340278146009458b809f193209cc4db854901821ee4221815302ba047c009833505ea0bf40c285350a620e7c1de858f004e27142ff8c9d06e6073426485d4839b07344324373938a10542648642804f1524298858f0a6a0e7c21b8b7d138a009c1a242f587060a3e02a8a10839b11f443a40a3936e027c2a48201014616a4655852f09760edc5ee40a3813e00944db85490f72030204fc09f051e028c038806f004a0cd44db8367039232a42a8899f099228fa04fc025051e26dc13989af014601c4037833506ce072465485510a9e141425b82f505da06242fa85f70bba087415a858b0186101c0e6858f08460e7c4cf89c514fa14441b9809f188907364e281cd0bfe1cc40f185111889141620d841712b9028e0518333947e0bce60f8b90851f26dc14784490896302a147c025096a0bcc2ec42018892112c1ef40c19496251c13085308147009419a89b707360ccc0098273162e26bc11082010aa2153c02383bd036a14e408f815d02a606a40c282fd133e0c04194832516a2030425b88dd0bb6041418685050f020a3c0514201804a26dc1108531128e047c1004221848e16da100c9b7004a0ccc13989af162e0cd40d481bd030a0bf41808325040222a440a882d04421fea013c511004d0cce1cd83330a531124605433387360ccc2ec899905e612ec605837f1306091c12185388737112c13a85d886670f7c22485d905e612ec1bf8244804b26dc01285490666110c320886307350cce0128c9911aa26dc2a4833300de01c42d48ca90d1614bc1db806b039227e4180839f138a2fe420a8c970e3a23f4264885709ca206a28ecbf91856113c1c78b82882b2e2443a882b1292117a199cc9911aa26dc2a4839b002609cc39d800b023e1a5417c82ff0302061429a83bd06660fde02a838286670ccc33983e705ba01fe074807f02c50f9e63589c6873723544db854907be11241cd43df806a00dc29a439b896212d408f8a4b06fe00da1b9c89d131222220ffc3b71181079e13385d8804b26dc012844311aa12d42ec899904e62dc4338402790be21bc60c8825101a2c243eb4025804a26dc038806f004e153c3458415195206a41d888d503fe2fc403581e713f2239418083e7073610241b986350d36182464e8ba50686329426c89ec875b30ac42d4373938a080610083ad0a220dcc4064201840220821b9c89d18321fcc110c2570da908065c38c8b1279066628880d6804f00944db88d503fe2fc403580270332161c100822111f6105c2058ab306e508864e28a3f0b0e2e944db88e503ce1b3c65083011566325c1f9840b0e4a1c74212898b11fa2cf45c285bd0b262ec2100c9b7004a271451f8b910b0e2e940ff802711aa01ac5f883f711f6105c20584b70232016410082f706021bf464b8bcf0e3a06f40e488fd07be2cf41108b2d0bf60e3c4cf43f7938a28fc5c88ba5136e23940f386cf044206bc462872307be1c04288851d10be2a7c4264221974a1b3c2948a3f17222c6c4f8838f068608842ff41ff80e201bc22483f7096106664db802511aa2fc4035802703fe23ec20b8c89096e) (ReplayFast.packedGroup 6 0x2d1a07ec7a701fa1e92345c88b0fa61fbc3a986ec863f0c7c404465382de0b1452a460795da1b5c5a045ef8aa6297a18fc821183a0c7a178c2f111be17da04bc09714ba30cc4e743a9843e31821a7c6b10be9047608e84b485d7185c17580c0864322dc03342ed925a2122139c5b314bd01860598060806f09cc45d4031901e24944004021913e22342b988aa802b28f400a8021093610f4018814908a900c624d8ba28043005424d89b70a9e2d8421e886300621054010806f0b621a2a010c8d517460e440108037017900c621e89b710c6005424d854f0bc613bc2788607168a0bb4090818c802b26dc21e801509d623a44c383bb077200c4177c4b107f212d402a8b14806326dc27589870772124421e886311aa286a00ac9b705de00c421e8bc3002a00c417d89b709de13c435c42fb8bba01f4365858685df18742a485a705dd00c621e803108a5096614385d884130704299403184b2005410489b7087a11ec24e85df0bc20d3c17785b308b2026c01884f11852184a018c7ab16d61e8c352803085df0d3c307861109e2030212cc43d04b20bbc229416d82da0dba177c9b7087a218c00a85df0bc231bc46a82fa84b310f400a845309e213bc4db85df0bc20bbc12c8a4a85df26f45a2406184ce26c4190820f05f9005603089b7016210f40be82ef0506005425884ef0c1a0ea42f289a1187d0ea62ed8a4a802b10f4030817d136e02c41778283093a011443188f117760ea4306801485df179c2f48619187d005621e89b710c605f43c880150b660d5c03482ef0bb614ba28ec16f0fa510461bf852e80c310f422985ef00c2082421e847b08b2026c2088511104a21bc41d86a50fad043e2de8969021d0e0e1de852e85d716c462a40eb8bb60302058c61d14b102661c1888e80f314744534061936e194c27784f100c226fc03c40618bde194c5d189b7008a13bc27883a9087a079c10480eb09e213bc4db843d00c209d40908009013208fc2d983570162184434a891a80c310f44db886309e200541ab8b5500d2176c0cc82eb08b1005627884ef09a216b461387a300c2005434843a98aa2179430e860707521ace0e08b348ca717bc21e81e70289190e01186b68bdf10f424e84528413190c4db843d0ca605f42f78bc309de13c4306820900aa2a2460189730bbe19c2104c3970b5a16cc104465385aa0b5c16c843d136e093c5d185df069e19c40a284d109e216b400487a300c21a4461380790029190e21e89b70c862664127865302fa052400c84b105062eec35986b98c1a292a329c43d136e190c1278ba30ca613bc27886b30bca182c3038b2717d51ace27884ef09a215442a485db0ce216b43d180610d22309c004801583c20052338c35b16a9194e21e89770289190e4db843d093a295c11685e90c32161c03e84528bdf10f44cc45d584ae064c1818768877f0efc05e45d385921f0a0a2c43d028916b627784f1001904de0b8813708a914ae21686f10e1623b4286892509b631b2294c49b126914763ec882710e220f4282c939162112b64be850c89572b345894433893a1e6a0cfc2db033d10463e98821106e1a94435440b97fa20e21f0c78102790e6e3658ba2870f10f460885f50d962a3422c437d893615642f1434f89de254203cc54900f10c8e0d18cab09750be613585d885eb0ef4525428f83860b5c58389de833332ac1bf8a4a820b26dc1c3807c81db2d9c38c406b936e0094035806f09e20d6408f8c6f0c2e186430e858f11aa03b400982730bb20be417f844305ea06040c283230ce601fc1fb82dd077a0a6429a809b0a7627c45d28c2b0a3a1b7c4c5819881db047c27886b9089212d2035c025136e01ac2a4861d137e16b403cc5a7168901ae01289b700f20a7c136835501da01ac008812111aa255417c84ef1556194c30c85a305aa0a3a076c355087207241a78af70a621774308406b804a01e41aa826d053e26dc076806b09de194c2d185dd16a903b603c829f004a26dc1be84ef176a194a03cc025136e01e427584ef020a153c186839b01d90e0e3fc885303c21f72186c01300160ef42d98a1e81db009403c84eb01da26dc082854f0aa2011c27783e106ae2ecc5aa86190bb617740f38b9717ee073e0e7830d070614445d0438393fe1c8c34e8511048f094c4044105804a01e427789b7070604140048357048d0fde16e864e870709cc0058ba70b6624da082c02500f213ac20880ed09de26dc20585b306ae2ecc034852f0c220dfc29881e70382011c25c8383023227ec08286e107ed1046012807909de26dc176840b801a0f7a176c5b313d601a203cc025136e105446a82ed0aa2153c023806b002609cc0058c0d0b6225444ce85db0bba17642c3844301da10cc0ce810b00f106765ed817080f326dc01285b104e6271c0bf8181033a14e403c8411082e102a219c047172e073c1868511172101ae46a89b7004a105403583e088471c54613406b936e2e340358b0f03fd10561ab8b3085db0df400589b7004a16c430b8ca902fe32ac1398415096e046417689c2882b0df400589b7004a16c429783bb01da32a40de868b008e32ac4a88383096e04644fd810502e20fde2ef8102820b04644fd817102090e0e250899686fb00944db82fb87be0bec0608b3100190bee2d883b70a5d08d61ab8ba7001a002435985110469))))) (q (q (q (ReplayFast.packedGroup 6 0x252c3048bf9029e0eb421589c509b2255c39881e30a222f5a27ec2fd05ee056448c414f9546053c5e644ab944a20aa21ac9d9115d109e43c88830ae621f21b7c77910d10c762c0885286370d0c40f42818aae23fa101c317119906de1e6834304061cc2052c1b709a223a406189b5014a026c140843509aa207a140c521121a12aa0dbc491087613f404d845481eb124421d8455092210ec07a84d1130e23a4046845300460dec02a839681eb12442f482bb01be15ec140869911fa03d445787dd1056204c0b783430af20dba07ac2810d3a1c8c35086f70d3223f406f84910bd20aec2bd80f50ee21e7c3e0889110aa1f7c40a882d062e12340b78a13099a14341a0833f084e133c328857f0c5103d604d80df092217a415d81d101ea2d2c18e83cd118a1d243d487c70afa133c31681b68503037c24885e90576026c2bd856301ea011413f83170fba20ac0b7834305020dc40c5824b03e206a449986a90e6215e207ac77b0e8e1e9c404880110261f143fe816f091a0d0c1e6836f0e621cd418c831b0cd61bdc07a822f018a1e5a2bdc09b0d7e1aec34e88fd0ac615ec1e687fc8af7026c35f869d0ac61aec47e827f0af30c5c1e6882a8ac7205456688ae89fb13f435f84350d3a1ff453f881689fb239c398869d09562f042cc44358d7623f435f86a911ce29ac64a40df8c422da421a8619092217a416b89b701be23fc21d8aa9136a13f41bd839700aa008c048c0910bb113f621d847508e2057c27e4553930a2f342ff4521992a142e3fe87c70696205a278ca6d069110d6248843b06fa244c2f384330aa20b5c27884350b3e23a221ac491087613f4037815f086a261a27ecb3908a913e62ab861f122513c621d8452881b032c242865c81bf1034346848f011a037c00c84fd082610840f48b6489df15e42bd44db802605fc531403784ea00da26bc44d093a1a8c36844738056220c25e886487ff182c51443c587ba011a1d4c5510bc90e162a8828e86731cac4c2430f81462322178ccab07f10bae0af812e853b175c1c2412f89f2005427f407781760b7424e858d021901664168841102a1174181833705d500fe41687df058a05bc065845d0f821e7c3b88c4311520bc402c884112461a9463286a70d5a1aa404d84d709b61bfc33786570d7e03e42318c7516be0dbc32a88bd0ff60c04097864505b601dc01f829d07fe0f1c1e2818b0a42224202ccc4311521f7c0b78325004a30442fb830f00b20b6c2ef87fb00322d7c04d86bf0cd603d202cc267052e2ad405d821d00b10c3e01283250bee10f43ef8409061a1162178cc43066a2a8c1338abb085e0c940128119024210f41c382f10bee12c410984fb0b16285c20482950bbe114a186c09b061603d4285865c8617221401282ef887a079a032c02d0d021a14315806509ae0e9c22f42eb902a0b8c3ef86a90d7e284a174c817061e1ff2139c3550c25088e2d9860e83f316bc61140698aa2258200ac069002a0cca0d5c551116501a60348a3d136e06ac30c81f90c2501a651e89b7035618644a88069001107e630d85f10bea0ea45cf41f78cb60d7a005c00b1179073e5fd8b94830f200c1a487cc81d7189c31786290cee07dc185811705d102560958a5280f30c0c19c81f915721422005c12b00ed0026004800a801b06f4654400b801a002a034ca3d035601a42218015136e01b42d9806b1662090c111860f00e20bbc075847280d306ac51e89b71662090c03489b70b6601b40388bb30a62153c186406980e2005451e89b70b6606ac598824300da01ac11182ef096a01a42a780c080d301b45cc80710b662cc4307899d11c20d6c186827305d601a402385dd012a061c38c81cf00f113ae26d88c288471c7c4758a3e80ef01dc3728649060a0db21e0c3050c91088e1e08538835706ac2d684f109de0024005c00b084506ae0d585af147a26dc57f85491649075e4188b0310c906ae0ec84eb147a00544db81ab03ae01ac26882230b460fdc5be85530ac617bc43585430fd517be2f7854318cd17be3e18c650fc5158e51e81ab136e17bc0eb45538a7620dc2a187e517c218644b042238aa6088c44445538aa614ec13985b30ac5154e41b82730a861f920ebc2730d9d06ae0ec86b1002a28f403589b709d613440eb886f111220ec23e81ab0446168c1fb8c68844720ec406855304e61fca0d5c88909d621bc23e801500d620ec3db87930eca26dc11184d1109a09cc3f982570aa620342d18825066e06ac492856b174a18642f8455384ae0c0c0c982c90ec61da445083350c322d520ebc015147a01ac4db84eb03ae154c31c8bf88aa728f400a89b709d601ac0eb85a309a2154c1fb8bb716ae144463345ef8b6617ba2a9c5a30b6609cc5db855316ad06ae161870d0e261aa40f1863f054a0a8c093845f117203340d583a3117d154e28888490fde1d4c41082c3066e154c35f870d15ea249449485bb111d154e35481e30aa60a8a0ebc5b303ae153c5db82730ac72c9c59b83370a2214c4404875303520c0c36a41d784e6158c30c867103ad158e28883ac83af075c288884883af2edc28888090fde1d4c4108303163210b419b87950df21da436085630ace262c0eb46b1802a27c231cc3f716f9168e16a82650b4509ce2a882728aa706a431c845e8413154c10446958bea1fd42f846918386) (q (ReplayFast.packedGroup 6 0x13740034169876a226447b855105be178c311854910560b6c40981690922272445780f50d1a123c06184d1036d05a641582bb0fba21d40b485df011a0054441840d0dd21abc48e833511a505a62a489c90119022e15d8169002a2d844e4847b0922022a0b4c2e1050e2bf4046c08d10e9020e04181690431009e013884882bf11bc0af8a4a81a3215422680d1004a12f442340db89220b7403b80b90212036c086415385ba09943258a7b02a606720efc42d0a86078453c86d30d9a18fc3868b5f0bf624a2062c5510189077641982a30d521cc44ab41d5905a21dc43387df1082120463241cb8f6200543e0416984c6015c12f414b881a1f4a07fc307078102ae0358884811b1f74055882a809f053c41688af10ee1f7c1f08840806b013c132808d002e013c16a808d01fe1c6c2a4895f09222ba448180b104ca28ac09f814b02d22c1c0e48035033f10fc2ec416992be11ec13282d50ce624840e480c30e32026c0b4866711fa07742fe84650b1e27da0b4c19f09821f740b487f8833f1f443f68169859e27420a5ca23115d04fe43a84c110d103fe0278549018b0994147408d809e0b5448180b104ca1524046828f018903b622482010392298a062c95f01da03fc06240ed87ee257c24c826505aa174426d8718818b257c24c860907ee11ec13282d5056a24840e483350e32026c1798865115e0c744ab86d9089d023602782d5120611cc03580b104ca15244af833115220314046813f08d613b40e582b4811b1524027895f05aa0994481847300d60cc454880c5096e32ac04682b5039203b400882f100ae3002046c26505aa1524046809f03920574339408d8e320234076413f84ca0b5427d89cb0ce624840e4829b00221e3a062c13b096a12e4235841905d5013e2a4804f05b623fc48180c509220bcc02782db1206152447f80c509223274239806b17c226ec0a78b69092a01143df876f0f3a1f7443288af058a05bc26384cb029617fc501858f166a06a415186a9027e22820a5c7310e6e1aa431f89c113ca0dc209fc6bf0e6203dc2ff8305027d031602782db1206031451f413d8892112c1ef81bd14c503162a4804f11fe031424e8b9105b6240c60f40c5809e26ec16d8903018a2074416882b09b22f14260881f05de205c2558b22818b152402789bb05b6240c062813d029601ac239414b85b614a40cf8045165205a40a587dd09821f4456388d50d1d05a643a84c110d22b1c46a86c6829702ac26080fb061502ae4578b89015504f602782db120626ec09e88af10ee1f7c2828840827b04f43e787d30fba1f2426c82c1164504f609e883301f703ec272413d858a04f443588750d8a052a09ec4e512e2248a062c04f13760b6c48180c5115e21dc3ef84c9058a219c0b4814f027a2102062c4d1079a26ec27b82db12061cbc38f80c50fa61f7426487cd02d21f2418489070fad05a617784f6818b1cdc31f87310d520d0c1628ad518420bbc30440ab81f60f32027c549075a310c0278015016218744e48b6105760b74489847b011611ec00a84cf099a13044d5878b0eb6207c43c87b10fa21fb44348545007605bc06580f90cd219b4333871f0cca232c13b857f0cf9022e3ee87f91056220c429887502de103401d80cb0a79013e1d68c430a92013c11682bb05ba02ac3ee87f91056022c457816f06862e2443a892f090a032c4ab86bb0cce1cc41b880f90d52075415440ab809e08b416e84c1015603145158885103e21a43e8831b0c0203ee39886a915a903161d6804f045a10f412c845480cf10f41b2867f00ce23c41ea40ab875a1524045c73904562bf2027c3ad188611ec24e84910936085c10d82850936127423d844d009e20b43fd86d10fbe215426b878102de00ec07c86671196248c420830d15ad013e2608491093a148c3c0804f103a1f8c3e3881f09b210f40ef81e7102d013e26684cf0936124424e847b089a09e41a1804f10d61ebc3c387570fd62afc42285450076022c28184dd000e1afc5478207049a2b62003c03b02de19ac35486cd01f22d341e78a7902d203141bb8006811705bc30081df0e6220cc335826717d203ea027c34309ca136439887350e6e19ac35481e30dee18fc0008a4d15aa1f0c3b987cb169a2a3c093804f0cbe18bc05580cd156e022a142c7dd0ff220ac4578b8910ea214c1a1816f058a00ec065892f13c5086e1d684910936152410d8013087e1eec1bd8459051a176210dca6315c605fc10a821d11c61eea10bc3ad093612442a482170bbe0a14149828904361c6457182918026298a142c549075a085c2ef871b050a0a2c22885d8850b0a642eb826908b21eec1bd83de842f0c041d6849b0a92179414882850846085c541840580260dec3dd4217880a015c10b8a0a884715242f282bb075a310c22c86b70286124424e85210982221418d84228a431f7441588af10ea0d0c37144058b961014505823704bd108e23d89ab110a21a43e887ed0ef200ec497816f13c50eb61d68c4303ad0eb600a861d0b0611ca0ebc1d708e50b062b987d683af152403581d718be2f8451f82c10d7a0c2438f8c968583132462587cc83af075c0358c9908e5075e62183ad07ee075c16084c90fb90b060eb814f0c120b040eb84d912ae1cc40f1896719390eb61d682dd12061a6c304814f12ae108c39743ad8942) (ReplayFast.packedGroup 6 0x3a400280e90c3e2d6c2f282770bc6000424f82e10b0a27140fc825f05de26da000c0010c3e178c2f280e916b62a8401e80fd09320b6417e89c481fb128429b82cc807b187c5ad80e90bf22a8460240018c3e178c23d85e501d209dc2fa830116b62a842b58bbd0922126c24e803d177e000201ec0e90c3e2d6c2f282770bc61274170849b0b0a00f444881f904be0bcc4d38082807b26dc28888a303f2169c30d81a3010500062fc8a2b0c020b8414f82bb0e621cbc39b866b0cb618fc00080fd027200f40b187e50a8a20ba0b1cbd90a8a0d2c3e14139906e0d2c3a040fd99261ffa01ec68901fa1a743808a090ab6063c0ca819308fe0b9c5ec803d0eee0e341c4811081d3187c2fa8aa1157a0c1c0a785e50576316c2f18b5b060203a424a849b05ea04e434c82468273232c169831e81d309dc49f861f0bea2a8455e8307029e0d842f185e50576316c5ad8139026a0c0407484a105ea26dc320854d0012091c34c88cb054a0a8c06181a902c611a429a4247914a091c28887d70a0e217a17acaa5102d03a613b893f0c3e17d45508abd060e0d8462d8b5b027204d44d48bbd09f20c2427b843f088222ec0748163136e003417a43078c3e2a8455e8306861311644c98a82860f14dc17ec61f00e60bf44d383058c22058430742fd801204bc2d788e085e7283446c42ef83f2169c30d84310012058430842d38a2230da163c82515c221f213bc61f0be1057e151850a815312542a783b3015210840af403184ae16e44008547006102b635f869d015909ae3f985730fdd002e19b86ab0d52262c35f8925117215c40054225865a09da0cec0cb058e25ac4b78a6481cb089457c40bd833a02f4238847700de0392134c26904d622ea168c211025d0b062a389288553030c045429b884204ba14bc33912510a562a88b68852717a42f385550c45054e13282d914f60b4c4808152851f003c4ad8a9d083e16da146c62b07161922144c447088a22ea143c45f08c6134c3bc428584ae150c0ed403f807e075616a8a9112ed00fe43b806103aa00fc51541679676059a0acc2fd05ee05641b3427793ae17ca11ac95304ee0d6411a427792a6184c5aa84f50011098e2ac890e84a70ebc1c883e482bf11d40af8470849b1f7c2c987d6847f068c525423d8e1e170200fc01f0eb908ae2978c2f0489084e5b885390426251a10dc531195216da10cc44b089222ea109c1611365083e134826b181507d62d585a9001107b61d88a1c83d72f2c5bc84b883c306a449d41df931a23d44ed413386b60d743488008823713d42798008817712c41418436816b1fcc16b882481670d7400440ad84f20c0c13e825318c62ffa01ec03d0fd9023e4358c67106d01ce0f586110842184a030c32504ce02d430c861f00e6003c00880bb0a46023c05684410166077c14b8a5b05aa1ed42ee85df00ae115c030839702360efc0388366815b01cc00780ad03c204cc133832505fa07b43a840bb80e6099c05d84470bb107b6109863483c301cc0078267064a296c02b860683bf023c0398447030202d430c8267064a1e2424880df06c625dc577836705fa01c40498aca8177060403980bb0eea21a40c2c4bd10ad02ee05a8619030201cc30f80ad04ce0c940478335017622140c28a32830301cc05a8619004a23543c8832f1715023e039800f04ce0c94217808f073a296a05dca2b04ce077c05d82d5052e060433d40bb96fa02ec3e888590efa207a0efc267030b110405982970bbe11520c0cb7d04ce02ec3e8885910f61df440f82d5055e0b4414a829715de1fc205dc98d0e621cdc0f1863f08c2030c25e87cd10c227cc42e8b5f10360b443f44073816a187c0568267064a18d403980bb052e275c05f40bb816a01cc03586350c3e099c19282db0176275c4e140bb95de275c0f0407383da18d405a861f041e01cc0c081850b1602d40568409080e2e8c0ef8043017617741f64185816a18d430f858b08122aa45d1845303be10fc05d85dd14c626da0c0c23d030a2812039c0b50c3e01cc0568267064a177c2ed849b052a01140c08aef040a08f40fa420f816a07b431a861f0c32099c1928abb05fa05641078297002e2a6210bc7d5112a0354425420f84ce0bf40ac82d50f6a17742ef84fd06ce2ddc0388c0f041e10fc21d843d0a622b0454c8a8308b5083e229845508121eb20f6c63504ce014c109801703c102d619285f4815b0c942fa8267064a0b7414b80ad052a2a9c03580b503c20604107861903da23441338125047e0d9c49841e184ce0c940f041f78c3227120f6c267064a0b7414b80b5052a2a9c03580ad03da083c0c08aef161a08120f6c267064a2aec17e8353024902ee1338325052a0a5c38d8aef017607865a98aba83bf099c19282db16ba2f1c14b80b301761a4c092806d02b2081455d41d789220ecc2a7848f033b104c05e416994c60e0429a415398be12640a982d301ba07b41e2847682cf0cac2f94113909215b442640998226059c19d84e3019207dc326408b93b613845384007800e11cc4db8025107e2abc0038473004a20fc4db87dd10ca122c04688af0ff2075c45386231536214c447831d03bd001e046882b087605a41e580070a9208b40458454800f148c3fc845d0fba0b1445783430f3a1dbc453862316be244c54d86bf0a76214c04c848d085a))) (q (ReplayFast.packedGroup 6 0xb5c63e824f008a01660a0873d042a0692012c005174a26dc00a80250c46006434d8c41107e2a6c47587251316034421685410b7a132434b40558896047201fc62312c1008e19585e10bb6059a00cc8a9172620f2002c005136e005402c80550032093c0118047069a15440e188bb035632a41bf80ba80330064002805900aa020416c8001136e005401285d70892112c45d81c9056a0ac406c8b9d077a08840da402380aa17641328055003226dc1278015004a0d3404780230962068c05d4023800200fc011408f80aa000400c89b7049e0d3445d85d9000a016404082d9002a009408281ff011e176c34a408f972e0bac25a81311751020616c89b7002a009424c829501ba054c023834d172d015600a8019004a00140408001136e0a5402c8055035a053c524892b0d9e023c2c9851101250156000800500b200644db8081052a011c00a8025029e126422188a3111220943f9885f109a0b0c244838f12122ee436d82dd00aa113c04d89af0e860432040c015003200940028059138a053c2518097176e000400c800500b226dc0408015004a2714251814f012e2cdc2a8813d17f21444445875d0f1a1ecc42d8849061e21ac1b480e50e5e0e7c1d080cf019a196c28d84cb098e09140758b1f00de0c8c02a82f90245025e5fc87930f6e1d9441d8889104a217c4268bc910de13641b4838f0e621cbc1d086dd03c6196c26584c7089e118456280f2810300540028059000200640128097029e020441d883d106e283c3f240818d9e020444580a301262122040c14f07b629043678081011e283c3998737104a262c31f82c304ae0a5c2dd8924812f00544e24059803226dc00a802507ee31345dc4005800a112c17c8058810302045e44093852e1fba047c849109a283c3f34059800a112c02c8745097101fe16b88f680b3005400c8025188200142258011136e00fc61c83f90832105c25a809308f22ee42a885330386053c61e80590a22025c42f403f880627342fb400d8a22028a002c001003226dc03f8015004a001400689d70bee04d425b84b90886112427d88bb014207e45dc400d802a0064012800500fe2ee40008019136e154400a8025132a26bc2ec8119040200340de85b71669001603f8001003200540128055017e26540028149007d015602a89d715d900fe56e88ba800b01fc00c8015004a26544d78b7d03aa00fc5ac84d9000a023a08cc01500da13ec4b1409790de1f5c3be882480ff000400c89b7002a009408c85f7012e008c02a83f5139a02fc45d820f00fe052616d88b080ff000400a8019136e025c01183f307ea22ec122839f023217dc01289cd041e26bc5be85d9095e12a402a830103aa0d8403f800907ce071c0b9803f0b1e154c1a287370c7e14443c08ad2812f005400c89b7004a15445dc8097023217c42ee8001003226dc2a8854f0bee0c0400a802515da0cb41fa83f3017e22ec10782990bb226bc0bf8a9117f20ef429c858f0f0200fc2a987310e6e078c31f8a610d1615b45694097823217c42ee8001003226dc2a8854f0a7617dc1808015004a025c576832d07ea0fcc05f88bb041e0a642ec89af02fe2a445fc83bd0a72163c01f85530e661cdc4c5863f01ae14443454119800200644db80150806008c2a8858b13ae087c2fa85dd1676025e00c8015004a2ee2011c02308220bc2033c3b90a5d008e20d85b7187201b40cc4019887a019c00c86b7179604642fb840317461274000814903fa025c0114149800200645d1849b093a019c4d085db023217dc21e86b71796100c2c5821d0bbe11ec554801517162ac43c181eb134a1444115411980322e8c24e843d00ce1adc00081190516176208cc43d179607f401189cd012f1c14612401980ce052400c849b165610f4000817d0506025c2584067830210f400a8067101a228c08c849d0032026c44481cd01be1fcc16481931332209460c8905121107364db843d023212742298b2b023e00640578001002a218c45d88f113320dec27d823f0142168208cc067002a228c0c0843d0002046461a847b0922126c4378a7509b2143437788fd1332236a033c00100ce06b208cc43d17cd019e0c0800100ce124424e81190d6e008c00782748047008c5468c3282330734033849b0bb61274248847b059a10f400080151656047c0be84b109a213ec09780a1083a14bc60d87350dee085c288894c80cf26dc21e84531656046408f81cd02e200640c081fd02420b3400a886311e2019c2688391169e0dec4cc856b047e14ec2ee8551008e042c0618b1f0b7e06dc3f142cd802a24aa115c89d11461f5c4378893109a29d404484d90a7e0de41b541eb917610f400a86b704560dfc0f54275887a0054090827511aa1c1427d84ff165e0fea0e6c06b073617d424e8b51039a0e1a13bc2df0751088e309895104460d6400442638a1a25f44b5424184da0d541398611084210042da8b3f048219e417f83290126049212fc3430ed1092616488c7062e25ea123c4bd100508d62eb8384831306242e987c483130b2c16787e082e709240c4821502e507e60de8b3483ef2e3c1dd895c833b186423940d181a2210a0b1c1f704c504e630c823481fb0fc41f740e987460f22000c9b9000100f60a788330f9e201440e84f1079900165ac8511104a20ec3f9819d0fad000630f8aa116b6) (q (ReplayFast.packedGroup 6 0x289a045c551124d00ce27180c908c100464db80d90bd60084008800704d61dfc04585a7086a00cc25580e303a6042206cc5eb00661dfc04585a7086a163c64f85fe802317ac21385eb006612ac3bf808b0b4e10d42c78021068617fc0718109062e074c26280f104d605c40508010811717ac0ea877f0bd600842a4808b03ba10d401984ab01b2004407d81b5092217a4003803505c103662f5802101161dfc0ee84350066327c25585490142060c13582dd0212000c0e98a4909ca2b8430081b5084e13440a1806710c6048425a409f893a2512041c2e114b100ce2f5802101b2020c3bf8035177203b43bf8549013e00cc1e1813b02ae14bc1c0899882af15241c140ed8efe152404f852f0efe00d42a480d90bd6020c01983c3076e107420b80030982292421380ed0976218c09040d9813e28bc3bf4083813e1dfc2b585eb01060d741ad80090042152430e8aad0d0d020e04f803307861dfc2b5815701b2152430e86870b9a107411b8a2f0105055e2f5809f0efe185430e802082771dfc2f580d9006a04240e78a4915ca0752070c2af0a71027e3bf80d9006a04242a485eb0b5607d401983c3039e292413683530982109c076811f10c60fea019c77f02ae00cc2d481ec8067055c01980e1036a04ec3bf854b0bd6027c1d7852f1496163c2d3843501b200d426c800312b2292439a826d06a61bdc15982d900221324242816f02e2143424d842504a5038e3bf85eb006a008206cc5eb0041027e0ab85eb004203843bf85eb006a04240e78a4901161304213843d10c6048416884b4811713240b8403381c217ac3bf854b01160ec41d78033149e008401a81090bd60bac0e78a4903aa02363a6806a8067036404f8032811703843bf854b01c6036429785350b1e169c1568011018606d42f58435090a022c2138021011a024a071c77f03ea2872070c77f0a960ecc4ad815d01c603820aec5eb0efe152c1d9895b051211d424a8020827717ac2b5877f02760b5c010413b83862d24092854b13be04ec0ae800903ea08e40df820907b2173a0f0c4ed09d200220e7c5eb03aa073c13c8015000507762f5801503ab130421341cf8bd613040288426839b25c431b40e183ea019c07041c787722db20dac86f0ae621aa0b8c85f0ae6216a0abc84d0ae62122084cb21101100463eb85730fa5003e0088157001d00465f181570021031616c864e8103031404040b985aa1c5c050849d0172011c084807712f203640b841a785aa09940e482b111de057407341a58a8e266a0b5c4df02d506662a0842d0dca31c42e2859d0ca213ba0c6c2690bb10296248800119360a0405480a4830712742f440bd892a24d4021854f0766257c05e412b868e139a04ac54304ae22e409580950ca213bc4cd41818ad2165c2ca851882ff1864308417d839205ce09185d882cf120c295403d8bf200f20afc0150481056e0e7883882a717ac47540f388ba03ca0a8c47d06d10526242826282830af412f40ed888603b209ec4850ca504c610c88f0824b2dcc5b64123887e048a070c0e1117502be05788ba8243048445d4123888222ea008c0110249003e007812481cf003c073411d8fb21f0c28487c88233220c2698874821b134c216850d09820412085c505098220d2048c0910ff904160b787dc81eb130442340f390460ae423083a501961f2a075c4e106862072072c6231529036e02380db02a102de159810b021230b405b8170811f153c04740d18a9e0ecc4a785350b1e0782060c2d901ba03042eb863b0511030616c8499150222d4068876b0181034624c88b507762a040b0825d04c209bc138821281832dc42378438817f0584060403f81be00fa05dc43d08a6115459583950f59025e05c8766811b126c1494051800e26da01fc6231225001e00280150aa2001c01a803e800f024c0508007093612442a88051011a10f42988a630a6a08ec0fa408d8522011404681f1034a014c531853500220dec321408d811a08dc0d3408d802a096c10d40598aa20b5c02c4051800e024c05081a90386124400a842b00a2015440a4051802a0014248808d015210ac2488005002a02ec35386a90e3e1cc418b80970bda0f341a180510ae62e1a05dc2a71266135a054cc5d0f8e0b2c3fe40918686205202ac7c501f62012003c007012615442f188f705ae2abc21e8005002a188c2d481f5012202fc02a80bb0a69015621e805502b6063204bc815086a231202ac1bd012e10f402a84bb06ca114a04bc11f012d024600385510bc6001400a88f70c46171c04881e90a5a0faa048c5510126001c2f18005002a188c2e382530b9207d429a8091087a176402a88bb08a60f5c0c140918aa2024c00385e3000a005431181f502b61402003c09311ee0b5c15d8aaf0aa2028421e80a90d66023c298852f035206f40f283af117600542f18005000e188c04883d30b9e15ac1d58c7f140a2b3c0a780d115b60ba40ee884081a3053c39187290d5218fc0af82e2812322ec21e809108ad02a604980bf0d6602a205fc8f705ae2abc0508551002a03d2054c0930aa2178c47b82d7000a2abc0508015000e188c15d843d0a6214bc0f280a900de02ee3068452815310f400483b711c615ac54184570136080c45240a1893a0b7c47b4097827a01bc02a89930641024e0028332811f02a44a740818aa2) (ReplayFast.packedGroup 6 0xc400a803b0016163c01189b700ce022401284728113214c41581190fba04140a44025808a163c01181d9136e002c018803b00ce005401980f5012e01f403a84c110fa207c3e8802502161fb416d8b2902460222051c0cb058a19f204bc0150e4e1bdc04b84830219025e39181e30cd61c7c0e5875b0f1621f440f87d106de120c2b789d3058a05bc07c83c702cd022660481e7100d01de43e856f108e10b405080db0fda201c0d2858900f9019e4ce817f02c2068c097403b806226dc011858f00ce00ec018801508e500ee0188015136e008c2c780670076211c26088528077163c01189b70062019c006808b002a002c0ec842d00761f5c3e187cf0fa21f74241810d0ade074c37a4067933a05fc30c835b02c2179400482ab083a14ca01dc48d03b210b42c78023136e022c00a800b02de00943f587ed09a6143437981e3002a1fb4269898f0a5d00960ec848d085a26dc011858f00760b3c2a3852f0a620e7c0d48076801b0b640c1400b8016008c2f480230932002c48b85e5001a00940ce8030801b26dc00580230b1e019c006818c806300cc4e2400d8a5e119c2f4400b801a025c00a84730046003401889b70b1e019c2978531001623a427a811b15fa15740e0826905c1002e248800d087626dc011858f00ce2eac52485310352125c04b80150062076404485950b2e0aec06182ad136a2f440de800b014600a43fc40a3814620ac058c4c1103d028e19b8b7f0541002e3d0873f0ee61f2c3e387c318a6095c2a3800b0541025e01189b70b1e003430c899d02fe254c05f400d801a022203bc3cf0c7a25b2018c089004600cc24c8031012a24aa018c2dd05be00cc0848089112e02240ec856f002a0b7416f858f136e125c06082bb00ee29245fa8097005215bc12b80e306da2644018407780ee26da04bca49066e1f8c1748097103102260198023114600540448499039e025630c85e2811300cc45189b70b1e1f5c04a880d014622840bf813901120cd41a48a488147005450c40958fae076401988a3002a163c16d87f304ae0224103833502fe073a044c0331146005443e86c30dee022426088a0811300cc45189b70046163c30c899d0bc62a6c268847b191d01f66048a1880ef163c011852f0b1e008c46b80770776002420a84690046163c0338baa80ef0a2429785310776304a01fc3fd121500ce0ec80890b2600cc450803f00fa1a5c050849d0fe601dc2fc802318a206ba03ec44d0b2600cc5f7403f8bf209342c98033114217e40118623007e06bc2f18c4f104a03ec0ab886e807f164c01f87f30066228403bc24914f900fe2fc80330c46164c450802303a2132434b89130bca21bc07d80b48067164c04485f90046163c002807700fa093401f808b0046164c0028077011217e403e824d007e0a7c61a814d09aa1edc3b287930b36167429187f30086095c167809503ae126c437895f090a06bc051854300661afc37987310dda1434261812b18f100ce0c9868903c614540ed8033037102562c98c8d14f900fe2fc82c7104a306439b80fb0c7e21bc5af803f0fe501f600285f90112008c03b859b0b3a164c0c180a105b20b743f981af012a29f203bc005029a12f434b4023804617e40518511004622742cd859d011215443f980b100fa00140a6854f033617e4051804709aa039c03b849d035e2f940b8886f0906025416c826d02fa02dc15880c3066a077a04ac2c90326095c3db87650f260b1c4128c190e661cdc0a0898b0c7e0c4c04a4171893a10ec0608825175606dc1dc80c308e9053643f859310f9039e43e84d5191902c60ec80230d2e01f4002859301cd008e4db807d0b1e05c40bf899d0046046c12180b1175e0ee4236818c816301f42c781710046186405886948047153c01381d902e2163c03e8619060a26740978023029a008c215807d02e2163c0bf8619060a26742a8812f083a0cd40d087ef10120afc2a887ef111210b42c78561175e06a415186ab03a7262c0d241a180fa05c42c7817f0c320c144ce8551025e107419a85110fe6203415f8193175e06a415186ab123e0a120a6c06100e5008e0b8807d0c3200140118a57146a01f40028a39097a27ba073c4bd10f9008e3108022819303240a6402380fa163c0bf83550c32008c0738695133a18641828c230012107408d89430942157c4bb895d0245039e2a7888711121644445402380fa163c0bf83551492267430c8c2302360cd418281d30a9e075416a8943044a126c011897f03422b8c07388ee83ab2a2c0c48511113a17543f941d3933a13442888c8c80fb06fc00a80a30a2206fc00a88a3136e028c45085511702161c03e8bed155210f4437845309b2127464641bf837e073e50c88a0837f225c0dac4c110a1025e2168589034901de16e849d00ee025a0b8ca850145055e2488b7a8277005c03540b18c1e18441ab811a81232044170820d0162201409d8091102904ee00a880702761244123413b802a201c2f386190982204a058c7fd0f8a04ec4008157002a02c4403880f09a605760b78149885a05220abc7c50ffa03ec40a413b8a9e1c5c2f485e51006125440280fb102a132430c88128123083440685f901221f8409d880f141e202209dc2e1000208b440984910992200a084c815115e224445482490ff503b62bb8ada81c708cc60440d99906)))) (q (q (ReplayFast.packedGroup 6 0xebc03683e7006e00ac06c802880430184003801d0166126c2a781bf002a10f405d80e510c6015c0298043032e00ec01040b3947e045c003806f023a002c4e285fd0e66262c047406f80de28d400a8005003a188c48a891301470bec554406f80de04e4044408f8d9e043c0d680d680df007421d808f138a002c00386cf09aa17f408d81d880c3099c030813b146901860308088800f00742a8800704ce2abc294849100de1762016c117147d001e003802d037d02760f1809c805b007405080df005a00c6007842b0c322714000800b000a00c439881e3146a04cc522809d881a121a016c0050002002c00e80df0142003c0548551085629442f1847b008a0274016880f100205743e2409d90de21c4435884501aa15b42a08104805b0074050800f0856169406f855100de001451a81d10a4612cc065840d0dd2176432c86af006e1984153837502f600b434080a3013a04f2022c4d10221003e007826d0275003e0078045037d02262608a3e808b0d5400e861902fe04dc09681250b620a6c17584390421003e00e826d001e05ca015c123093a00aa009c0a10089003e0a0801d04da01dc51f8013000228d44db8863001610ec11a800f03b20004367808901661b22007c077147e26dc43181410002153c1478ca906a20f9c00781c481672d6400089c5016602242ee8113056a120c154414180ee007413681c9037617640a18a3f000227140058c1b07c62692044c00b0236022209bc61904e501ae09b898c803b01ac51d401b8036007413d412d800218640af40ff814226da044c00b138a29a45ac405f938a000425180610be217d41a7800b0ad6275c0968a2b00be10ac1368a570252051c0a0833503b202245ac811b14d1022616b8089045203fa0a0c00b138a18140a081d8828f126c044845a8283002c08d8045136d046e08d8732825314ec2f285e305ae126c367405f8946002c4e2829f00621cc439986a9131626dc528834303b204a4367827706e6150402f412981ae1444176408995a205ca012c3370c8e05dc1af400f84da009400782fe810f0c0c35f86bd0d3a196c13f82e506be08c40a380870252022209fc89b002a21ea09bc8f51401021604282a4826b0d0c618413381ea21aa08dc98b021d045e00a807680672ccc08d40098b6216cc5b78033001210e4105828913d2071c23c40e1806607dc1dd828901c211e2040c23501820202049c44d0125022608b8675011101460288a3480b308d402c4131839a2992095c49b0e9504962d989130236149c4c3400f826a003a08fc11910d904765ac811989b2134c4e28015146904461118a2a821b15dc12b897480b3093c02c4045846a093c022410b895a0c42084c29d006d03ce08480f309061f2a084c48501e50416387892c81ff048c22c40fd90921e544c882c081f325dc0d3812280e301c42ec8af1195103563e780d51089011602c8b63008903d643c814b104102ce0598bf280ab01543fe40eb825e0024523861281cf08f428640e394920cf41a5811c817f02fc04440b3824610ec0e4816880df048c0de829080670d6c0594021824200ca00bc43d03ce005c0028a3c802f005c009811f087a008401984528043038c010843d093a0a0c00b806f087a26b422c80e700a62baa071c11f0e990086010811f00da07843a64021802e004c08f806d004209b41a983fa8043005445680e311560084414862513d9005e01b801681cf004c036843d040a0a0c22c87bd07ea2d4458540e390e61cb426980151101017e02f884480bb0c540b640498092017407e40db80ba01240cc40bf809203fa05bc04900ba0a32032c05d00920192017c049005d02d602e804918e102c602e8632815f017402486e481570174024811080f7017403d40a380ba18aa04bc05d0c5d022602e8049117901f602e80490ca9017e07d87ca80bb1e34288879280b710741ff8398809b019c397404b88761274249864b02aa04da024c04b00be013402e804900b6233c28887b280ef06d450c40758bd2115415d89fc80cf1c7c00888c480770e44575845680670864098832f097100c62fe85ff01d60c6a015c0af08a900a617b84fd02b2090c298402585ee0d4c1a8800880470fdc06d400b80162d640118033006200a426080511109008e0148031004a26dc0118015009e02c401189b7006200a401582db05be0764019801500ee121450c84c103961d6c3c5803b100d00ae4db8025002a00c438b802a809f04cc16b812513bd00a60188033009e1fec00a8028809f019c027801500fa26dc012803103b2022412483f700e90226260887880fb019c0278015006217ac00581d900661e045d28a190b2e165412b84c1099e13340e5875b0f16207c3e8836f00fa17b418c86290ca20d044c088b880fb1c8c39486a90c7e028c18c8a7680ef13043e8404f806217ac012800b136e00cc011862314a2178c24f84c10156013a033c0310bd600944db803300ce00543118a510d35019e4db8025004600c42c7852f0a620ebc0e48b6d0bb2048c01540318b1e008c4db800b147e019c01840258b1e008c4db800b0062019c00a813f0b1e008c4db800b0062019c0128a3e807715bc2c7807d0e461c9435481e30e06146c2b2856711f214bc0c0839f18f500962c781d9136e00c400a803b0046002c0338025098201dc239402583b2) (q (ReplayFast.packedGroup 6 0x2292005c003000e0014215800114920c0c15e800f008a004c36787ef001609fc04d89b48017000c000869f1316002c3f9856d021d004e002842b057a001c52483370876124406f8a3f00ce242408b89c4801f00040ec80050856001c5248303066e000c00085090d7e1a74383800b01f9000e0078003002a28d42608a3f0c322a6c00880050856001c524800103621f6c10683030dce15d2007c003002a28d42fc81630111000e4db80050022001c524842b138a000c64880a9029e0342006c50f02b500260008011000e008a002c009099228fc0028a36801300ac00880071492268c02280091006217418180c1010206240568bd4801300ac007800d006600240708616801b003c02289a30022001c524880b060600343ea816f059600ec5e9894108150036015843b0002003401680370abd003e02289b7138a00ac0008011000e292400980c10312009c51f8bf5001e019c35e80e2804f00ac00080c10026010c0eb89c5000e2924002800b004d011600081d8807700ac00a8a3501be022201bc2d701ba126445a8a8100b6179a016c02b001a012c1ee8682805726dc01589f10002004401b82d9007600b40e1807f0116016408081ab056e107c1104037806e00ac250807f007600b201bc0370056001c52480c5008a28d400a89c50126316442b40458946153c0038a49006e00ac00080c516fa12f42398185098621843aa8a310f9a0c0c0b78099006a271430c804f0be21fa45ea800b10be15ac12b86bf01ce01e434e819100f500de0158011100600dc01dc015146d00de00888050056200c0038a49138a0cf40018151073e06ac4db402b800200ac0ec4035867a29ba015c007149200d4014801316c6000401b8433005627143118005146a28b44fa873103c6029c5a18516805700a401b802b086500de01a802900262d8c00e811d014e145c216810b0a1e147201ac0290026000400888951016001c524802916c6000401a801d00261d8408f886d10961f5410b8037060610b4165816f0de61bd437d89c5027e032434e86cd131600ac26188870252002c13e892d14ce147c07480b4802700440094037800e292443687d517be315a01ac001000e292421980a10ec2047c436884b110e10b4241802b138a188c19e89f5000a1ccc39a8a3513161bdc03584bf098605ac1d180da806302ac2534029805200b60038a490022000a011c6190d29007600e80230f9d00a6014802b8c3200b200ec483003900a60088001000e1a540164001805200040164029800e29240088003138a000451f84c9000e292400880291006019c19e86bd0e5e13040c3834b13ea255c51a84d1023a110c08a8499026900a64db8011002626dc05089c5000e000451f80a50022001c524811d00aa01344fa4023891a211200ec4850f95005e25e89e0802326dc00e80010016007400081d9002200740028a3a8023001c524801d004618644e2801101be000400b80bd000a009e51a84d5004e1c2447e8602804f1b3c0878113085a170c3a9856d1919008e008843b122a09644da401f858a05bc1e687310e6a1cdc35486f70c7e031c286822f18ea03dc21480be802300445ac401d8022001c5248a3f0992007400f884510ae047400b80350f9e21c424680d50de21c7c076886a803f007c01a8007147e00b44e2862300ee008c0ab85e70146054a011c00714921c7447e80218016261200fc035005a28fc31181570bc500761fb801d006a02f200eca3f0992004442b8a51006a045c3114011802228ec0088119002a00d400281d9138a001c5248a3f0992216c2bb8b22802300d4008845d002a27140038a49000a2e940058a3f0c622e6a008c011002f02e40508022802328d4008847b090a120c55787d70f861f2c01a871703b20b543e980170855004622e80f9002210ac06584b2802f16e42b6800b13ba02743864011946a19740f18731002201a401a800b14d2271430c80888023117407c8a350cba1ba43578007149210ac3c08910801f1f84404833d0219001e4db8007002e15ac00885f7147d001e00b856b003a004451f8b510be2007c2ed800708762aa41c98baa800f001c00f854f008e005c0088a3f0ad617c42ee85db001e10ac30c89c50002002c0028a3500c213542fe87310d3a3124194830100621d9c04d8c8b04fd007e00b8011147e15ac00e85f1001e10ac30c89c50002002c0028a35000e018426a85fd0e6e18fc398869d18920c0400f803103b2060c15d834306da1d4c12b856d0fe5007e21d849100e9005e007801f0a92001c00e8021146a10f400b886300e2009c48b812f005204840464029803a003c00f8021146a005c0038549087a01c40138917025e060c03084050289009e007801d000e018400f8027087a15242ef8029080a114a014c0370275009e04f80828043128c00f8001037d007e0308007003a1134007842b001601bc0108005146a00a430c8a51008a2d643678027011e120c0ec870d0e261c0434e81e30c7e130c00f840d024e118422f84eb0bea17c41a780cd073e0e8c180832718c204240cf802b012202c407a402b80c600ac15d8175012e01f4128833f06d900a6037800f00420014515800b138a17f451a8007003a10ac02f803103b20d0c01486cf023500a64e2800b00c2001c00e800f08561c5c2a782bb127606a465485350436) (ReplayFast.packedGroup 4 0xc405783a7081d0036003800f14920044002842b066e1afc1a48013001a1f4a009c009138a005451a84c1147e18640148433002d002e00187cf000600a430c8277014d00260038a490002002439880208013000c08e80030002002443880050856003c15e8011000e1aa449981a914922994061800b06061a7413e818f032a062c19b827f010a026c00d86cd00521e6401e873701e20b7c31f87f700ba191c1b6822701a601ec0b2824b189a198c083810303de211405b847b007214ec1e84009801e002c002842b057a001c52483030d3a09f40c783370d5209fc0428933003600a40e88003023200d431b87370c7e01740098009089a144c0584013800a10ac00782bd000e292419b83030c6e1cdc31f836d04961a7413e86a9126606a40c5802905be18840f7400b800a10ac00782bd000e2924181833700520744001886b170e1d7407d8637026224f43e987310e5e1cdc06780cd03c6196c31f82e5044e05e4626884909061c8403240098c6e1cdc31f82bd0606089c39881e302620334067833716fa00bc0324003936e00a40038a49002200142158003001600244e2814f052a000400c80a9002612f4028401387d2200c3aa8843030e1f3418186c302de007c01f80f10dee2b0c04389848013002c00a800908e5002e005800f8022))) (q (ReplayFast.packedGroup 3 0x11ec04a8088802f004c0038a49000a10ac19b800f057a003435482a3002e14943ed40178232078c014845f08fa120c16f89e10256321a009c007149200142158337001e0af400686a9054606a408c81e30d3a0c0c014855100260b7c050827d031614d40f9839f008229cc22f4013801227140148551000e2924002842b066e003c15e800d0d520a8c0d48015146a078c2608a3f012a11ec4798286801b000400180071492001400489c5002a076451a842b001e0af4181833700521ad435f86eb05ca0d243fb805d0c8e0db412a8251098228fc30c8073001603ac08c83050b1e003413b8c350e7e01240fd807b097e) (q (ReplayFast.packedGroup 2 0x3fc42b4001801a00040088003000e29240028009138a00540ec8a35001e0c0c215833700521f3c61e8a1302de1af4361802500ce1bdc51f861906fa007425280d4801b0014215800f057a001c5248303001a1a7400d81e30d5200244e28015146a0cdc01481190e220a8c00980170faa03cc0d98559005e) (ReplayFast.packedGroup 0 0x51e8029000600244e2800d000203bc0058a3f0992))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h46 h48 h49 h60 h64 h114 h117 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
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
  have good : Claims4 f s1866941 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4051,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1035,(R u70 Z1938 70),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4137 u60 60),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1293 u25 25) u58 58),Z2227,Z3500⟩,⟨Z562,Z1481,(R u48 (R u46 Z2436 46) 48),Z3778⟩,⟨(R u65 Z824 65),(R u65 Z1681 65),Z2776,Z3952⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4070 u114 114),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1105,(R u71 Z2004 71),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z433,(R Z4160 u117 117),Z433,Z433⟩,(R Z1343 u25 25),(R Z2271 u112 112),Z3569⟩,⟨Z625,Z1512,(R Z2567 u58 58),Z3875⟩,⟨(R Z894 u114 114),Z1748,Z2820,Z3979⟩⟩,⟨⟨⟨Z187,Z4089,Z187,Z187⟩,(R u71 Z1152 71),(R u121 Z2100 121),Z3341⟩,⟨Z472,Z1378,(R u48 (R u46 Z2332 46) 48),Z3617⟩,⟨(R u7 Z695 7),(R u32 Z1540 32),Z2659,Z3904⟩,⟨Z931,Z1798,(R Z2883 u64 64),Z4013⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4119,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1213 u96 96),(R (R Z2193 u41 41) u59 59),Z3417⟩,⟨Z516,(R Z1422 u96 96),Z2394,Z3713⟩,⟨(R u71 Z732 71),(R Z1582 u96 96),(R u49 Z2701 49),Z3927⟩,⟨Z977,Z1839,Z3098,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4056 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1067 6),(R u70 Z1950 70),Z3246⟩,⟨⟨(R u1 Z379 1),(R (R Z4148 u114 114) u117 117),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1300,(R u48 Z2234 48),Z3510⟩,⟨Z577,(R u32 Z1485 32),(R u48 (R u46 Z2450 46) 48),Z3826⟩,⟨(R Z840 u113 113),Z1696,(R (R Z2801 u114 114) u117 117),Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4074 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1118 7),(R u48 Z2019 48),Z3318⟩,⟨⟨Z446,Z4164,Z446,Z446⟩,(R Z1347 u59 59),Z2313,Z3575⟩,⟨(R u6 Z638 6),Z1517,Z2627,Z3879⟩,⟨Z898,Z1760,Z2838,Z3985⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4106 u114 114),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1158,(R u121 Z2107 121),Z3373⟩,⟨Z481,(R u32 Z1386 32),(R u48 (R u46 Z2341 46) 48),Z3651⟩,⟨(R u7 Z703 7),Z1547,Z2678,Z3909⟩,⟨Z939,Z1820,Z2894,Z4018⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4123,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1251 121),Z2201,Z3433⟩,⟨Z524,(R (R Z1453 u25 25) u61 61),Z2419,Z3724⟩,⟨(R u48 Z746 48),(R u32 Z1589 32),(R Z2724 u61 61),Z3931⟩,⟨Z985,Z1849,(R (R Z3102 u122 122) u123 123),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4060 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1091 70),(R u71 Z1991 71),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z402 65),(R Z4152 u114 114),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1307,Z2252,Z3519⟩,⟨Z590,Z1490,(R u57 (R u49 Z2493 49) 57),Z3830⟩,⟨Z856,Z1721,Z2807,Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4079,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1126 7),Z2043,Z3322⟩,⟨Z454,(R Z1370 u123 123),(R (R Z2323 u110 110) u125 125),Z3589⟩,⟨(R u70 Z661 70),(R Z1531 u96 96),(R (R Z2642 u113 113) u123 123),Z3883⟩,⟨Z907,Z1778,Z2849,Z3997⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4110 u60 60),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1172 32),Z2147,Z3382⟩,⟨Z495,Z1403,Z2382,Z3658⟩,⟨(R u71 Z717 71),Z1571,Z2682,Z3915⟩,⟨Z951,Z1825,Z2909,Z4023⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4128,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1258 121),(R Z2217 u123 123),Z3439⟩,⟨Z528,Z1462,Z2424,Z3759⟩,⟨(R (R Z789 u96 96) u112 112),(R (R u32 Z1612 32) u64 64),Z2756,Z3937⟩,⟨Z1000,Z1866,(R (R (R Z3205 u110 110) u122 122) u125 125),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4065,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1099 70),(R u71 Z1999 71),Z3291⟩,⟨⟨Z417,Z4156,Z417,Z417⟩,(R Z1319 u122 122),Z2259,Z3563⟩,⟨Z616,(R u32 Z1496 32),(R u57 (R u49 Z2505 49) 57),Z3866⟩,⟨Z872,(R Z1743 u114 114),Z2811,Z3972⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,(R u71 Z1144 71),(R Z2062 u112 112),Z3333⟩,⟨Z463,(R Z1374 u123 123),(R (R Z2327 u110 110) u125 125),Z3613⟩,⟨(R u70 Z673 70),(R u32 Z1536 32),(R (R Z2646 u113 113) u123 123),Z3895⟩,⟨Z924,Z1786,Z2859,(R Z4006 u117 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4114,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1186,(R (R Z2168 u110 110) u122 122),Z3388⟩,⟨Z506,Z1411,(R u48 Z2388 48),Z3707⟩,⟨(R u71 Z726 71),Z1576,Z2693,Z3920⟩,⟨Z972,Z1832,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),Z4028⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4133 u114 114),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1269,(R Z2222 u123 123),Z3446⟩,⟨Z552,(R Z1477 u125 125),(R Z2430 u112 112),Z3763⟩,⟨(R u1 Z804 1),(R u49 (R u1 Z1656 1) 49),Z2765,Z3946⟩,⟨Z1019,(R (R Z1901 u69 69) u117 117),Z3211,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4052,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1041,(R u70 Z1941 70),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4138,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1294 u25 25) u58 58),(R u48 Z2228 48),Z3501⟩,⟨Z574,(R u32 Z1482 32),(R u48 (R u46 Z2437 46) 48),Z3806⟩,⟨(R u65 Z826 65),(R u65 Z1684 65),Z2793,Z3956⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4071,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1110,Z2005,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z437,(R Z4161 u117 117),Z437,Z437⟩,(R (R Z1344 u25 25) u59 59),Z2276,Z3570⟩,⟨(R Z627 u69 69),Z1513,Z2594,Z3876⟩,⟨(R Z895 u114 114),Z1751,Z2821,Z3980⟩⟩,⟨⟨⟨Z188,Z4102,Z188,Z188⟩,(R u71 Z1153 71),(R u121 Z2102 121),Z3352⟩,⟨Z474,(R u32 Z1380 32),(R u48 (R u46 Z2333 46) 48),Z3618⟩,⟨(R u7 Z697 7),(R u32 Z1541 32),Z2660,Z3905⟩,⟨Z933,Z1799,(R Z2884 u64 64),Z4015⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4120 u60 60),(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1215 u96 96),(R (R Z2194 u41 41) u59 59),Z3424⟩,⟨Z519,Z1428,Z2395,Z3716⟩,⟨Z735,(R Z1583 u96 96),(R u49 Z2707 49),Z3928⟩,⟨Z981,Z1841,(R (R Z3099 u122 122) u123 123),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4057,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1073 6),(R Z1952 u110 110),Z3247⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z4149 u114 114),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1301,(R u48 Z2236 48),Z3512⟩,⟨Z578,Z1486,(R u48 Z2453 48),Z3827⟩,⟨Z845,Z1699,(R (R Z2802 u114 114) u117 117),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4075,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1120 7),(R u48 Z2025 48),Z3319⟩,⟨⟨Z447,(R Z4165 u60 60),Z447,Z447⟩,Z1353,Z2315,Z3577⟩,⟨(R u6 Z647 6),Z1525,Z2630,Z3880⟩,⟨Z900,Z1763,Z2839,Z3986⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4107,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1163,(R u121 Z2109 121),Z3375⟩,⟨Z484,(R u32 Z1387 32),(R u48 (R u46 Z2342 46) 48),Z3652⟩,⟨(R u7 Z706 7),Z1549,Z2679,Z3910⟩,⟨Z942,Z1821,Z2906,Z4020⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4125 u114 114),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1252 121),Z2203,Z3434⟩,⟨Z525,(R (R Z1454 u25 25) u61 61),Z2420,Z3737⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 Z1595 32),Z2753,Z3932⟩,⟨Z986,Z1850,Z3158,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4061,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1093 70),(R u71 Z1993 71),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z405 65),(R Z4153 u117 117),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1312,Z2253,Z3522⟩,⟨Z596,(R u32 Z1492 32),(R u57 (R u49 Z2496 49) 57),Z3832⟩,⟨Z860,Z1724,Z2808,(R Z3969 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4080,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1127 7),Z2049,Z3323⟩,⟨Z457,(R Z1371 u123 123),(R Z2324 u110 110),Z3591⟩,⟨(R u70 Z664 70),(R Z1533 u96 96),(R Z2643 u113 113),Z3884⟩,⟨Z913,Z1780,Z2850,(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4111,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1174 32),(R (R Z2164 u110 110) u122 122),Z3384⟩,⟨Z496,Z1404,(R u48 Z2383 48),Z3660⟩,⟨(R u71 Z720 71),Z1572,Z2683,Z3916⟩,⟨Z952,Z1826,Z2910,(R Z4025 u114 114)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4129 u60 60),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1260 121),(R Z2219 u123 123),Z3441⟩,⟨Z549,Z1466,Z2425,Z3760⟩,⟨(R (R Z791 u96 96) u112 112),(R (R u32 Z1613 32) u64 64),Z2758,Z3943⟩,⟨Z1001,Z1880,(R (R Z3206 u122 122) u125 125),(R Z4043 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4066,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1100 70),(R u71 Z2000 71),Z3292⟩,⟨⟨Z421,Z4157,Z421,Z421⟩,(R Z1320 u122 122),Z2263,Z3564⟩,⟨Z618,(R u32 Z1497 32),(R u57 (R u49 Z2506 49) 57),Z3868⟩,⟨Z873,(R Z1744 u114 114),Z2814,(R Z3973 u60 60)⟩⟩,⟨⟨⟨Z161,(R Z4085 u117 117),Z161,Z161⟩,(R u71 Z1146 71),(R u121 Z2093 121),Z3335⟩,⟨Z466,Z1375,(R Z2328 u125 125),Z3614⟩,⟨(R u70 Z676 70),(R u32 Z1537 32),Z2647,Z3896⟩,⟨Z926,Z1789,Z2863,Z4007⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4116 u114 114),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1190,(R (R Z2169 u110 110) u122 122),Z3405⟩,⟨Z507,Z1416,(R u48 Z2389 48),Z3708⟩,⟨(R u71 Z727 71),Z1578,(R Z2694 u114 114),Z3921⟩,⟨Z973,Z1834,Z3095,(R Z4029 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4134,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1290 u25 25),Z2223,Z3462⟩,⟨Z553,(R Z1478 u125 125),(R Z2431 u112 112),Z3764⟩,⟨(R u49 (R u1 Z808 1) 49),(R u65 Z1670 65),Z2766,Z3947⟩,⟨Z1022,Z1905,Z3231,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4053,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1053 u69 69) u117 117),(R u70 Z1944 70),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z370 1),Z4139,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1296,(R u48 Z2230 48),Z3505⟩,⟨Z575,(R u32 Z1483 32),(R u48 (R u46 Z2439 46) 48),Z3816⟩,⟨(R u65 Z830 65),(R Z1687 u113 113),Z2794,Z3957⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4072 u117 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1113 7),Z2011,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z440,(R Z4162 u60 60),Z440,Z440⟩,(R (R Z1345 u25 25) u59 59),(R u46 Z2280 46),Z3572⟩,⟨(R Z628 u69 69),Z1514,(R u49 Z2610 49),Z3877⟩,⟨(R Z896 u114 114),Z1754,Z2823,Z3981⟩⟩,⟨⟨⟨Z189,Z4103,Z189,Z189⟩,(R u71 Z1155 71),(R u121 Z2104 121),Z3353⟩,⟨Z477,(R u32 Z1381 32),(R u46 Z2335 46),Z3619⟩,⟨(R u7 Z700 7),(R u32 Z1543 32),Z2663,Z3906⟩,⟨Z935,Z1803,(R Z2885 u64 64),Z4016⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4121,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1246 121),(R Z2195 u59 59),Z3425⟩,⟨Z521,(R (R Z1450 u25 25) u61 61),Z2396,Z3719⟩,⟨Z739,(R Z1584 u96 96),(R u49 Z2712 49),(R Z3929 u117 117)⟩,⟨Z982,Z1846,(R (R Z3100 u122 122) u123 123),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4058 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1086 70),(R u7 Z1978 7),Z3257⟩,⟨⟨(R u65 Z396 65),(R (R Z4150 u60 60) u114 114),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1303,(R u48 Z2241 48),Z3514⟩,⟨Z579,Z1487,(R (R u48 Z2460 48) u64 64),Z3828⟩,⟨Z847,Z1705,(R (R Z2804 u114 114) u117 117),(R Z3965 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4076,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1122 7),(R u48 Z2028 48),Z3320⟩,⟨⟨Z450,(R Z4166 u60 60),Z450,Z450⟩,Z1356,Z2317,Z3578⟩,⟨(R u46 (R u6 Z648 6) 46),Z1526,Z2639,Z3881⟩,⟨Z903,Z1772,Z2840,Z3993⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4108 u117 117),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1168 32),Z2117,Z3376⟩,⟨Z490,Z1389,(R u48 (R u46 Z2343 46) 48),Z3654⟩,⟨Z709,Z1550,Z2680,Z3911⟩,⟨Z945,Z1823,Z2907,Z4021⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4126,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1255 121),Z2207,Z3436⟩,⟨Z526,Z1457,Z2421,Z3756⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R u32 Z1609 32) u64 64),Z2754,(R Z3933 u60 60)⟩,⟨Z987,Z1851,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4062,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1095 70),(R u71 Z1994 71),(R Z3262 u123 123)⟩,⟨⟨(R u65 Z411 65),Z4154,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1317 u122 122),Z2257,Z3524⟩,⟨Z599,(R u32 Z1493 32),(R u57 (R u49 Z2497 49) 57),Z3854⟩,⟨Z863,Z1730,Z2809,(R Z3970 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4081,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1139 71),(R Z2059 u112 112),Z3327⟩,⟨Z459,(R Z1372 u123 123),(R (R Z2325 u110 110) u125 125),Z3593⟩,⟨(R u70 Z667 70),Z1534,(R (R Z2644 u113 113) u123 123),Z3885⟩,⟨Z916,Z1783,(R Z2855 u117 117),(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4112,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1178 32),(R (R Z2166 u110 110) u122 122),Z3385⟩,⟨Z500,Z1405,(R u48 Z2385 48),Z3683⟩,⟨(R u71 Z721 71),Z1573,Z2690,Z3917⟩,⟨Z957,Z1828,Z2911,Z4026⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4130,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1261 121),(R Z2220 u123 123),Z3443⟩,⟨Z550,Z1468,Z2427,Z3761⟩,⟨Z792,Z1640,Z2762,Z3944⟩,⟨Z1002,Z1883,(R (R (R Z3207 u110 110) u122 122) u125 125),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4067,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1102 70),(R u71 Z2002 71),Z3295⟩,⟨⟨Z424,(R Z4158 u117 117),Z424,Z424⟩,(R Z1321 u122 122),Z2265,Z3566⟩,⟨Z619,Z1499,(R u49 Z2551 49),Z3873⟩,⟨Z876,(R Z1745 u114 114),Z2815,Z3975⟩⟩,⟨⟨⟨Z163,Z4086,Z163,Z163⟩,(R u71 Z1148 71),(R u121 Z2096 121),Z3337⟩,⟨Z468,(R u32 Z1376 32),(R u48 (R u46 Z2330 46) 48),Z3615⟩,⟨(R u7 Z688 7),(R u32 Z1538 32),Z2651,Z3899⟩,⟨Z928,Z1794,(R Z2880 u64 64),(R Z4009 u60 60)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4117,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1196,Z2170,Z3412⟩,⟨Z510,Z1417,(R u48 Z2390 48),Z3710⟩,⟨(R u71 Z729 71),Z1579,(R Z2695 u114 114),(R Z3925 u114 114)⟩,⟨Z975,Z1835,Z3096,Z4030⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4135 u117 117),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1291 u25 25) u58 58),(R u48 Z2224 48),Z3467⟩,⟨Z556,(R Z1479 u125 125),(R Z2432 u112 112),Z3775⟩,⟨(R u49 (R u1 Z811 1) 49),(R u65 Z1673 65),Z2770,Z3949⟩,⟨(R Z1027 u5 5),(R u46 (R u6 Z1920 6) 46),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4054,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1063 6),(R u70 Z1947 70),Z3245⟩,⟨⟨(R u1 Z373 1),(R Z4147 u114 114),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1298,Z2232,Z3508⟩,⟨Z576,(R u32 Z1484 32),(R u48 Z2444 48),Z3823⟩,⟨(R u65 Z832 65),Z1693,(R (R Z2800 u114 114) u117 117),Z3959⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4073,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1116 7),(R u48 Z2016 48),Z3317⟩,⟨⟨Z443,Z4163,Z443,Z443⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2302 u41 41) u61 61),Z3574⟩,⟨(R u6 Z635 6),Z1516,Z2626,Z3878⟩,⟨(R Z897 u114 114),Z1757,Z2837,Z3983⟩⟩,⟨⟨⟨Z190,Z4104,Z190,Z190⟩,(R u71 Z1156 71),(R u121 Z2106 121),Z3372⟩,⟨Z480,Z1383,(R u48 (R u46 Z2340 46) 48),Z3620⟩,⟨(R u7 Z701 7),(R u32 Z1544 32),Z2666,Z3907⟩,⟨Z937,Z1809,Z2893,Z4017⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4122,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1249 121),Z2198,Z3432⟩,⟨Z522,(R (R Z1451 u25 25) u61 61),Z2401,Z3722⟩,⟨(R u32 Z745 32),(R Z1585 u96 96),(R u49 Z2713 49),(R Z3930 u117 117)⟩,⟨Z984,Z1848,(R (R Z3101 u122 122) u123 123),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1089 70),Z1979,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z399 65),(R Z4151 u114 114),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1306,Z2251,Z3517⟩,⟨Z580,Z1488,(R u57 (R u49 Z2490 49) 57),Z3829⟩,⟨Z854,Z1707,Z2806,(R Z3966 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4078,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1124 7),Z2034,Z3321⟩,⟨⟨Z451,Z4167,Z451,Z451⟩,Z1365,Z2320,Z3579⟩,⟨(R u6 Z650 6),(R Z1528 u96 96),(R (R Z2641 u113 113) u123 123),Z3882⟩,⟨Z905,Z1775,Z2841,Z3995⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4109,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1170,(R (R Z2141 u41 41) u58 58),Z3378⟩,⟨Z493,(R u32 Z1392 32),(R u48 (R u46 Z2345 46) 48),Z3656⟩,⟨(R u71 Z714 71),Z1553,Z2681,Z3912⟩,⟨Z947,Z1824,Z2908,Z4022⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4127 u117 117),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1257 121),Z2214,Z3437⟩,⟨Z527,Z1460,Z2422,Z3758⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R u32 Z1610 32) u64 64),Z2755,Z3935⟩,⟨Z999,Z1860,Z3199,(R Z4041 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4063,Z35,Z35⟩,(R u70 Z1097 70),(R u71 Z1997 71),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z412 65),(R Z4155 u60 60),(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1318 u122 122),Z2258,Z3546⟩,⟨(R Z602 u5 5),(R u32 Z1494 32),(R u57 (R u49 Z2499 49) 57),Z3861⟩,⟨Z868,(R Z1742 u114 114),Z2810,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4083 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1142 71),(R Z2061 u112 112),Z3331⟩,⟨Z460,(R Z1373 u123 123),(R (R Z2326 u110 110) u125 125),Z3602⟩,⟨(R u70 Z670 70),(R u32 Z1535 32),(R Z2645 u123 123),Z3886⟩,⟨Z921,Z1784,(R Z2856 u117 117),(R Z4005 u117 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4113,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1181 32),(R Z2167 u122 122),Z3386⟩,⟨Z503,Z1410,(R u48 Z2387 48),Z3690⟩,⟨(R u71 Z723 71),Z1575,Z2691,Z3919⟩,⟨Z964,Z1829,(R u121 Z2944 121),(R Z4027 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4131,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1263,(R Z2221 u123 123),Z3445⟩,⟨Z551,(R Z1476 u125 125),(R Z2429 u112 112),Z3762⟩,⟨(R u1 Z798 1),(R u1 Z1644 1),Z2764,Z3945⟩,⟨Z1013,Z1889,(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z4045 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4068,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1103 70),(R u71 Z2003 71),Z3301⟩,⟨⟨Z431,(R (R Z4159 u60 60) u117 117),Z431,Z431⟩,Z1322,Z2269,Z3568⟩,⟨Z622,Z1506,Z2560,Z3874⟩,⟨Z882,Z1746,Z2817,Z3977⟩⟩,⟨⟨⟨Z164,Z4088,Z164,Z164⟩,(R u71 Z1150 71),(R u121 Z2098 121),Z3339⟩,⟨Z469,Z1377,(R u48 (R u46 Z2331 46) 48),Z3616⟩,⟨(R u7 Z694 7),(R u32 Z1539 32),Z2653,Z3903⟩,⟨Z929,Z1795,(R Z2881 u64 64),Z4011⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4118 u117 117),(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1210 u96 96),(R (R Z2191 u41 41) u59 59),Z3415⟩,⟨Z513,Z1421,(R u48 Z2392 48),Z3712⟩,⟨(R u71 Z730 71),(R Z1581 u96 96),(R Z2696 u114 114),(R Z3926 u114 114)⟩,⟨Z976,Z1837,Z3097,Z4031⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4136,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1292 u25 25) u58 58),Z2225,Z3491⟩,⟨Z557,(R Z1480 u125 125),(R Z2433 u112 112),Z3776⟩,⟨(R u65 Z821 65),(R u65 Z1679 65),Z2771,Z3950⟩,⟨Z1032,(R u46 (R u6 Z1925 6) 46),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4049⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866941 ok1866941)
