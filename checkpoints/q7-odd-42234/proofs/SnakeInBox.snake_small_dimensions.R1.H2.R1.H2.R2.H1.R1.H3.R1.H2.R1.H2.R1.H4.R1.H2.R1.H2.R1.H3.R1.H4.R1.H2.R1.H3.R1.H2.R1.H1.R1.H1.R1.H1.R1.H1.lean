import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (lf 11437512784544570728470) (lf 14966972619) (lf 1117020816129425576)) (node (node (lf 18143619768341) (lf 3416479) (lf 18143619768341) (lf 18143619768341)) (lf 137451705696410) (lf 136904298930329) (lf 991351)) (node (node (lf 6375858207) (lf 123158187999296) (lf 6375858207) (lf 6375858207)) (lf 141300197744825) (lf 9298167940976811278492) (lf 141304224719037)) (node (lf 128104447385737) (lf 44535120453641) (lf 1603340847951945796) (lf 3195149))) (node (node (node (lf 1695903) (lf 3359067) (lf 1695903) (lf 1695903)) (lf 35737953558553) (lf 123159329751244) (lf 130307430383788)) (node (node (lf 119307280490633) (lf 109961363914776) (lf 119307280490633) (lf 119307280490633)) (lf 12685058205) (lf 121510733439131) (lf 206716307161192)) (node (node (lf 35736342732825) (lf 119860995244116) (lf 35736342732825) (lf 35736342732825)) (lf 13356277955) (lf 8523604047) (lf 14093884496544902398014)) (node (lf 12819243183) (lf 7969930299079227113608) (lf 130307497435301) (lf 3375385))) (node (node (node (lf 46732801187861) (lf 3457381) (lf 46732801187861) (lf 46732801187861)) (lf 101717107974313) (lf 1531274456545771540) (lf 1007699)) (node (node (lf 120407194820755) (lf 125355600674856) (lf 120407194820755) (lf 120407194820755)) (lf 69823216672799) (lf 51133398294557) (lf 141303956054201)) (node (node (lf 1008911880453079192) (lf 126458870415456) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 112713432342723) (lf 12986944728738600452128) (lf 9445881521099734106302)) (node (lf 12282405043) (lf 5436448843) (lf 135805726957799) (lf 3522857))) (node (node (node (lf 954862087519248530) (lf 3424627) (lf 954862087519248530) (lf 954862087519248530)) (lf 136902151184553) (lf 9003002017000365523092) (lf 1728691)) (node (node (lf 12684861595) (lf 138550545711156) (lf 12684861595) (lf 12684861595)) (lf 140200551833775) (lf 123709890977949) (lf 16980599003)) (node (node (lf 126456052383911) (lf 2080894) (lf 126456052383911) (lf 126456052383911)) (lf 5302198343) (lf 141302345474257) (lf 1157564759124410560)) (node (lf 103916265447589) (lf 15906480325) (lf 66527500738633) (lf 3162431)))) (node (node (node (node (lf 110512261243017) (lf 3375445) (lf 110512261243017) (lf 110512261243017)) (lf 7010591510958326464662) (lf 16040845519) (lf 7449976907)) (node (node (lf 10330428900450345598984) (lf 3539325) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35738221977629) (lf 1117015867454554264) (lf 8523800631)) (node (node (lf 14966595743) (lf 136352327729216) (lf 14966595743) (lf 14966595743)) (lf 106115557171361) (lf 53332690034767) (lf 139104664527069)) (node (lf 8560081976655523119240) (lf 128106595147973) (lf 195720318328900) (lf 3162383))) (node (node (node (lf 10403094675) (lf 3178845) (lf 10403094675) (lf 10403094675)) (lf 66524279136281) (lf 696403) (lf 7449927759)) (node (node (lf 7969714099905612644488) (lf 125354526933016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557138605) (lf 9224371956933029675210) (lf 206716307046456)) (node (node (lf 10625612834976808796184) (lf 1736788) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 13624729795) (lf 123710025195679) (lf 141304358953199)) (node (lf 16040583343) (lf 8560262142083443753096) (lf 9003056068993060733092) (lf 3162395))) (node (node (node (lf 99516071190675) (lf 3408231) (lf 99516071190675) (lf 99516071190675)) (lf 106115288719513) (lf 121510330785989) (lf 2007267)) (node (node (lf 2214830107) (lf 138549740404776) (lf 2214830107) (lf 2214830107)) (lf 12953575583) (lf 68725987057749) (lf 9445854497302812229816)) (node (node (lf 125906229469349) (lf 139653010145376) (lf 125906229469349) (lf 125906229469349)) (lf 125907840311491) (lf 123710025212113) (lf 9408965512754617893054)) (node (lf 12282388627) (lf 7315529805) (lf 9076870068535266394278) (lf 3424565))) (node (node (node (lf 3691192343) (lf 3252619) (lf 3691192343) (lf 3691192343)) (lf 9150449853405433594024) (lf 1540295950055653446) (lf 16712114389)) (node (node (lf 14832378013) (lf 116560447045686) (lf 14832378013) (lf 14832378013)) (lf 35738356260921) (lf 139103053766861) (lf 2056411)) (node (lf 1333122668064743432) (lf 113812943986883) (lf 141302345375905) (lf 3219847)) (node (lf 134702322458773) (lf 5436465223) (lf 13282196222757233557544) (lf 3375425)))) (node (node (node (node (lf 630813) (lf 3490133) (lf 630813) (lf 630813)) (lf 9076653869361651826838) (lf 53331750395977) (lf 8389501029)) (node (node (lf 119307280507029) (lf 3441023) (lf 119307280507029) (lf 119307280507029)) (lf 1423172670715232284) (lf 104576584825608357357961290) (lf 17114800375)) (node (node (lf 12819095703) (lf 119860189937736) (lf 12819095703) (lf 12819095703)) (lf 141300197728417) (lf 8523620447) (lf 9445872513900345000124)) (node (lf 11879686309) (lf 128107668906183) (lf 130307497681093) (lf 3293455))) (node (node (node (lf 14161207443) (lf 3375457) (lf 14161207443) (lf 14161207443)) (lf 31339638497305) (lf 14295916739) (lf 140203773452463)) (node (node (lf 7969822190145161560200) (lf 138548666662936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139101174472861) (lf 9224362949183415074970) (lf 136905775456473)) (node (node (lf 123708011454623) (lf 123159932829786) (lf 123708011454623) (lf 123708011454623)) (lf 15235375299) (lf 140202699612319) (lf 141304358887615)) (node (lf 97318524526761) (lf 113813212455107) (lf 61029942616135) (lf 3244321))) (node (node (node (lf 117110136283283) (lf 3539303) (lf 117110136283283) (lf 117110136283283)) (lf 136901614297241) (lf 119311307415701) (lf 2023651)) (node (node (lf 2214830101) (lf 109963242962996) (lf 2214830101) (lf 2214830101)) (lf 140200686117047) (lf 68725718556749) (lf 2056315)) (node (node (lf 125356406538405) (lf 138553766936676) (lf 125356406538405) (lf 125356406538405)) (lf 125908377215173) (lf 141302345490649) (lf 141304358969569)) (node (lf 1387141674337476628) (lf 14027432139) (lf 9076870067985174806694) (lf 3359031))) (node (node (node (lf 100615582834835) (lf 3449251) (lf 100615582834835) (lf 100615582834835)) (lf 12819341491) (lf 123709622493385) (lf 16980549813)) (node (node (lf 8117414157133615939732) (lf 126456051843126) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356162593) (lf 123709890928797) (lf 1711436586065690684)) (node (lf 128104447402149) (lf 113263121064130) (lf 9445746397716005126304) (lf 3482023)) (node (lf 9002839869819446395028) (lf 6375989319) (lf 136904835915977) (lf 3547567)))) (node (node (node (node (lf 1679533) (lf 3424599) (lf 1679533) (lf 1679533)) (lf 31339772813353) (lf 123709085573325) (lf 139104127590605)) (node (node (lf 88520954912905) (lf 92369177608216) (lf 88520954912905) (lf 88520954912905)) (lf 12953559213) (lf 122610379350219) (lf 17114783927)) (node (node (lf 1318945) (lf 1638472) (lf 1318945) (lf 1318945)) (lf 9445602264933595545760) (lf 8523604059) (lf 2089087)) (node (lf 15906218149) (lf 128107668906181) (lf 130307766132933) (lf 3227925))) (node (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (lf 66524816023593) (lf 1744981) (lf 139654017433774)) (node (node (lf 10537361555) (lf 105564391079976) (lf 10537361555) (lf 10537361555)) (lf 1564735) (lf 53332555817037) (lf 136905641238745)) (node (node (lf 123708011454617) (lf 136354072559706) (lf 123708011454617) (lf 123708011454617)) (lf 55531042054213) (lf 1843297) (lf 140204310388927)) (node (lf 97318457409704) (lf 113263389532354) (lf 13208400242012188368966) (lf 3408169))) (node (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (lf 101716973658265) (lf 9003002018649834406084) (lf 2056403)) (node (node (lf 6241361941) (lf 125356405981236) (lf 6241361941) (lf 6241361941)) (lf 12819292319) (lf 105181121517887267174711324) (lf 1040507)) (node (node (lf 127005875314855) (lf 138553901154406) (lf 127005875314855) (lf 127005875314855)) (lf 1026937276696404162) (lf 141302345490593) (lf 141304224751809)) (node (lf 1387141674337476628) (lf 14027432133) (lf 57731273498665) (lf 3506487))) (node (node (node (lf 100065759912082) (lf 3187075) (lf 100065759912082) (lf 100065759912082)) (lf 12819259547) (lf 119311307448473) (lf 9298276040562678857908)) (node (node (lf 6375612447) (lf 139650191573046) (lf 6375612447) (lf 6375612447)) (lf 106115691421881) (lf 139103053717661) (lf 1711436585126035516)) (node (lf 97318121808009) (lf 1646665) (lf 15369789635) (lf 3178761)) (node (lf 34638441930775) (lf 14027448519) (lf 136904835899561) (lf 3162439))))) (node (node (node (node (node (lf 1589394) (lf 3178833) (lf 1589394) (lf 1589394)) (lf 105015777091751) (lf 16040714443) (lf 1049465172316979368)) (node (node (lf 31338296188951) (lf 3441021) (lf 31338296188951) (lf 31338296188951)) (lf 137451571396762) (lf 136903761928345) (lf 8121147447)) (node (node (lf 10805829787) (lf 125357211287616) (lf 10805829787) (lf 10805829787)) (lf 106115691323553) (lf 9298167940976408625308) (lf 141304224653533)) (node (lf 128104984289417) (lf 12101532526851584983048) (lf 195720318353509) (lf 3244301))) (node (node (node (lf 1695919) (lf 3391835) (lf 1695919) (lf 1695919)) (lf 66524816023607) (lf 123159329751240) (lf 138554371571884)) (node (node (lf 119309428007061) (lf 116558433779736) (lf 119309428007061) (lf 119309428007061)) (lf 16980091061) (lf 121510733373595) (lf 1693419988264484920)) (node (node (lf 53328528777241) (lf 123159530176596) (lf 53328528777241) (lf 53328528777241)) (lf 13624713411) (lf 8523603999) (lf 14093884496544365527102)) (node (lf 16040468655) (lf 8560226109437932765320) (lf 9003074085041039229124) (lf 3424537))) (node (node (node (lf 1243022086335823893) (lf 3506533) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 101717107974297) (lf 1531270608053633044) (lf 203417839386706)) (node (node (lf 14698143899) (lf 126455112319016) (lf 14698143899) (lf 14698143899)) (lf 1432179870104207390) (lf 68725718605901) (lf 136904835801273)) (node (node (lf 1008911880453062808) (lf 1835104) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 117111478853827) (lf 1585320401457250336) (lf 9445881521099733975230)) (node (lf 1482931) (lf 7315497035) (lf 131407277777063) (lf 3178801))) (node (node (node (lf 954862087519273109) (lf 3473779) (lf 954862087519273109) (lf 954862087519273109)) (lf 136902151184537) (lf 9003002018649834291348) (lf 9224480056518695862450)) (node (node (lf 14832345243) (lf 139650057355316) (lf 14832345243) (lf 14832345243)) (lf 140200551833759) (lf 121510733455565) (lf 2072827)) (node (node (lf 126456052433063) (lf 138555109113976) (lf 126456052433063) (lf 126456052433063)) (lf 6912811079) (lf 123709890896033) (lf 1157564759124213952)) (node (lf 103916265447573) (lf 15906611405) (lf 66527500738601) (lf 3277119)))) (node (node (node (node (lf 11275534473) (lf 3391829) (lf 11275534473) (lf 11275534473)) (lf 9076653869361651925158) (lf 8781650092566125297862) (lf 1007727)) (node (node (lf 10330428900450345582600) (lf 3359103) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723839311925) (lf 1117012018828214424) (lf 974951)) (node (node (lf 10671579287) (lf 138551351017536) (lf 10671579287) (lf 10671579287)) (lf 141300197728441) (lf 69825498701915) (lf 139104127525053)) (node (lf 8560118005452542083208) (lf 110514274869385) (lf 130307766132963) (lf 3211535))) (node (node (node (lf 12013707411) (lf 3277149) (lf 12013707411) (lf 12013707411)) (lf 35737953542185) (lf 6107603027) (lf 8523735119)) (node (node (lf 7969822190145161576596) (lf 126454038577176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115557138589) (lf 8191345281055680184474) (lf 141303956300009)) (node (node (lf 10625756967207516225564) (lf 136353669906516) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 14161600707) (lf 140202833862863) (lf 141304358953183)) (node (lf 1071961176731410598) (lf 1663051) (lf 9003074083391570215076) (lf 3195163))) (node (node (node (lf 117108257235091) (lf 3424615) (lf 117108257235091) (lf 117108257235091)) (lf 136902151184567) (lf 121510599237829) (lf 2007251)) (node (node (lf 1946378261) (lf 139649252048936) (lf 1946378261) (lf 1946378261)) (lf 17114341567) (lf 53332555767837) (lf 9187586568371679461560)) (node (node (lf 125906229502117) (lf 126459138850916) (lf 125906229502117) (lf 125906229502117)) (lf 125908377182403) (lf 141302345490653) (lf 141304359002361)) (node (lf 1466515) (lf 6241755205) (lf 8781695141208057757862) (lf 3473717))) (node (node (node (lf 3691241495) (lf 3375481) (lf 3691241495) (lf 3691241495)) (lf 9150418326558640242840) (lf 1540295950055653398) (lf 16712114357)) (node (node (lf 12684861589) (lf 119858981978166) (lf 12684861589) (lf 12684861589)) (lf 35738356260913) (lf 139103053766813) (lf 2072701)) (node (lf 10920940896786848227336) (lf 127007083520195) (lf 9445746397716005191888) (lf 3350935)) (node (lf 6936804533563976614036) (lf 6376005711) (lf 136904835916005) (lf 3408193)))) (node (node (node (node (lf 17985798172) (lf 3539285) (lf 17985798172) (lf 17985798172)) (lf 9076653868811560468630) (lf 1513254010252525640) (lf 7315693645)) (node (node (lf 119307817394327) (lf 3473791) (lf 119307817394327) (lf 119307817394327)) (lf 1423205656265465884) (lf 104576584825608357357961242) (lf 16712130791)) (node (node (lf 14966579351) (lf 123158724870216) (lf 14966579351) (lf 14966579351)) (lf 141300197630113) (lf 6510338079) (lf 9445872513899808129212)) (node (lf 12685025453) (lf 128106595147913) (lf 130307497681061) (lf 3326223))) (node (node (node (lf 12013756563) (lf 3408225) (lf 12013756563) (lf 12013756563)) (lf 66524279119913) (lf 14295916691) (lf 139654017630414)) (node (node (lf 1269787) (lf 139648178307096) (lf 1269787) (lf 1269787)) (lf 139100905971885) (lf 9224371956382669815962) (lf 136905775456441)) (node (node (lf 106113677893785) (lf 125358956118106) (lf 106113677893785) (lf 106113677893785)) (lf 8338874188302428700867) (lf 1008928926708908190) (lf 141304358756543)) (node (lf 106114751783085) (lf 120410416455883) (lf 13208400242012188368966) (lf 3277089))) (node (node (node (lf 99516339658901) (lf 3309929) (lf 99516339658901) (lf 99516339658901)) (lf 106115288703145) (lf 134705007206597) (lf 2023635)) (node (node (lf 4093911069) (lf 116560312827956) (lf 4093911069) (lf 4093911069)) (lf 140200686117039) (lf 68725718556701) (lf 8523849851)) (node (node (lf 125356406571173) (lf 139653278580836) (lf 125356406571173) (lf 125356406571173)) (lf 125908377247941) (lf 123710025179297) (lf 141304358969537)) (node (lf 169328817668149) (lf 13758980293) (lf 1908841) (lf 3408183))) (node (node (node (lf 100615985504407) (lf 3473785) (lf 100615985504407) (lf 100615985504407)) (lf 12819341467) (lf 136904298930389) (lf 16443547861)) (node (node (lf 1302559) (lf 1490998) (lf 1302559) (lf 1302559)) (lf 35738222010401) (lf 139103322218701) (lf 1711436586065559612)) (node (lf 101716168335497) (lf 126457260597442) (lf 9445746397715736690848) (lf 3514795)) (node (lf 9002857884217955877012) (lf 7449731143) (lf 136904835915945) (lf 3195205)))) (node (node (node (node (lf 13691617436) (lf 3473751) (lf 13691617436) (lf 13691617436)) (lf 31339772813337) (lf 123709085573321) (lf 139104127590573)) (node (node (lf 101715631349909) (lf 98966247473176) (lf 101715631349909) (lf 101715631349909)) (lf 12953559197) (lf 138003676373211) (lf 16577781943)) (node (node (lf 35736342749209) (lf 136352864600136) (lf 35736342749209) (lf 35736342749209)) (lf 9445602264933595480224) (lf 6376087583) (lf 69826438225983)) (node (lf 15906349229) (lf 128106595131529) (lf 130307766132901) (lf 3277077))) (node (node (node (lf 29139004497941) (lf 3375461) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023577) (lf 46734814781461) (lf 1144045712428351662)) (node (node (lf 120407060603027) (lf 109962437656616) (lf 120407060603027) (lf 120407060603027)) (lf 35738356211743) (lf 68725987057755) (lf 136905641238713)) (node (node (lf 864779649745649816) (lf 138553095848026) (lf 864779649745649816) (lf 864779649745649816)) (lf 55531042086981) (lf 1585320401457348688) (lf 140204310257855)) (node (lf 105564995961004) (lf 119860593524939) (lf 1612353545167495238) (lf 3424553))) (node (node (node (lf 810733705035423890) (lf 3482023) (lf 810733705035423890) (lf 810733705035423890)) (lf 136901614280873) (lf 8117540287063797563540) (lf 2056371)) (node (node (lf 6241624093) (lf 126455917625396) (lf 6241624093) (lf 6241624093)) (lf 17114325175) (lf 123709890978005) (lf 8523833435)) (node (node (lf 127005875364007) (lf 139653412798566) (lf 127005875364007) (lf 127005875364007)) (lf 1026937276964839618) (lf 123709890961617) (lf 141304224555201)) (node (lf 103916265447603) (lf 14832771277) (lf 66527500755017) (lf 3522871))) (node (node (node (lf 100066162573463) (lf 3219847) (lf 100066162573463) (lf 100066162573463)) (lf 104466222563482) (lf 136903762026649) (lf 2023543)) (node (node (lf 4228112411) (lf 109964048269376) (lf 4228112411) (lf 4228112411)) (lf 141300197744829) (lf 9298167940976811344076) (lf 141304224768237)) (node (lf 128104984289445) (lf 44535120453701) (lf 15504007363) (lf 3211529)) (node (lf 1396180759832100919) (lf 14966989007) (lf 128108474212521) (lf 3227975))))) (node (node (node (node (node (lf 40134926082057) (lf 3211601) (lf 40134926082057) (lf 40134926082057)) (lf 135802505339063) (lf 14966972615) (lf 1117020816129196200)) (node (node (lf 10330428900450345598996) (lf 3473789) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 137451705614490) (lf 1117015867454554312) (lf 8523800679)) (node (node (lf 10805829783) (lf 126456722931776) (lf 10805829783) (lf 10805829783)) (lf 141300197744817) (lf 1826911) (lf 141304224653501)) (node (lf 6789194545579406164104) (lf 12101532530700077023240) (lf 1603340847951945796) (lf 3260685))) (node (node (node (lf 13825851550) (lf 3440987) (lf 13825851550) (lf 13825851550)) (lf 31339772715033) (lf 123159329734856) (lf 1957999)) (node (node (lf 101715631349897) (lf 119856968712216) (lf 101715631349897) (lf 101715631349897)) (lf 16980091053) (lf 122610245066907) (lf 206716307161144)) (node (node (lf 53330676293661) (lf 125358553464916) (lf 53330676293661) (lf 53330676293661)) (lf 14161584323) (lf 123710025195727) (lf 14093884494345342271550)) (node (lf 12819226791) (lf 8560262138234951729288) (lf 9003074085041039229092) (lf 3490073))) (node (node (node (lf 1243039678521868309) (lf 3539301) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 136901614297269) (lf 12544200348022960848916) (lf 2023669)) (node (node (lf 14698111123) (lf 1376296) (lf 14698111123) (lf 14698111123)) (lf 12953575607) (lf 68725718605853) (lf 9445854497302812360920)) (node (node (lf 99517413531813) (lf 136354475212896) (lf 99517413531813) (lf 99517413531813)) (lf 125907571876035) (lf 1585320401323032608) (lf 9445881521099197104318)) (node (lf 12148170899) (lf 5436448837) (lf 128108608413863) (lf 3375413))) (node (node (node (lf 1237015) (lf 3506547) (lf 1237015) (lf 1237015)) (lf 136901614182553) (lf 5570617367) (lf 16980582645)) (node (node (lf 10805813397) (lf 105565330604086) (lf 10805813397) (lf 10805813397)) (lf 9371810785588483047582) (lf 139103053766869) (lf 17114816731)) (node (node (lf 1384489) (lf 139654620758136) (lf 1384489) (lf 1384489)) (lf 6912860231) (lf 141302345474209) (lf 1157564758855778496)) (node (lf 101716973625493) (lf 8707854109071898132676) (lf 57731139051561) (lf 3309887)))) (node (node (node (node (lf 13423018121) (lf 3424597) (lf 13423018121) (lf 13423018121)) (lf 9076653869361651925142) (lf 1712209) (lf 1630370142700273738)) (node (node (lf 88520954929301) (lf 3383707) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311901) (lf 1117015867454455960) (lf 7986798647)) (node (node (lf 12819095707) (lf 139650862661696) (lf 12819095707) (lf 12819095707)) (lf 106115557105825) (lf 53332690034719) (lf 9445872513900345131228)) (node (lf 8560118009301034123400) (lf 119311039013063) (lf 128108474425541) (lf 3244303))) (node (node (node (lf 14161191059) (lf 3342685) (lf 14161191059) (lf 14161191059)) (lf 35737953542169) (lf 745555) (lf 69826438291535)) (node (node (lf 7969822186296669536392) (lf 1245208) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139101174472885) (lf 9224371956933029675162) (lf 141303956299993)) (node (node (lf 106113677910169) (lf 138552693194836) (lf 106113677910169) (lf 106113677910169)) (lf 15235342531) (lf 140202833862815) (lf 141304358953151)) (node (lf 1450033) (lf 6107537483) (lf 9003074085041038983332) (lf 3277083))) (node (node (node (lf 99516339626131) (lf 3457383) (lf 99516339626131) (lf 99516339626131)) (lf 101717107875993) (lf 134705007239381) (lf 2007219)) (node (node (lf 4093878299) (lf 100067638165556) (lf 4093878299) (lf 4093878299)) (lf 106115691372719) (lf 68725987057741) (lf 9445854497302006923448)) (node (node (lf 98967590600869) (lf 1867876) (lf 98967590600869) (lf 98967590600869)) (lf 117111747322053) (lf 123710025212065) (lf 141304359002337)) (node (lf 1482805) (lf 7315497029) (lf 9076843046387410583718) (lf 3506485))) (node (node (node (lf 1252030385236410391) (lf 3408249) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 9150449853405433495704) (lf 1540295949250248726) (lf 16980549861)) (node (node (lf 14832345237) (lf 123157516910646) (lf 14832345237) (lf 14832345237)) (lf 35738356260897) (lf 123709890928845) (lf 68726792364093)) (node (lf 97318121824421) (lf 127007486189767) (lf 8302034753247350751392) (lf 3416479)) (node (lf 9002857885867424759972) (lf 7449747535) (lf 128108608659657) (lf 3440961)))) (node (node (node (node (lf 1417373) (lf 3359063) (lf 1417373) (lf 1417373)) (lf 1515577) (lf 1513262256791076940) (lf 8389501005)) (node (node (lf 119307280507017) (lf 3506559) (lf 119307280507017) (lf 119307280507017)) (lf 1423205656064065564) (lf 104576584825607806998102042) (lf 16712130743)) (node (node (lf 14966841503) (lf 125357748158536) (lf 14966841503) (lf 14966841503)) (lf 7121298999747529801888) (lf 69825498701903) (lf 9335178535360133824700)) (node (lf 15906250925) (lf 119311039013061) (lf 125909316706469) (lf 3178773))) (node (node (node (lf 14161240211) (lf 3440993) (lf 14161240211) (lf 14161240211)) (lf 66524279119897) (lf 14698569923) (lf 139654017630382)) (node (node (lf 155033153011739) (lf 98967321215016) (lf 155033153011739) (lf 155033153011739)) (lf 139100905971869) (lf 1810525) (lf 136905775325369)) (node (node (lf 123705863938201) (lf 126458467762266) (lf 123705863938201) (lf 123705863938201)) (lf 1613893) (lf 1144037465621381278) (lf 140204578824415)) (node (lf 106114751783081) (lf 120410282221763) (lf 1612353545167503463) (lf 3293473))) (node (node (node (lf 117108525703317) (lf 3359083) (lf 117108525703317) (lf 117108525703317)) (lf 106115288703129) (lf 121510330671253) (lf 2023603)) (node (node (lf 6241394717) (lf 119858847760436) (lf 6241394717) (lf 6241394717)) (lf 140200686117023) (lf 105180088500219139439820828) (lf 1024123)) (node (node (lf 100617059377319) (lf 1884262) (lf 100617059377319) (lf 100617059377319)) (lf 954875284611965122) (lf 141302345490641) (lf 141304358772929)) (node (lf 1387141674337476628) (lf 14832738507) (lf 66527500755045) (lf 3424567))) (node (node (node (lf 100615985488019) (lf 3506553) (lf 100615985488019) (lf 100615985488019)) (lf 16845889725) (lf 123709622493337) (lf 16443547829)) (node (node (lf 2214846487) (lf 136351656640566) (lf 2214846487) (lf 2214846487)) (lf 11806208975238779568176) (lf 139103322218653) (lf 14020088513050138345532)) (node (lf 128105521160359) (lf 126457663258823) (lf 9445746396616225063072) (lf 3547567)) (node (lf 9002857885867424645268) (lf 7449862223) (lf 128108608430249) (lf 3227973)))) (node (node (node (node (lf 18120032286) (lf 3490135) (lf 18120032286) (lf 18120032286)) (lf 66524279136309) (lf 123709085556937) (lf 138554371768524)) (node (node (lf 119307817394325) (lf 100065759117336) (lf 119307817394325) (lf 119307817394325)) (lf 16980123837) (lf 122610379350171) (lf 1144050661371723958)) (node (node (lf 53328528793625) (lf 138551887888456) (lf 53328528793625) (lf 53328528793625)) (lf 9445602264933327044768) (lf 69825364451407) (lf 14093884496544902529118)) (node (lf 1062952877965025444) (lf 128107668971721) (lf 134705812644037) (lf 3277079))) (node (node (node (lf 46731190542357) (lf 3391845) (lf 46731190542357) (lf 46731190542357)) (lf 66524279021593) (lf 51132995510293) (lf 1007735)) (node (node (lf 14698127515) (lf 116559507521576) (lf 14698127515) (lf 14698127515)) (lf 69823350956087) (lf 53332555816989) (lf 141303956185305)) (node (node (lf 1008894837821505688) (lf 139652607492186) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1459212463857270853) (lf 12986944728738600452128) (lf 140203773386943)) (node (lf 105564995961000) (lf 119860459299010) (lf 131407277777123) (lf 3457321))) (node (node (node (lf 954848893111279762) (lf 3359091) (lf 954848893111279762) (lf 954848893111279762)) (lf 136901614280857) (lf 9003002018649834406036) (lf 1859795)) (node (node (lf 10805813403) (lf 1474612) (lf 10805813403) (lf 10805813403)) (lf 17114325167) (lf 123709890977997) (lf 1007707)) (node (node (lf 100067236446375) (lf 2031736) (lf 100067236446375) (lf 100067236446375)) (lf 1026937276964864197) (lf 141302345474265) (lf 141303956119745)) (node (lf 101716973740181) (lf 15906513101) (lf 66527500754985) (lf 3178813))) (node (node (node (lf 100066162565266) (lf 3375485) (lf 100066162565266) (lf 100066162565266)) (lf 137451705696434) (lf 136904298930377) (lf 8523817079)) (node (node (lf 4228112407) (lf 116561118134336) (lf 4228112407) (lf 4228112407)) (lf 106115691389105) (lf 8265136760400524181660) (lf 139105067180253)) (node (lf 101716168319113) (lf 57729259987013) (lf 126459139875010) (lf 3227913)) (node (lf 11437512784544570728470) (lf 16040730831) (lf 136904835670185) (lf 3375433))))) (node (node (node (node (node (lf 145140366901257) (lf 3342673) (lf 145140366901257) (lf 145140366901257)) (lf 105015642742935) (lf 16040714439) (lf 1117020815994978472)) (node (node (lf 10330428896601853558792) (lf 3506557) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1548349) (lf 1008925627771322520) (lf 1040503)) (node (node (lf 12819112095) (lf 1572928) (lf 12819112095) (lf 12819112095)) (lf 141300197744801) (lf 6510338139) (lf 141304224522429)) (node (lf 8560118009301034123428) (lf 12101532530700077006856) (lf 195720049893444) (lf 3326221))) (node (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (lf 66524279136297) (lf 1728595) (lf 8523735143)) (node (node (lf 6789122479188201341064) (lf 123155503644696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16980091037) (lf 122610245001371) (lf 1693419988264484920)) (node (node (lf 53330676293657) (lf 126458065109076) (lf 53330676293657) (lf 53330676293657)) (lf 15235326147) (lf 140202833862875) (lf 115457101795695841518534718)) (node (lf 16040452263) (lf 8560262142083443769480) (lf 8707908163813707907236) (lf 3522841))) (node (node (node (lf 1243039680132513813) (lf 3359079) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 106115288719529) (lf 1531274456545656852) (lf 2056437)) (node (node (lf 981871590655615122) (lf 136350717116456) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953575599) (lf 53332555767885) (lf 9445854497302812360888)) (node (node (lf 125905692598437) (lf 138553498501216) (lf 125905692598437) (lf 125905692598437)) (lf 117111747289283) (lf 123710025212121) (lf 9445881518900173848766)) (node (lf 1499315) (lf 6241787981) (lf 9076870068535266394310) (lf 3391797))) (node (node (node (lf 2080579607) (lf 3539315) (lf 2080579607) (lf 2080579607)) (lf 7084382990303170461848) (lf 6375923735) (lf 16712114405)) (node (node (lf 12684894365) (lf 109963377180726) (lf 12684894365) (lf 12684894365)) (lf 1581121) (lf 121510733455517) (lf 2089211)) (node (node (lf 1333122668064800809) (lf 139654889193596) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 1468229558850879559) (lf 141302345441441) (lf 1157563659344150720)) (node (lf 103915996881045) (lf 1695823) (lf 66527500509225) (lf 3350935)))) (node (node (node (node (lf 13423149193) (lf 3473749) (lf 13423149193) (lf 13423149193)) (lf 9076626847213796245654) (lf 53331750412361) (lf 1941613)) (node (node (lf 101715094462613) (lf 3408255) (lf 101715094462613) (lf 101715094462613)) (lf 68723570810909) (lf 1794139) (lf 974903)) (node (node (lf 14966579355) (lf 116561655005256) (lf 14966579355) (lf 14966579355)) (lf 141300197728433) (lf 6510338127) (lf 9445872513900345131196)) (node (lf 8560118009301034107016) (lf 114912455614601) (lf 128108474425509) (lf 3260687))) (node (node (node (lf 10403111059) (lf 3318163) (lf 10403111059) (lf 10403111059)) (lf 66524816023605) (lf 14698586323) (lf 140203773452495)) (node (node (lf 7969822190145161576584) (lf 136349643374616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139101174472877) (lf 9224371956933029609626) (lf 141303956299961)) (node (node (lf 123705863954585) (lf 139652204838996) (lf 123705863954585) (lf 123705863954585)) (lf 14161633475) (lf 140202699612367) (lf 141304358887647)) (node (lf 20401618993) (lf 6107553867) (lf 1892455) (lf 3178785))) (node (node (node (lf 117108525670547) (lf 3506535) (lf 117108525670547) (lf 117108525670547)) (lf 136901614297257) (lf 121510599237781) (lf 2056439)) (node (node (lf 6241361947) (lf 105565196386356) (lf 6241361947) (lf 6241361947)) (lf 106115691372703) (lf 68725987057693) (lf 9445854496202495295672)) (node (node (lf 125355869667493) (lf 136354743648356) (lf 125355869667493) (lf 125355869667493)) (lf 125907840344261) (lf 123710025179345) (lf 141304359002305)) (node (lf 33538930286613) (lf 7315628109) (lf 9076870068535266164902) (lf 3522869))) (node (node (node (lf 87421443301523) (lf 3424633) (lf 87421443301523) (lf 87421443301523)) (lf 9150449853405299277976) (lf 1540295950055555094) (lf 16980549845)) (node (node (lf 14832607389) (lf 125356540198966) (lf 14832607389) (lf 14832607389)) (lf 35738356228129) (lf 139103322218709) (lf 1711436586065690716)) (node (lf 92919941079177) (lf 127007486173379) (lf 9445746397716005191840) (lf 3449251)) (node (lf 9002857885867424759956) (lf 7449731147) (lf 128108608659625) (lf 3522881)))) (node (node (node (node (lf 1679517) (lf 3408215) (lf 1679517) (lf 1679517)) (lf 35737953558581) (lf 114912858317001) (lf 68726792429645)) (node (node (lf 119309428007063) (lf 3539327) (lf 119309428007063) (lf 119309428007063)) (lf 12953559221) (lf 122610379350227) (lf 17114783975)) (node (node (lf 8191210140627843104918) (lf 126457259802696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9445602264933595545776) (lf 69825498701855) (lf 9445872510601273245884)) (node (lf 12684992677) (lf 128107132035269) (lf 134706081112293) (lf 3195157))) (node (node (node (lf 7748434236364146507923) (lf 3490145) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953443865) (lf 14698569875) (lf 131407076245678)) (node (node (lf 10671595675) (lf 100066832859176) (lf 10671595675) (lf 10671595675)) (lf 9298023808193998979228) (lf 53332555817045) (lf 141303956283625)) (node (node (lf 123708011454621) (lf 1785946) (lf 123708011454621) (lf 123708011454621)) (lf 55530505183301) (lf 1144036915530023070) (lf 140204310388959)) (node (lf 106114751766697) (lf 120410416439491) (lf 1612353544764842054) (lf 3326241))) (node (node (node (lf 117110136316053) (lf 3391851) (lf 117110136316053) (lf 117110136316053)) (lf 136902151184565) (lf 134705007206549) (lf 2056419)) (node (node (lf 4093878293) (lf 123157382692916) (lf 4093878293) (lf 4093878293)) (lf 12819292335) (lf 105181121531399715726917660) (lf 8389615707)) (node (node (lf 127005338443943) (lf 136354877866086) (lf 127005338443943) (lf 127005338443943)) (lf 1026932878649893058) (lf 123710025113761) (lf 141304224751841)) (node (lf 169328549208084) (lf 15906480331) (lf 57731273498697) (lf 3473719))) (node (node (node (lf 86871620378770) (lf 3539321) (lf 86871620378770) (lf 86871620378770)) (lf 12685041819) (lf 136903762026697) (lf 16443416757)) (node (node (lf 4228128799) (lf 138550679928886) (lf 4228128799) (lf 4228128799)) (lf 11806208975238779568160) (lf 139103053717709) (lf 14020088513050138345532)) (node (lf 128104447402121) (lf 126457663250626) (lf 15504023779) (lf 3383707)) (node (lf 1499191) (lf 14027448523) (lf 136904835899593) (lf 3293509)))) (node (node (node (node (lf 1433759) (lf 3539287) (lf 1433759) (lf 1433759)) (lf 35737953558569) (lf 114912791199944) (lf 138554371768492)) (node (node (lf 101715094446217) (lf 105563317338136) (lf 101715094446217) (lf 101715094446217)) (lf 12685058221) (lf 121510733439179) (lf 2039929)) (node (node (lf 53330676293663) (lf 139651399532616) (lf 53330676293663) (lf 53330676293663)) (lf 9445602263833815416992) (lf 69825364451359) (lf 14093884496544902529086)) (node (lf 11879702695) (lf 8560262142083443769540) (lf 128108474179749) (lf 3293463))) (node (node (node (lf 46732801155093) (lf 3424613) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719541) (lf 1531274456545771588) (lf 974931)) (node (node (lf 10671579283) (lf 119858042454056) (lf 10671579283) (lf 10671579283)) (lf 69823350956063) (lf 68725718605909) (lf 141303956185273)) (node (node (lf 1008911880453079196) (lf 125359358771296) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1459221259950293061) (lf 1585320401457348640) (lf 9445881521099734106334)) (node (lf 105564995944616) (lf 1679437) (lf 128108608643239) (lf 3506473))) (node (node (node (lf 954862087250813074) (lf 3391859) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115288604825) (lf 9002984002601856041108) (lf 1859763)) (node (node (lf 10537361557) (lf 136351522422836) (lf 10537361557) (lf 10537361557)) (lf 17114325151) (lf 139103322218715) (lf 17114833147)) (node (node (lf 126455515512999) (lf 2064508) (lf 126455515512999) (lf 126455515512999)) (lf 1630279) (lf 123709890961569) (lf 1157564759124410592)) (node (lf 99517816152213) (lf 14832738501) (lf 57731273269289) (lf 3277117))) (node (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (lf 1126004373065187482) (lf 123709622395033) (lf 8121147495)) (node (node (lf 6375596055) (lf 119859653066816) (lf 6375596055) (lf 6375596055)) (lf 106115691389089) (lf 9298167940976811344028) (lf 141304224719085)) (node (lf 128105521160357) (lf 40136939708425) (lf 1876069) (lf 3178765)) (node (lf 1396180759429439510) (lf 13893198023) (lf 1117020816129425608) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13942544b719536160a5b7c58316db2c6441d4b6b849e083a5b4c25b0d8d2d9e214844096cb2b742c14b63964a1aa24c4c5d50c8626244c04b618dc22d7e26f871096bb0ee42594b5b8dbe1c323f7c57d0cc51dd63ba87ee96b3189c2d94b578a221c725aac6e70e81262e4c5883e96a709140e081ec96a319fc2ea86a0969f08fc18f4337866e16025a6c6d50c221bc25a5c613067616025a4c7d1111a1e825a3c6e304f92d1609289ab935600725a1c06908d92d0603481fe94bb00fc52e4771909a01a43b887d703fd211e33f86a710d61ddc4238b3f8c4e16d259ec9a90d4d1dfe3bf8012967714142b84b39807e075a59bc883166b1dbc3e481d4931b26344374b3388522cc601f8440965f0ce42c04b2d846a1a92595c2b904f92ca651a8580964f1a9c592c86d16471db441ec83d0b052c861b18468963f18442c14b1d8d422c6e4358b198eee2c5e42e8642962b220c3b7886f0cfa1a92589c28b0de5267e4cf86a6962300fc0ea4b0f86721604420843e961b00fc11881d696170c8c1e9835a961310bc2564b07850e0c7a582c247160705640c64a3b856228ea580c3dd07b2168a57fc24704152bf657e84f30c321c3257eca570e1a1c3c27a8a3a95f71cfc3a182d513f52be61ef835495ef0f7c1ad4aed95da2532579caef0c32186c5794af58aee16a2579c9b500362bc6158871095df1c3438782af13692bb648c85e511892bae57589170bca230a575c5d70bb222ea4dac4eb13692ba616886df0e852b9e12f8139015d2b9615681ee95c70db42e34ae18382083256fc22f12f12b764f286a095b71b6c55e4ad991222b5e53a86a09003216c4004ad58c1e168a569c86b0d452b46283853e959f28bc4364acd832e006a565c2bd0e3d2b26335825d0d912b1e335825d0d8d2b163778ac3944e21f2560c777108e16da55fc511157b1a2415e8720957714445478ab9942a11a255bc87110312ad64e284689567223440a4ab1832e07c2557ca0f10751f8e00e82c30f1e21643f14aad86c616ca555c05107db031401b43eb87d60fb2554c1b506291e4e0e1829703d91dae00e876b0f25074640987cf03a12a9e405888110652a96342862d0e392a8e12286ca954303141424a9f855a1c4254ec87702d21f063ba87c08f7721c43dd4a9b944e20ea0ecc1d9152a1bca54cca3514152a5e34c82d1147d2a564c587c89527262c4064a61858a2982548c1590b9129b60e382db14d92a3e2888a8d8d0e1c82545c62f0e7d2a265138830950f06940124a858ede20d24dec9bd11152a0e122866b0d912a0628a854307db0fb438e47dd8fba0a4a53fc66b04ae1b223e3c8810f8d29f6440883c94f721d43d2c8390f4929e631385ba94ef0d3422c47e98fa222343f44a758ede21ba3d4c8790f5129ce2fe8a2c94e31a0c3524a6f8e420fd438f4a6d8dce09fa535c1c7053a09fa534c57908620d2c1d8833294cf28a43904a6588d20fcc38e4a63854609fa530c1c70419297e1a9801a94bb10a42214a5b8d2a0704122820c8f7b1dc43de4a598c861f14446885c94af186c00d4a558be609843634a538de629464368a4f910221fa526c75d0d89292e12b86c69493268c3e24a478dce0b2c4cd4a458dc212b2521c76d109129062858720947f070411f820c947b10bc26d84ac8f9f1dd43e74a3b855e006a51cc86d102322043e381d68ee71dcc4084a378eb21b2251ac4431083210442d880e9467075c518c81110721f32517c881101528b6335825b0d9528ae4e687ca945321ac513c88d11152896507886a944719943ac8a2184961b1a50fc74f0e19287612586c8943717ac3624a1988ee1b1250bc36508d20fd42d94a15903221c444847fb90d21fea4f1c9e30f8d284e0e08695048a083a508c6710dbe1d3c156870e941f22344234a0d87be006a505c3390b0d2826348875109021b22503c6dd0856190a4f7c3d513dd28162d485a507c20d524fdc40713f5280e31884070049280633586930cc527fe33e871e93fb184430648558c22265c306887d111a21524fdc1a9004927e61da80028e031c0413e49f7935e0a124fac71113e7193413e49f1937212a24f7c3d70e1927b63308277095927ae16f89e985ba00924f3c335087d279641e89e3910221b24f0c8a7007e235a4efc7d713bb216c42649db89460a0a4ecc0390881275e01c81d693ab03bc13f49d3818a12b24e8c2c904fd273e4398581139b1dc442049cb80d207f24e4c339087d271e2358441138b26f440a49c384fe19543a049c18a6226fe2978024937b1ddc40449bb8b56168c2fc814c937310dc4dbc435000526d6274801a93670a9c4d8c2a5003526be0e58002935b1a443a5874293571e2c3b4c0130ed21e024d4c86d134f1db43e381d2934b07ec43589a3911a1f424d0c3b70005267e4358777108e16d24cec66f0e29266e0e1829704fd266632f865512fd265e14586f0932b1a2c2d9499386d226461db8332931f1e2c00e498d8dde262e3b7888293132174446886a930f1a0c35289858446241a4c1c24d015d260633f86a292ff05642e6497d80a2117a4bdc05708bd25e634086a492ef05242d4496f92de25b24b8c22f11c925be4b78971029225d64728973847222da4b8c96f044e088c0a488b892df08540f6896d92d6239411788cc92d7087411188ce92d325744a685d512a9) (q (ReplayFast.packedGroup 6 0x2eae3448baa961f175c5874a818cfa2a0250bc68b142d26ee33389ba975b00cc5d648158d0e20525aec43716b9215636a885499631a246584c618d1231825a1c68f16852d5e3438b5693871b9c4e149f58dc627d254fc671153d2f8e2fc8be2991b09946464cd58d363352636c69b18d9313e1248c4e94c7070c5314c218d36308266cc5d90b0529563498a5494d71b8c5354a71844629c24f6c65b13d9335e369899693fb1b544fe4c998eb23262647c257191d31ee1298c7a97fb19d45fe4ae98d322ba261ec3d3187931f62fc8c7c99ab071c6364cd3824e08b417b4cd181de140c667c019056d333600480ae9997105c1d04b5f853a2d7a64cc6e30cca3262664ca2912f1331e213846897c709845f1487f90fe1a92662c0090161330e0a3818e8f9321c43e44cc18a32248265fc1cb04fd215e44088569973037418c4cb38d2e2d523c5c69116a91e063698cb70c5600743c5887b0f0232e4659487f90fe21b265ec10f04fd32ee338870e997318540094cb7899e32d614786f299671bc4377828f099a004a658c2c1195f145c390403b80760a3c0ea4cad81b20752655c519085a11a2654c60f0b55329e25d8920994b1a3c034821b03fe2e542374ca3949e205a650c6d30de1213642686a28fef20bc3fb485b8c9e09f2426c87310b621342d64c9f924e3276313892e8feb21a43fa4afd8cda2bf264dc03903a91fce43d87f299330a743874c978052037c0304c958012029a649c28704f932465a088a297932f245ab4c8f8cd61e4a646c009090602ba645c6d709761bba644c7d303fd1e0e3c18012990f01a44514c85942a2dfa641c28710ff220443f86f0990320543504c7f8ab20c522d6c68d0b69169e2d386490b5931f633386ca98f7052433a87929837072c60d4b47853a2d1a63cc10301ba04f263bc1310186045a512c5b7144a1a8263ac6e9050931ce33385f90d8d2f8e33386c690df10b4490481590d6223440a886f10e222445f1871c98e30d3c2d1461f852e0c5230ec61d0032187a5d6c035175931be36a86f08ff321e43fc4c6d82b2082a425c871109616d2635c68f0d0e23e2634c68712b5319e00b80150c413196254819b042303844f7801a8413084432a820895231a6c5484c63910620d426786f301a614fa630c2c118bf148c3904c5d8dd230c262dc2d913f526a631e89a90d49316627c84f70035315e27984f500353156287854307d211a2629c30b05f6082a628c1f103da03ac02e4c4f859e01cc1064c4d86f614ea625c2dd0e81312621589c8988f0ce44204c439886160a622c4ad095e0cbc1dc4c439456074a620c363187f175c5574c3d86460ee2557c5b3155e16025c8c643172211a261dc7490e7e0b2c3b34c3986be30e23cec01d00da1e3c42c879c8f1321e43c4801c908310fc4208586987301942364bf78d162fda61bc74b0d22300a605c6d518152d5e3698b56986b1b4c37741e583ca16a2406c871101930ce4208580907f21c441f4c319372198a617c32907711e8e43887a2985b1d4c3644c2b8bb2161a614c1c7058a09f2613c883174a07f2612c05103dd1f6e3f887da98471b6438f4bf98da62fe2610c577183f070433a8662983b097c18a4c1b805e09fa60cc01d0f161eae43d87ab0169305e4ee881a962f28a438e4ad395a62c5a60acad90e39304e313871c903320644414c118dde303e4418c0d90e220fc2c14a5194a21aa2605c6110ddd302652886a2980f17ac2e4481990e220642344c058aee1a6c2e34c038dbe1cfa600c6a117ff2b3c21f4bfd8aee05242f785a897f701a41108b7f057a2fce5f9881c940f17bc2d1478d8f1a007242fc88110be281a5fcc98d0d411d1e52886a08e8b1d14327874691172b4c4454bf788d2206c42d884d0b652fd62f386a895132a2429f4a85824e14fc54286a895d31d3c5744ad3911a2b4a5f9c8390fb207f25f8c2a3050520de41c883696bb00040628b5c97df195413e4bed838e0b6c5f5c6e704f92fa610b8bc517ad2f9e24e828297cb10b45bf4be38c8211aa3b7c76f0f92074a5f0c127170e2dfa3e8c87d0eef1ddc3e881fe97bf01942354bdd8daa2c4a3b6c86d0eda21fc5edc6d50ddd2f66559883097af1b543794bd58dce2f4e0e3828497a32f2c4244bcf88d62f3640b8bcb8eda217c3214bc991221f563b787d503fd2f1e3798bc591121f3c0e94bc3838609fa5e0c05701612efe56186f2977b2b0c38e4bbb851614fc3798a4f106520f63b6860f10792ee615c81fa975f00e45d74bb7857218943a04bb580a207ca5d9c1c304f90bb6176853e976309a402b826c975f0cd422f4bad9726198a521c6430b6a290c42f4bab857a2af45d4c1fb174f22445d2c8710fa92e8e3dc8168974316d45cfc891173b21c44254b9b912a1dcc21f4b99963220225c0cb8108812176435877710ba281a5cbc1ff172b207441c87d8972700042be4b91902e220442f480b90161db4419853e971f1a2c2148363067211a44e2843e971b0cb419383a2971715dc3314b898476049c352853f150b2a144374ab5956a2d9a5bfc68f16fd2e1e40a8777106214fa5c2c1270a7d2a0e34a8a8297072acc4354b8190161db443686a496ff01a42354b7b815e1ddc0328b7a96fb202434780690eee2dee40a846a96eb2dd40ea4b79885210fa5bbc5070a752dd655987c496e7) (ReplayFast.packedGroup 6 0x272a718c0b1015a38be082813e9b2b0e946ca83a89c5b049c4058b329c570d8c6524e29804218da713c2cb0ea61d0a100c2010ff938962fe86ca9c472c6443e4e21885227165bf89c51661387e32d8661027e040c70b84ac9c3b1a1c36d8d3d157d386e08c853e9c3310042584e17821204fa590c19919b91ff63458b2085e319dc12e805703dd080660b85b682d701a434583630bbe00145a1881b103e1ef43d387db02d602241788200870b0d8c0028b430ffa0e1270ac32b07f20dda709c2b3056a006a506c70f0e1a0acc15a8a0c9c2321242db4e0f854a0a9c62c801b07c21c32706c4e50e221c3415282a707c2006a705c42b096e2cc2704c429007e28bc2214e078516074a702c32106ed380e21687909c0301a44594dff909216d26fec64f0caa0a126fdcd87050937e633484629bef19d40a485a49beb19746eecddd0b01309e15e8c2719ad370e27786690e1a1c440cd8dc300360f742b58575061237ce084813a9b87039c0758dc29be30ce42158def96da16026f6c2e300ed37ae12a87929bd30564127818a9bcf117422f80ef14bd37962cd859f07c9378e2f186a28d9f14142b546cd8d9a19143674de1827202c26efc51d154934ae2398d2a9bbb0cd422c4ddb8a3a1c726ecc60f0b05375e2f185829bab2c643e281d69ba710ac24949e393c607526e8c75d1a45373e0448dcd8f4e207a6e5c6690cce24926e4c75d1439371e5cc84429b8b04e42b74b11845a2c426e1c6650eae13bc231845d0aea15bc32983fb07b21b141cb841e9b830e2419083569b7f10bc26d845c94371a4c50d4af18eba11f433285f70d8a193c42cc85909ea2bc26dec4730d91287634a8a1c94af186452b4dbb8f121de40034db98026201a6dbc287063136d623884db085e35c26d9c83518c610443bf4db186a219cc2d14daf88b236b619183d306ad36ae6c384609aef1da46bb4da9885610fa6d3c66f085e139422e4da5885e13946b84da3890621926d0c6670b4a16ac2fb83549b3f00e4213845e9b3b0d4422f47fd95661ff26cdc42d1795219633388649b3310a42344869890621a2438c69310e1365e1d485a3074a0f746cac3f90841364e23b8d709b230ffc1dc47b38f6612a26c7c4370392198a6c6cd8709611ece08784b08f0f04a43c387b29b17150c1e3853e9b13056c2e84d8781be00a402d4d85879e1da26c1c40f06c20e126c0c4791ae135fe040853e994f13246534d7d81d202c26bdcac30e41349e3348d269af303f407b80889aef0404287898e89ab1354415c78510553486690804488231334208406d80da11ba6bac98b0de1342e3b48d0b131d34ae12586691a55342e28a8d5b07d6133468585429ae70d442d34d718ce60d4422c4d6f86961162352c9e30d4935b607b853e9ad71b242fb848694cb14845324d6987e611a26b3c52115722a926adc5151ab5359634985d09ac712d414387109ac31b84388870f0c3626d26afc5111aa9344634a8d109abb001c0b44d59890635626adc3eb0a752bbe3708aee9ab317dc3624d578906347a6aac42908d5354e08f82f69aa3042418d4c658dc21c443868c650959353e2008c3c9a9b065c0a64d4b8996131c3b4443b8876161a515ca2b03ad28ce01f8a331661352626384108bcb17945054d478bce24525d7ca7d0f8e161c5d781d6962f2c5c3514d458efe350e25c8411882214ea6a0c2330d4934fe2d485a30332053269ec4291a1d34ee50a871c94431a545104d398c4e2f2c69bc88f0e3934d620383709a672dfc4794d318aee17ac34985c69a5f10c41a583329a5b15dc2d14d2b8d2a1b22694c65f0419349634a8d249a3f1a4c68f4d278d2a11ec692c2510d91348e334847b1a3134863cc87829a3f17c43624d1d927e346e28389329a33098c3644d1781ea032405a4d158d0e24ba689c68712a5344612886c69a1f2f2c4474d0d93de0ccc1f083df0e19342e09487850f653426263833b087d341e4918507124134166828239045e22d2682c8b90466233a681cd03044e08cc4664d03916a087445b4cff99fe34062888519126133fe4a48507127933f64a284bb127133ee1fd8405074d33e633b8059055607ba67bc06908dd33d667a88b7047a227267ac229044e2262679c61111dd19f6350867d0d0623e2678c109027933be34086a099db1014200833299d7044c03d4ce987f6108a673c40506ed2cfe3428b3e99c7338c672c61112a5338e2c0895299c318442c04cdf8c22253231dc4090c76007c29a4c43822601da5aec34307412bf6089807c94f315ec2e34a6b829e07d2531ca63116e088444c4a63846e087c44e488d88be03b422c488180ae02aa43dc677038a21ea232c46503fd21ee028887983e207bc0cb814e90e319a423b88698be21b2a433c66908ee21962fb86ca90c7176462148598eb62bf241cc6e916b920be3428a7890471b8c53147e7858a29aa009c7e700251ede3f387b6803b20bc00e47b5905e1ed23cfc82f0f3d1e1e42c87868f0b21643c2479990d21e623bec8690ef91e5e43d87968fc321e43f0479190e21e42410c88110451fc644688208f4f1fc43d348279072209a40ec8391039190e433864290c32194321479190c2190a3c7c8630c8500763c8801c8f0f1e3c00e40138f0e004a3c2c785002533761f1801a99b71a340fd4c818d0e32025fdc68f17f5))) (q (ReplayFast.packedGroup 6 0x3f664488ab71aa93f5e358845895b7142c56d4fd58d1239427e9cab711222afa7e8c0d505ed3f3e21685190ff93f3606c84d4932b0d8c4ca4fcb8e423f2607e846a9f8f10a46004fc5851a3f0e26986f2894b12941424fc1816202bc01380609f7f09443654fbd82be08227ddc5a30b5605fc3024fb990da2c8e3088b229f6f1a6416887429f6b17ac3634bb38dd22eca7d9c4350cc53ec6110803f051629244e54d6980ce148c23543f587ea35a2532cab3144e29927d7c437018a1ba42564fad866a168a7d5c891111e2034527843f15ab1bbc19a8ad49f532a4c75749cb857a272a4bfc5ef12fd076e0f081db0b52281438bc3250cc51c4e38b86470e253e9e15f8e769dbb178476e86a09f4b07c40138c50823b047429f4fa3865a0dda592c5d516493e863a687109f3f084c0ba820c9f1b3e343504f9d8db21c727cdc0c505053e6605180629f2f197c328824704193e5661a84910c121c727c9c04b0919294652886ee9f2303447c7cdb908253e36773886c9f171c747c4c891173a2cfa7c3c9dd11262d5a7c2c32706b53e0e06284b09f030c9c1ab4f7f864e3c927becbcb0fa6272a7bdc42d1a1e3b427bcc6d917953dde05880af004e01f22e7c6510b9d3dd634d86629ee7104c2a14f718cee015c22e4f6f874e38141d44f6d858a3db406f827a9edb0b1411f81ef1ed7191c13e4f69849e1b1a6aec2a31765119634784648ef31e243bc8d5c9ecf083c75f820c9ecb000402e4f5f83e207b40758f5e9ec7070c0f68f61853e0a8400d4f5f8336006a7aec5f314593d6e12d825d00153d6614d80bd01e13d5e00583a29eab0f8c077801a9ea7070c7a04f5181ba031a60cc6e90951032e41086db0922374c39083ef01f6032c60c4495854a1c3a067c495092203ec0678c189e9f10ac5694f4d88c216840f94f4b907e161a19bc617066d1f8616187e10efd103e208853b0a7e103c06989aa9e930dac2e64f4785aa1d0a7a2c74f0dbe18c416987409e871d4c52a4a6f8af2000a0faca6f01f2263a0f5c1f50c9a07aa7a0c0570cee07ba79fc69b0b8e3cf61b580029e77293c5ee4f3980a201640634e19885e38645844f3780823cbc5538b669e6b00c46214f338d1e2e42798c21703f53cbe09284cb0a7d38561d48e1507493cb6075805a9e571d0c62182129e530e6457c4f2781de038c1404b25964a2d42792c3e106ad20f6677883d10d93c8e36d85190e393c8623c805a9e3f0cd42c04f1d832606ea78dc42d16353c6633882ad05fe03a407287111e2f196c0f74f1581ca0c6a789c5e315a53c46074813c967b038c0634683843a1a0c59e4f0f83de07cc12d814e9e1b144429d4b5b8e9a2d6a785c28b0df10fc623683f108d52cee2358b3b01093c2612382c519a93c1e1688f05848e0822781c06901093c0623e8d1e953b001454e4eff959e110a77ec4291df700fc2f24d2b8eba34aa21dc43b10213be608580769def19bc3314a3594721aa22f2c339146a179277ac42d0a0e11a2779c4b516253bc615c87429ddf10ac5e54eed8d023b3a775cab71abd3ba61628b469dcf29f42c34ee3885a3b8a772c40d07453b7676e886c9dc714642354ee1824e021276fc8171dbb29f45054edb80ca0ae41064ed98c4e2fda76bc2db16a93b5633484730ea21b22769c2bf13553b4636d85190e413b3e216850708d53b362648b789d9719943ac86c69d93191c3a14d5f8d0e357a6f4c5f31bd103e607b80f90e413b1e20183b89d8b06840dd4ec38daa265a760c6d90d0a1c7a75fc1a502bd3af612880769907195c2da827d1906212275dc1a702bd3ae60af8212934b2694354441587d2105259dc11916753ade15181f29d6b10a44368eb38daa2f2a758c4bf0dae1bca757c42b097e1102756c2dd04f93aae06182849d530b741424ea78dba1e42752c3f10b652fa62648be89d47085c5e24ea183520b9274fc4b50add3a7614582170ede224274dc6d3097e14646bd8e4c9d330a2c17a42bb8d1e085c15d806b03f93a5e290836108d13a5637187149d27085c52cca5903a53a4605680b11d1f041403e4e8d8be61b2a745c6dd10c13a262838b7e9c0f085c70347cd851600fc26481d50f9a1f243b98883088219045894e878f92075a0e8c03f03a22cca742c6c90d8a17e41334e838dc61c425bec42b166614645be4e81979a2dfa73fc087169207fa73ecb370de139ee0ae85d09cf312d43794e778c561e2207fc689058207f407f87209ceb185c2c283cb0ddd39ce5c1846c887710ec5e54e71885e1182737c50b0db61c8424982b9016609fa149c2930fbf1e143ef4e6d97961f4c0fd4a49949207526f0c4811bc139ae34887409cd3098c5044e678ca6196439f4d6d8a2635b2732c06b08d50a463c287df052138a600f8e289cc70a5c13e4e61834606e272fc42b08812bee3a78afa9cbb1d3460143c7878a0f1c5bc4e5b9cb20bdc06a80d116cd396606d80d716cd395e32d865505961d5472ac5270e85394e0aa82cd0411394615e81fa933f17544cf4e4f8dba366a593c5e3164d39363698b12964f08cc5934e4b93ba2cfa724c115021e0a02723c75d14fd39164e68a0a9c87062c0c7819f0375390613286c89c7f303c4cb4e3d9b9a021a71dc5710d7a15b271cc33916512dd6214803f16ea2dfa71bc51915b538d628c8bfa97571b6c5d54e338d1e) (q (ReplayFast.packedGroup 6 0x221c53a8a27106e25e454782ef0a7d07d615582a90035035614586d30fda220c44882f719ae2c4c0fa80d51b093a7e14587ed11060bdc58981191d3d445621b8002a2272b1c56484830c054446128824f00153e86277866f0dbe3e82887c6690bfa11dc12786caa21b443444f82231139443611d822911c937ce2ba8df30ad5442e387870d09ee384a884c6651e0f1b8c3314aff82b21a6c1688f0715fe01cc32f899914062a42883c2ad0caa193c0f6870f153e06641f18620a20b1a4c2f88ecaa207189c7c54d358b9234d42e6510180160e8287fc6310e8143f6141810d018d43ee13e828305be031a87cc29b0532006a87bc5ed15c5112632c864b0cba16ac1a9844913661c5287ac7110e1a0a9c52b43ad875a26aa879c2a518b1033e30480cea1e30b1410550ef843e3f527fac04b1fe943b64a284b712712cf6141827d021a2cf2875c429134b2c6c4bc467f8cfe17744d250e986da172a873c5d50b01439627384e30035438e21685070ff9438621884330005437e02b867701ce03a47a0866108b9437611d86a8a1b7065c0a950d99c261c3c86bc19903e543562988024a1a71d048208212a1a3316431150cf829219d46fb85a9219b0f847af50cb92c20af448350c98d1a283c85450c78ca2194c59050c58ade15cc1ed841ea187066c0cc81eaa183132460550bf8af6000a85ec5f107460e7c241800aa09310d400d89b5076a12a265ec69b041e173482485c88fbb1b9c75647c1822a32f2175c2190d1a17642c3883b108a283c4d187c10f9e16d42db81fb03fe059c0e981d707e603f417580d70f121f7285dc6550cbe173453c90b9834e057285bc45d08c211c41ab44f189da13c400d50b58392284c122802710f12e863428ba0a1670af43924bfb8c8214445fd50b1a162259c36b893ca1631b4c36d893aa15f257c3698960a15b141c5424b2186a235c42d185a9111a2c82855c19900353a363498e8c985b1a4461650a98bbe16da853c6930be61722852c01f00460dc4851c00100ed42863188748a13f039409d509d8ba62c7a617c4ad07aa30ba84ac1152129426e25f8c34a133178458f50978db21c8284ac10d1489424e05e8282a12308a4466508f8da6343c760508d90da422e36e8bcaa11312cc843c0c5000542160048488a10741bc34088dea1031b547774acf822a15c2353cacf0d4d3c362648511171e10a434286d31122223c44a880d156e293c41b8b7916ce11a43798f0d0676035c1b28f8ea0ff1ae435b856aa0fb107c2b5507b8da630d43448bbca0f31b4c61a8ac3157941de3268645022604541065075910620fc2c44c3f867230fa839c4050a6941c60ad85c8a0df19ac46e506d9796223c393506b8daa2ef46055069910620fc58f506789924182832c627155d310619c8c40961f10a45875063899210a436a90619c461bba45bc217045622da82fc0150a0541762eb8918994f16cc2ec88c4871f329c49184bf12610e2e1c5838f07c9416e1ea83b8a0b30f6c281505787ee0f442105055961612cc25480e307be140a829c12710162cc2828c15504153b8601f822d1dc1050609f814101ca0024056504f82264102719c1a90c6d021610b8069007e049c7198b4901092cee2148069007e086c71987d30fb228bc3d2881d088212d459d4a49949238ca4f4c52b022a27a2826c3a5074e0f641ad504b8eea334a751cea31625412608889faa08f0cd41d250458456218a821c009031d41060d38024a07f329c3774d3981660a123f0c28b0fc1309e3428d38939708844e54b598d12309a31ac21b1c6518ce3428b588b9f037c00d45cb8b9e172a27fc633004618d227dc4fb002e13fa685c6d31a151f8614787e083b719d40ed416b843e05aa69cc6d91a7129963438a6493971a1c4e54f0f8cd63c3a74dc6871d35309e10b8c2696eb086c5ba4a8584762a126b4c6871ad13a5e3438e9699ef1a3c67b4ec18c4e3b02768c6871da13b8e3438ee29bbf1b6c6ef503d8d023552434c69310d135663338d589abb1b8c6ae4ed58d223b52729c2471ca5286e3338a1a9eff1a444b04d2f8af234ba2c8c5911efd40ee3458954a0730e941fc83a8a06f0b7c012503585b640ce34788f2a06319944af4ae395c6009277cc02f1df140be3178024a05b1a044ae502b8d2a09446d15029853a3a0a813c163031940963698d3ca04719cc1a88460a043177459f501f850e00e40f7501d842e074a80dc039088d2d1608f8b44a03330f425449a9845e0a2c4d48b12a02f1b0c05450158d32071c16d820aa02707047d28f66a02319b43864a1f8dbe287a807c5ed1a7d2c562648b15186940363698abea0171454552500980ae401e12c81f0a00b1a5c3738662a0070af4798446588ca2dfa800c5eb0d261b2a7ffc21903fd3ff634887531a453fee4e6888518152cbe40789cd165d3fe6332870c9fef19c415187148fbf376438a42958fbe0a527fac47908b93fce02b867703e53fc67dc86a89fdf096423c805719893fb616587409fd708ec01e8fc50c822e027f4c6df0e9e2a7a7f3c1c1048a21e27f2c28714d92a7654e86a89fc70b4457f4a2b843228aa7f0cd2314fe016a7efc00100b53f765df871e9fb71a1c2888429099211a46518c348a8b0f3c1e485448f9b08b43e64ba197421c92728c2391bc5214610f86890bb216d442887db1ca1) (ReplayFast.packedGroup 6 0x487415c83350ba647ac91a89f10a0a468c9178025064e1024635920f1cf717cc3498e7aa45f141419a85d3245e0d628d1d1eb246a27c428290af0dd22c2c25782b9038e0b1434a9243086a009419386630a4a41bc4af91a312c2223c5465243961649064dc86e9210e12c24f8c6e9161627c291ad1eb215e2c2c25782b9066a174c91a923f8dd227c291ec9b7095147ae3748b0b095e474e91c802497431ba4585921d05720cd42e981a9034a0b7416b89b9096212a406282730a0a000c1938ba10e2a191433285d1242e258436c91d292e325c447a8217121125c64b5897097430c9c90e83350ba647ac91e85f1174148f6282923ca3d714142e9923d1aca174c4b08c6b215e1c8444891eb12bd48f663590af23a547f685791fd24421c844488a750d46479291dc6ab0d6e198a17cc30105f21c4a91cc52f13e148de1b19118a46b00942828525246647443908891111e29d452786a11256253c4b190c11289474e4b091d30e4148ce340868712c948c634089570d0a2592917c5f1245b485c907522b89922f6a914ccdf0de1489e00f9225804614d2911cad9240948866718966a43f0e5c1ec835ca43b0e241908358a437485c85785d312be337c4b087211122223c41f8a4f0b021bc490cc90305162362431c28b10c5485e8ff88f90d1a256a54dca9b163d38ae4aa891911e638ac4565215822a0434909cc3d09554846340868911e92e862828ba0a41f42bc4b08f890e42224441f8581241b337c4af520ba21a1a8a904c27309614766340896712a647649044f8992963e2476052099196394448652079a061aa2902d1c50e41480e44c867f1139480668186a2a3ff1a1434488f0a3bb47744b251fd9076273451388730e421a8c4b244af822a0434255c4ab0cb212ba8fdc9672206256277fceff0d4147e605680af01ca01828fbc429125147d649488dd23e7297445651f183ea08fc0f651ef8d021a2c4ab51ada35a24928f6c6e50a5e12ba8f5c83f173a33848f4c94b122a479e1b18632a3cb253c6708962a3c719dc0f651e184aa3d028efcec112b147764a7895712c63b0454d8ce0a3b7289c36c8ec1238e1c828ecc9e519c5475e313894aa3ab289c84b51d3912220fc53a85870d42253a8e8c96512a63e363408f8c964f1a0459351cf804600840f681f300ba37ac12182e4a39b096c0f6506599be25844aa894d237a31a483251cb92a2256446488f705d623825d0c96112aa189c5d051c992ce14444a351c78a2225028e2c961238714444a14ed992c225548de8ed8a38325848818954a37f11a48dec95506c62462634c68518d146de8db895ea3772524766892ea3731a2c63451b792c22554494895d12861a142648c00a36725844a18511236546d62888944a36725844a690af0d0e1c8454d8580a3631c54386829d0ec946be3e688a8a34b144449f4e09915a38248d251ad899224fa8d5c1ed03e6096402e51a98d1e1a2c47851a78dd212a4257864b04e61c528d1ccdf234546963e9886d19de23d431a88aea347293c36a91a1932e1bbc47e84c91201467e340868f11e92a2e34b8a8aa33b1a04611519b8386361a8cccf612125465e0d282e4a32b042c017807ca327256425f8934a32308ac0b4499f8d02267a8c7c6e303960a124e9c43713a546360a4825303d5462e1ec83df0ae946264da82af09d6137c3f382c501860c5c18d824902793ade33881c31d6d119640b87d308c9461e2178e19230b30f425846a58d02118401c86a503a944ae70c912b0961460e1a083a307a20cca8c0c01b03ea0bb28bfc00908fe02c2590c471164145f633a911b0cc545ee324865f03e145e62bb85d10b8e17bc0ae5177828a07aa8bac7450e921b7c3b3517381a21e1a8b8c5d10b9615dc303516f8aee17bc2e4516d910643028b5c1a502b9272658583a28c7f18fc4e450f78aee43da8b4c1c900052c8633985770bda2c828b3c10f17a545964428996816b1dfc3d480b4a2c71b9c1424bc585162f145895161943e457e38882b114ad457609e831ca2b70554109515988be223402d515788c2024422c51558aa245524ccc5f506d626628aac54b08b1454e2fa90e89def1b7c77b5151896e414a874c62f21d1453e2028748a29b0b8c0398208a2970a2c17b497f8aee25fa8a4c2c504fd451e678831aa28b0b3c1668024953b179c54e514383820904636514181ce04ea89fc1c104820ba289ecd5d0ecd44ee1d8840b07b20cca20ac7670e850e1e076805c87070e0c20a8386a27306340c58191037544de0e0824120a144d600d835308b144ce00b80e5083e15b2898c63d071e1bca628cc5100ba00540a7512f949e322a53dc23d000a1aa453d8086953b08f454e512d8b92056c571512b987a1182894c1910371449e23a84f108b944960ad82e10415448e317863100492b963388ae4a24319d40a58f5f0b55159e00780ad014e159c242511f85b61b9c3a4511d8ce62c8288dc1c50005446621486871721445e0cf81b88dfb1bf43ac911706360c5c0748263050209f463c81030396137c063511787c61bf40ca8e739e4e006a6c2c261062e0c640db80e900350bce1248a6085df10a473986a085db014c0f742e982b21a6c10742ab8a221b4c26482ab0de60ba44bc886b10ea289c41b82ed151d0ba628882e905e62a2454742ab89921b4c288888310fa)))) (q (q (ReplayFast.packedGroup 6 0x140a8d9c6e9013610d4794832106460be41ef82b9066a174c94584db09ca0d0c90684250bfe488c8d9528b85f2487c04d8321064610d437484b5066a174c794928b252248c4923529185b6467c923528b8ba6488c942d23324d9488e16e80250a5e18bc20551df8b0227344428c0b12bd46de16e89be9f8312cc13c86629eeb071c7ba4447a4de24ba04dc2f90572174c04d84db09ca111c7e091b70bde42bc4ae922312c146de17c809b09b6111c27283df1f820ae419a85d306ae17d48db51d1a4be475444791dea36f42bc8e84fc185f2026c27284db088e0ae42e98fc1058a4934857895d238a4a127e0c44705f2026c27284db08a610bc1ef84b5236e1ba47e092578046007c29a92039072000a8dbc42f0dd2071c8d3858d06a2198c34d8604a34f174c91990af24c13f061728f29822a495a223c2f90136115422983df05720b6c16584470b3e08148cf85d312ba1a848cf886b13462374479897103f5341647088f70c6a22c2223c2f90136139425a82db0ba6467c93084458daa257a102c1c3234d026e17c8f2907be0cd42e98af715f216742c6859f07360e5c2f685fb251646dc88a84df09c248c425a82b9215e026c102895d12be340c900929510da21ac5178a2711ba49f44b087210a0a0bfc22281391f811116223803f240622aa102d23105720b144ae8d050d4621ac5138fc724f9026e26f90af0dd2070c7b08f63088a198c0f982ff040a1d8404d826ca36f2bdc37483df066a4a4c94884270cc2128437491b7136a0a9414152918dd24a4494b89b5054a35843b28305251e1a743315297857225746819231096a42bc281875f12be005407680e901de4a5494b82c700ca06e4054826b063d4a5e900886b134607f44795295a4622574900886d10d6293c51388dd162647944b0529387be070c93d8f630a0628341808764a5230b143b29291136a0a946b05291a3ee46da945c2f915ee2be42f685d325154a3e138819c8137026c2b9528d9ec20a0a945c2db066a12d48d4926d92ba47dc9364f2988963ca233fc2270cfd2bce3ac8af2a513252449788e3121a414c459528792ba4a16350886b144e1c844b0528389c2006a939d2730ec9111624d8497096a446c91886630d3a08140f69235050e00e48fb8444a50310a4496527da4fa24ba93fc1f303da090c02e527d9d82249a93dc0ed01de07ca93cc241246949de143819ca4eb07d48c65273860a067217fc2ff060215ca8f8c1c123e149c6372874f15e549be3538b78a4db30044944445888a24b46008962888b1bcc441880d088a24a2935c243246949a60fa81eea4cf08fc0f7526582b21742931d1d512bd49864ae925f10da1a8292fd20d2375495e010810d187a12ca923d2470b0e24947e3894ea48f210c4e6877310e61a845bc892a9af735ec4b051d7885221028eac6ef110621f441f8a27244216048eb871ea3a724b47e38962a377293c377895ea34f3d840f94e9d91e6241c74e88dc85f30be42ce86e9234e1c5413982a5054e461c00d834f0692495a8d3c2f90dd2469c1a59087230d469e17c859f248e469c2c6859d05720cd48dd85eb0bee492c7c191d324b6485c0018435004a4964292850512c247544af8809128649767668928a4b71ba4929c1c70d2a30c28e9c6e923a546ee17c859f248e1ba48d3859d0572174c92990af23760b14926923d0a0a10044f28003086a00941a484b104e602f413c91cf003606740db895d12c2299c90352598dd2274c4f284a8a377494c8d391bb05c9491e3748023034226e461e8f830962000c13980bd0692491a8ddd253247a469c15c82d723760d140018401804a10047c151bb8b3a163491981c70a0a1ba419a85d324ae10d401286630a4a1a6c92286a110da21ac51791d52376259a92bd24b248149560e386e9086a0d2433182051ec53e0e37484371f0548f637489d313ca48f2929c2dd13820b7437491a713a627948e95223a462488a5dac1c51769494659f8958a49f1bcc2648928a49b1a049088964a4970f4c1918354a49334143515247833a006a922c9651236255c760836324872e7c31951fd92ce1a144ac51e59d82241217cc2b90ba60be421791a70dd2461c0628273133a279425491fd058e0b1416591e524120cd42e98535000610242028343064e486e73d9064a3cb42bc28291e4a3fb0be421786e9230e03144f284a90a0a09cc4ce8279017a469c15c83350ba6490c92282e51d42465c0d0800306420d0c1a38327003606748fe8d650c06051490d51fd98d614142e98607028a23744b891fca48b1ba416e91d2a4871ba416d842f248619a434a8663064e000a921d0af0a0a0ae48f2c33523c9279619180028cfb279433e5235838207c2832d06512bd48be41f921d8b0a25328eec891107e2e742c091e8a3a346e48ee922323a1485647b88e112b222c43138635174e1c9a557c363155d47968e892330e42224441f8a750d424792907c3892345469e0109214a3470c841b84e09805e01da5d0c62712b127c612c81ee85f32c2c37489f123460be435b871504e6490c21a84b085f32c2c4f891a30dd23fdc5d082b9066a174c49491a7058a0a7417c875b060e1c5432588dd0962325c8ca8e0901560e6424251a7a34e468c39984af0eca48262928024a3d705440ce51a38dd21c34389864b241127c65d08b0b095e) (q (ReplayFast.packedGroup 6 0x10a43fe5309899241ea974d2e9033925d64ba93078446089c45c530582ba4bba981c6910e854c0646e892925c623cc71088ac85eb237447992e7120e085c17a52ff8b3a163433152f7a15e4bdc74f92ff0e3a47f43428ce112954bfe4478a4f25fb48a44af51fba15e47ea881c68522054bee3328714a5f3189c46152f792a633844b352f58852309a7e0c5251f814bce74f871ca4ab1a649104747a32a23744b880a90e8e24ac92a88f48e8f1d1c3515115a22a49646a79240a5e31b6458b4e0f8cde383a977c40508121742175c9531196238c17588f8a5db3a7c5de52eb92b6232c48f88f9121a05ac45952e982e206aa973d0cb11e54b9648282bd11e14b8e95b8928980347bc4ae8929256e3002970c87313ba4b7e2da89549f1323bc48182bd1f114b760e1829723c14b6e1a98204a5b3117496bc05100054b560e192c4a58f070c374809b258e0f7c96252d383e6028c0f652d1a41a25342c089cd110a2d344af4fc1a15e48cc7e04ce199c2262c5a651d9a3b22592967c0c30a5212aa966cb9d25972cfc4aa52c781364b1c92052c981860092927ca4f12be1b5492752c783861ba41e992c59ec209f295ec693257a4b0e0ad820aa583473c7b34ba7974e3cc295fd2a900ed4af635f82511be54aee2408e46a573262c2c04e2b9c56237295bc95f0992250a95ac1f303da097402e4e558d221b943a88e54a5673f1c47e47778eee2022958c07300494abe23a8f70a49f493c4a152ad83ea094c8f152aba13e15ba954c113255146d68da8964a553042c25552a7885224ba952c1b303394a8e0e0824103d94a8647e890b1d9a240294fd04104114a7637284ad096214bc61e529b92822ab4489529996fe22aa94bc8ad11e646f45a14a5d9246235c52e88a69973038465c52958e5e0c6a949c269014d4a4647387fd11e14a3e49387fd121d4a1e5c18d549e2b03ac78a5273862e0c6c12f8c78a4c730f4747852f0e8949864f186a2a4bb10a45bf525784da21e292acb75115d494610e82351139491647988dd043a0752916c92d11c229744584fc1a41a3f02910c0251c1305541058213049a38228f2c63102ae17428eac02f00052b76326864515b93cd69068335161612a4293895d205a3cd492351d1828a478a8e7c02700053fee0da831692e325c446e4fc192ba498479ac6a110da29f44af858123593a3e2018c3c9af71a0458b4be78cc2194c109820b04863cd256ec15b042525ae4b5897111991cb64b292210d022b7233ec0b110f63a3c056437392a6259c7fd922085f3259433e922084e336b41ab83df0951026e19a85d305720be41ef86e9013609c421a8323064e3ca41b9859d0b3e0d141a585eb0e722f9c90b872d1af60b9464c90af1f8225821c2c9551232231447991f7070a22b27e0ce9f0e3e2e7c4aa8aad12313a7e31389549af71ba439c9217096a0ae4533828704e60a9425990af0a0a257c6bd86f28e5b485c21a86e9057226d400d90af017a138425989610a0a1c84448880d173a250c92e925086e71ba413884351e520c9c190832301360be425a82b9066a174c1b9845309ca1ce49068be7215e3a7c0128c6b24c61ba439c86931cf6198c204872c9d3f42bc90686e90e720ae42e981a9034a359490b926297cf10d437491b70d223f024edc25703dd0dce3748271086a3ca419383210646026c17c83df096a0cd42e9835d243e17f42f8837309fe276c00a8be70cca140c8e782b905ae3a7a5f3c5d3086a0dcc4ed86e9096a0ae439c8be71d3d473e01291b38a4a102a74fd21712c242bc90691d097cf1ce464c82a505ca1c3c53382fd2475276e37482b9136a006c05e80ef09664a2c282922c86e710d437482dd059646dc34881bd0966038c139827900360674331866b02a109c617c83df01361ba4138859d0b1a167c2fc8da1085e439479484470e723a7c1728299135e276c21786e90bd61ce44d790e505ca0a6426d85f7084a0dcc5f384ff0816480a74fc6e901360be41ef82710b3a16342cf85f91b4210bc872844709b6495a39cc1c70d2a198a396c2790965111e16e82cb0d2206f4947866284e30be41ef809b096a0cd42e9835b06ae10bc22984db09ca43942fe85f104e242bc90682b924be223c8dc920523aa259a138c6e905ba0b2c34881bd04e21fbc17ec1c302a109c6374928f0fdd026e37482f907be026c21a832306423ca48d9859d0b3e0d1413889b509be0a946b08a67004a109493991b70e62102a138c09b23660d2c1a2859f0b3a1ba421a8f29064e0c8419182f907be0cd42e9928709c2006c39690af0e7249344ae82fd0d3a198c13c82710966299c90442fd800201f4270801b086a1ba42e985ef001e111c533802505ca14948f284b30ab609e40ce91cf05fa47e474f51e58dd21494259840b04f217043314a6783420672223c6e9096a0ae41398f610966340c900850514ce111a74fd2010e8f21b451791f48e730c9c3748435068a12d415c82c51eea495491888dd248a25843a39231215e257c3508b1310d6289c8f2472d89c210d400086e90572174c16e82db059646dc01284b304e609e40ce8663037a060c33d872d0e7246ac205807d11ba01842ad8563015225c44ae920b14ea257c36a8e9f120d4a1e21a86e90572140c05e80ef09664a2c28291b7215e4934943528b838e0a0a911c4b301c6) (ReplayFast.packedGroup 6 0xa02600c1c124fd1cb639683350ba63004730c95d205a3f1a6c4c0a904d930063968175096a0cd42e9852725092fe60e086628e5b05d4272832306960d0c1938321093a126c25a809b066a174c6fe8285038e17fc303919f0e5a47944e0472da41a1cb44af8bf912b90c8e0ba809b02ef127424d89f682eb445421a8323064e05dc600817524b1300637092fb1ff212c413b923a94bb1a443a9831b1cc21d02422c4090c711c4e2928529004905d63899115064610d437484b1017a1ecc282817701360cd42e981751c2e36242978025108a486c52e85f31802071c92a51a18386198a600d1a912be1b549068c0094bb486c193832100020cd42e98a5d07320e6c968828704fa2fb40e1919500c202a49804a5da41a174c301800f0c6219e46b286bd0d7e48ec0ad8f77038623748d086d514b9468648e892d1192254477e88b094bb4684441883f101a16049508a5d235e249290dc691064e16742cf83450bf20d2497f8739001e006c0e18277033a068c3c586bd0d7e3ddc98048458d220c9c19a85d3069619a490687390cc6070c4af894d0b0221143e788dd11e6381c48351dd864e167439c91dc97ef0c9c19083350ba60d2c1a186690e72486a0bac713222a0c8c21a86e9096202f43d9850502ee026c19a85d31b1214bc3a9878b004a324433c862503462b640ba921f0bfa24a4939828712be10a44aa8bf706c6338448a521f95b2054430183410e8d05d61a183471ffa180c87c8c7902e936263899115064610d437487b302ee026c91286e90a0a10d40128409215e0cd42e991dd038e1a5497f920d1b1148069178882a3bb0c9c1908e7b12c242bc8ec88910ba64b328b8c92911e63f065ba88ac8e27445421a83230dd21ecc2928025013605dc72a90af096202f428283350ba61c4c7e091710bfa17e42f9920d237225848ee92f2a2e310d419186e90f6614940128e55215e12c405e8505064e0cd42e98fe1243e45c432686b9210625848ec92bd18d64c5a8ecd1b925e545c685786e90a0a1ce4635908321ff4c5c4b05083a41a48bc4484fe1a15e0c9c2ce85eb06921ce427f91b912c2058400d93170356064c4af827d03863a727e0c32706420cd42e9834b068619a41a3801b1e6a17cc0d884ff25d20a1c97b4f358c061a4c331827705fa067463fc1a3033e3592389c71315b2483485783350ba631fc3268d89929a09f41438581139a221497e4c918386398a63fc3270e7231ac56c920d215e174c19a8c01929a47dc6f74ad98b3e0d243a3d0f9254a006a389c75d000219a4239834708ba43e45f78fe082ef44540bb843524b119e634b90fe82eb05d40da92948b83324447442f98d3636220bac1b5062a05d40d54177a22a0c8c21a86e9096202f417c8ff7000226c40308679064e1ecc282832101360cd42e981770a5e149c01285c10d2e18c47a291e50ba2385c3038151033e056c1cc839b0682467c3a39277003517062ff86010682006c15281b10e261cbc9744177a22a1ba41918435096202f417c89b10cf23fdc19387b301360cd456c834111160a1c14e85c12362257432280bd1c2e000403086810c0e17fc28285d30a6a1214977815902ee1d1a2e0c2f90136445419083270dd20c8c56c8435096202f433c83410bfe222c14e8277050e0cd428289b10c0e3fdc00080610f66174c29280252466055c4b0895d0b82191470485d112e2189497845c18ba614142ff860702ae3fdc38686631eea15442ac85c10356060c3a34b17857a233256cd1150dd20c8c21a84b1017a0be404d801b054a222a4d8c99d068e26c2445c9f30e2919e62ce834913621c5217cd11506460c9c3748435096202f43d983210ba60be42978527004a19e479a83430bfe181c350c69723c919e61938321066a16742cf834506960d2400d8679200a1a5c31885ef04ee45c40cf819c8cf3174c8fb8c0085f3445419183270dd210d425880bd0f66141404d85d3215e4c4c98a8b1705f21a841a086070cf2450c4b0924d262e2b644ae4679a15e19e44b08f75249a4c5c4b8888b12b91a862e98335262a1ba4193809b00360d742fa91d925aa420a17cc5d3066a02f498a8b171f8200943748327086a026c17c827721f20a5c1a086790c0e198c0ab81b50b8206aa17cc5d3066a02f498a8b171f820094494809b18fe006c1df83410c0e3c2492682f911e625744af920d215e1a84436886b145e293c51386f1085239645328c61135531fe3748c7f22cb4a9417e827ca1071ba421a81510cf23dd49004b17866a02f498a895f241a42bc3748327086a026c2e983430c0e2c5c340924d129e3dd478491430b02420c48489cd22c92c5e05e93150686181c1a3850512be4834857832706422c5c14390f90de2258443e8a270e3a4c5c312869b24c92c5e05e834700364c541a18607215e0c9c04d85d318fe25844ae86e90a0a4c6c0128157036206ac13e8625038e2c5c0e18970a6371414350886b144e4c5c34d815925dd31fe0db931b0a4a0094952817f18fe0c5a98dc75f24e54c563748327086a026c19a85d30b3a167c1a585ef06923dd400d92d512c248064ae924d215e1414900886b144e4c5c98a931985324a9298bd2e70e414c5601285251f8f24a49718fc6a62714142e9895d246242bc56b889125e62582988c69d25fd4c3e47a82bd12114c3692e889ea617))) (q (q (ReplayFast.packedGroup 6 0x26d2911d1df0509305636c8c14a4070b248f2c2c70049477e16b802493bf2cfc4ef8fd49f37072c7cd51dd9fee052c4da4ac5958a1c7a8e9d0e508c10e260e18388a357460430651a7886a12b425480bd076a006a8c0c4b5075612a282fc65f1f0b2a845374f3ba15e470279ac64d050939ce21790e508c23c8422c439d9bfe0e724c9c99300050e762b8839d0add0bd617a814c9cc309548c04e078cc20a126ffc4dd2505370626d84589b43116423080570919274e0e1842f071303141c489d28f87072c55041af8f121f0c0d74c09832e43924d6c3b7004918ee00c905e8b3b334413e438989660f54946435b9a9a09f2191c197056d0bd60cb828081371ba404d417584ae21e204dc2eb013605d41ef91dd085e114c2f585f11f0236b419184b306ae13948728dc10be612d419a85d30e723cd49068e7b06e618bc85792010dde477c4a8409b81360bac19182f50dca1a5c3a48e8f0c5e42840ba838906e60d6c57b438981360bac19182f50dca1a5c3a48e8f0c5e42840ba85ed06e62be41adc42f06b50dce21a835b804a030c25942f582ea0d6c27284b5066a174c17a9233248d0bd604d817506b6158c27286e105d612d419a85d30b3a163417a435b8dd205d41ad84b5234d0d6e191817501360d6c2178f3b06b60d2c217838886b70bac2f6858d0b3a05d41ef84b5066a174c1aa843505eb3dd4926926c85d70c8c04d83730dc230244d6863b02ea0f7c17a835d06b610d460491b906e619942fe86e1136a1bac7c284b5066a0a9439c870f2476070c4aa82eb125210a45bc88090db22c621b9c17507be18ec17a835b086a0c8c04d8c0906e61b9472a905486e705d417a84b5066a174c8dc90af06e6497c74f8dff12a930260ba863b05ea47bc25a83350ba6491a56cc9090516237a4b5c6b10d564312426ce1324fd0e16007929285eb167c2c6863b064605d41ef809b0dd20bd41c285f71b423954981924b086a1d2c91145638dd21984250828487130c8c8444385870a16740ba89b505ea49c437483230136174c2b18655038e1d2431281c323de0e222b1c2a504f90e264ae895511e625ac426438585ea18ec0ba83df01360cd42e98385068a17ec96384b50712398487c86e91cae09f21c4d1ef23a62574959924910da293c5ee88dc870b0bd4374859f0b3a18ec191817507be12d404d83350ba6492c1aa8605000210d425980e30036140c1c28f61038646aa1c2c3850eaa43e449481b7062e08548f7926f12b90e168f788dd12ba0e1411792b2870b47bc4ae91d31c0e4aca17ac6e90b3e16342ce863b064605d41ef809b071217e42fb8da1001e492c000843506421ce425980e30186006c24f82f509be2bbc152813f1ac21af435f8f770709156e95392ea870b471471542f581c6000403084ff001e174c281919505ea1d1c01283850815127e7b081c325690bd627f8161000212d4030849f081600940d581ad12be42bc46e922511121dd4483828b05e9127e0078385881a156c2b180a907090e26374859f0b3a18ec191817507be026c56c89b509d6137c1528d610eca1d1c6048389072e13fc24f834524053026374924b06aa109421a832109fe12cc20592c895b31ba40ba83df013639cc374832302ea026c56c8389072e13fc604849f8816127c79dc4a323c930260ba8ad9068a0c8c1ef920295b318ec0ba83df002a140c91886e9064612d404d83350ba6492c1aa8605000210d427f91e5215e3cec0618ad912ba474c46e92b3244a08bc6044ad9864200541ef90f915b206dc012840b0ac2158c18d52258de62374832c28b120d3cee2cf859d1ec2070c93f93109c0f1a8c79d886c8c774894191817507be18ec83286e501361a443a4862526061d4c2728453085e12d42e992d51c0e0d0c90fd08713ed381e19a8f810e7248348d48e07123a256455789509c0f237436a920d0dde220c48388f30f92381a31dd0650dca4894348842f0c754196374832302ea48bc272842f01360cd42e990650686487a864d0c910d548962178323013648bc2ff8343244948be217832301360d2c912c6e9243f421c8f2521ba1f209f28f2c4b3050a072c4f251dd8bd617c41ae472da42e470224bd0f905010c8e396817509360c8c24b8665136a1d2c24a4f279252475c4a6449782ea0f7c04d872d0646395424b850309363c9a57ec6f912bd125e191849702ea026c24e849b096a2bf25fbc343135d2bf619a85d305020a1c906895f129a4ae437c449782ea1cb4348849b092e18ee97f834b135d0c8e3968175093a126c1ef809b066a18ec272832306ba17f42f88afc95df19943ac8aee95fb1bac28282851046071c4aa82eb25ea24a2579c66515e50c8e0ba863b09ca1cb42f585050bee26d419185f9001e00042758665093a126c04d82a5050a208c0e38d6100c22bf435e86bf015a38aa31dc17509360f7c04d863b17ee3f86793850297ef18ec91381750e5a126c24b8323108a2fda31dc63b0e5a05d428283df096a0cd42e984db06ba17c41b990af23b2497c447463b8e5a05d424d84970a0a0f7c2f585f71fc218ec91391e523ba0d528f2c175093a126c04d834b13ed3f8639685f702ea126c24b850507be026c26d84e10a4a14a41aa80250bf22b647f051af8a5e14c433c8024941b19c4506472d82ea1cb404d902d936a127424d8fc7854a) (ReplayFast.packedGroup 6 0x4f4a72ec5271cb94c962729324976b19dc5da53b38cd24eca9aac67126a94e5637093949f371ba47cd4af38dc22bcaa10c40506e125fe34d897ea21f1a5488750018cce40027fbc6e31fed3d1634b8f449ac319b46b04c698e3231a27a8c1031ea13d560cd8f54a087097c821541f8082132c5b3541d8a26047c29f541b8a22304aa0cc65d086a2812772c35f1dc934ce8fb88ad238a34caa0bc4a90cc60cc42be5299a53223c2a0ac3d70c41504e1ff83a6a82310a45cc41d183a2238a77ec94d11ba22b448c8efd1189503e48c85df118950360a4818f031606d40b1540b87ae168aa04cd0f16ad501e0a492a2a80b0d1488d54038d221d4c363540195262cca009c3cb0025292601f821b14914ffe2888c26a7fb12049fd4b43920a23f4472889f11f62d0c45c4fbf8d2a12047df53e7857a085c9f352fd8ae24bf425553fb84ca1b329fcd3eb0442226a9fbce2316254fd612e8da2a7e71a5436553f18eba120413186cc949719ac52553ef8d2a19ac12286c6a7db236c46188ab1dfa245a9f5c2170436227a3eac0690fa94fa603487d0a7cf1e4406a4b35966a03529f2c5d719c14f8e01480df00b94f8613286ca93b327640f753df86722e629cdc8f911ce4e6c47753dd8bbe23029edc19b0c414f669e08954a7af1b240538486a7ab1b8427489b51c26066438753d38dc235849ca8e12a7a30ca400153cf890634925cccb99087d311e48f92a7188d4f360cc90c3279a07b29d2c7572749307e2fc8245257e307a9e6c02b00b94f2e10c823111394f263ae84810272098c86280211eed4f1e30e809a98831a2c62053c58672246261fc929123246f461f53c3867237ba9e0c929129a2c3c48c53bf834a058a9dec4810156159436453bb8eba0c5a9bcd37911614ee60d981aa83a324bc0e888b29f7b069c7de53b78cd6095c61653b5a38a1cb295fc58f0b164afa9d9c42f09b64ec6239845896870d8c2148b42a75f07047b353ad8bee194432986550c9e1acc35586b1224237fc25493ab8ad62f461fb83d1083d2ab65e88aaca75301ec01b53a78672247a9d2c47d15054e8e3a98fb6a743253438c8929256e24648e28b8e8cfb015c12e847b0cf94e7e5d7884896872d0c034822517e54e762408d2495330ce40f7803915312aee342836315754e6e2888b8ea733220c65046a78d4e2d9a9cbc42f09ca19bc63253958c3213a4808535b9c524d6a9c9c21911bd4e46034822503fd4e3e16982d500492fe634c8bf8a71b23f44678b39113d166e336871514ae166c06f81f2a4f3052493c4e6798ce1c5272ec4df0e9a3974733864518c94bde97b9324a717090c03b5389880618da9c3c4070806497a9c2c7551f6d3d1e3aa8f46a7071bbc9c0cad711054dfe012807303823e7a9bec107022202ba934c25324d14dee0db831495af1a0456b5379925a2ccc47053778dca0b7c90f5375829643946d0537387aa12ca9b8c5131355451e14b92dd228d419e2149066a5a319dc968536f88523aca9b2d36512294db633b8878a23f1a6488f536b920624fc477936111514da6485894711ee4d84458536798161b544818b1311b14d964a5930b12494d8e4d683b88c531da4314898ea6c3049c78151d38cee00548e9535f8c8a4d7632a81eea6b70b542988744a6b319240f753578cde40a29aac4e50dc24d1a9a9c891174a272a9a8c45d264a4d3e6c39186a69b065c0c98184a69719bc6a953498eb62d829a3c2a30e214d161d983b506ed4d0e15c8d5c9fd7430c872482d89a63faa175c42f266e015c96382eb21c9135e99090e48027004c41684d6a68308740fe533f899a30d299ec0e501ce07ba99dc4dd083a15aa76fcedf26154ce625a8c0aa66f11e47b842eba1860baa99ac4a70509354608a8d50a667026c1f2533180722d9a997cb6d19b144062a9813922014cb687c82c7063510ee53e843aa657094c0a28184a6532e4c0e58662a64b10bc9924c138db2304a993c51112254c9633784589b4319dc6d05323899a185c61a53218cee0a7c0a281c303d94c7e12f8139063d46660e191990035150629d876907d220142a0531d8da6220c76980d4a3bf0b648ef4541931e104c08f85409f2312d4220853f1f2214ea98dc53f0a7603e43c4880308260cec1e48580a62b19c47098714a627200c209439d803604dc1ce50e789ba0f927e8c8770eea21b4527828d1fa21bca7e1ca4f14fa185c87383cb186937061478fc29aa710bc2388dc0852b1da414a8d53131d3b4e7e28ed2a623134c72c86f2a58f19dc963530f96464bd297fc10325fb037409d52f79ce211e46c352f590922cfa8c0cb1f129527f642b8a4f181646044fe52f1a28a0832890c01922414bae11c823b11314b460288e708c1b183443652cd804214a462252c788f225ea960c07100054afe0e086750b5607c4328857925814af602981ea92f710bc4bd52b9a4de43946d551d3885e01648e952b3885e136c95752a58b320baa950d0f922914a568579316a527084c1058249257d4a3614c827ca5074a0c4ae52858ebe0c7a941c9610ba633bc43989dd2595183642b860ca4ff265c483527783860a0a8a4c1c7229149ce5278996a4e34c3c4b2526fa1ca2c22936cca316254996253925f8666000a924c90f0992244a923c6d521d526864d09238a4631274142522f84f20edc2595225854a)) (q (ReplayFast.packedGroup 6 0x20dc3e683f5283a22cc40283630f3a11b2793c62d11ba1b4c28884c91c9a38b4441887d110e2adc51388371abe2af4778d41d0f392e8608f85e91dc22e844b34ee18f763a7c4b045e9920e17a44a14edf850e2fb2409c81312cd17a646e811f0bd2224444189291ac21eec95b8bdd12bd358691889609673496c7d78a6e96231a540e3820a923f1444859484b92ce47248594813851613245eb45e98bd2241a402c91f205623e23fbd195015917a646e884b100a1fdc08f89290bd22e9458889611026503a588c22b0f92214e59c88ac8fef212c4028929023e05942f4c943156e2e942148b11156e2034214857f0d3e22b48fa91c516661ff426385e9067e1fdc429484b9252047c3dd884a962325848e287fd1232204e815881311e52c3e1458b10941f14c416f87429097257c34584290daa1e423ddc74b0ef7358429ed39513650fc61b1882e823f23744a6811f120d048e091853e823f24a408f8955238a0fc446285d91dbe250c8e28f3712c22554a3a85d9045610a440687bb0f9234240eb803f0ed21dec003919087e3047c4948943238a25544b083f10cca51d42148ba5156e1ff448c853d0bfa22b4409826509064fcc4794813857a085c66d411f929a047c46e48058d16212a08fc3f10e961994775860f0dd2047c48347a79726363a08fc11f128514f63e49432823f24a491288350e9619944aa811f096a1c4414387a70a7a411446247a78e96510448c85051882189461b453d8d223da49fd88f3115a45c404285051de1047e2148b0f0f4e231466c883b1086283c5598773099617642148f270676285c3b4898f100a047c28984130a791e9e9e093e11ed24fec40988f3115a1e9c0348ee0a44b1d2c3e4883f12aa3364462858320ba50cc91253e196664f04912d3fb11593bae374870d244a1c3a1f8c8dd07e23bac4af43f192be24a41f88903235a10a466f8f0b11061b544a5868b0f210fc649483f112a94dc6241916d8bfa4f821f8c943120e47dc8b6828b0d161a4440687c9156e1f3468484cb115a4fdc12881c705b608340328d5507e24dc2775d1b912862584494894d1dd625529fbd01d11e53bae26486d327ee3c345478d6d01fa3bac41a53f788521b4c26493f71ace3c345478b5728e21f8aa3ac891246151ce19c85d70b0d4f9e36993e6a8e314445c784291ace3ccc3c88b190b6220d441d931aa7ef132421486d327ed4ffe21493fea8df24bc4a492a712ce13248578ce520c151b637480c3095a3344141546b924623f449688e9125e40345618e4ca8d311f42fb86cca8cf12047bb54658bf237daa31c47d10c92b562648a2f149e2b5476654618292517e0c7818b033e058aa2ec8492151516e24186cca85f50bc448545985c244daa2bc25b0bfa1b1aa2ac1c900ed514e13085fd0d99514650a930aa89f3dfc362544d8d8a1b3434a8266a897002c7b7544992062c444544b95972a18d27b4c6951ed1511e66c88c4a883253482e9440a88b120c00485fd19f614d40898109191951064a6891906724c2c5c79441102d358e5ba8d631c41510e1328c729ed317f47b4544194fa160425a860f1ff150fe1ee8420a87b1b8442c543b836e051c82144cb8082132c22040cb8856032a90ac6d9242950e62ed8994a40b1c649024c1f8d2a307a9bfd13726fd2abe2eb8aae909b07044264f7b8db63dea6e1c7571b85359e3458d66a5ef19bc97b52bf8b1a4afa8b3c11522cd440e36c91028dfb1bf464c50d98ce24362a1bc5d71329469e37491a6a86b1ba43e14a418d022902706c6651c193db61508f6c90b319b43ad8858a7f717f424193faa86708b459c543184362ce2a17c68f0f21320e32f8c829da71b4c769520195da4802560c68b1581111e3738446a42b46a490a4dd58d023752556c68b15594dd62179374a85b1c6498b51db98d2476a902d1b924092cee3478b3a9e571a64795508f8d0a423a60fcc21183d476638c91d8955f1a2c557484d8ce221327f3c66b1fcd46c637191b0a20f191488350d38d32434a61dc6e718753dee3438f7a9d0b199c742542b8d022b4a6fac6491be9370e2398dc29acf0d946b351018aae440297bc4e525ed4afe2bb92be8d4f1a04353541b8d1616d24d8c6e31361277e11589dea56b0b1c13e41758cd605d2905c6812415382600f8e08a4c31a0493051338cd64ad253dc5e714f53bfe3408efea1f71b9c87d470b81da44ca37ec70b0df9436600c90d8a1d71a048754f3789963cda5b2c68116c93ec63478fb090ff1a0443f4b818d022e02918c6872835126e24d9230a8530b1c64849939372264a1b9c6e906e5509e00c92d4a35f1b948d742ef8d020bba520c6db148142a634690a896ef12dc5bb50b58cd642d276ec6811db938363708e0c9bcf19cc6f34b898d022e229eac67127a94d06340934098271a146094f478a5a3d1a995c1b7265550963238f3492f719dc4bd52c38d364b0a8ccc6e92331268637289a09f8f1b8c7e352398dca48e2200c4011f5d46de08a91b6a8471a0477a4ff588663fd2892c699224926062ea8980a39b19ac8e6510b8ce2442a7f1c6991fc543461f190d0a0931b8482450a18d2e4282863c645218d3db60e08f6c9bc71a046f14e518d02394278cc3071e312bee36f8afa9c1f1b8c7074d418d023502596c68116591a8e34086a2a7f30b9c9fc53d38cea) (ReplayFast.packedGroup 6 0x157e06186e9286a01e408b855f291f4b3c4fc92cc82d7256448e88b1119205ac47b4e85823e3baca44870b0186008437491b9215e524c2ad8e9f1d0a0ae40838b430e3e223c527895f292a523c2575495896a13742708dff16261bcc41c805d11ba0a1c0e1814b03e53a16a4480c30dd250d45378079022e381c37484ad0cc615940e18e84a927030c01086e90bf21b14a46856509ba37fc41c814700f2506408b949189663ca41dc85790b51523606186e9259e12b4966924b0cba502a385c021023e1204097948b001e52349be811104ba02a438580611f5e137441c548d823e1204010812f218a030c374943514de381ca46548f8ada0f44966548d8902522c00786e9095a12cc33184e12496070c0308d3f0d7e02c2a45c26518f9522606186e9290f0b645e94eeb8dd21d5c26f8b611dd640a415389b307ba27bc2b8856b259e120409d548585961d0aa41ccd11f354bb69768c349f331ba40e580c5006e0a0c0758f98a9030f8c311547fa08651f686d827ca8f702f414051fd8dd2008400f80c300060dcc1ea8496a3f747f48fd4d6b8cca1d646b5547982aa0632a3bc891173a20baa39c95928e625429ffc9591216232448e85df27fd472e4968951123a0ce48e554758de6328430891aca8e3054ca2f545b91062c4aa2bcc1325ca1c82a04d3f9281151161d383a507b21082a20c5f904b65182a19c24f1c495076a078954a8130af452e53ff91c2256446489df11ed4fce1278c72a0b712cc82d84aca7c312a420584e9084941361d2832720994f56881894aa0a3071c16b9050a7a7085c10f88b4a7831c541f289b2a743085c0fe539b89d24e564d98f9aa6b703ac031530f9f0a304c97251bf876a26ca8c4c5a30e2a0d244d9506789d626d452b9063828e1692577c19b056d2a661f0835c94bb2ea438f44a18bae2a6208fca5d023e1ba457786910ea60b2c3a1935b16aa14bc82091bf1e1a12844944f0d85961d4c3328d6b8dfa40a2577ca5d23722bbc90689431252257c857906695df250c08f86650eb240a457789b5032a46244b086650eb240a46b586fd0572098c8dc8f27272935ae3328759205212d414e91b9062e0c7c15c81190a222a249ca4af38da61324479894d1e1a51c45ab4a5d8cce047c579825703860a5c0f78c8f029631ec37490630d221d4c9db82cb14ba02746b5524f8da613242888721137a2d9a579c929023e2bcc83186910ea60b2c37487430a0a2d544af842926b614bc82091bf23521b549808da3237a2e428dfc24b2029418e4aa892920c6250a7eccfd91825418e9ff89609b47098c6d14be982924732507c6e9141d1f362ec930e894346a49068be91285047e494903b023d0e2677c8284823f250c08f838909421f349068be9a0c6257a4e3ce230de11f360e1866b0dd20a8c3a58cbb0e22319c9ea87cc894346e41c4811f0dd2128490689430ec624a485789c717d2257c26486ef10fa289c8df4be9838619ac12286951ece21e48898fa51df2079c14149c79252250c3b191b917d21a544e391bf92c2144494a49c7885242bc8dc8d0e894346e41c4811f038619ac37482a309422e4c2be832d237e49dc06180bd2266053c6ae801903320ae47fb8cbb096a24a44e382e51286008c210924f10f200e45b38809144e25849cac5111f09493e4a1894d237224a4214825d1eb61b0435f8955074e4e6c4b08b431d3e214436c8abb1175271e1c491bf023e070c2508b9305461ba493b80bd226624a40a781991fee12d432882451ece3f9c0328039237247144e34c239d3e308a4e3c429138d46fe1c484a10afa047c15191b9038619ac374825b239a07bc0a289b524ee469c9f18505288a25846ae8e9f05721c944488ab70bd324a421491be8943047c1518f9b023e0a8c1c481c30dd217a44949277017a44cc0a78d5d03320ae47fb8cbb000612d425184a12372070c33591090d5e21e401c91c516ce2ad4404880f06be289c4e68333066a3e144ad89531856232a7c2ce9f0e4917a615181c30dd247340a289b5233249dc7fb83e107ae030c4dc84a90bd2000a425c71d0da6212a55ac4291569212e485884b11ed31760a781971f352fa6335945712c24e844aa45e999da14d21c4c11f0bd23e145f4865d18ba24a4537924f14de1974374917b007201241c4850512be23cc4a1842909922d9c4048ab316fe22b262ecc5d1251493e12e81e298bb2fa432e8f85023e17a453791a903861ba4062838924ee141414381e7006e01946aa924f102d2fa608f8be90d22070c3358c5ca4b7005c00a86229f0b047c5f481c30dd20b6c7c29045023d078e0e186e907120314675927703c600da912c1c31ec247d60f791dda7c649da859c3d306920f7c92050458d2a19ac37487391b1e26da5f4c11f0bd22fa2793c8911dc32adc6994d6b9ad61b1a5f4d0af2372257c4b08929128610a474f9408974319ac12e8812903317e412d90ce9027070c7b08f6303de052c029801a900b17dca2d45e983861ba49e982a30bd21c0c27591dd0f9b3e6c89945e99fee186430d919887eb16ac04d85a4823f25544a18907023e17a477086250d1624a41fa895f11ba1f341458be88f9b0a2c26484290f9a141471688ad11e640ac5eb91bd10311f3688f88f287eb24a408f85e91dc22e8479388e305162fa4264868b0852204c4418887156e))))) (q (q (q (ReplayFast.packedGroup 6 0x292649688e1149222c24ddc92f11f2238c5ba88b28ab7242c47b82bd2429156637494351375153608f855b0a4a14a42ac875d1d02153426e8dff004a42ce0d9932c9d03047c2ad85250a5215642c7875d0a0a46e481490b3004a24a447982c712be25843698429226e3a0445651378eba4fc4131813909023ddc0c1c60303060c72859c11f0ab2156c29285290b1e14143748713285242cc7154ffb84c23fea859d3f104c604e42408f770bf2003a376c2630272519a2c7c75d1b920b141258553063a2c440cf80248ab3047c2ad85250a0a1ba42ac849d09be257c4b086ed038e477c14245598ab614148dc858f12c2156449490af1a7a4c3a2acc55b0a0a163c2ac811f0a4a0dd437487570e221c3414382a313660f5c7c190b3208a19443298d0d000542ce8b888dca08b120472090258c061b12376c9292372409494a458f8ab2047c2ad85290a4a14148dc869512c2163c01291df215e48344af92f32026224489b883f173a507458f91e88b1f156c2ac811f0dd21d5c388870d273a26cc1eb82a30a0a25840e38695023e14a429286e9137212c41399221283a24a49ea910327d915662ad8505023e494c2ac86510caa1a5485789610b1e2064822458fa3724a5444888f311ba2e9480189068ab3047c929855b0a0a1564006858f215e1bb4a209045a83a1cb2376d0af237225844af9417202623743769170a0274bcc60fc88f149e50622c7c6e90b1e26e474290131f064fbc9258c1ea027047c2ad85250a52494c2ac93ab0b1e42bc28291b912c24bcc4af8907111e293c46e8cd70c1e488c0e386e90cc64f0c2bc86c31d0a3e0c1dc83d1002e37ca2c7c11f0ab64eac2ac85512166091480986cb0b1e4112859c11f0ab6494c857850523724eac4b092f312be241c4478a4f0ab214a429288dd19ae183c91186bf2786197421a85a321660d529e1c11f0ab64eac0e385250dd2198c2bc90b307723e0c74250b38032053485985a6a447071c3748f671df2488a9d5c24f27e6154463e4559823e494c2ad85050902522c857800f283a156439652538dd21d5c8d5c53d0e21156624086e91a4a09442ac80af00e226ee53792528ab746e408f8eeb215e26ec494920d12be10a42ad8e7f896a41822adc11f1dd626ec4948961215e156c37491b91f5e39fc32984ad0952030c9d593e323561a5432a8261275a4ee614b935ea75b00344b08929215e1ba48dc8acb0ba64eb487c92b516714eb600c9470a7571d7409c84810add39fe08f8eeb137624a44b090af237239fc8d5d41d159539fe08f855b13763bac4948961215e1d748dc82610d8e174c565c429241a2b2c4a593c3122d2b2e74f920d187e25324ddc11f0ab61d7477586e913761a548d584dd1bfe489400793c91cfe489434a8acaa44b09842fc81b7028e4fc4006818ea357194c32886e9095a12a405e924b1c761ac49d54e3b9686168c1eb801a9377047c2ad875d1dd61ba45f1800f1376137471d82c527922b2c73fc257244938ee08f89bb1bfe138426e855b0eba2f8c0078eeb0dd250d42b1849f1d0a4f24565d1f7159526ee2ad89bb05920b1c4dc8faf0dd212a459cc9ad000526ee7d7811f0ab61d745f184ff167226e453789ba959742bc4b091b911e62b2c49388c311b6245c45593cb007e01a40028e7e95973a7ca0e8aad123126ee7d786e90cc612b4254925902c2070c06180bd1376006c00193b9135926ee00c83d71375215e3698ac48ab7047c77586e9237238ec32986950ab623cc4af90af241a258474f92e729322b2c44786ef10ae46aa2adce3b0d2a194c2ad811f0dd24eb400080c50f863ebc25982e509ba008c1dc5419a832241a9d6c11f1dd638ec34a855b292601f49d68002a927047c25a84dd09c237fc24f941712c1127e0a5849ea82f42bc8dc949725ce52629d6c6530ca21ba425684a924b2469c05e83b7168617e44b593ad0d661ac4007813b192e02b271dc11f1dd646e471d895f292623cc857920d12c22b2c37784b525ce523c4dc81c30dd2505aa49c9b90dd21ce471d9329023e3bac001920d066212a49ffc4b527b138ee4dc811f1c7613742ad9493292a0b9401188391bfe3bac37480030af2198c0e1827927fe12cc2fc924b16855256a4982b9023e38ec26e84b51dd642bc37491b9292a525c4b094999d3e1c7aa4bc88f149e241c4af8b1311b952561228ba12449524e08f8e3b1bfe3bac37494350ac63a1400185790cc6070c9ff85f9028e16943078961215e46e4973948ea7ff258497393ff1d3e42bc8dc94919d3a1c7aa47ce9f0e3e223c527890712be506666b88dc9c77506471d548d9f5e000aa0ccfaf136d38ee7d786e91d0a1ba492c84ad017a12a47d7855b023e01f40018579076e0ed48d38663083e2d0c0e185f91c76325c007813b090202b435f856a9d0b29bc39c455b823e3bac37491b90042030ca44855b0ca2194c25684b3096a37fc6fe924b020e25ac5a188f312be42bc906896115961bba5a1c5a90332168a2adc11f1dd6522406186e92372156c479895f19be42bc4b08acb186a12d47d7948e959721f4513870b920e3a7c565455f842e07622adc11f1dd6522406180210dd246e43858e85215e157c15c81072832156c5a18e9f0e3e223c527895f292a12bc966948d07a238eaa0cc0c300421ba42fc948d09ba37fc0a394192921) (q (ReplayFast.packedGroup 6 0x1914a12854d9df208320b0d1b900be199c837866502c2141490690af12be2584979888f149e49fa27fc24f20a1058602f8665125205844b090af237210a4a4a416180be19948dc86670cd6058415c8c1e85ff0ffc1cf4161823e017ca4484ff02c219343229425286a0bfc332896112be42bc3328667241a41bc32586470a9a12d43778883107e2534a2389548a9b3a7c25483ab129a215448342ffa44238249f641e3801209948fc416180be199433391b90cd6257c0b0850512c21b4c906901282c3017c33286671252257c8dc866b20de193432284ff12c242bc9068e9f291e10a462082b9057a265ca12943511e6220c0618ab703c6093c0b08c390419078e74f920d283a25348f48c3f122d058602f86670c9a192c32286492442000c1db913b06ba0cca02fc11f02c21d742a6847d28a61ba402f81c3191e0a5c12b942922520c7c0f781392785017e08f81610eba0bfc2a6847d00be0b2416381e3004a14941cec41b0ad615cc25a8139241a156c46e42ff8dd22d7a0f1c2c705921d7423e946924120b1c16482ff0836009202fc11f02c21d742a6847d28a61ba46b581e30c3a0e742928529004a017c32a849f0aae026c95a90f909ba0f942ba93452201155e3ae847d28a64fc4a25449f8dd210742ab90f92166424c00d405f83c6047c1ce852902c21d742a6847d28a635ac29280250c3a483446e86c50d92026c131855b001612d424f81cb05fa017c00193790e8e04dc7ac449f8a4a1ba424f8ce71f463eca24fc49f07410e760b0811f0eba153423e86e9267643e45f78161023e153423e875d267643e4a298d6b286a078c30e920d1b92237437486c50d920e74131855b00f212d463b856b08364594012455b9252257c4b088ad280230d20f1c11f02c21d742a6847d28a61ba42fb93f10d8a002c32a81e30a4a3dbc24fc41d2435078e23e875d0bee1b1432a86e92676486a0b0c56921ce05844b088f3129a3a7c4838955037f214446241618ab6439c2a6811f24a606fc92d81611ec2188c7cd849e82c3047c2a6856921ce05849298961237242bc2fb82b908fa10741a7839f06be1c2a0dfc5f7037e194432e8a6f27ea078ca31482f853e0a0a385d49911222e945ce88f3105e46ca0b0d0e70ab646e40b08bb3050e0a8c479895f215e48a443e8a270e1625820b0d0e70ad2156c374811f0a9a11f42fb84ff25aa10741a783a902c2002a0dfc5a50b46052c1a7919882c330c432986510bee1ba408f8ba1002e006426e834f037e38ec0b084a903561c4a8d9c90521de230a618c11f27ea518c618843703c530c60e186e914de30c2873c5690ab6047c2a6847d23724e9434a82452912219487382b905ae477c27f920d215e46cc4af89612932223c5278c35096a100400150e78d2a047c2a6847d048a21949d281c3041a2ecc7b0829f083a053c7d2807100060d041da861d21cd15a62ad811f0a9a11f48dc85fd04b61b343ab89290ad23ae615c90af1d7225822b4c55b023e153423e8929282e46e42b489610bfa11f412d86cd0eae42bc0e18a730ca2206430e920d0dd24b9ca4c888f149e48a461a8287096a47345e18145018a000c8cc834126f310748f9c3b507c915a623e85fd04b61b343ab88f32372259c4858429057a42bc2b4455ba372047c2ad82b923e6307c374875709be1c4438689b304e60f5c4dc84b0a45b4f9c46e51f3a3e6156c15c811f2372494c4af949312c1004e4b3890b11ee23844588a490c6a0a243e98a2f26f2004c91651f38ab60ae408f854d2372526ca388c1f023e1534a4d947108fa505c2ad82d705b20ae48dc85f7215e258400594991122203446e802508360ea419a91f31251526e2a6811f0ab60ae48dc902b273a1d5c60fc961241a3a7c4af86d3183e1c7aa4bc28b11b9156e2ad89292372258421486d9292b4b9c2b454938da63a74a4c53eda366000a524c90b057a29228d9c41b06d226b48d94eb9885215a668794988ab7156c08f854d08fa46e4a0b856927da002ca3890af12c23a7c9068023023e11f437489b90e723e8c82685d31d7151c6374847d0eae137c38882a7136610746f953ed8dd24e747df87570ba626e439c920d215e258474f8eb992be320c4aa456988fa505c0e386950ad2522475c53d58afa1ce22b4c47d282e071c34a825102be082a2adc55b27da15322add3d5023e494c2a685f70dd211f4a0b8569003e01ec2ad84370396031401b935ba6b60a0a2adca6f000614e424783450b462d0c3078dff234e188c28283bf0ab624344b389bb91c60a2c4dd455ba15e46e494a855b1122223c55b8a4f19421bbc06d84d528cf4c3466b88cd24ba226a986d30d11c915a62a6811f08fa505c9ea8569004a50d4a0cca6f259d2bbe92d8aeea59f4f744c945698bee1ba423e8529018650d403c81171bfa1b142b28569259a4b3c1a79345073d505e34a9432a7ab15349ea93ed8bee4fb2929c4df24a54fb6a1a8a6f1a7e4f761a28002a7ab40ac2fb811f08fa002413293d5003e50d403e91f8a7ab058c89c53c3a7c60a0a575caeb122a4f744a54ac38da61c845618ca0a3d320fc5ce8a0b23d1310647e890511f631044814eb9a86a01dc75c4fdd8da63f729d5c003249737fc8d3522388522f2c3e992159faa07fc034889e9c0f381c2564e81803e008c3749041050a09f40c480bd0645) (ReplayFast.packedGroup 6 0x47f421a80251f823dac2f985f112c2257c4a68c1f18693dae3498f5906d6257c4a68f6b18153f060e18a009ed7220c41f81531ed63ece5768b1e9ed709840ab81b5030d3bf634986670bd6168c7ac83210005387e3ac8a548b3b1ba47d78aeb0b3a387c0014c7792be2534906828728ea307e900877792320ce4494459d9f5e26dc24f8faf0dd2017c25484ad0186009400184a30dd21a4c8d3832905323d6477e827d0bd60bf430e9318894719943ac9028893f1ba402f849f0af6487a24fc4a3093e1ba42ce8777286a26e482a89928eef3dac25a805f09461a4c01180210b3a17c4571862517de30c4374866509d6307c09f856318ee198c2598c6b232a072c0e18c8d13260cd47d9892f121a23e44598b7927f201a43bb4fb398d61b644799409282223f22cec6e91f661934332866b0b3a3daa7d9c4a300be3daca1a8fb306de000a7d9c49f1f6650d401180210dd2000c21a89ad20aa0cca7d9c05f00460084374869309d20d742b18663039626bc9c3836f135a4f827b5c4a30dd2523470fc023004210d44d684a88947017c70f85f1094650d432486931ed5387e251864d0cca19ac374859d09461934332864b0cd651b4a1280bd027e50d4324849f0dd2017c34984a9004a000c1948f591dfa1ae435d800f25863ddc48f44a380be50d485f943500be1a4c7d9849f0946387c25a94350dd2017c857920d12c2257c61a887d144e3f041b884351eea31ac8e2942c9f8325844af920d096a30d443e8a27129a42bc374805f0d263d642f98003086a3dd43318c6b285a070c9939201067251ac4694e1fa86a017c3498e1f1f6717c47b5cf3d1eb317342e381a70c71387e3748e1f06e20ca421a84a89c3f128c24f94350ec61ba402f8693000610d48d38f750cc612b400a81c31c3e030c8ca8c97004a3bf400790bb123e405c9eb4efd8d2617cc0ab85cc8947017c2518ce795d613a441c90be95d7017c7d790be8947128c374805f0d262bac2b18f750cc626bc67385f11d730dac85d4e098c7239ea673caeb093e128c61cc4b512522bb44a6855b12312bae02f86931f5e2bac2f88ce695d73ebc251849f136e003c7d786e900be1a4c7ba866318ca291457581c30d7a02f48ca86bf00c202b448fcefd1251128e02f8c39123e017c2f986e90d2638242b18663135e0dac25185cd02ae0dca704c05f0be61a4c7d78ce7936e2bae37486630952291457589ae98ef093c66a491f80be247c61cd0bf107213a47d7491f80be127c3748693187213a41ae85631eea198c0e58003123e128e4da84a31f8d247e02f85f30d260dcc199815706be1724312891f120d310636c9118923f31ac47991f7128647144b08ab9123d30e62f986e90d263ebc001843509522914575c329018615662e690410b8d127e02f85eb0aee1a4c24f8763286a15640118bef259e199c02f85eb0d26286c24394431a2205722acc66700be17ac349849f0ec61b1ca1a85770dd22d7c6ac8aeb0ab2099c0e189b714011566333855895d7127c3b1805f0dd250d45af85eb0aee199c575863b29024f742d14aeba86a017c2f585770cce1ba43498aeb018600944dc815709524f442e64b5f8cce017c2f586930d8e286c2bb848704ba510c6888003086a34fc331834916bd127e02f85eb0aee199c349849f17de30c461c4c3f9f5e4b3a61cc0230aee215460f923e9863100c1ff85c6983f1ba42b18f7502b92fbe2e484070b9921562bb8854893f017c24f85eb0aee199c3498acb136a2d0c2b18345135e4422565c6e915d602f452b85a30e2a0d3c4d9449f80be17ac3338acb093e017c2f585770cce1ba434984e9136a158c7ba910916862d7e1aa91a32175127e2bb86e9093d2bae2558c4507a6502a565c05f0bd615dc33388558dd2419c24fcfaf0006469c30d918880bf017c05286670cd61994325811f0a4e395437286910ea21cfc16d82dd1c4e127c23e89eb0836100c2b585730c3a12cc6ff80c5232a09cc97f81e3037a47aa24fc05f014a199c32586490dca047c29386910ea21cfc72a89eb080612a425984dd018a0d749c340a580be047c2938e5505be1b9434887510e7e27ec7138eeb093e11f436286c90bee27ac20d856b0ae61874270809b027602941d0449f823e017c2938eeb093e1b9434887510e7e395416f8e27208a27ac20183fd241a4ffc97e455784ba282224fc11f00be149c72a86910dca1d4439f89eb080626e41cec4b3018a09e453786628307100c25980c514de4e1a0b0c0c30222509202fc05f20de1934323811f02c21d740c1839d0a0a1494294855708fa24a44798025093e4ad414390f909ba15d409c8fc08aaf4794333906f0c9a191c49488f3226e22b46498b74873b017c0b0811f0eba199c33586650aae11f499d885505920b1c1ce802490ab43e43268f6a8aaf017c3338161030619ac332855723962bac8dc892912c21b4c565455780be46e433289291d72047c0b0805f0cca199c3358261030619343258647284a50d406180bd226e155c87c801b036e4eea2abc4dd275a12a20c1c11f0eba1914162824b14c22c4442a871304960b1408f875d0aae060c09c847f267643e418c48558c9a191c0cf8285063a04e477c418384960b1408f875d0cce19aca128557192e4fc409c8481030602c2385cb23102d15a61458ce08ab70ce48eb45578c9a))) (q (q (ReplayFast.packedGroup 6 0x42bc85985590a721ba47e08505091e055c853943500060dac0c3864d0b7e1b1c9fe82150a8d16fe63590af0a72141402f8693091e1544365821504ca151e009849f893e26ec486449fa85a224444787c9156e293c9c6946719ae234a0f1c5470a961b120c3c6e928fa061a0e8c1ad0dd2017c349802325de101420485c70be626e40e886651249074602f86e91f8206b420284091a621a4c2e385250046008430e809b1322000ca418400835b127c02f81ad0aee15ec32f865d0c9207443ae8a550b7e1ba402f8021000603143e18faf18ba0b142708af7191e078c00793c900c64ea20e8c05f035a15ec32e81d10b7f20e400141d1893e334402f81ad0aee15ec32e86490dd200840118003018a1f0c7d784b305ca100c1ff8b170ba617cc2df90b503a12c5e34985cb04061b1c2ae86ca94cf236447786351151292647188f90c6a22ca0e8c95f11ba4834857890703a2265a4f6d20d111e420c527833919ae23ea2e0c92923ee253445688c51df624620f1c41b212506b602f849f035a008c66886e91372078c2e085eb0c3a026c4c88003018a1f0c25982c508063daa2e0c9b900461ba402f869317de30c425484b309ba37fc062800306de0ccc2e383fd0b820d743339225124b1ce40ae45c1a7e21d7423e83a728a6002a0f1c05f035a26e424f8cd103c617ac30e809b1322170400147f7935e198a2e0c05f0bd6174c24f8cd11f5e12d490690af12be1bbc0e8c883107e07420f1c49f19a2017c37481ad13723f0401180210d26123c5f78c31095212cc25a84dd1bfe031464b800306de0ccc2e383fd124a078c0de815d0e72199c30e91ea83c71a4c19a84b5215e14e40ac807d18d6078c85280130fee00341ae81470b4a183c0ca86ef031e220c10a880d174a2de42e047f788fa0e9c0b986ca83c705646358335215e14e4837866706ba11f41d381e30fee004c14588fd121a23949f59222924b42bc143895f0de6220c4b091f70d0e1e423fbd20d215e056400480130de6220c41f87c90b12512449246b98c9a1b120e8cb1f129906b64dc849f19a2017c0e885eb0c3a17cc3748fc11072054400181ad2496006498c8299004a030c95087f6835b127c668805f1072000c0e885f30bd61ba47e081510c3a483485789ed0d72071c4af87f70186009452484b51bfe1bbc0ce8889035a1dd497388dd120e2314479821f1d31292637491a7095206741948c7e8fef20e400185f30bd61ba47e0815119a2187425984ad065237fc7048a6705011ae64f6805f0dd23f042f885f3001e127c349866324761ae435d90c514922c5c64b87f725fd2c5e37482829493292458b942493db127c668805f0bd648342f885d3215e0a1c7ee8eeb13d93f7602f85f1093e33443748fc1199e107c14385eb241a174c85786930cc641fc775c4b522752c5e96192c894930b5c083802483a3127c66886e900be1a4c4dc8f591f8220e40018c1f06420ca41b584b509ba13846ff83730966018400f90b322ca462430e81d10eba4c6487c8d8502a1074624f8cd10c3a483402f86930b92068c3128dff096a1ba44dc8fc1215e14e42478eeb04fa067432681c702a24654852800d031a08540e880130dde220c3e494972719004e4b388f712160af400941d198d6074452486f31fba220c3e481d3162e4e32524ca4911ed429613293bc9dd7017c34985c90c4a1ba47e082771dd6084c10582512149061e0d18e81030e099400651898cce2d0a8b2cfc1215e067c0ab9137241a18740a88aed033a0a1c89dc95f0de6220c41f8777929a1ddc2c04eeb98d6257c9738eeaa26f199c69f4eeb92c21b4ca484cd18cca3baa41cc6e9018a20e47d74c4599a23114667c017199d446648088ed1e62235a880cc6b28dd127e374805f093e19742bd8003018a3ebc25983d52202140e28180ef1f354406374849f0cba017c2bd8003018a12cc7d783d52729282e2e5820702b200dc85e803923ee2bb44948441101e273448c8a0b1299404e131886899cf31ac61cd20d215e25844af86ef10fa289c8e1872095d71bbc441880d278a10fa24fcaeb0046127c02f869319ce0b1461c840318623dae1ff8e7a9873127c57589b900be1a4c61c86e9095212cc31d80bd018a006c001901306920dbc1994ce780be1a4c24f8aeb18721ba44dc8fc10046008417287390cce404c0628faf19a24a2a61cc9b90dd242ec884922f00052bae3748c390cba3dac57580c510734dcc41c4c39893e480c4dc8ce700be44042f885eb0c3a127c2f986e91f82054488c80c3018a09cc012800314ce30e48d3511980be1ba47e0849f2202439c67384b3095a0f5466883b925160ca46b28e08a203339c24f805f0d2642cc7ac89b901861ba402f8fc128da12cc19489aea167156454389fb0b91339e02f8ce7093e42cc02f50e7835218e2859c693217626dc34990bb2166199437491090e7209e42598003065238240d48d65834a359285dc43703964422859c6e90d26000c21a910904f212cc1948f589fc301e40a18116983f1ba425484ad01864f442ac459d99a20a0224fc6e900be127c6b594351ed6167460f8fe12025424e1b690bca02f42bc63b8960a0273dac02f89b9000641544c8c36f13213f8631d86670bd652042d183df1fc13dae85f805e983f017c24f8d6b0dd250d42ce863b29023bf490684b50006) (ReplayFast.packedGroup 6 0x1d5c36249bf98620ca42ac49bb98a221e22ced30d11f9140e30785a3241906b602f86930dd2004c0d6853105be283c7138e550e96030c16f853100421ba414281c3188a0a020d6c0130a0606b416d94350026140c0d682db038e1ba402f859d15ba14bc01291250d7e19e22cec503035a004c02f8693137614bc01286310006056c2bd85c88a07004c374805f0d261d4c1658e270cf226fa0d6c0130a0614bc5af80130a0601f402f859d0be217cc007852f0a0a06b4374802505ba26e400186790af61d2c35e86bf1f8247e4980459d8026140c297859d16bf009416e9434962f0974434459d8026140c29786e900be16743a5802514170b7433c459d835a004c2818b1700fa14bc28286e900be1a4c012863105ba26e40018a7916aa15ec19485c91f82055c007859d14164c022cec6e90b3a12c2505c0bd192e27b470b8a0a962f004c281852f00be1a4c0128b118c62000c1b58a788a0706b42818add13752bae99e813e95bb017c2f581ad0a0642fc0d6850300be1ba40098aa1004a004c374805f0c5e26e40018991186e4152281c05f0dd2004c5508437018a3ebc01284b30c5e0ecc61b850295430b748504a0b8d82029a4f6c0bd192e04fc05449bb80261ba402f8693217e24924dbc3db0841249600181e32166428401241e38c5e0dbc2e341ad80261ba402f87510a4e39540c3ca8b13d5004e374805f035a004c2bd8187018604544fb418780be004c2bd865f0dd2061c0f182c50b1f2a8400141e380be078c0c380130aee15ec32f81ad0dd2489c00180c508020a1425a82b919ce0a747cd41e3830e017c00985770cbe197432481ad0dd214943ae858f14aa078c2f8800f0dda01ec85f80c518ba00dc647935a83c7004c32481ad0a4a061c2c7875d00be15ec32e869327e21b1c3628a4b00f63e64001418780be004c2bb81e30be2061c85f85d3035a489c20084b5125224946898687188d249637480130cbe017c2bb90bf018a0a1415c84b5273630e235ccba52741061e02f8013035a14940c390bf004a0b5ca1a418780be004c32f86e9217e031414181ad18d6017c00985770c92141414386b9215e48340c346b98dd21d5c26f89b30a9f27bc7c141e3835a078c839805f002615dc2bd865f0cba06b4374854f00460fec2048003018a100414284b515ee282c17241e380be004c2bd81ad0a4a078c1b8854f8d762a1c87385ca83c7017c34981ad002619242a781e30a4a15ec32f86e908fa1b143658757000603147c182831a9e0ee41d48f5b199d18ee5ba88a686371b4c5df871c802706b418d811501861ba4142866100be004c0d6831b022a35ac29486e90c7617cc2f585f1202e392231dc1ad06361ba402f811501860a144d781cb002635ac85780210a521a4c7ac836b06521ecc49484b50c76520477e920d12be25348fb8aea8637004c0d6805f0d260c6c6b582c5058e009442284051cf6074218dc9b900be1ba418d85eb0c3a026c2f885f3002606b434986b9124a000c0628961215e14d49138c7725de45240ae4925932214d235cc05f063617cc2f586e91f82054430e8013035a149401282c726321ae435dd43500051ae66ff801300be06b429280250dd23f0418d85eb0c3a026c2f885f3001e000435c85c506521aec0e386ed123d1aee009805f0d2606b42928025058e1ba418d85eb0be217cc0078663252641bc37685c08d730b1c37485538666129c252c3b5092d0c6e0d686e900be1a4c0e890b306361984252431b80be1a4c0d681d121660094a1a85550ab2004c37480030a6a0ca43ae86bb063609f42a986b88d77017c3499435035a004c9f88c430dd2141414390f909ba12c413b866320de2b748b8449f92160af447b41d1880a10242e3401380be1a4c00990bb136e017c3498013217619940e881ad0dd21ce424f801f000618e449286bb1cf524963748013035a074424f805f0d2642ec0018f590d770ca43d984e9136639222a3d1f708d1127e02f81ad0d2642ec88480030a6a1994374875709be2d844d98277076a12c2009c9b9093e017c00985f10bd6174c3748fc1035a141435d91670a8d1aee0e885350359127e0d6852900be004c2f885eb0ba61ba47e081d10a0a009424f85c50a8e1ce435d82d71621151e63588dd12be42bc2a39229243248344cb88fd121a27b4a16449f8026017c2f5861d01361ba40e881ad0a0a2494a1a9265093d24968738d64893f48348578281050a0a1c0e38c6b030f257c2a386f080270744374805f0d26004c3b181870cce198c0e5800316be0dac7ac4187802607440d6805f0d263d6491390af0dd207440d68505004a030c8b38115220231aca16888f149e27dc906832912be1ecc25a8c348027017c3748fc103a206b4349848f0a7214a42ac90b3215e061ca1a86671d0a000c1908d3f0b46183c24f80130b7f1204a45449f98d6199c28285bf0902154424f86c68b7f31ac63e948b093f085424f418780be1a4c0e881ad0a5242cc2ac86e91f820094a1a800306420ca42aa818702a216fc0e3873925863af456e45bf8c3a483485781ad0a0a1ba402f869318d6151c4af86ef245212d414384b104fa067405e864d0036153c1f2418780be06b4294869303a2009427f81868aab068c0cf85c88a9f153c2aa86c48a8f21f451390fe830f06b4635920d00be14a434981d1004a)) (q (ReplayFast.packedGroup 6 0xda492c6e5000615ec49282df134f030c7f046c3807619a421786e51d1a1b0c43dcfc110cb21ec85f46c38cd210bc22f803908b212d499280e700ee157a2dec07701ce1a44334842f08f625ec992845908be12d401c855f92be135e2af8906813f329c7bb40778dca10bc334803b0d2201dc128824f048a027c2bb8d8f0d86000a04fc077013e36b4372842f0cd200ec39c857b1f02138c920409f848a094401d86910cd21b9416d809f0d82314450784d70049027e217943522b101de3728077013d135e170867880ef00ec23d900100ed09e60ac9138813f1a4416d81c70712083203bc6910cd210bc23d8d270d961d2c30e809b08b200ec3488669085e1b9416d8739038e126c2de8748807700ec04f87510d2201dc13c84d68f4f3814a22427988ee21942fb8351222240e413c44d7807601dc334842f0dca1e9c12884d706864f523d3c09f0e96187401d8077221e11dc3488669085e1b2c04d8459134e1ccc4fd44d78dca19a4348803b0f4e01dc23b842f09ae45624fdc1c70935269e88f8ebb202901de04f874b00ee257a3ecc2e10e9101de3ec8076913308ac44c4863885e4ae23ecc03b0cd210bc37282db286a3a1203bc0e7013e241c01d874b0d2219a4217920d0c3a01dc23d897b04a21b2c46e85d30c06026c22c845f096a012c7858883173a1f6488f8625283625523ecc52f0a621ccc24c8375004a0554001820b0cbe0cca03bc0e7013e241c01d874b0d2219a421786e509ae23743ec824f10c6447c16d81c7265238a403b820c90c714bc2988733004a0554104820b0392310a3ecc28b241a25345a6941d181d135e01d86910cd210bc37281c1048a198c5c987d900060cc443181551382135c254486382be069c75f8f6718861d223ecc24503821a445098ded041500ee04f874b0076257a2afc8f311ba1b5417fc28b0abd07f61458f0b042e2cda01dc09f0ea210bc3728863007611dc2fb8351223a09e42978a6f018a12cc82b82fe8077255404f875110c627ec46e80e7120e46a434888f3134e2aac10b8943237a1b54456812700d207f4644861516821f4c3ec87c7103a00ec6bb8cf69913085c9f48996955711eca4549a790c627ec46e88f301ce241c10b828b123246f446290a9134e21224fdc42f0d2219a437281c312f6198c2bc937714de01ec555486381ce241c4fd809f0e961a4437284770cd24834644897b22da255447993d3129a237443188c4991310bc334932908ee32248ac8ce78686000a670c039096a1172644c4770cd210bc0e181bd0cc6298c90691a912aa22b4479894d118a01a42ec8c8919a329f452793391be9329e09f80e501d211725aed39f215127ee4aa91a9237a253482e8b231c2126de025845e92f711ec2178f7100ae09747f5847b0cd209744bd809b0d950e764418a4f156e119467b4279885e11dc6c98351223a138c7d18421073d06f623b8a72813f039c3488669085e1b9404f8021004614bc981873f272e27ec1fe8403095212cc25a90e505b60e7413c8273241a198c0de87e9120e257c46e828b1e16220c3e493f68fd3096c99041bda72e18740de819d02a215f4889800b0fd211dc5ae47e992aa246445688f30ee2231204fc6910dca027c31b90d50e7d07f60fe87e92295027e4db809e98ff164404d49b7885e1b9426d93b30a4e406204fc6910dca312c34886e50c4a06a43a189b708f6027c5bace0d2649027e23d8b75009619a4364809f0072085469391a915921b14720842f18fe3564906861d12be026c22c84b509c6127421083a106be0a04143894d0df2220c3e48b9d03aa329c46d4c7f885e0dd430192a508b21264697800296eb19a4362842f1b4e117c5ba93c6936f06a43488669085e1b94a1a8ccf136e198c63f847714321b14364861d013645640ee845e98ff1b943488669085e26dc33181a9038e31fa361c669069644dc361915898ff1b943488669085e198c3a18505038638aa63bcf2d050126de372801f03524104a1a8ccf0d221d0c334865f1e5626dc63b86e5003e06a48209435199e29bc30e80e70d221d0c32f8f2b136e19a40068423093609f414284a718fe28149998f6098ff068c0d48e811e5a026c73849b79f4619a4217800b14de187463f8477288a026c1d089b708b131fe2118c7e999f19a421784e526aa1c447068f2d08c131fea0e865f0a0a257c537849b04fa0a1430e8e2b129a0a1c7b084a707ca0cd46704c7788ee17f43624c5d885e4a747384b758cd210bc36292a508bd039e3a980e716ea3146372852f15152dd6372875301ce2efc5ba8024988f00e40434bbf85a619e2073c6910dca2efc0738b75004a0b4ca1a4a198cd217dc50c4c459e2a016a61cd2a5278d039e34886e501ce2efe2978e2681cf3ff45df80e6986f474c00d4bbf96ea1d4c34886e527460b44125874118864a7a073cb751ffa1b945df82611daa009413087530d220b4c7fd81b50e860c740738cf0977f1b94348842f16ea3ff43a9802505a6000c72a87430e8214140d18bbf06ea30dc5258e2a986f19a421786031a5e4a9424c846108b23c54361915c977f3ff4334834308ee4edc8ac477186c61a2c85482250ee12dd63a986e50a620b549814a01838a28025b4c3710ab128163358b6886ab199c5029137029a00641aa4aa38cd62a8a5afc159049e32f46364add8cca) (ReplayFast.packedGroup 6 0x1a5c31890a10e7e0b4c3b34b738e9a4e5a5a4c6970c62055c2e48447888e172a350d20d12ba33bc8dd886c8b8b0f5c38a43738af62644012417785ba05da0d5c57b066617140d5403b8d2e00cc37286a1154200ec339857706e6138c27284db187618bc3728033004a09c650782df018609c21b9c6e50d2e10bc33181cb15422d24256403b8d4200ec21786e506e6026c6d68b730c390dce35086e5154210bc1b984db147a2cde2548faf01862ce21b9c03b0066181c37286a115421a5c2178373166e139461d862f2592416a59bc6a129190dce37286a115421a5c019842f000215ec4c88373004a0ed450782df01865094256828524de13940e1876721f206dc59b46a193821b9434b86a10aee10bc3398663039600cc7ba803b0bde149c16e86790006135c1a58e71007231744ae41b3853206cc18a4c5d8386174c9038d0319112e4e52b8715237e4f02350c52f007600cc3038b93241e31fc35089c09727270401d80330c0e1a5c2978527085e1b9431882dd0cf2055c26b8b9306e2000c2e880c50c9231747c98458972700cc293842f0dca0b7433c84d71b4200ec303863119d2174c2bd86a1065212c405e8b930cde3d144178f75007225744b68cef191321b43e381d711b92e4e30e876707ca43e40da92e90035135e27184e5093a09c624b876680771a5c21786e500761fdc26b82708fef19cc2bb834b0fed09c63728aa104e236b44fe837289af00ec34b852f0a62353c8d185590af615dc26b924093fb1a5c2bd81e2807700ec5c989fc98a3447c16d81c70c5e3aac0124b938dca2a8426d8b931479307621786730aee168c5a1866321a2469c4d749fd8dca00ec550842f13fa13945228b939f5e2d2606189a1004927f601d803313fa10bc34b8c3b0c5e1b945508b49259212b25a4c2cb007600cc34b8c3b0c5e1b9455084e3004a030c24b4b37940612348ac4a03825a30724fec0330d2e30ec31786e515421d9c59b47bb93fa21b201dc7bb0075253e4a7861112c524962f085e3117521ee14592608f77149c298852f0d2e00cc3398577168616a42ac9375029a2704501855f82ae45ba01dc03b0f76157c337874f2051157e3dd82cb0a4e33a434b85310dca187443d86490c9a157c4df83e5243521ee0198527085e14c434b86e51ce2116424680a3013a012c4e080030af626fc3318555096209dc18a47bb85961b94271849d092d00ee01d87bb264900ee019803a905f10bc272866f08c11eee0198527091a10bc01d84e51b4219bc27286970a5e14c42938033085e1b94230804b10f633a434b872f004a000c2bd89bf0b924f040ab860f00ef25744a688dd164e231201dc6970a5e14c429386e50ece21ea019c6690d2200cc23b803b0be21b143a88871085e1b9403b8aa10f760084317836d21d22b8c88f8a7902ba197ca46800322da05cc062807b074a115401b47bb885e20e4673842f08b2138c001842106d60e7a03bc6e5085e19a401d8691006611dc2f886c50a5e14c439980251622072c062849b230e1162019c0770065157e297853116d101de37286910cd210bc01d85770cc617ac3dd8fc10396000c1a591890b4644dc8728aab08c2496c02d403380ee36b4019803b0d2210bc372882f0abe2a84138857b03c60dca2afc03300ee20bc01d8dad0d2214bc29891a309ae3e0c2af482f8d7e026c706861c8abf1a4485f855889af138c2728f810c3a026c2ac40e782ae172a03bc42f0cd201dc0738691105e2494992845908be12d401c84d712f6157a26bc42f0cd24ecc417892508b2117c01c84b501ce4c94019821500ee00ec3728b9304b64564a1a82b909ae23dc45888e10c6a2d249b44c4b824a0bda5c9c2671f822bf602890be924b00ec3728aa100661a443608b92905f10bc334803b006601dc3488925264a116422f8039105e25ec57e91b7235d2bf624e84b5241a00cc10a86e50e660a041438afd11061f2460fc1d511b920be217866908b21274872845f0076039c348882f0be6096c36291590e66072c24d482f8dca099c0ee882e924b14c429786e500761a44360887b90f618c44e0487b989600920a8c1c3105d00ce01d86910cd210bc372815110f615dc800834b0cc6112c8c38033000521ee21781511b5a19a4492844b24b248e48d1887a924b1a4436486cb0e964f1a43dc03b1b5a1a442258f83138218c416e8003235e1af453c46c3824e22a22dec32914f1111e2bd837082a300ec3488669085e1b940a885770bd640043318fc123121b1c23d81cb226e4394431872f22de26842988157004905462de8447124a19a401d852f0a621b0c372842f1daa21ec298852f0dca05440e580c51d5200920a8c6e5085e19a401d81510a621414073869113820b7433c80030e961af42bd89bf0aaa307c6c68460983f187490684b521ca0674143895f0df2221c41b89071286269e5c288ac924b1a44334842f0d921164399849b0396070c8ac46c38d2217cc363872f004a055c85385cb0af65082223c0770b7a1b0c49286e5085e00ec76a887b0dca10bc334803b00ee039c4318c1f14261d2c30e80150d2205444d390bf088d269e3728aa10e9218bc4d38024983f00ec3728aa10d222e4e6288b37941e0092492c03b1daa039c348842f0be6284c00189250af6078c2738c1e942710bc00081cb018a4ddc03d8faf089e)))) (q (q (ReplayFast.packedGroup 6 0x381418886450e561a644f990f9071603144e149f38076005c00c834d1ce639c40628ff50072270c677828710da1f1c66188dc862338142a982dd085e1b9418890f913e64ca41c5c03b0dca000c1a182dd0d7602f424b43118dca0b742a9803b06223cd41c54cc3a4a207521c5c34d0032005c21793291ce50c4616e8e05003200ec1a680170dca1d040198553198614c4282842f094e031473986490c9a497c1a683e5002e0d7c1c5838d08b6016c4b4868119de21ac559831105e60194237431184fa0c2c1888f769c0b00cc2a98dc5241a0b7401d86e50ece1d043228dfd12d2031405e86bb066a381235dc42f08b23c8473845539b8a0b7401d80330dca32cc3b386bb085e0d0c1b5857b0aa5371666182dd00761b943378ff70e2a26cc15282a7069a50d47394cc385ba18746338d5d05ba14bc01d86e5198636241dc92409b1310bc1a683d725ee12c2661c66f00020d0c73992f71f8d1f6634c87d8988b10bc2568d871ce118a6a1b893e8757090c106418588ea371201dc3ab030a18a401d8b369727176c48c4b378eaa1b9421784db095228f416580c51cae1d1493187430806191431b845908c2068c23a827d052e3112314c03312ba246401d8185075618a495981c30dca10bc26d84a900662cdc14f8b93223e1f749c44b93a3de33c443989dd1726255259bc18507561b9451e80c5275518a648c842f006606141d584db0dca28f425480c304de18a429c803b0872123c59b426f8d32071c88f82db08063a3c820820b24aa084c137808f08ea116a59bc6d512da25542ed86a310da293c3e3890711ba265c589828b0c2a3f34922496f851621fa314c18507562dcc4af43ab875600cc4ae4453836e330a1d5c3ab21ca1b9422982cb284e00cc01d83ab21ca114c37284e505961f0c14c84b517da18a248ec76d19dd18a64798e270ce6257c46e862914de38245a14629843a25e443589a30d02174c0fd821d12f221cc43a883713ba21b452786d517ae1bbc14789551232250c30a89951ada18a2229c3ab09c6439427380330dca25bc225845508a624740e18f61284e054410281ef05be0b6c8ca8145027e003c6c4491d923a0ae416d8b36923b00ec1d584e500661d9c4b784b5030a1b943e187450e86189434c896d12f22474704c34b0005247643989dd10da293c9b38959123a35dc4ca496f80660eac87284e509c612d40c2803b085e1b943b389071c120ae416d8b370cee070c7b08e2712de38444e986511ca938468908b431f76174c3078e110d5139563318a6f1c4f25a49068cef1c2321b45278bdb12bd2cde483896d166d38260c286e50e86195434c92c5135325b44bc886d149e257c4d488dc814f003c0534df5885e49626bbc5d50bb6245259bc68111e625e443589a310f73cc446e43ab830a0eac21786e5166e12b2306c3b300490eae372842f030a12a40118c3d0066368443d82d3095a20e41d586731be90eae019818510f635dc372842f09520eac01d8969241a33bc4af8e090c8a30ec31286d50c1938260c2887b0dca10bc2548023187a00cc6d084ad10720b4c6face7108b2361c051809d036636de8d380029aef1d3c9cb487b806621ec3b386e5085e06142548023187a00ec6d089071aee19cc16e87430d3236da6bbc969241a33bc4368a4f12be3b0c46e487b8046108c372842f030a12a461e84ad007600cc337882f0072037c01482dd1aba21ec16e868112d233bc43989dd12aa35dc6c6c625237a16ca6bbc749223e19546498df497270d8c2ed85b68d43220c53a8978830b00ec29783750d42061424c8d2f0a6205dc012473b84b2433a0c2c6a1006625746bb8033172600ec293842f1b42061434c873b0d4219cc29783750dca36346dbc96d12be2374483828b0d4906163508b93138210bc33986e51ce200cc2938459091a012c0508055014600ec29783750a620b740018a6f1b1a0ccc1da8e3b0ece006c3028b55028e06c482081849b1b19cc738842f08b21234025800314de36325c9c6a10a4e33a401986e5172635de6a7834b24812e4e339842f1ce211642468055009621ee5c980028d4300cc01d896910f612d427284450d4121ee019803b236e25a429386e51aee191439586991c1225a42178da11ce2116401c848d013a028c708895d11e6257c46e821d10f61a946db89069c2340a438882871beb25a44ae8cef12da21b43e38c1e9aef00ec6bb8df5064e15f26fac03b1aee197c3248033236e25a4293842f1b4239c422c8039091a455c051820d12ba23cc677886d0f8e237410e81d69aef00cc01d91b712d21b946fa872f1aee382619a8e091b1f19bc70787109aef00cc01d91b70a5e25a42938375085e1b946d08d77241a2574677886d149e257c46e86d5132e1bc448382871b1a09f43268d8e9beb00cc01d89690dca1d046fa83351c2238269068e089c231b943a08df5230e02f46a78f83066a00cc01d8969000626c43078e0992ba3816677886d14fa48726fac0331aee149c3b3842f007614bc1ba86e51b1a363c326858e9bdb1b5443f4d8fa652000a6c6c42f0aa535de01d852f06ea149c019842f0dca19bc41793252652123400180550666129c1da8fc700352c9e4a888e1164e23226b2c0c120b5344e1b98002986315dc6188c3d0b46496c71d4cf1a21a25e2653c86d12f132262cc809a98bb) (q (ReplayFast.packedGroup 6 0xd6213bc7670dca09dc25882dd0dca000c1da89b3050109de29783750ece00cc28286e5094e02f413b86630cda25744b48cef10d62acc4aa89292616246213bc64d04ee000c38a833314ae2a620d5c2dd286a14bc29889b903562d2400782dd16aa1d9c01984850dca000c85f83ff0b9226fc8d1815b096201f44f6835d0e020e2a1aec64d1a7e247a0d5c2dd00661b940d587670e822574483869925c626a20d5c6e50356191434b872b235617fa0d5c2dd19d21b940d5809b06ba0f948f984a7231e000a1aec9b3111506ae16e8b550dca1c140d580c5197d06ae16e8b550dfe1c144dc803300061f7452b86bb0bfe00647e3819506ba129c0d547dd85ba1b94a3d46bb8ba600cc28286e514ae006c2ff941507c242fc7ba8333233e0d7c4ae8cef10d62acc2a3460d82b243a2196c32d09650ffe34b8a78877319dc80443738bc62312137cf5521ad027e170915a80774944848889a806700ec019842f0dca027c26d852708e228f46da8b73095218741378c3d0136008420d83ff0ad615b41d3875501ba04ec9598009241a01da137c03b013e136c29384710dca10bc254845b147a354c33b8d87077200e432680331b6a030c1b98b3712d209bc4ae896d004a1f74143926111b90ee620d83ff0d750dce3728527147a030c01d847109b610bc22d8d530cee361c2548aa106e618341dc841b06da1aee2b680990741183629386e5154218322a9cb231299135e2f6857716850cb61ff8c2e84e338a408687488367097c666409f813e1b940d9827113a60cb40e186e521ca0a7c1c98ead0aa60092196c09f04e206cc37289d3038610bc25484ad018636dc00c829f1d5a154c9b142718066257437281b3013e00ec13883431bea4394843815084e306cc37286bb21ca09c4062815084e31b940d981c30d76439414f8ead0726138c0198271241a027c26b896900764b1c33b80251326000c328832d19de30ec436887507fa1e944e1814526424ab410292a3042a00e4227936919a24daa35dc09f0366070c21786e5095212b496880c30d760a7c59c876d8dca3ab235dd2d11b6d09c604f81b30dca10bc0e184e5148a0a8c25480c304fa0b744d6827089af070c33b8033085e1b9434b8aa1200a15ec1388c3b26ee40ba138c4e525a2000a0d9c03304e2135c0d9895c89af19cc21786e50d32071c16d826ba0be198a0d9c09f04e21b9401d867306a210bc0d9845f04d6154c062804b0966415c1ff839f074217ec005426b807609c41a88673085e06cc22f8039013e1b9424e90e5107223cc46e821d14de2d0c2e98a348367027c13884d70dca00ec3398351093a139487284e7006611e435d855304d606cc30786510caa16ac0cb89eb04f91aee01d84791425154e01d835114de264a135c03b08f2027c13886e50ce60d4424e803309ca154c26b90e509ce12d42178839036619445a185d3123906ce61d8e290c6e38cc537813d0e862d0c3b385fb04d606ca2a9c4e512bd135e01d83510dca1a5c2f68c1c84e300cc138895c893b10bc2568faf017a1aea1c9c6e505be3aaa188c76d12f109c6188809f04e20c44272895f006625a418884e5241a12d448e427189ca138c01986e50d2e30ec317827107250c4604f8033085e1b9425484ad1f5e030c18886450c9a19bc61d84031d1e127431b8e330fba1d0c3b389f921f1127621786e51542344a1c9caa100490c4621786e5013e12b405e8faf0076496435d409f8066027c4ae4177824e0884781409f89ae027c24e90e50dca054204fc4d7093a138c372809f0596125a04fc4d700760c441a886730a6214bc217809f004a0b74a1a91590932439401d83510ce629bc0bb8b43072234ba04fc4d7013e0b6c4fd409f89ae0c44298852f004a00ec1a88673085e11e422f804b093214c40198a6f02ee447469785fb07262ec404f44d789ae1b940e185530596398a2a9c42f062219cc26b8553007635c423c835125a2310c73880390a6214bc01986e50ece00940e182dd21a6443467888750f4a250c456890726c223ca37cc5772009154e01d835123a6295c7fb44d786222704339803b06a21b9416e849ba86a31da188c03312ba14c429780250dca00ec188873d0e6e10bc31886f90cee135c1a18d4f0aa6126c2584553975a000a26bc6f906221cf426b849b8386126a26bc6f9006619dc372803b06221cbc26b86310a62474c96381a30e7a14bc73892d10072310c0e191470aa51be601983110c621b9401d872f0e7a189467386f9068605da37cc96909ae483424c849d09c612d4340842f286a126c4fd84970502197c4b68003050e1a8c199886d10e60d7c52789dd0df238162d9895899cf0c4439e94350076339c01983110c6225a4372803b0e5e135c39e842f18ee1b9439e864d050a129c32486310c4a1a04677886d10e6277470285b306be497a702c94b1646256263bc42f08b239c423c8d8718ed135e272866f26aa1c343888d8927b50c46298852f004a0c4424e80330dca0b7426b8dfd0e81371698a8e1321ad0f161e583c50a75330e1b5833293e71a5c77b49c38c023d5a188c5310a5e009437282dd0622070c9628033085e00ec99b81c30cee371416e85310a5e1b941a692d11ce2310c01c838b1cc6154e4b48cef10ea1e94436876721a644349b48b2326d50e2e85f900486230b74019855312d2) (ReplayFast.packedGroup 6 0xd94021808523de25540198929223e0b6c3128d5d11ba2b7c4368873145e27742da85dd1726060c462436586ca2572287c14904b207b21b2c8f3130a02144aa91ef0a620d944aa85db0bba25e4435886d145e268c48c88c51772060e4b482bb0086060c31b89690dca060c3a486510a5d0d964bc887313ba16d430590ea81cb0d9407241838dca143c8ba8567096a2de42b183350305159e7d794188a1f194433685fb20ce30fa042c0430dca1a5c042874f29090a560e08294875705648b7429580e60eaa072c50f1b31021602182bb0dca31440218697057600cc3ee82b905be0a543bd85770e6243dc3b5885504d203944948943120e23cc46e80851159039600784851eee04fc27580e51f5e01f42b348558dca1fce4dc872a8ed719b42f78854852b1f7416f82bb205e00cc15d87dd05720b7c3f98929233e1bac3b5894312ba241c479894d118a40dc29e8e510bc60f9c436887714fa28bc3ba8b4b1cb60a54728886b107b268c7984839a17e264a3b5c6970576010c01986e50bea009457189fd06da19743b590888fe700cc494895d129a3b7448c47df80723ada1b9c95d06e625323eec6e50fba10d490f47dd8d2e1b9402187490c5e1d0c15d8025018612b438382808f7725743b6c94d0bc2246215dc033035a0aea3b5cb0b20ae1504842839e8e6f1b944b4894d0f7633ba395c67523410aee15d895c8d77088c2f4c6d521d50aee29882bb0bd247bc35d872b12aa17744af88c50ed6241c9b78c7b10da23744bc821d042a1cdc479476b8dca010c15d85e905ba1f0c29886bb0e5629bc4aa85dd118a26e44af86d5256e174c1c588dd0cea070c6fb814904fa3d5492c85a88e6f1a64828472b857617a429891ef0e0333bc43684290dff3acc4af46bb92d2250c677886d149e257c860894c8a27144c73245ff85161a0a2f4c2bb00861b9462e453d844625ca15dc0430576241c16e86e50e9e0a743a186550ed90ffe0e0820b2716084a15dc95d05ba0ffc0118043057650d4537853d0a5f25545c985dd0a5e231229ec3ff23de33bc43989dd008614f431292de8a7b0b7401185e8857714c416e82e707fe47bc01989690bfe18946ae82bb19de21cc4ee886d14fa28bc2da894b169614f22ffc2dd0046010c2f4c6e50e92194c32a88390eda0a9c1529049000514f64a088db0a26143ca0f89aa85770aec1bc853c8a83415c4e4452f8cda17ec8338aca87ff010c07ac6e51541039e2f585770ab1010e02189c081031324436886b10ea29d45178ab3106e318c5b38d99207a14ec29f83e90101020e53a8a70808700cc37280430106017c3a98bbe8107257407391ef0066010c173850507fe0de4298852f12864b8c4af895526de205c419886d207a366429f853b12f20d9407a80830ed61e1c4038011082514be021874f05a60a7481689f487ff039c0198505125224644aa85db261609ae5c18cee81cf257402182d313721a5c29780e712f233bc2e983ff0ba618c434b8b4915da15dc2e4815b1a06070c33a86f881cf14c401980431e8a18c4372869705a614142a083ff0a0a1a044358ab31b320d7c073886d149e17b430e920d013609ac593922b128509ae0e1899b018a09aa2a0c875106e1a044358ab310da28bc4a1895f09920d747664531806624a2040c0f501021e1a1c5c22f0d422c4a19fcd77122e17844a5426b937242fc00193350665010e01981ad008506ae12281c12249010e4ae838b04d606ac01985050086174c49489551726177446281490a6210a4479898710d62acc5bf833f115914c634c9458867f0964004945e80870e2c2bf826b23de06ac0e680330a6214bc28286e51252250c8fb890712aa33bc439886b10ea27745598837142e11ac3fe8f2f00ca010c2a088f2808733bc43a883710d62acc5bf806b131e1e5c3f980431dfe0f1419f454185ba070c89e90d2871709ac4b4803319de21ac5598505035647bc494886d145e10a415d837910ea20dc43989dd149e29f44a18955129a430450b8b4b12be3e444a6883d1fed0aee677886b156617a2135c1ab0c621a5c16e81c316aa26e43b38671104603141c541ab92ba15048f781ab06f200cc28286e50bfe24a44a191f7120e23744aa8f3715be21b44358875145e268c55988371b320d9416e89b91d66257c336877b0e5609ac47982bb0d76263a135c1c704d51aee6a58769078e14ea2ffd1ef12d214f22a0c6310d2e06ac16e8b550ece17fc2a0895c8bff26e434b85ed0cda2c440e586f88a830b7434b81ab0a82174c1ff454180661a040d583790a0a14f6677886d10d621d451787c7156620dc494894323ee241c46e894d0a8e3424265822f0a82075c21e8f8c81cf17d407343ffa86a2c421aec919189a151a1acd1a31a7d06ae298852f0a0a00cc16e81ab0c4a1cbc39b863120820d74816835886bb47bc46e892912ba241c1ae822f038e084c4bc8065250d0d668f7835912ba0dd64b492e119dd0d6629e89f483571b9416e80330356191433d86970e561a641ae902d06b10d76494895d120e23cc4af8eb514e10d66388870d050e0a9c52b895d12d223cc34188dc83570b74a1a81aa84ef2e4c4aa41ab85ba2d543b3902d035626e413b81ab05ba2d543b38ce900661414372864914de25744b48cef10da21ac53e8ab326ca1f7c4d9870506b247cc0014359864e))) (q (q (ReplayFast.packedGroup 6 0xffc2fa8009142628d2522c157036a063251ec09107fe17d44da825f0012024c0f589c9004a01bc0888003217e0c541b5816d0b9928d61b68a17882e0e8a509c09107fe27d42fa89b504be0024049847f09060d0400181c513422b9414b81eb139207bc012864917de05b494249fb942649d24fac09104be27d44fd4a13869e2ff24fac29713e9283e49b8ecf128527d61ff85f515fe02444da825f0012024c4e489f502da0c7c18a873105aa01f457181c526b127d6874802500de000c85f8f4887ff024c048825f13ea0a5c0f5935f05961b9c5e1831518364654085816d07fd25ce4ac895112c624b44a3893b16a212dc283897293eb097c04889f513f70a5c0f549f98a5e17eca0649f5829211e423f848300ca27b68f78969125225742148cef10d62acc8e2846a93a70e3c25b893a840f27240c68315040e058a4e4c023003e06d40c68a870629270e12f8009198a0e9c1d2813307b227060fa9177003526b60b18023003e26b24dac25f277126b61bb89a9800201f24d0c06f132704b464a49878cb6195c6368159197926162bb85ed0b4525ce436886b10ea28bc559883716f2508c29d83351dc925b61fe84090ae5247e12b8cf8923b17dc23b90c69117016412e847b21be02c2279c4f31c2521560e181ef1ec6016485548398a7224f467f84bb17c11fb64718a4911662e943f68cd28fe70a2c15e876f01a91f66343822d057a272c3e1cba501a91b962168e888937257c257894d0066258436c93970dc21394584842f09521fcc3ec88f30cde471437285e112321f0c24d47f380661d943f98dad264a11d48868919115a258448388f3129a1784354886b1346272a3f9c4712696369c3eec3430e6f00a400144af92ba1cdc257895f11e61f744358979043a089c46e8c7b11891f76a1e803312c21b64282924d144e1c8414e82b90cda1b84019902d236251ec52b40f781ee07ea39bc95d12be141401987dd0e6e25a44b089550c6e304a3eec6e1095e00cc26f875b153e1f644b088f31252237436c85668fb31d6c26f93568e6f12bc019924d0e6e23cc4a689430fb2178c2f088c5123200cc4b086d912521b8414e856711ba19c40e182530f821e4c29a81451f3626d48cc883907c23fda3ecc92900662584479850519de21b44358875144e20dc36c871d0c5632c44c78a7d1dce352c19c931a8e6f12bc21784e511e6253439b85e112321f0c01989610db2141424dccc909351f0e114821d115a4cdc46e449b8cde1394019924d0e4246c415c8d5d0cde13943708d890c424a345fb849a8e6f19bc27286e5806633bc4368a7d1bb246c236ac2c100d64d02257c505006612ba31bcad71121158e36c8d7a8a4f24bc9d38952895f25844ae890711e6088c36c8cc9157900ce2b180328727088445740f582961692021c5ef1bed00ce4ae80330726010c29386e501ea18dc48340f581ea0e4c3ec8024806712bc01983930dca010c293853111e629c443686810bd347dc75945318d320b6c3a14401917208f444f439380861d544838393008612bc29386e5080208bc11188dd11e61a6416d911f0f8618944dc80030e6e15e43954401806612bc2f48928872712bc1c985310086149c317911f0eaa10a420084b509ba37fc36a8729920e088c47946d58daa1bac4bc8b8110da00e452786ef17ae241c906828b11ba052c33a8204880303d41c98021080226821c9c0f5004a1b9416f80c317a612bc07a80250e520e4c479472980861d5448343938daa29c44368a4f0e5212d4589839303862372394c0c305be010c29386e51c0d18de1658e570e861ca43a244af8c6e12bc4af47d985be030c6fe8a0e8e53194c20184a909ba486a257c4af01ea009402185270dca1ca43a184df1cba100c25491ed0c9609cc5b044af8086149c37287290e86137c84a810d095e192c4f792cc8dff1a045e540f592ba03d4021852705ba1b943a1865504fa1f0c37f829927551bfe07a80430a4e0b7437287430caa09f434c867b0fb21f0c01989290dfe1f723ecc0f50086149c37282dd0e86257c394c6530c8a010c29384df18c91c062bb917c8dff0a7c9d540f58dca010c29386ff0fb2069c07a91ef0e9a405410a895d12be00cc92389288dff257401980430eaa1d3407a892923de1b9437f87290e020b743e18a6f0fe618dc3eec96d248d1c068f789690e011dee36a92288dff1bfc16e86e50086149c3a486550ca61d343e1827d0ef61f747aa819b0c460f5c25447dd8c8a19441fa477b8086149c37280032496065c75646ff80861d3407a920d12d21aee5b2894c8c6f010c3a6895e81eb010c29380f48c0f17cc5024563806606b2021c033035a010a1bac68f1ef90aee40e846c8307030c82d40858c0e171a021c95d03061aec2b180430dca0b4434c8749010a1f0c15d86370c4a00cc494837514de255437f8cef259e2e4a37fc4290d021bfc43643758d020dd235dc033010a060c494895f05961b9464886ba8ed748344b493828d7717a4305c8f3043a23722b3c21d21d5158e04281830dca010c34b82bb059630ec3e1862f004a030c8fe8e068307060c4ae452f8cea49e220ac64910f1060e0c18699010a010c37282db0829060e019808503050d963408eb2830724a448388f30d76257a042c043010a1d3c37282cb0e86191432a928d136a40a2042c95d120e) (ReplayFast.packedGroup 6 0xe412f806f011a120c23f8479001227e464a8119076625a408f895112c624b44a3897319de00cc43a8f8d239220dc21e853e823f07a401c811f038a01bc1b4843707d90da6004825f03d200e44fc808d090625a423f806f08f2325408c894312ba33bc4368875149e20dc1b4411f80de097c0f48039192a046400489f9011a11e4241847f023e0ece2e9874512862574677886d10ea293c41b8369125a24ec25b8ad086d30e3c29f8c0b1a35047e037825f03d200e464a812d06262704004811f031a06d4186c003040f0d041038024823f01bc12f81e9007232540968313138200240018341023e2a1c103c369142d047e046848308fe01bc12f81e90072325409689b5040e05b414b82cd023e1d7c18b411f811a11fc0378a97023e008c0d381a507a21d22166c6471e2d081e037825f192a07ac186904282c705b4103816283d3097c00481e900920b342fd83d883d3023423c847f0906097c00489f903d10c4e037825f00a604cc64a42cd811a11e423f848303d1081e1678a0283d325a4494895d19de10a44368a2f25c6110208fc25f0012409a046c06f04be00240568ae7036600e402b811903d20c4c04682cd040e047c3a29444859b0c4c03781b3025a002412f85f5148a0092103d4450bf617f4166408d80de002412f80ad0092081c0d9812d062607a408c8057007202345738003004a0dac19583291ca646a41d984170bfa101a20bc06f0366002412f80ad00922b9c046805703d2081c189812d00060dac195832907663d440128e53036a517c0c681e703be2a1c13d43b3823e1d1460c90591edd0c4e29982070012097c03780ad00ae00e40468ae70626047c3a2880b036e006c20b83b307520cd41ef834f183225744b48929084e3bfa405c53300de0024573825f015a015c08f8745009202348218003029205144dc8369209a460c00d4533811a00242fa836d074e105c00d8467828a06dc8214313804601bc0d981cd04be0024233906f0bfa505c9fd8313204d119e0f4806f03660464004825f015a012402b803915ce47bc20382cd07b3503453781c10e750b368f7894312d20f6416689c2880f174c4e1894307b20b36677886d10d60b345178ab306062484233942287b324ac49c90ed0606141c405420783d201bc0d981190012097c056805700722b9c282820719f6174c2fa85fd0e8a250c1668cef12b90b364368875145e20dc181853f071e24b2103c06f036604b40048ae707a107a603781b3025a002412f80ad0092015c0468ae7055a19c400182cd07b2081c00d8145036e410c42685f503d20f421ecc36907a314cc0198534859b002412f806f015a012402b808d000606cc0968ae7059a0dac1b480251ca60f44019811f20924a0c0a2945e87a301bc004825f015a012400181b3025a0da401282c700de06cc004825f015a01247a88822859b002412f806f015a012404680030ce20ab45738207003605146f5420786820e8420b9057287e0f6c1ec41e980460fec0b183a126560d0400d409387c613f2046c25f00a604cc662406f83d217f42e9809304be00241e8807300e207044f689d30072014c046820700de0b342038335125225742148efe859b106c20e8025059a0ffa203c009012607a41e881c113da17f42e98065080e0e82103c2ad0ce230048e7814502f6006c18a8341228a0da4665406f93a60234029803907a207044f6807100de07a42fe91ef0e8a174c049806504be00244d682070d320b44206800326fe0ffc1a083690741274e1e881c113da01bc0f485fd23de1d142e9809300ca097c4e98cc493db024c02b867721c2117c93483df266d0f4604983d11fde015c33b90e1025a117c99b807d07be071493443d180de07a42fe91ef0e8a174c049806504be00241e88f7713a7046409c89c39286270c495892104d63b3a4e1c943138624e48768507170e3b3a4e1ccef10d62acc50749ad9252257467f8cef0ed72e0c81e474580664a0a1e8c1e90bfa174c037809300ca097c004812d198a014c1e8840786be0bbe49482ef12b90f4608883ff007217f48f785d300ca473c1a083a1081a10741ed83dd07a24aa410382ad0ce20f6638a86570cb20cca103c943040e33bc436886b145e2acc1818ecf12410c0e21489d30881081e49589391d9e2f645bb41e98126097c181812d198a01bc039800902160444a2f81df03ce07a4327827e83d30c0c049825f025a33148e7800900de014c10383a5065200847b7807328be051400d83db255210747d181e903be38547f7940d0226019453986630da227b457d8973071e1dac4ae430380de024c032825f00120f6466289b5138627e409c813314e626b40128cfb06d2101c1fc8003075201c4a2f8163028a063400d831306060d343a289ec935b024c4e1806f04be00240da818d02aa26b21ecc06f0126097c004804900a602348e78207074a0da4012807d036a51e2103d1cf068207d400d81b7040d01be049825f001217d4522806f004a0db44e183a7074a015c02491cf07fa0d148268a9100f901be2fa825f0012024c0378111025a000c662836b00a60e9c1d283d907ff07d49bd801a8127024c01082971479024e004825f07fe17d452289f5012226d4049847f090600941b68a1303ea2a640f5816d0b9a192432f9268953307d42fa8b0500fa071457292849427)) (q (ReplayFast.packedGroup 6 0x21b4340908a829b00640a6436599de21b4215836498771a5c2f785770b9930be2168c1d8d02269260dc681045e035260cc6d9196130366ad8c018f0e14fa519c4b7085628ca5fbc6811c9e21b25f8c6871dc6146469d420985a208225efc06917f63f4c6af4bd98a0e2f825cdc42b17362b6a40dcfcf1c96206a5e6c4b717312ee615e82170619219e48e8866975714645d54bb19f4213bc0cd8b5a975b19bc277845c971b4fc43ae8d8704ae1b325c1c47109de35c24e9c7630d91251e4a3853913a51dae3b58978850311d4582427b8502196c13d4b738382433a065c6db01961c725b0c6930aee34c485c85cc96bf1954329867500b23d325a5c3df03e649ec22a84fc92d71a549f881390dda00844b545738ad615cc5a4c0e902752ce634a8aa2966f00e402b8441125d2cd634a824f18f928de3328a3696231d7423e945294a7294c3514b0b886219cc1a584611eaa16aa582c6731add2bee129932095e719c43ad902918ae05143c94ae78a22141c47c803311d52b5e373948495970f8451d4aa199124eca54cc113015d2a5e7c38994950f0f7c2804a3d86ae0f7c22e4a17981a4e62509c4731b7d280e00a850093f706b467f49bb9376296a4e9c9d3116127e660588a8907324f4216883893a7242c4e988f6937721e401389ba93eb4d4c80649d392ce47245fd89d293db4d4c55f49d3a6a62af24e1c5191b3126de953803310dd26d6141827d021a3a824d6cc6b11d224bc64389211dc6285438f49a199e623da4c9cce512cd25ce47582bd11fd21be214886e909b05745f7480b91fa049c451439b8cd24dc49fa805704ba118c365839b0cf91ae60aa8fe28c7f149420d856a8b8b220c41288cf0da61a2438e84bb085a124c24880b30b8a0a1c30486f48b8b1a240e18721057209ea2d9c6d3186a1bcc1e180cd0521160e55e82bd0d7222422adc6e91611150637189b3135e09fa299d2e7120e23749d088f288cf22445ce85b312a910f68e8801a882f11ec3348433136d101e23d80b1015a37e40748e2e87ff11cc56e43ed8296006a1ecc47b1c01048e25e812287670e3c49d8947096e24b21cac6e307290e6637186650eae0e56387870d054a315a186c28b16690c1e34985f30d8d050625b85070afe25545c7891927f617f42418009028223cc18393710d222584186895f0eb20c4e9738f7a861b1a2c5794307971e2464345842d0cca257c36b8f3317320d7c8234141896e141c5c789190906099434a8141282e1934332820d12be01941894141896e0944283853905720c34332895f06d225545c78313123201949fd8483191a041c183814086d3193432481aa86271b5c216868b179a3552186c4b704a21a54283937112322e3c19c895516f205644048a271da240544b042cf838219ac128869505e2349c02b847b07721b2c0b881810416314c16780b0835717cc5af41658cd6094434a842d0a0e06ac53e8a2f040e1b2c56485d3163e257c3a58165118a4dc47468ed882cb1a540d58a2f040e2b24335825114fa1b2c2e98b1f12be1d2c4b0868702ca160a0d5c66b0d2a0c344b081ab0e964f3c5638d271232174c49484b70ab506ae18689611066070433582510afe48344af83130d1625540d583691e860e46746815905d217cc04a913886d319ac3458955162e0944007866b0d16255458b89190976141c645853f11060464406863f040e2f04494431392be12ec2bf920d0dba10b4830430d911e205c36e842d0a0e1a1c39082b917be296a0b2c1c10afe48343328613085a141c36e8695145e20841038ac90eb21d2c0b284bd092602cc16ac6e317e105964b089070a0e1b740b2877f061a2c5c16a8ab711221c847d3871c861b141c8e042d5848a070429c800f1d9e019452d80af059f4df45754207890611ec48c8929067212dc5bc41df82260f420bdc79d1aa9058e0c6818b036e054a08fc36b068a0e8a04ec66d0036295c638406f852e0c4c0b1801b0012047c2fa825f148a027402489a1004a28d41ef806f011a11e423f836d13f615044da81c502f644fc0f782cd0c92192c0e885c709521894317894312c233fc906892912be4c24479409d8626058c00d811f03be3cf404e41df8682000a04ec31302c6006c08f825f001217d4522806f0006081c4c9808d013a0c4c0b1801b0012047c2fa847908fe2ff42a0817b04be2914241857b040e330c32586530b9a077c0f3816d062a0c7c16a875e83bf097c3c9417b8626058c00d811f04be00242fa8a45011a0da4186804900060dac1a083a282c7047c2fa8466823f0c4c046848304be002408f82ad0ce2058c1cc839102f6270400d809d028a4cac1ff92a3277d05ee33882ad04be05ec57282cd038a000c16783d50b8905ee04e87450ce20ab412f81df0f2605ec164831483bf012406381de859f197c330833283bf1b8c156927682c7047c33882ad06260234241806f04be00240b181b7036a006c1868049013a000c1b48341171a081c1d1832b03be4b4c0b6838d072a0b3c10443958d3a3c1a1c6c74f05aa0c620efc1c103be517a186c06f04be00245728c95038a04b41864163823e097c0b181c315c9058e1899043028a006c12f8009031a047c156808d0092027400189c902c6081a1b4c671055a11fc1ca838d20ae0f6c1ee87150cae1964166833303d30124001411f83d2) (ReplayFast.packedGroup 6 0x333657b854907412a7e982802482e317bc6734131859209f204cc5c702e2174202ec25300ba2a7c33882ad01321bec09881ef26be19848d0413181321bec381825300ba2a7c09882ad00a601247848ccd13721c8a666ca570ce21bac8d0865503da0664a0a8723095e12a23b6c76d19dd2706076918d18cd02660e180990bde094c33882ad03da06644e04a9f8cbe15ec0f48ae4813301746668671055a094c0f581ed00a6196c54f83e3003606dc0c78099063d33363388199029227064e0862080bb19c4156825319ca01740e28ae503da01340cc801b13830f8c81443878b922fbc31c405d99ca0ab4129805d231a0b3454f83e318ce270202ecce500a201741c38ccd0bde319a666c2ad04a62a7c32b865b059a433c6664d0992f223cc11488ac99e721ac5598d3299cf15dc8674ce580a21bec12981c3055a2bce9e18ae482631a4c2f98ace80a3094c33b81c3087a0f841eb83dd07c6014467282ad1e82000c2bd843119860ccc22c800d06de2bcc5228025026236843498acf8eb2292a098c75b02622b3c18c4af384a60ab47a085f315e61232028c67700a210cc2304ce5838610f41f08ce4887b094c67c81f5087933965fe861c997f123422d47c1850e1f020d9c13908fe06ca231c92f097e24f222dc45b0c96118a653c75314412eee49b88dd115a250c4af8507024e12ec36b8bba933f267c4aa4c85a33612c237fc4711ae11b464e786a283f307e437488fe83f310b40fc86d10dfd07e60fc8ca696932d242b54c7180ae319623a8bac97d310ac83041f98dce1a040fc4b3d9da2285477141f9921a239436886e911fe10b47bd886103f220747714a01a1ca4cda306c1d703a6035c69042e3921a00cc47f42e185c20b8c306802493b3096400485fb0cea052439d9461280a2bd24d3c5e119dd256e3458ef49047193432a86c88f4f17ec6d845af885a2ab21cac6e3072a295c27a82a70e21158612b875d0d99079633485f710ce0d4448e8a191eb60ea42b08d9308c619740f2459d8e321d44a274593923222b49fd88c485ab199437182a3038631943ab87590e96164c000859d0b5e0b546428823086601440f78f0f048a3d6c35f86c10032117c0a88357017e1e9c478c02305c9208e16a872503860a8c371882290ab1a1465f87208e0339bc4b042d585aa332c380886f18ca1d5c392874b0b3a16bc67f82a303862fa400585930cca02e40148a5703de3fdc35f86c109fa0f6c1ef83a910a90b560e182d490474f0c6658c650eae070c15186e30cca3c3c00c801509fa3712357c24503dd167663287570e96332c67f85930eb21c940e182a30dc619944ec895b0e021abc47f89050aee280401a802d178607bc15c82451da228542ce47018b2631940e182a30cca10cc0288bb503de052c3608c5908b91abe33286e30546070c39291f50cca1b8c15181c30e4a31943ab87590e96164c6658cff13b2256c00082450d5e23c44d382b90e0200d4411495b929224f448688b312b610b42bb8ce5140224bc01684b703de2f8412288f893b331943ab874b199633fc2c9872503860a8c371866518e2321415c8b3d129224f4459842d024e339449784b717c214fc47c8835048a20344ec4ce5886601440f782450d8223e422e84b517c1332e2c98c650e96004c6438faf1f06353c9684c858b26070c15186e3104600a4a138f0e967b33fc6658b3c934f21bc4d38931114e23b46428ed0934f269c452892117be23aa665c1c3086601440f782450d82117425a8943126e22b466588f299a310b42494ccb885a2f8259ec9430386269c452892117be23ac12291f4934f3b4444a883712521fa625b89a68b271c940e182a30cca2cf47fb87e90b26332c0f78ccd98ce0172478c8ab11e2256a665c5930fd22cf47fb81c30546096c4da8c67226523c649388f117be250265fc6db126d26d60cc814e8b2731940e182a30cca26d40f786c10b2526d615181c30fd21c9437193c28b271c9415181c317d2002c59e8ff70fd206b4632874b0eae1b8c33281ef1d6e091435f86af0b42164c0018663084e0cac67f8b61074a2156a0e8ed88fd32cf47fb8c65054619943f48a570c32016442a8eb70d8216846fc47e998ca1fa459e8ff70e961d643ab81c305461b8c3328d5d05060ae408689b503de215479c83d707c210bc25493250a0a489c29a86bd0d5a11dc4228405000629e48dc89611d3e3e144488b9d12aa253482e85b4936b070c141810d048a3d6c35f86c10d5e26d41729197004650fc63b865d086210bc2e48f6f1e723c946fc4c7788b211741f085ce8fd32cf47fb8c650e961d643ab872503860a8c37186650032005430d87e910aa357414187230016091435f86c10d5e030c217932505ca44247c08023217e1e9a59ecc650e96070c15186e3190e2cf238bc7170b45319615186e30cca1c4463b8c650066321e272801298ef0a8c3718cbb0cca1c441f18c4d038631dc00d92770052436263bc01501da3c3a632c2a30dc6199438881c316791c960e182a30cca09747a981ef035a014c024872383860a8c3718c648c7b1c9431e872298e31d644834c65a1fa357262eccfb2889314e2498c5181660a0a626c2a30dc632ec3888a5701c649da5d8c66f1761310e2688aa58c2a30d2149c1d703a6035c149462d954a18b475244f38e9a2d6c279870e987f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b843328e5d08f611646d38055190d397666588dd0dc2153c3ab842f0cca00cc66788ad018a3972731c4e5085e1b849a84e5d92c2471400185790e7223cc0348582818b139437080c49cb7016c7968e669caf29e400145838d12160a667ce5500661b644b04c8786a6295c4d992fa8a6b1b6448641cb8db2238a062c42f006603140e58faf1c3214d484a82848a9f00cc64381ad0cca2dd4388847b1366153c6674bb784ca0c1a0c3c18726051bf63a5902905961bf224ac3af18b2186c24a402f838e0b6c2988741081238a48698bed050a0a9c01780c6927b1b6436e893c83f71a3448388dd126e23149e9908b13be1f4c424896103f616d436f874b176d2d263328757072925b64a18d6311e51fce11586890fe522664b683fd169101b60368231820e43120d5c6610cba06aa09dc13b113e226444d413b827608c411688b88277233c11b88b480db4314036813a9cab1b7449b45418a8224ba728c6d9126e142c3964e4ba7f24fac4674a33926e22b451988dc875f1b8c87a43ad875e0eb2721c6871219370e33284731b861b22100c363040130ae5e592f492231b6c15e8e6c91d710b44758910918722ec3fe88c286ff1f5c4ee87bd0fa629f4854919106fe30aa475c8bf114a23ac3b88934973712dc5cd47e5a3ce22ea01bc03700051ed612d81ee814f029c243479f8a3224d2391c51912650b0e37386910ea63fb206fc1c305461b8c75b82830052037c391406da18a005c074907c803b1b4c2888b57151e03e416187e50f3e1ed400e812907e6318c55b806c9adf0f8c7aa8d6e9c7b1d3c34c86df15d2313c719cdeb0e81216e0e3831510b6005413d827d0c9e1ba462782f300e2031a42dc1c7222e216c1054e2f910621f455b8a6502f5388634c8fb71e8e3882716c69905a21b7c5748f470e8214ac0d180249c4f012480340938e22024c3874af7856a2bda710c52b00493566348874b1ab138460348bf094df15dc12d81490086063c0ca8a6e9afb014c6be4a6f8292390a38bc07114de1c5c0014d898bee4fd4328865501ea362415a82ec9c1315dc0a4804314ae1c1495e4e018bf228125adce0105660ad452b8b5a9c031b7c3a68e009c0f014c7034b5b98ae2d6a703c24303dd2d2e5a587149c0332ec388861b18ad0136026800281eb186c07a4dff82ba0d626bbc52b1aed0d562bb91370d261b1c1338d5716c20d541b791a29bfb097424090009bef272c4744df58dbe2162601c6df0e96300a6f5c40907a137661f681ec9b6f1d7452542ed84ba0bb26dac319063e06840dc4d898bee02726bbc52d004935c6909845880eb01d400142bb85762182045c59508c1011e023808a86b32fbc1ac85cc902308ac4084d638cca1d5c9ce4d1d88fa1d8a68ac8ad11e601a459e48f1804223c2639c519097e41e2624c24714c12eae02a80ef08b92e3e23d825d00ae02b250ac263146d150625b893c89f70ae42a043fb923231244a64391835a13ec1fd87070e9635c416a86e3096a33fc437839125122e3c5d588fd1246248468a88a317c2049c50a88e8975733fc4a1890720a622b25c7c86f11a6226c46b88d5119e2f7c0938687119a285629f81c7106620c427fc821144e39ba1c8c1ad09f60b5446e8391125206b427d83fb0e9635c45c788f305cb241c49b8e1d12c10436141827d021a0b921c8c1ad09f60fec3a58d710cca1a540e384ff26e20e4449b894312c224644aa9231142a3f3a1c8c26507212e3e498890111da252410b8baa8ee7233c4728e21113d0fee1fd89290ee606b427d8665096a31cc4768f69049e1fa44898307127e2e3c4a04c7387f624a43b98d71035a13ec33282d5096a358c68e8c729ac74fec7b4889d11ca38b44664c7392aa0fec4948773096a31cc48c4d0d903a3b3a639cb8f129a23cc3f4c69527e50fee4948773035a12d41fd87e910de4fec132891918e6253419c8b7910122acc3fe895498e731cc3488955138b309c4b047e992521dcc6b881ad09f6199416a86e3096a21bc4e28d6311590fee0fb89290ee635c40d684fb0cca0b5437184b50d2617cc18386c504ca121c3f483fb19664c0c31783d1021e13ec37189f7050a15ec1b586610b9a34340b984fd1366108408f8af798ce1c3a1fdc2df05ba00943179153151610141fd89fd22f205cc57b83a29ac7358c5f088ce938b235c4e288a68fd306b443792891aee1fa446b8b7d114d1fa636d8907157a225441b87e89aef235447f893120a6229268ec6930be60c1c3628265090d341e3488c03a6062d544fdc4091c520f423b9c1ad1a0e14140d684fb05aa1b8c25a89fb0d22300c298874303520b7c012862f128621bc6bb87731a3a141c4524d1d90de4feca218d1d087e0ce428389108ee721bc3b94d7780fe35dc3b9c7731b0b24dc47989550d1a3a2a6bbc8dd166222b26b8c1ad126e24a40d684fb0eb2199452a8c9907c60a746c282b905960b1490b8cff1ae222444b086db1d3e1c9a6b8d21708563a9a6b7c27f251a038c00d4ce788e6339c22e8b05009f013c0014d5389b6156a6a5d1bd0b6d34ee71e8d549a6742bc9794d2f838221e2690cfa9213502460e092351a363d9c0488027239e3e94537834b0b51346e2bb8af5219a169258ed33d027925f63408b1c86af19dc1ab897d0005339e278913494bf19dc2d285a30296297a672c4310005) (q (ReplayFast.packedGroup 6 0x14fc4af81c1106a20cc4068a4f1d5e407c89845b58d0225742f89033194e241c019867b1a3e16743658aa30e9609445dd4585984e25522c1c013126d03064b08539238a01a45fd8582804f00cc4b0805f0cd210bc3658c8908be031401986c915421d8c060842f0cd21ba453080271d0903064a189550066485c2e980c50b0a277444980c08b0b00cc90b8e9f0b69133e014860288cf10bc872845908ba461c1a685ce88cb015c71844478cd211dc4e943879282189c4a44125824a150a04cc25b085e19a44bd847b00ae3dc432a89f1181207c2014c05b035a031430e80290ba617f404d80332766250c04c81b192c23a7c48c8a9712a900a60d686690052099412d81b114264ecc26d8d87060b1ba48c341b1818a00cc014824f11e6096c46e8265115a0984906894700d20c144834029818a06b402d8669006600a44a191b903621b2c23b8961018224644488b9d129a3a7ca1b8954836306b402d8029018a026401991b9128648343348ccf0c9e1a541c38477088e12d40d886ee888f10bc211c45908ba1f748c34387806603148dc8943241a10bc3348ccf12be258474f8511018224649768891096a2adc1c3847b08b20cd44a68aaf12a90e1e47988ad237a33da182cb5906f900a618281ad0cd211cc50993b309b61b3436586550c9e1a548c38029070e47442119198870f06b49d984db230e031402d80330eba46e43348a1308e6483421788dd1b0e257c1c384a90a0a25841d3d2e720ca2b0a1c3cdad187a0fdc0049412860b03144af80c50c3a06b418293b3013619a4509803909b611cc143920d199e0e1c327918700520e9c7b08423868e000a1d3c1ad060a11cc062861d2766026c3348a1309b6333c906828700720e1c3279187171a1a5447988dd1cfa085c4834387945a1b2c46e82151cf90c16143803300b603146678943060a02621bec03312c10c1690691b90de206c643e8a2712c203062888d32813303144af405b835a19a406280330d2617cc66580c108ee11cc006805b140a096c30e8763148a06c40c78297013106ee6ba8584813302640e28c248133064c0a290e5085e00cc0018467037639c416683210952211404c41bba1ca10bc02c84510036264421191f2836310bc01981b7061e43940c9838702da478c5da81eb0cb6446c2338c848327197c61290be83132c0c182914280b706b466580c108ee00342f9805b04c2058c0ac81ad0182332c01980c5241a11cc23b895f11ba0624456894d238a2464479821b194a11941be8a7d0b11062623988ad129a4714479821b163e329453e846482a747143c0871c80b706b466580c108ee003423985f30d2619a40628ccf074e0f64019800d241a064c0c490db02a6006400a805b0cae197c0d8810c80b700cc4a385c91a6a173431280010642016c73884b512c2483463592e7158906c601992270046251c63586570cbe15ec7c08b2b06e231143f685cb096a18945624193832606ec01181a3088e15520c9c0330362064c1c386570cbe04321ecc5f3137d0e9e06081ad199605642398477018a00cc66787d1074e133c4a383d9119e2b9c47143d9806603142398947199e11dc3e883a7099e31ac1ec890d113e240421bc51100d20e740ff8781174a224463043d988e603140198ccf07b21f4c5d28a4f11220a2c21b86f1157a18448d243d983fe3f541ec44cf98d623dc47c89a1113a23b446688e711ca279409389970516221c5618837057e104429f8e77099e1dfa3e8ce4b113a233411688e4874f03140198473199e1f4447b89a1119a23944f283a7132d1f460198c6b018a11cc6678bc912ce10dc1ec87d097935024485889f120201a45e44c87919e0af44714ae7913627d446b47ed921a238c4b3894905161fb24f2cae711d9264e5098713a766136c9a740c1835a19a42f986930d8a3a3413080c5006603043b14437921a238c4c98996874f31ac43e8a27109622cc1ce88f8830710bc21b84b313ca45620abc6e90305030606081ad0cd218e4665842f14264ecc26d8d871d1e1ba425840c1835a19a47468261018a17cc34986c5085e00cc3898157074e009464385c706d6000c0608da709b614a46b84da7806619a436280c50ec50e9e1b685cb02e60e9c20d8762990f369c0124157835a19a42f986930d8a3a34130863919960314019802302ae429c32b8763085e19a450993b309b6361c8c247138be6321c0d686690be61a4c3628e8d04c2031431c8ccb00661c4c3b14da7a17e197c32b80c1086e359608a82848e2719a450993b309b6361c6d687130955332e334847b04ca3a32643c02302ae111c85349bf849e37a4581819102a510de21b8001004235924d8c24f06d23a32233c033076a119a417c31f062e041c78840c5818a06b231cc6931eb916f600b8c672629119e23385bd0005119e20186391d8e007c85f89be818b139425189070dc2153c3ab8ccb09ca10bc3328033199e2584643894d1362398c35e84770d5a03148e28e5b0d0e20bc8c38dad018612a491383d1108a101472b89551d3e46f48ec905d08cd26c601989610d0e1b842a78757238a1394217866508f611648c380c31b4e0154025833519962374643894d0946333c0019259064e0d1c4d8922707a21ce44d9860f285a23cc973810d1122085c32a883f174a160466d85d303a22552643c4e5085e) (ReplayFast.packedGroup 6 0x11ec800887115da154a1bdc3350a7e150c25a837b198e11621fdc35503561d644af80b50eba47144a1826312c216d4349892925c63b345b3833500720d744a683391232120c2f890130c920fec40b801311250fee6af8d9900ca0d7c05585c7073e04b41fe855886bb0d543ac875d25c624a405a91c5128642bc4af85b50d26368c33385eb0aee2b5440b883306b906ae1aa80b512c21a4c48383fb129a199c2f58411125226fc49b81ab09022b747df895f25ce3a6a0d5c961126e24a44a685770bd6199c48381cd12861d8c25b8b79066a168c37d8e1d11e61ce40d58d3e937f02d400944118bd6241c0e680b512c21a4c23d900104a223cc97389bf12862b744af8e9d08223b4449b49bfa00208547ea8ba51122333c55f43fb86aa1a4c1fd89290cd211ec66587e112be1d5c371884111e609440e38869001e04fc03890bf19ca1ce247cc42f126d04fe10680af015a4df402a813e908302d449487e112be2584865876f818a1dba41ed01d107a1f123f0c90706aa02d44b081cd0dd61b4c1458763082224dc28c87e111e63a7455e47e18cd215fc7df85d30b9b337c50b441188f619a405a89610b6a10bc6df86e90072012c5dc90bf0e7223ca1fdc907016a25842da807f08720fec19c891905ca257c8578583051610a428c8e9b1d620af415f8e2e85cb10e41aa80b50cca1d5c434894304a223cc00982e487f710a421c8355016a10fc1fd895f0eae250c25b858287f710e405a85cc86ab02d41aa82511a4e23b44df892923ee253448c833907f6257c208843f0b9b12fc2c1441186aa0944476894d0b9a237405a85b512c207dc6938929137e246419c83fb12be42bc208894309021b342e98e45101d104628884c91d9a2024517880d144e20cc441872108221bcc6b687e08b9b02d41aa825111da25346938a830902250c0b2858287f70d5412888ed129a19945db89bf15da07dc4b689191a4e24a419c91f70dc6153c49b84b710810d5605a88f307f60d5410a825d0b6a258447990cb120e23742e6895f0dc6153c3b7cf7b126d0d5647983fb06aa253448380b512c21a4c47c89bf1252246419c8a9312be199436484810ede250a549c8f307f60d544a6869311f224a44df89190672241c05a8961152612044a1900d137a3b32549c69311e60fec05a90cb120e25842da8ac911ba179610b85cc87f702d44b0869300fe0b9c1318d2311da24a48fb894d07f642bc4df891906722a4c9f885f3118a003c6f080390bc92a4e4af892912864b8c7668a318a222024517880d144e29944198c6318c230021fdc6e304c61a4c76585d3220a348c49488ed129a246419c8665193240a42a7860f096a24dc61983fa8a8f03145e68936816b02d44af8f0d0a8d274e16887410b8618bc8a680248a8f333c2a380b512be199448386df006624dc21689d30c1e1c3c1438a31206623cc7498a338e4a2372518c547016a257c36f86650d260944688901505b6170c3a049d38a8e02d44af86651aae2edc3f68aed129a2464019893713a607dc6938d2512da24a4597820693a7151c05a895f0cca2edc6ab87ed15da26864a68033126e10b48198b6e8fdb17ac6888354816b00cc49b86d70dd6151c2168693016a12045648a1b241a23744a687ed120e265c441883f108a094484e86cc908b40cc3c847ed89021a4c1318e6927e204e432385f10be62efc7a3800f1c423dda05ac547006624dc4a184bb016a241c1318ffd11da24a44a68c0b1106203410389a107f50d563498a1b2886199c2f5847b158e0d5205ac943006624dc25d86d7016a085412e87ec816b250c422854700661a4c47c80b5125126fe24189a18be21b3247cc66908f61b2205ac6eb087202d2422c033126e12ec36b854704a2349c4948845090623b44a683fb02ca2034a2d88dc91db1a4c3338fb4908b151c693892904a200cc49b84bb0dae1a4c5648a1b0d9a23742f88b1315260fea2a3c033126e1a4c3a9874b0ea2241c4af89430dae12ec476854704a2211480085d3129a059446e8b1319be303a2a3c93712be250c25d86d7016a23e44418887156e20dc47990330976141c36b8ecf00ca151a47ccb130de62374143825d1ea5151e66588c5043e19a429f81190a8e003c58b87ec8a8f02a45c7803905fe237205ac8f3206624dc4af89430976141c21689291126205c4198ecf0a8e144c797853f0a7601941af8119081a02d45bc833506ba323485e40b58dae20243f8849109260f0405a48ed806624dc3a5895f0ea2250c25d85070dae1d4c483842d0d26120c36086bd08f624644948845206623cc449881710660d742898f2f1a862de440487f1016a124a449c929126e42044af48458dce40540e382db02b6083403880732246009485f914f0b8d1fb65e288dc8edf2e6c2e7c0c5126d173606a828b0edd172608a90b286d30da42dac68712c10da681d85cd0d0225741b48f43120e19ec9b890330b6a443c7b4847d0b910da6340895d06d240ca2e6c68112ba00cc49b867b118a1734324864d0cca19a4837895f125240cc25f90350b9e22b45868a311665173e2f88251041a01c403991231e7d1736340895d0b9a11dc2da45cd918a1a044ae85f1006624a48198ca7120e16d4241847d115a250c11b85c927de28ca2e4c033126e250c2838929096e22b409390330d0225743a586c11776))) (q (ReplayFast.packedGroup 6 0xda4009895500fe02342fb8d8910ce4fc44af8929071e06ec4a1822b95aa28c403588331ace0c0c8b9853e811b0074131848320de30b44b085190026255446e808d118a1b6c1b4894d0bb24702103c01d04c6120c8378c2d12c22374024848f00261b2c72385d31ca2250a024c01d0906012434a8263185a1d4c16886470c9a082c9818741189e10248204049a05625340098955009223142ec8483003a098c34a8a3712be1b5c1b489610a3247020ddc9431252357c05ac893102d0126815894d003a004c588910f12860504494401d86d2120c0098907003a012405a88f30d2a50cc887906f1252017c1458937027f1b5c2158e231d6102d609f893703ee012405a906f26e21a440d5c31312c102d605a801d027e24dc36b890705163a8a09fc04927f60074375890706d2120c009803300be258409f8762816b01249fd801d0dd6241c1b48483002602bc4b08763016a24dc02f813f8cd24acc6df88dd00722ee205ac01d00924fec0578961096a241c1b48483097e24a433493710ca610b47b8922c815f00cc3a889370976250a024c01d120e0da424180af11e602d40198691126e1b5c02484b5097e24a41cd88dd051610b47494049918a007448380af11e6012415c80b5006624dc36b86e70d220da40b288dd038604fc494842b1c46324c7584165843e2f12024c01d015e23cc483836900922374145883c8093007405a8033126e1b5c34880af11e6231448383690906004c4aa866b04ba070c2ab86cb1286174c25d81651ec207bc176804882cb070c0198017077e059414381ef0093012487d4165843e1bcc4418889173a1dd42d685b705ee0fcc5a2413f8cd609740e193f500ae21e205ac8c5002602bc4798907043e00741b4896125ce02d433385f70196237412e93f51742219c328834f1252017c2d189370c1e31ca065c7c31e6102d60578961118a004c4aa88f3120e253474f8850815f231400e902b015e237405a8251019604be373901505b61d44981878b0a5a14ac82040cb929a241c145801312aa17642e68960816b02bc46e801d0dd6094434a88c5120e004c4a180b5126e00cc223805e816b08ac14586d709762f1a057d02b129a094434a848300262a8c0578937016a05944a140b58026007437582510d2a120c55180af126e19ac4628955205625342ec83690aae258428c8a9b1a6502be175805e815b258447992e717524c5a00ec95f0cca241c1b484830026255439288dd003a47dc02f8937015a4fec9e788b711e624444b0944f0d22174c0fd40ad80261c9446e801d00be24dc8fb89290cca241c1b489550e961d5c4b08943238a1b6c6b380ad11e650bc98b40ad9e6e12dc1b4848306f21a54128943320561b2c462894d0ba6475c19d8db908262ddc41988311022289c065401d8cca120c009801d0d2a09446938d630d961d2c2e991c506d2333c8e0401d803a25340e6890709060de4009895500fe23cc05693fb0b262dd42ec8937085a07ec4ef8f7e815b1d2c4b092e70edd007648383690906004c4aa891d0bee40ac6d28d5915ba23cc9738961238a2e9c42a401386aa02d400e880f139a02b4009866908f6332c057895f0ec6098c809900102a502be0568943002602bc665847b0cd210e405a801d10122acc1aa85b50d261d64208894d10821b8c4798251038e21a4007813f00ca01c450790bf085e1ce2009c0b5015a47144a1801d145e20cc4048ab3144e20341aa896100fe24a48fb8d5f03562374097895f0eb20b9448389191d2e004c49b84b715b63bc2097cab31abe220c51386d318c613245478a651c9a04ba0d5c0ad128602d44b0801d10122acc4948d5f23ee47145178833144e20341aa807f0cd62c5c48c8e970e4a257c857876325c6318c54782e7025f14fc07e8786815b0074406880f139a0d543ae84810eae257c056812f0cd637f431c8b1702a73ecc4a6412f9252241c44180b511ba0a2c7588582815b0d543ab895f09021d7405688dd0fc210444a640ad999619a400e8809156602d44b08693162e09744bd8057001e24dc0d580ac803b0d5405a8693003a41bc46e8b1704ba054c24087571bfa1b2c746895f215e25342e9800f025e015c33e8bc1038215941788df9050e0cd466f81ba825f007483788dd162e09740a984811d1a003c6fe894d123224a48fb8339088600e405880ad025e34bc03e81c510f1054e00e8355016a250c057892902a62534519895f0ec60d7476641ab80ca3b8a0a9c153003a250c057892920de237458b89190672081c5bc8937018a4b8a0a9c01d128602bc8fb892920de237458b891904ba0d548008e8d129a003c19c8b7908864b8c01c87591c62005415a8a6a815f237412e906f162e1a4c23d8ccb12f640040078937129a059433e401d86aa06ac17382630eb21d741fd866908f621c4800801d0cba15ec85f8417009628f200ec47b20022534665887115da003c4af88c50cd21a4c365801d02a60dec800894d016a47144a1853f0e160464057437b9e9620d20a9c94312be12d425d8937085e4f1c22c40afa002253405a91c50b6a02c4057803900ca11ac50784270dd21ce42c38a2b11e5007623d9001129a332c462887115da2464007895f016a16d44b08669238a250c857807f0e16154c419888f06f6046407c801d0162086401c81d70f92220c0a945539996) (q (ReplayFast.packedGroup 6 0x3ff44b08013000e10b40b1416584c605920b1c5d3123225542228e9f155902be7fe896104c6007423d80071232004c4aa87591c1a1b346678e9f126e174c2d7401d88f6001c48c801312aa058ca07801d12be4c9449b80af1ffa206c4b040af803a257c0b188c5020a237402488f308f6001c48c801312aa02bc3eb89dd237a42a2057c90711e6231410c89550d1a19a47988fd50dc6432c7bf874b092a409200ec41708f619a400e80390401007600e810511ba01244798163118a08640098955000e503c34680af0d223ff4483828b03aa1f2c3e289dd13463cc437382b91b1a1d020b2c1390dda2a644b540af8cd211ec00e804911e6004c4aa868d020a23744b08bb9120e348c3298459096a193c131882302c61bac22288c50432001c007940f276a076437687c112d500760b1801d020a2374003800f00262554a078417009223cc346847b02ca1afc35580af12c23a4401c818117723744483418192c2250c0138e50815f059435f86eb088a041446e800702c6003c02488f30cd228247fe80af080e241c01c82fe82cb1bac222810511ba11ec33480071232004c4aa8165006616747fe80af045624da0b2c1630dd61114462800700262554a07810511ba012447989610fe6241c3ae93b4803b1bac222810511ba0124479801312aa2314003940f0d1a11ec48c894d0c06060400e890706fe059479880af2195060610c86690d8a194c1b18b5c82c70124479847b0cd2001c48c801312aa058c22c888d08be12d401c82cf0302390434882e50356257a172c36312c213bc99291c5126e10b436d8f32830319a423d816308b22234167845f007212d402481ab12be4c940c0893683571bac22281aa859f11ec33485f9291619445a18cdd0b45071601989368357041446e804911e6007417f890682c7099402488f3020a237400989550d1a11ec33484270ca610bc3648c7d126e06044af86d702c60074057890727ce25820c0c7590e9606aa0b1c10511ba012436b801d108a516c4834105809211ec334800700ae01f40828201000e012403e810500ae097423d89190026255419a81630cc219544118f71145a0f7c0c081eb050e1c1c4af93e518fa25320c0c1450302222c00d416384ba11ec33483b91e8205140018325068e2eac00d410588f619a400081c50866105c7138f7102920f7c1ab407d80ae097423d8669001e222c5e08b8f020a058c03e867d038a0d4c7a08acd03e1058e5c7825d08f62f04082841700f9012623d86690092105c0b188dd00ae0806672845e82c711ec334869504a21b2c2e98d2700262554345816304021d7451b91c51e7508060b18961000e2464009895506c61a2c024847b0cd21a5412886cb0ba6349c10093b3126e14649218d6312c2004c69942018ec647149928937037710b476c41639a4e094423d8669000e2464009895500661d2c6168a09126e257c48389430dae02bc100404988f619a434a82510d96349c003891900262554024859f254a24dc0b1895f0dae05b446e81bb185a2824057822b920e250c100cb131946438a0ddc66908f61a5412886cb0092004c00392a5126e10b42e98961035f146476c416d80ae49aa0b1c47b0cd21a5412886cb009216342cf8599038e112488440498026001c23d86690d2a094436585d31a4e246402487570e9647142e78955011b1a2c21682008093001c009847b0cd21a5412886cb0c06349c48c895512be01240198c2d141202bc49b890712860b3c36b90e324da2372024c94d0026001c19a891912aa25849068e9f155d007600e804912be3ff40098955129a001c48c85d727e206c44a140499ffa25840098955129a001c48c85d708f61d645ba8e9f0b5e24da00ecffd0b6a004c4aa894d000e24642eb84cf126e10b45e588491a95001e009848306d200741318007126e00cc02f8669199e012447986951a561b2c2e991c52381012600e8007126e004c02f866904c6219c4a6808d11ba2554217848303ee01240b388c50bfa4dc432a864f0012058ca2f93bf02da51fa0b3c2190bb22eba024c01d000e24dc009805f011a23746678048811b10bc3348263140225ec02b82a926b9012600e82630026001c49b805f10ce2534019896106d20de44aa807f009200a44624049911e21243e987b904321764172862d01fe36ea003c01d04c60b9c1b4848306f2004c4aa807f009223cc0468007185a258436d81af0b26201410c894d085a2f2c0b341af803a098c241807f0026255402488f3011a001c61689610db6123c17383690eb21d744af89430a1612ec0d7894d1b4617dc4338651125206ec8fb822a835f00743ac895f011a098c241807f0026255402488f3000e30b44b086db05ce0da417588c5043217640b38a7d149e1f1c21d8e750c19059e2ec87b90fa62124447816701fe18b40d742eb802625542bf801d0eb2257c3ae89430976098c241807f009223cc0468007185a258436d81cd06d217f49b886550c9e10b47bd8bcb0f220ae4447882528fe0c3c737400786d20de4323864d0cce1994334894d12be24a436b842b097e2f2c3c890610f72223c41288830c2e3ac46e082870f061df400382e5118a164c58887530e02250a172c2190bb205a2103c2970f2650a4894831e811b0074131848320de30b44b082070a3210b432886db11ba0124479848f05ce) (ReplayFast.packedGroup 6 0xf1c1f4841301a204a43db8806815f001c4ae868100a211e4494806110d62acc08288f323ee144c0578875106e21b43e38a2f14fa032c1bc853905ce01fc8e280e5028223742658163098e237437582e70525058e3408d990a7e14ec09483e90f5e1fe41b34141800e2574037825503862314572803900a62e0425a8ff70c1e295c6eb894c81cb0414479806110d6014423c8929000e2574559868123ee144c0578875106e21cc3de886d145e0de4173807f01ca050446e806f118a17743bc41418a72471426587890f0e200c6c58f72820b001c4ae868100a211e4494806110d62acc0b18065144e14e40a0810512c247141628f0502b205ee6098954820b0924032810482830924003895d0d02014423c892900c221ac559816300ca289c0a080ca82c714e46af837d141d05060a0869b14c105060a086df0e9e0b4434c82091f7a1d020a0cd6112a901c6328865f1ecd01860658051000e257467789790ba6085405788f300c201bc33881c1055a231470381ed0bc617744a689550aee052c04e40618a72001c4ae805108f2032c03091c512c225e405788f3042a24a467785d311ba350446280710ca21a6c4b4943b013a04cc0a08c95192e1f9a0a0c00712aa257434080651fb101c6028800712ba350446280090a7211e40658061238a25844bc80af11e6085467785d323ee298403980710b0a056452290bf17de0092030c00712ba25e405788f3042a1b7c3a782d10d322ba43a08e3d081207040e483d103be23740968d41071a231415880611929032e02884791252001c4ae8681019600cc49b88930a0e205c4368d5512f2019410a80af11e6041634c8a60819714e4028847925c611144af91f71252001c4ae82e70d0201fc4b091c50ebe02044bc8215015e23cc065880910fa20c422086f30a7e00e40e78287023223745a781eb063201bc07ec1a12251032e5138ab314ca1c846af80fd02f502be003895d044e0874462806f11b90206340808080a3001c29c8919090a014400982e725ba2314003895d044e179c3548875106e21ac4d18a2710da1f1c21c853911ba02bc4b091c5019502be2f38033126e3954216897c810b1b7c02b8fe904aa442c8618c5880272464003895d010a25548de8012810b23cc34d82491232001c4ae88c50bce14e43408cef010a21ac4b08ab30066283c056c06514c10216288869b04922464003895d118a179c3408cef10d62acc530806500e2320423780ad217e18941af8084815b15dc003895d19de21ac55985110d36092429c8681190211ac2378a0f0c4a109c1af85c705f23224530807300e2344a028c0070a72121402480af0a7202b48e28961009210e4003895d05ce4b7446e821d00a221b443588750f8e289c4d1883701971b5436c800712ba237403f81d701960364068853e819701143ca87990f121ec40948a80815b012448c800712ba14e43408033126e10b428380ad12be111425d80af00a221b4435887514ea208455988370926283c29f8d170f5236ca028c95d19de25e43dd821d0aee23740288042815f3c2447940ad8066001c4ae8f450dbe1d3c05680af1caa2374479821d12f224dc05ac42d0d022c6a057c69704be274c57f40ad80ba442a024c919237a001c4ae89550027176c3408a24800f01240038919015a1204009805f12aa24a44a1893706c6256c40b868b10bd02b6009804900be24dc49480af015a23cc4b680b5166a05044a640b5815e02b4479825101962584009804900be24dc4b6850b125212dc0038919016a255400783631f9e2ad455b8039106a386c05840ad8196258405780130092017c49b8929000e24644aa81f7020a1d6497380ac820b032c4b080b5009224a4009805f126e10ac08286cd042a098c4888906820b004c024805f126e032c4b089290856001c2e981ae819702bc33280491252004c02f893708562554348874b0d8a34943648e411592174c479826303f502d605786650026255434685b511e61d2c69240af802640ec05780130092017c49b8929000e24644aa80b5102e21241b1930b1f9e256c282896112861a442ce87510c8e199c39f894d0c4a50da05ac0130092017c44940af809224a40038919002625541b1868b015e174c02f893712be12fc222842b27be253433380b50aae39a43a888dd01961f4c42481051a4a23ca082c90712aa3cc42dc82b90c4a1e2a065c68b1ddd02d602480071232004c4aa868b00be24dc4a180b521c502be4af80130092017c49b8929000e24644aa89610b6a0d8c4e19081102d02b628c94511da1012602488f300262554346810511ba02bc48380ad126e00cc9738961042e058c065895e82c7173c056c10511ba012447980af120e085c00989550d1a11ec33481630356250c2ce89610db602b20d5c163020a237402488f3015e241c23d8669000e2464009895521c6205c55b8a4f11222b6c4b0944f0e96257c22284bb1625058e0578907003a0cd408288dd08f619a42e9816312c21a440d585f91c8225343a5856912bd06ae462804911e6001c48c801312aa0d8c216868d211651720c0c56f0aea14ac20f4163815e041402480130db6241c479871911ba085c4aa868d015b146405640af815e058c7fe93f1238a001c48c801312aa0d8c4b0804911e61a34a3b8d3282c702bc00e801302c630e449b4163815e)))) (q (q (ReplayFast.packedGroup 6 0x4c0c0d4817f004a0ff46678cdf1cfe15aa0bfc021046101b63a8817f26061d44348816b0d92167409b881b0b1a180c130806d004222620bfc7510d2205ac364859d026e206c296873d0b1a180c130817f03021d44348816b0d92167409b8603049e163440787510d2205ac364859d026e180c127858d199e174c4a685b7241a067419a860c833b46a46f741818066109c437845d08b2427c8c5818082ff04dc40d8d770a5a1d44348816b0d921674301824f235205fc66781a30e7a08542e9894d096a0be4906861d12be4f64278819d050e1bdc441883f0f92160446e83350f22367c0ea42f9806613d462b82a51f8e09f416ec001135d04de3a8869102d60be4364813710360b746bb86310e6a1cf4295852d00660d0418485571eb6070c13e82851ec20a848a08001083a15d41bb8ccc86830d0417c813710360b7439a873d11ba1d440b5859d0aae070c13e829f054213c41cb8df286830734184c7510d2205ac17c86c90fe604dc09782fd800e099a17cc81b05ba35dc3188ccf0e6a1cf438c864d0cd21994818903b136e483464989c6826f206c16e8d770c62333c39a873d129a05ac3a880330e32514c09b864d0cd21994818903b136e4834649879111061bdc0d0932f05f104de37e881b05ba35dc318816b039e46a43a886910d9216742e98e6928a6391c66781a30e6a1cf4296862500661c64906861d0016152433089af05fa0c2400b813726590c260008fdf0e8e09ec20e8341050e0c242ba83a108be12d41af89b70f1e2c644ee887d0dee38122a4c27d050a0a6c00080350fdd0b763a8869115ae05ac3a882dd13d60b7c20d80070ae50b763a8869105b90e5e2a483970c19206e348875110231b9c5aa89e90e7d04be3a886e705b604bc29882510a5a14ac1c442e59c06220a16ec6e70e8505ae408871908e626dc23e84810ea21a4437387f905ba0b6c6bb873f0c4a05ac4a6895512324a5c60b943682d7206c3a886e70d22204416e8d770e7e0b7c01283fd05b60b2c3fc82b90e3211cc4db847d09022d241728e0102d5206e40882db0ff21c6423989b7103621248d48eb29037204416f82dd004a1d4437386911aee1cfc31283fd05b61fe415c847d090211cc4aa8929115a24644798771167650dc46288dd1c022532408c47308fa12043a886910dce1fe45aa93031c5214ac1c4880f8dce4c0c2828719136e06bc40e80331b090e2637381c70712434a403d3cb1136089446640e79bfe008c00f8b6901ce0c8469f48058ea219e46bb93028ff31d443738187141635da3f9c47d0bfa16723f0c5f315211f5e441889119621e0228dc42d0a36019c235446584b211923e5d3810de51f1615f8cae8f87090c7a047c181364eca3dec4c51969061627881848f73110401c81748f6f421c01b47b1885a2b4a3d4c68719551e660618c748f2b33245ab478b85160c6a308c611127d1df6214897c8ef3148c7e5476f83824bc2392c05726d91c2e14b8f6d047e0b14530827b0217475408580008e03194c32293b08df7194469446ed947225e2095c5db167d03e607c812a8dab17bc3a2421d93c625e207fc21d01fd1afe15e8c1a8a3f147c15f87208d570a2c758468d8d0225e4840886c8d171d5c780467d84a221a2320c66908e62932316d0e108bd185e0e086690d262bf4331460da1c211622f1c47b1fbd173e33484771a3d1736840888e829b0ea41d283f906a250fc210814d0b4d171648e8a188b7315e496b45b78ea21a4436f8dc28b5f141c5c390e28b3f2fec4f645998eae13bc23986690ca6193c22c871115963fe22c9c257220d120e2418a148b1b1a443a890448b0f19a423d86ca8b0b10ac6e345838272092418e433b9566289c19d8641196115be0ac869b0172084a2b4d11b03e515962f18cee8aa717844e789a68a674384638451784be45fa01ec4d3007a2e02082c97910da293c2688105079a30d2289cfc518861dfc7698e7713fd133e7e189aa89970afc62f44c78a2e03e429f411d8a2e047224fcd770e8511262bd91ce88874b5c230443588ea10ce22e80c70095107e3a586df1cd5105e8708662882342c44d644078a2217121fdc68d27cd00be019802e87d31b64a3a43c78e32212a1cdc7191a650e3e342862c871b1a245dc437fa3fe4c3a1bdc68914b90da68708ce686bb27d441c43578b6a14ca138c10f04e10d56267874486771a3c28940bf817e27da189c1c11c0d0c3e2178a0086071a1c79142ff886a2642063c431160902e64cc9168800702e400140bf817e000a025c04b000500ae0158002806b00d4001402d805a000a018c0310005000600080c680f3000403c42f9917e12fc45e42ed8d46177446242eb8012260a172c8e1125a23dc59d88b0859f001c0e442b1897608ae2168bd88433001c4564201897e2df20fdc49f12cd077e64388cc839f1d4c50e41c99776241a0b5c16b121506be8d49299252211ac3fe8069114106ae531889f11720894472416382c625820d0d193124d03f618f80fd0631058e68a89368283355c8098762817702ec001412988522992082c42917fe25e2072c13908fe15b2065c5390a0e07148e240af8d023c4a030c6df1fd20f8c65d405180a211e48fb892906f2001c4ae82e70d0201fc030886d10d621d45178ab3106e04144798513015e00cc49b8507096e2ddca118b670a7e) (q (ReplayFast.packedGroup 6 0x19044a186eb11060a5c0e1819303de0c2422889370a06322a056c2190e32019c74f86930182241c32089430cd216d466788dd03ba23cc056883511061e0408e84bb126e1ba40e3842f171615ca056cccf00ce3a7c10c87190b6a1a4c06089070c82250c8e288dd03ba23cc0678871107e2adc1a0835f015a11ba1a0ce9f00ce18942e58d3102b2054a0eec7d704361f52067c2190e3216d410a824b086e23ca060c71905ce030446e8067019e2ce497388f30cd23a7c34986cb042a16d410c806903ba05fc49b41dd8e321bac17386691d3e1a4c03380cf0d8a1d8c36580c111ba284c0ee80d595fa0c22067c7190182237417386eb0432019c23989430ec627d49f788f281830b9c3758007039a033c23980c10391033e17386690e3216d474f869300ce1b2c067824f11e64b9c2f240cf85ce19a40338e9f0d261b2c06089370e321bac3628763043208b414581cd0c5616d40038625199e099c1a08d3106be10b428c87a9102e2adc527882101aa033c66b417594c23be48a4406786fa3a7c2a3817500ce241c38c85eb129a174c66785b516de183c64c4169858a35aa033c547070605d41be8e9f0d260ddc1be82191286049c74f85f1123205d406289370a1617cc4628237000a18ac30180670f1205a43df8837098105a61be82191d3e17cc46285f11232001411b85d302d1180e6e78ee28a8f05d4062842d126d13060918d4487070e0c343837c87070df44948e9f0bd625342f885f302ea03142e98ccf043224dc4628919179637c400283390ffe184c2a38b99070613046dc458f843224dc2c7894286fb0df40ba862512c2107c15c806d018a0b542d7c219126e250c46e858f91e62e54372458d885a2dba2c0cc591eaa0654417437d8c4a25840ba82db083d023648c8955011a24da0bac58106fa021e10c858d1232163c2f988c5000a16044af85eb129a18742e98ccf035a1f042b9894311e627d41128069120e2c7c421883f0f4a1f5c04388dd0072070c0ba458192be18942d782c30b5e163c2f5920d0d26174c4a68961043224dc2c08b1f107627344d18885156630d425f89291a56180c479871b17c9180e10c8d2b08e623cc723863511b916064a68943097616022dbc4731c8d16be4af89070b1e17ac2db806d129a174c2c685f3241a333c10c8919118a24dc4b08237000a38fc315906900da16d44b08219186a426c26284c30f0a1da43bf879b131e14ac08d85af112116de2c785eb241a08644af8937120e250c0938c8b0976221c41b80cb0a7d16be3d180468b1f08642c689191d3e2584036894312be00cc49b84bb12aa163c48381270b5d1676373872a8b1f3a7c4b08625058516362f88e9f12c201b44a1895f006624dc25d85f7129a48342e98ccf18211606906896112be2c7c4c58c348aeb185c7f3457380522314062895f241a00cc4b0842f0cd2253437487390ae6030446e8fe70c2e1f344aa4573838e1ba4062895f199e00cc2da8961058a15cc2bd858e8ae723144aa8e9f0bb2320a2abc5eb1a5909ae01c8049850e08c2009c0131e120122009c26b126e2464003895d049207dc462800f0026179c4a1813908ea4acc05888dd00720b1442d8233050e4982135c919000e2574340824903ee10b413588c5001e004c2f3894319de04e423a8b7b10d509ae003895d123210b41358f0912a909ae5c9826b0ff905568a2802526f605549a645498bea2c0a07ec671055a03f40f6452d84aa220224fc6970eaa2efc24f452b8a3e1e2473b8dda868314ac1a0895e8a571a541bbc0070eae1b8c6e14341929a333c10c84730cd23724483822d00da337c5a68883107e1f242c483350682326c22f43418b6a109c3c840c1839a001c0d686e90cd2264c0d68669006610bc37489070432250c1a08739018223ca1a0c9430dd600cc4b081ad088a241c10c80070cbe14ac1bb803906820e34479452b8432250c09380330dd6111429584b51626221c41b8943238a14fa295c1cd000e361c0d68669085e11841939086872f2bb40d843778cbe06b4334842f0dd244ac374828b096a2c4c14288890572412a1a0c6e9051607346c3828505720b6416b8cd3004a1fac70c8a4f1cf107c60ea814b0ce6379c22f81ef0696446a0eac67303e207540f542e38a0e1444171414d86a217dc23b814c86131ba40d68693085e19a433142f98cd62c5a15ac9af0df108c60e086ae83ab197c585911a835306a40d1cc590566068a0d4d0e10cee3fdc52b8059056a11842d0834b0ad1068e33b84f918b2295c0a581a303e6197c88d834b0b55068e62c814b09f2295c33b84550345022e33b86e3092a070c0458c5909ca1c0c0a58b4b03e6068e2dc85aa8117070c3718677092a43847fb8a570c321d9402c8b5f040a022c77b419d8d02141c6bf8ece830312dc5c4417f97e63b8a0b5c9370432382c46e41379d0e2242097c2b904f501b6003875102d601b450d895500da05ac333859d0bee2464036816b0cce16742fc85f70ba61d4450d8691006604bc40888eb0c4a2654427881d252d01b63fc806d0ea21a440b5866b0d92096c2ce81370c0501b63738137103605ac3a8806d0c6218bc4028d7702fe0092036c81b00da193433490312076060439e8ccf19be324c0ce88830de106766678719136e1e420c0c71900da19a44db903b206204dc40d816b0ea2) (ReplayFast.packedGroup 6 0x33fc8ec8891101a237410c8b33125111ae074896102c617dc3338a2112be2374100c219125224dc10088f2809b199c1a7834503ea006c026823082c7058c0748961012206b4343895f08d62372234c5190f15058e0d680e9000e17dc0bf8162881b14644b94163a5ce058a1d1c41d069e0ea20bfd3ef1a3a2ce2074c9610bee0b540d68091199e05fc074800702760e8c20689311246235c4f081370605103649484b7126d0e8e67f886f00160e8c4988923114e235c18189bd16650e8e343871d137a1c744488895156e20dc29f853b08d210341af83a3066a10fc40540e982fe06b42fb866712c21d6464c8d6b053a128c6678a210c36295c15c80e9012233fc63587271b6a22441318ee082ff17dc3ab8af102fd151e0e08eb9223514ae02b8f4108be0d347b044c184ba19ac02f830f00ae2ac47a044bd80ae07c2135ceb104d63aba25cc039046111b61a592d6886f012c22e420788fa29fc32a825728520a5c10389db24ee04c409c93e31e72009426d863e82ff11f421b8f0102fe017c9d98a1306864b5c003944c82ff01b44b0806d08fa10dc36286950cf61b3410a821925ce23cc49b806902fd10de03686490c9a001c21b830912c202442da866520de19a44af846b920e24a449b828b097e0c6e28c831a886f1994837866900be24a4456890712be0a2c49b8eb1152a2c3a1ffcb7500bd0e0e8ef827c86fb008c00f853686e306b485843578eba2f8a1a0c91d0b8a05346d1876285c313bc3ab864f1b1e1c0213cc25b18f905362e288670ec6095c130800b029908ae3ac8257055a0c5c18f81071e3204f20eec2f900f901d61258693217a424c1b5914522d24b0c1068075004906261709142812b1a4c4d887e102b20624243865f012a2daa0e4c2510b0d06263498de90fc205641278b030cbe082c0c88ec4815b00fc71c4067812225840338625015a00cc036800705860722033c09112c200cc49b806d1286333c3128067015a257c25d82190312241c09381dd0a0e10b429f8833149e208424884930c1202cc7f286f483bb019c04889610312241c31280ad12be00cc49b806d03b3250c25d8219045623ca0d2d081125106263358257280502b616a841f057201b401988dd05b6163a048c0670e323a7c34982190b6a01244af80c5126e024447980690a3210b4235881f0fb602b449483ff1286167c4838acf11ba18d415c8d6a815b01244af80c5126e146438c85b5085a086404888f300d211ac40f87db0cca3a7c3498067015a250c345875712321b1c0c48215118a001469d82d5007e23720c4c693140a29541ab40ad8092257c06289370a321c642da842d04320244479806908d6205c5178e9f0d26019c5ef816b159e241a048c04912be031449b87190b6a086474f869300ce333c511890701220ffc4a181270a1602b40c482b915121c820c4c0ad0092257c10c80c5126e019c74f86931446241c04883ff12861b8c2858127199e14fc4198821038e10b469c8492815b1c642da804912be031449b80671d3e1a4c511890701220ffc4a18ccf097a12e4056852b0efd02b674f8891156e1a4c033804912be02441ff8943018a24dc25c84bd0092257c06289370c5608642168d69135502460338e9f0d2601244af8a23120e0b5446e804912be031449b89290856086474f80670a3202448a889428123199400386930d161d5c363824f072a1702024c0911252086402488dd015a23cc0d68201126d02b6056824b012224a410c804911ba00fc74f8693035a298449b80651d5e04764048ab31dc502b604889290432012446e803f199e241c145822d035a24dc25f81d88093024438c8007009202b4060d2e7035a058a056c6251d3e1a4c03380c10aee301c024866b0122001c6db82570d9602b488d90cf02ba007c2aa81a5163a187a060c219009223cc034809112521bac90681ad126e3b8c651909a8093024402486eb241a019c4948e9f0c4a03042e581591fce00e469080cf835a24da060c0071d3e02448fb80490dd64834060894d00ce2ce412281c127de19ac494835f1fb6250c3ae847d123200341b88339004609e443c8aed00722ca2060c94d00ce09140e0866b12523a7c34986250af629e41b587e123ee24645768879007238e2024c0670cd6024437580071d3e1894698857706be012419085030b46496c7b28231050e32840d68883126e2adc3d4404981221c6433580670dd603048fb8b3927de1d8c2ae85511d3e1894698835f0d2630c449485b5023a296c8e78049019d047674f8577012224a40338ccf057206b449b84bf1f563b42067c06523aa11b42558817126e293c75840c19d3e1a4c31280670aee41c459c81c127de19ac0488929000e36dc4a180ad0182276c17d8a3f00ea2b8c24340c18e3216d401c91cf147e0ae492740ad9d3e1894698800706d6121a048c6eb0e3216d40038e9f0d26019c31286690182241c32091c5015a095c52588710d9600340678ab7023a23cc0e08189123e43840ee8d310aee024452f814b06be1684a40846f08c2019496b836f0edd077600380ad1d3e019c34980c1120e190412b80cf156e04744798871001a292c0c48153907e054a08ec2190e32471433485b51d3e1a4c033862500d233dc507835f0b8e29e4698865f00524b5c43c40cf8cd2019c74f86930182241c05682570d96))) (q (q (ReplayFast.packedGroup 6 0x144490684770c9e119c00c87930caa194c26088ad0b3e241c12b81f520f64d7c25a831f88b20d0c96b401d8d26191405286550ca21f540628561003a183c0cd8199032a257c18f91e303e61acc2369188863f193c32a82830d221a4c46e8067199e258433d864f0caa194c322827d0572476c42b887d096a265c48383f51b0e31e422e86ad0d6a0c7a1fac69112c219ec0338857096a194c322847b08ba065e0638736803b15843ea86930c8a029432786550ca619441fa814b032e1fe42d186b108be0a0c00e8d868ff315843ea86510c8a0fd40cb864f0caa0a0c3498645014a1f541a590868ac31f543498645014a43943278561230e0d4c1a580bb003515863ea85610d26191405290e50d22193c32a86531ce2116423d8c451b0e489c70c8d65004915863498645014a439432786530ff21584258918707ae30da2b0c6930c8a0294872864f0ca6194463b86b10d6a1ff48e98e711c761cdc2b08ced09511ff632a864506a616847af47f98d261914052864f0ca21fe46449187069602ec52f47f98ca619143288fd70b451fbe5cf94368fc323ec2cf88a08fab03143488693128600a41cb895e8f271a5447945df8bbe265239ac4db0149196e4928d471181161e66f86a10ddd150623f8f568a5b0d8c98390c90d45118e0878dea86fb10ac057430fa2d609ea163cf65239d0aa62ee89548373446c0dc422783d215e40a740df81fa037a0dcc1e90c1903f614b81c305962faa06fc0df01fa11e418782a90cb503f68fb822712c21b6460e40e598c6303206fc0e5044e03f415480df08f2196a06fc2a904aa21bc4bc837d10da21ac0e18191145e208451381eb01be1e4c01c84630766250c323852c81fb0394113806f0d0203f44bc837d10da06e41638d5d11250df667f82550d0221bc4bc886d10d628bc513837d03862b94231893d26861c82296c681170239bc49044639292150459b437d8d021a7c858875f12c21c8415c8297062d03f633b847900ae1cd4730834d0c590396113806f027211fc2c380fd0fc200641df841d0faa0394282837d0372118c39a852c88c742c412a81cd05ce1a044bc886b144e0a5c4af83150fde0ae439084628fe724dc25f89288fdf25e44368a4f145e42c43f747d581fa1f842c388f3044e13b43ea47ef8de61fbc49440fd8eb603f23f0c47f03ea196c2c388f3044e1f564bc886b216221bc3ea458782721fe423f87f3044e4acc3f081f50ffa161c012841b0ada12d44bc886d149e28bc12a86e90fd6202c01c90af100a2d9c496480b838602ac8ca8282900b12d43ffccdf0ddd161e0fa81c30b0d1fce3fc87f28ffb19c49a447f3827211fc3f081f50fe51fe62928529004a0a5c3f9c2c717651fbe72c82908cb71cd48f040fd855a19c40378255027203f432d87ee81031b4c04047e1883a13742b642278fc2089c479452d827219dc02b91e10a5a0aa408989a90062449a3f7c70f063e06546da4735a236198432680570e691fae33a881281fb04e403782550eb603f23f0c06f11891f6e23a874d09de3e843378e0f08b11f5e6b9814718b10ffe02f84730eae0ffa17cc57905f11f563478b18889307040ac9143048244fc65e844903dd1f362e985a312d11efe00f8021070604323dcc1ad0455105e33484168f4723740de89188ad3068c23083530696384c2b443a3853a193c32a8645205235bc38740ed8272091c23f85fb03660024662943b00e60e8c00d80eb01da2724012841b19f603921dcd0e107711e3e15c90968773015c33b83b9028a449a3c5c1c721e105b633b816c8edf142c9794751868611623a3d0e11b251cfe65c810a8e6b0d0c22f4727a58200da385c1c124cd1c0612982970386478a37bd0e50ac11bd600d84f114ed1abe33287570d8d0266132866900ae3d047b8809908be2eac543463f8d261d8c3034635926e127e758892885a71a5c3aa849f05a618bc9c7461f8c8a3b22169c7410e7e0b4c6bb4617809e11822e4c1d10b9118360f781eb0cea053a301c3431fbe117a2e3c9af050517064dc86e9247a353c25845878dd2030c4e8452d88f214b22b9c1c1047e478a2b0c7b307a212a22aac5a31686188a2a3c57903d1120e02c8a56875f19b41d7446b8d364b0c958820c881b1ba426d80c30a522c2217cc04b08bd081e0cb80eb0035058e0488206818301d40b185f105f205fc060422b8e3a103438f4163809a058c494896100be24dc4af84bf0122257c4b085b5040f41ac4a6416392c2017c074c519126d01d6335807508fa1d74723864f040d01d602680e90be2017c03a82570cd60ab43ac9107090608ac0b1865b15ee024a0b1c2ad01fa07b458e801f225101d607485f100be01344b0837100e903a64b0804d01d2058c2a381ad12c20134906886f0766257c4948c35110620343dc4163999e017c03a40e984ae2b3c3ac910680eb33fc634920d07664bb44af404d92c217dc0b18ccf000e11ac0d6804d00ea03a434a870a81d333fc79391d880eb11f42b0404d82c611ac0d6886f0bee03a44b08091199e199c2b9804d19fe31ac5b0871d06be2ae2026c5f70a8e199c12b8d1b029601344c2807507ba188a235c1ad02c6199c4b0846b0ae624a434385548ae71d7478045558122333c67f85730e3911ae074816308d61d741d9855512c115ce448880d0abb05ac4a14555999e) (ReplayFast.packedGroup 6 0x60c142865f038646242fc828985ea16ac0cd827a830700cc4b0801d0ce610340618021085e1ba415c81150592156c15784b509ca17ac0ab895f23b615e443e872b11ba393448341118dd2030c08a926f0ce610bc1ae82af0e8a10bc33981150dd2030c937818306ba0abc36a845f05b20b242ad82890222041c20684d7070a0c7a1aec6e9085e3ca218fc6730896135c246418381860b6416481150ab61ba493782890ce610bc2278455055e1d142f681830daa003c134937c830719cc37480c30ab6113c0c142af80422d0c2bc815685131ba40a842638c2a1dfa100c945236a141c0198938814b340c463939311e902663a782cb074501d6052895f040201d400e87930d222584349828912622504480842d04c602641fd88d684c71a4400e807519fe0294858820112c21e4c1448901157a223c4108a4f126210b4327865507661bcc13184928513007410080a5055e23fc03a8691216233fc3c9828912c10abe348879312c20af4806888f149e0c7c7bd8099055e11ec34880a5003a42c43c989610ca6191446a8b1319c20e3204cc2af08f6029403a801d0d2a195432986451ee20bc402b809901de117c03e834d0a010c7e3c9869112c240344478a4f112220341578075014a007485883b30de62c4c143831f11aa248412e933126bd0c7e03a8691014a0074858888f149e0ecc379828710de208467f864f0caa314a171c7850f590abe03a8691014a080400e8cff0f26258434a86930cf6251c18f82af114a227c45188a70b9a4032157c06905c62cf415792e4863f1a5403a8691040202944a3801d19fe1e4c4b0869307ea0b8c18f835d11ae1f64480435d86ba0abc48243f58d2a01d43488201014a251c00e90b10f26258434988a5113e22ac453842d057a403425d8abb111e1f84527891d13f10c7e0e680750d22080400e879312c219ec03482e3063e0d747678ab71122101a18fc06912020af459e430d863e1172171c93106ba23fa131c28718a10806052820112bd089623d8263114d0806100822485c310b45e742af885a309a112c69112c201d43498941044a0b9c00e80a5216233fc3c982898cf6098e25d826281cb20d40724263885a3dec5e587910582205c419888f0dca0392100c69112c2007403a8225085a33fc61340a5999e0b5434a867b014a1a4400e807519fe2584349945711221e4c3c8945711222e94131842d200623fa0ffc2891895029600e80750d2a08040ff886f014a16ba131c42d11a902963ac80a50b2507fe100806703fd08063ac82b9074507fe348801d00ea33fc4b0867b20d90296052864f0c8a059627b8c591476186c38740a58c9e19148af901080eb00743c986910cf6029443781ff199e059458880751252086432188dd0f9e50c20b2c69303fe193c0b288590c8a1d740528201096a315c157870f0c1e4f62100c1ff0946059600382e10f2608040b2801d0d22258434a867b100e03a44568069172e4972100c0a51252059400e80a50d22258434a82631276080446a426382ca07fc052801d0d22258434a8263162222d410088c884c7246434889610a32098c00e90b1246d098e0b28691003a02944b086950d26256410088da834308044b041658d2200744b080e90d261a444b0801d05c602940ff8263001e05940e6875d05ce21bc34a864f035e2adc44881a104ae215415c8c8f052e50a48948316834342c449a895903420c320b2c1ff0d2a0592186c8251106124c2d9849085c70b8434880a503fe098c00e886f12c21a5434986550ca22064171879f122e06844a5833916f220245598007035d0b8e328865510320b8434880a503fe098c12b801d10de2584349891901d24c2c40b8a7d145e51cc14b86510caa206400e86450f6a128401c8eaf12650b86052892882cb12040b24263962203020ffc1ff044b007449b41ff920e1a444b0801d014a21bc3c98e35043107c615e80691f622cf446a4167843e336a052c473003a1e4c34889610d2a19ec3298645014a0b840748907252a0af44478a4f03fe23740f88217096a117401c830d02cd07fe052869105c2258434a867b003a03a494a8891174a241c3c981ff139622b20ffc4730d2a1954329864507720974295807c83e30af446e8e4d02cf3dec49d40a5803a1e4c34889610d26166485880a504c2098c0b381f100ce065a0f8c91d118a1e4c10c87711231059e0528261118a029412b869311ba11cc10a879304c622b403489550f2619ec329864503fe1f4c0b3894c814b1a4c3488961003a166405280e900ce11cc3ae86cd0ba642c43c9867b25e6224441f8b9d23f616b48c040a580ce11cc3ae86cd0d2200742cc90b10f26258434a8693123a17e40078165032e02944624197926a384445540a588e61d74366891d0bf21a5400781650d9a174c00e869112c203a448e87930d2a1a4c3298219123238ac8de8069044a001456081f10f42311a00ec6930c8a0294327801d27661cd48c384731426065c03386450d26029400e93b3066a1cd41ff920d129a255455782e312310e9e2cf889a85c7191434980a508ee193c329842283eb0b8c480401d818a257c34889610d26031432280a5003a24744a18511241a019c23b864f08ce00643c986950cf6195432981f511ba0e9c83d90f9096a116422e87dd050507d634889610d26031432280a5123a)) (q (ReplayFast.packedGroup 6 0x181c31f91430be60bec2244231825e250c375843906e213242e68891111e203452786f3050e4cc411845cd88721bac060854f025e11941b88245038225842da80070e42121c15c90011375153e21c805f10de258463484650dd60dc42a7456191a200fc450412f887204bc0674163866a406a097cc6b025e2244375843906e21582097c94312c2142c375812f12c2485c1cd412f9286058c097842b0cce132463585cd0c1e279c2ab45cd8dd610e41b88c8b0b831584441412f92c2142c21586eb08720dc42648809101a1fc44418491092630d437980b3050e1824097863c8b67019c5de87fe8b3313243ff4593944e1fc4737416392c2119463589430992058a2c2ca4f0ffd153e3758d0f07350ffe21c81ac85870b0c3a980750496125c3c58a610812413a1fac2bd07e90e6615e842b211d02b64af83ff00da25843ab807505aa1b8c2a78b4906ee333c49b80ad11e61a2446e894d043224644948339007e1612056c95f05aa0ffc48c8399015a23721ccc07506ee24a2056c95f07fe2d242c98007129a1b8c3ab854f126e10ac1cc860f015a22b22c9c0750ba62bb412786ae8b0f1b8c2a7829d03d515d603a83570bd6039a1ffc95f00ea11f456e85fd118a257c23e86650d16255403685b500ea2b742fb894d07fe333c49b839906ee183c4948cd908562db22b0c42b0f21156e28f898e8a571e7477143eb87d61e2498944c18cd2070c14b81930612333c0338bf1126d0b26334807508ee38920aec359226e0d2c164815c897b0d2c88a44b3859237fa257c52f1ecd12ae1b7869722f112964ba897889431b9c16f8284893719a403a86e903860a5c39585b913b51266070810a892f1b9c29844658196250a231ccff030f1b9c0c34457922618a44a044518076087202ec2ad00ba1c52226c6730c59063632e818c85f3192432e845c85d711641a1804a8323002412c8d7d08c9063633982f880e701cc175418b831606440c644239c320f42206c24d1989024e3878c670125101e3a9806d00ea291c56b8463058507ae03a824b14c20b1439f9148833f1f143c440a18cce01d42fc825b029209e40cf800d0142401c8bd81eb223651942d4819b0692188a1fcd11107490fd634485e487db17dc23b83a4833f05242fc825b0316063c0cf866714de3c745a9945e803f008c00f83d085bb1a5c545938f0e85026636f80330132125c13e827105b90f66339857706a2403a1e3c505095633fa1d9c24f0be6261a1d5c24502963d848f143a586a20e941d483f91f46385488e43a788f6097419643a3918a24642ef8954871b17ec27c8a570fad0e1600c8a0286f707043e1435d84b245da198c1c104824742196d0e109790c7e8708c2085eb43842ba42c98046007c5b442b18eb2099a157c02310990a261ec910f0019085e10b88ce84d3295c62c8616842f0e9c46641fda1c24cda0fdc57b1985077e46285d912a9075602b8259029207520c1c8ad126e0ac4479417382120dea0abc1490c72096c5fe845103a9050e1f691f0822f05242fd8d72822b287c38784f71475044687084608213019c4ae41078c4a3a7c079c69b075502ae0118247228a2aa2054d0e12045023e06d84d480f301a453d401d8dd2030c00e81c3050a04540a8926e803b030c374801d0dd61394062855b22ce12ba00ec173020e055c088840d018610bc374803301e6007428281090226459c03c8117111e293c04785c108b1023e85784b50ffe251c047834308aa02a40558265001d045e0198c6b252a258203cc6e9003a00cc079916718d614144b090af02e61034088842f08f6251c03c87b3096a1ffc43e8a27285901e60838157004210bc24c8c3d08c20abc00a8fde803b1ba406180f30066258400e8173081a04440838157004210bc2ad84b3096a139c61e83310e72105c6358079011e337c0c1847b0286045c15c806710ad060e01990af0ffe21f45138cdf18d62584217845f0072060c4f281f5157e07f446b4183806643fa047cc6b12c24724470894703f6242c47b9097042e11ec448845f0f92275a03cc07908f6023c3b1882281e7030c3749487006610340888173030625c485780c301e6077c28291c90ab612d42c341df830642bc919826919be077a134c8e103f6242c4b3872114522b7a0efc18312e242bc66481df11c625bc48641df92e242bc91983c7212e077c4bc887f10da0a2c52787811201060e91989650402258c4a7927115b22b0a047c097011e117a0b9c2c902ae030c21786e902e612943d941738dd20b2406184e3092d05863098292820f030c08382c92849041e019866f081a19a432686450c9204440618021085e1ba43cc82b9022a0b642ad832d096a42bc083816102e61ffc24d896282e721f48ed896082c300cc87385d0820f19343cc82d90cd200cc919866f081a058433b811101860ae408a81070ab612d422b844d215e05cc4a38cdf0dde220c43e8ba5144e2924547911882e702ac054817304d1055e4d780c3004210bc0ab811518e904463748183022202fc1a585790306044433980c30dd20a140e18289055e49ba144c6e916861b5414442af885e1ba487287b308c239241da89b301d643e415b41838ce6030c21786e90306439493787b3022a0c1423080bf076a006c0758e488307030c21786e903060d2c4d78f290509060e33986e90186) (ReplayFast.packedGroup 6 0x10040b7840304f630ec873441584d217b4339835115ea0dac1fb816f0b95101601d8978880303ac7aa80a887b3141467f86e921ca1272134c5ed0aee438488e8479001619cc1a884d71b620fdc134840107b10fde8708b2106a217b42bb8db1023e330c1fb943e880317b4339835121c2135c2bb8db121a2496c2308e3b19864b5a1ffc6751a350fbe870845908ba0d34027801a87db438433b92d8828f21d441b81471ab61f8a072ca75028e03921efc6791aed0f2600583ec856321c415885ce85ff1fdc17f89ae86d313c41b443998db62f121b8c6d3106a220c631853b0dde1bcc1e4829086af1a647198fb686734bac200431b8cea25da182c4d10ed109ae4368a4f18dd097609c8243052e0b1442d42378a8e45ea0f5ccdf132d06be52b8055089906863398d9c828f21d441b886b144e131a08ecdfb08ba047422f412f828e35ca08ec3df0a02038c4ea40a1899a2a92024c907009201b44b086eb19be335c43e8a2712aa1a1405080e7805201b44b080e9073502864aa806d12c2012466f8cd7110620fca23894c809302544aa806d12c20304024893701ce0a2c36988831122393437880a1098a098a073cab70e8e3f3c48c404980da25840248685018224dc14584b50635030623984db27660c14063908681431a1428f8ddf0f110256494805f83d601d404a805f0902039c335825d0d964aec08e80c10dd615dc05092bf0341033e2bd81e90829017e21c80cf012a01b44b0804900be337c11b909a814301d41ab80a080bf10e408e857700be24dc215809500da258402480c10a320c0c448888f156e09ac0d7411d81ce030404a806d12c210e403a812f04ae4aec3ae81eb11da017c49b886f023a220c43e8ab7144e14647718ed1035e019415c8ae0823b10e4073812f04ae02543ae81eb11da017c49b8eb1050e10e40738095025e095c3ae81eb11da017c437893700da46e40608075257619ac4b08519023a203455b8eaf097206ba11bc87d144e0c0a097c12f03d71bac21c809500da0dc44b0868707fe24dc3f981ea825f10e40678237034217ac0974237800e10e411b81ad126e21bc04a806d12c21a1c07382450bd6070433586eb08720254036837112c201d425f826b0a323eac40b87211db63b8a11bc0e708721bac06080a100be507449b88c5115a24644838237000a2e8c135c0e70cd628bc527826a84632adc77141a1920e025403689610872017c49b88f307322552097c09500da31ac21c80e70cd61bac1b88961085612fc7d5823081cf001c073906f0cce10e404a806d12c206b449b81a1025e22a20d0c439035a24dc04a806d12c20ce40d08d20867310e40d689370182025403689610ac20ce40d0907521350686073866719bd039e00380e7012a01b44b08439035a24dc45688dd025f00fc66f8d20823b12fc21586eb08720254036837112c2209444188911f29039e08e83ff126e039c04a806d12c201d41ab85bf025d039e08e83ff0182039c0d0429b890234620d0c9370182025403689610a32001c715411d91ba0ffc10c81f7126e12fc215809500da258403a807f007e06841258a6100ca047422041f18a321a1c51387f114ca156c3d584928343025403689610d0e24dc25f842b01821bac21c809500da0dc44b081a1113e146459980fb1011068625f842b0d56220c43e880d156e289c28f8b310856228474b852a81cf15dc2f5807501cd05ae2bb85eb0aea1d74510412f891e04bc467889b03e22332097c12f113e227415e8e9a825f12fc09794010d5504be5be88e48183025423e806d08721bac0d680c102d623740d0875d08fa04bc6e441a1812a01b421c81a08463019c3dc416b812a01b4375843908fa03040d68937097e23740b5890683d714642d940c180ea29cc060416b812a01b44b08e4d11061f245878218825f1934323807504960b140f5820d0536042c142409582d6025409780331286101c00381cf8306241a0b5c0070872119404a86eb2601025609782db0462073c12883ef00ea153404a86490c9a1adc0e8846a812b04bc2a6875307de073c118816b087219f420285f3012910161f781cf087219f4097854d046205ac2328251006624dc36b842b1286132403a800f038e11ac1068405258234c453c8cdf0d7a40fc4418887101a20dc220853f00720464058454d825e0fbc0e78231196605ae12880750e5e1cf46f5816b1a22170c8a6423187de073c128812f046218bc16d8487838e11aa118d11f025d073e09781cf006624dc76f8eb0839f10e409783ef046201d4168824b0ea6073c0b584870be2500a118c4651286132411843ef87de1704360812f000e40ec019893700ea16642a645cd9f5a10fa2a6ceb1050e071c16d854d14d9170609786e705b6341a2ccc6d70b810fbe232812f006624dc4a184c9039e0fbc7588231910e20dc11843ef825e073c2328033126e10ac4a184c90b3220cc1f74599850e00cc49b86d71042124c0598a6c87df11944a184c9046308645c28906839f01d4168824b0ea6073c0b5c61f0c8e41dc71940fb944e1fc4390871d0922124c07d83ef0fc504be21c8943025e08c40d68883101a19ac0b542318dd610e41b886670b3104be21c8961025e1bac1b88075035a24dc118854f84962984032806717e108c621c86eb046206b41674231825e01d4375854f0462))))) (q (q (q (ReplayFast.packedGroup 6 0x3a436586c708e61d8a074c5f90be60d52064c075011a071c374852b0cd210bc3318285210e15e401440bf821603845f6408d811a0b6c373852b038e02fc064841f0aba31642048357054a3ab401240c9817e023416d82c300da071c1c28bed01de032452d810b22c5032607782b6817f023437382db0a5619a40e38075082e02fc870916323aa3be41939156817f0234373852b00ea071c20b90e101920b6c036866914b608341288dfb023a118436083270a621d0405f8dea81930b6c03686e7083e05f42ae408d926e14ac0e3807512c21b6c074895f05aa1b8c20b808d0af6019c06481bb17e201941188d87050603ec074895f05aa14ac046817f01921b8c03a81c7082e15ec49b806712c21b6c0b481bb17e20194118803902760c0c44887c9050e307a118c6e30a5601d40e3841721c219a417c8461006e11dc6c785910d822674139820c83774384334847b086d05fe6658288819303a403380ad128612d44b089370a1610b436d8303112a209c2488493106e2fc429f853b0192345c1e082e2811b03ec074895f0dc614ac03a81c7082e0b54334857d011a147c1538e6681f703a44af86e30a5601d40e384170aee03ec43384770bee0fe207dc0e912be01d40e3852b00ce1b8c20b8577015a24dc4b086db19fe46e48ec8891173a25548de85ba81d303a4125807514c20194033893702fe2582074c52b038e03a40dd82cf0dd61d8c6938cdf0dd6258449b86db00ea03ec448888f173a293c645838708ae080c122844681f711948dc8cdf12c224dc36d871d0e420e1c15c84bb186a03ec4418065046103ee23291b919be258436d81f700ea296c106824f040621f44438a27106e1c7407d8386859f1bac07481bb0a560d043b187e912aa1bac4b08937283a250c2858685073622445ce91bd0c6506ee0748937037617ac19186eb0ec64fbc167432380ea258436d854e81f704ec36d84bb0646390c21680fa864712ec1918b8511350c8e25d83988407322c37888d7051624020ddc0e912c224dc36d89430976142c2da85b282ff1b6c5f840e9926e03a40bf894d0a5634ac3758473136225843348075004217ac2bb900103922ce4870806706b2080c89b834b0376117425a89070b6a11a446e41bb9b0e0bd402781bb0b490bd6577827a83770c8c13d417f8a5634ac024817f11ba14ac33483690a56071c00c83aa82ff2534074c52b08e61bac49b866900ea15fc0748cdf02fe06ec12786cb2372174c5b880e6837703a449b852b02fe1964239896103be06ea0bfc57f19be1964695847312c20ecc033817f0377019c2bf8cdf0db619a428c8687060616cc44884b5107e37720bfc6eb0afe258436d85d315da241c0bf8303111e49cc46e40e98afe14ac49b89610db61a7c2a681bb01d20bd446e8cdf132e21f45138109060503a68dc86eb037625840ef80e915360e6a0ddc52b08e6258449b910f136224644aa80e90bae06ea2a6c52b1a56241a295c54d0a5515763a584968a9b06b443786eb015a05a416a89371252241c10c88dd1286032c8a845478aba24a2295c09512bd147e03a8431082e0c9c22c85e308c102360628547011a1d640e386e300ea1c1c27c851e811b151c06281c70dc601d42c3808d18b213e4152851f882e15f414187bf0001023606285470cca14ac6938937038e0b54371870d1b1e319c28f808c8a8f1b8c03a874b005d02364b086eb015a123c680808c8a3f11dc2e7851f1bf114ae03a85d30d8e1b14127847715d9147e03a8fdf0afa105a287c8cf035223f2280c5b908250fbe62c83ee882719c4230856906a6168498a4125882614ec09284d889af151499f44c7848607043388e130626376225cc5b90cea165496d44af8aee19442a392c1048612ba250c6750a1d127633b805713e10f161518bec867b0f1419e4499858a071c5a342dd8dbe1d3c16e40998cde0a743a782cb205213dc27c809882cb19b436f874f02ca121e33686df0e9e4582240c297038607cc0f78253029d0d5e08784a0841319cc37c41e78dbe0b443a7820902260d5a088c6771ec20d4c2d581e702210cb623a824306590fbe870875107dd04be2fd812e88fb0a8c224430da1c219dc1864451a7c63ada20ac49905091016124848680574384339801706a611847ef8d87005609fa201d3e3229107f6037819188f206440fe4073825a01ca200c5fb029208dc5b989d887ef35dc3b343c78dc61d3434c8811005e1d0c3188d7684d337ec230417da2ce37aa09ec97910d61b4c53281051355027602f895e804309a41a88bfd0bda15dc870911d08f211dc590867309ae36c430790d1015200e46c383f7009e473c15a8e3b013a48cc85783c712c200842b7827b050e04f44b1845111c104f6378887d144e1c74084803b10fd00862f6857721c2447423b835104d22ff433984d71b62434405483f7009e027471d924116420ad44b084791b0e0f1c85792330c1e0ae43908891111e2e9453a8a4f0042439c0798d050dde101467e40218bda15dc870911d08ee19cc1fb82b524662c841a884d704d236c486880a9009e02744b090af1c7611e45fe8d87078e0ae43908891174a1d7c00d8af50c1e00841b68a35027a25fc0be81791a0a23c45838ac287ef17b42bb90e1223a11e41a8826917fa36c433984d721a202a46c38af506d6330c7ef83f7082a) (q (ReplayFast.packedGroup 6 0x19c4af8cdf0056333c0138961242e04744a1402b8056016c03d860f01aa018c33485eb00ea009c0108557069615dc25940d581aa01ec307805b00c619a466f895f0dc63264085870e81ab01ec06a8cdf12be1b8c3078063136613dc7fc805b1932042e003810a81ab01ec307805b0056018c33485770bd635342d2407b80f6018c2f580210aee016c0158669004e01d40ae407b80f6031402d802b00c6333c01380d5000e0ac206ac93715da026a03dc07b00b600ac0318669199e009c4af846501aa11dc2f8813b00661ba4217846712c231ac0a08019002a16cc0058d950c0612d488a413b80c603542e7807b08ca019c6678027126e04ec3a9896118d61c747018890827724dc03d895f00b6333c01388f304061a3c17240d58056333c0138aed134200ac03d895f08ca019c667802712c231ac38e8153112103266c38422813740cc06a407b804e018c239805b005619a403d802102d60bf4800407b80f6019c0368961015a009c479809b0ba6001c06440d58b1a2532064c937060622444478ab7164624dc3918be51151026e013806308e6016c015866900ea1b2c32082fc80f7018c03a837700da136c9d980c1247a445430e85250af60c8404d8f5880b7018c33481c300b611cc03d893701aa36fa03dc02711e6016c03689610d1200ac03181dd00ea16dc0d58ccf00f6032207dc0c707d901ee02d806d0a32258202dc2d512be009c015806303ba070c3348ccf11e601ec48f8407052e095c4b081930d12019c184893701f60474453805b19fe1c7202dc05b11210476285912f1a6d03ee3078cdf0bd6297a03dc0270056018c0ee81c3128603ec49b842f003a0c2457e857b00f61eda07dc48f00c60b544af80270056077401381ce81271b9444f405b956e11945f2402b80c619a4667802711e6332c01582d5038618e40ab825b12be11cc66f805b21c211940498961080e40140c98907050e060c45386f104420e72049c0630056055c02d893705aa257c31c847308ca019c2f98075140a337c12d8ccb199e009c47987190d121c743b1888f225e229c03484c0805717cc0318ccb0cd2009c03a802b05ce190470f82611e8621c4746896118d6003487080930aee30c422980870dd20c2417f86f6810f257c2328067126e333c013808711e5024e0318669005601d42f98261004e3d0c6358961199e387c4af864108ca019c74682e711e6016c04389368057024c02d80630be619a403a802b0d8a11cc07d40938126018c2f9866900ea00ac362847308ca43846658ccf004e23cc09d811d12c104ee2bb80630cd201d436284730dce061c3fb85c903a20f442ab810f05e9047634787d101930324a16402b804e00ac036896100c6019c6358ccf023a08ac4488ba519961f4490a88f2811b29e40468558823b018c060805a8057024c01580330ec500ae01580fb8126333c01388f312be24dc66f820311061a3c70189368057018c8708577012617cc0318ccb0cd201d43b186e7056a1fdc0f185570aaa27ac1f18aef0055024e0318ccb004e1f4466788f3018a019c049874b12c231ac07d410b804e23cc3e8874b12c2019c0628c6b199e03ee064822a81270314031807506ee024c01388f3018a24dc667868f0432029e03482e0812714142314063804e23cc494805f12be02b433282d50dc6042c37e874b030e14140318391060e2edc3888215050e024c31d88d68127017c4af82d5035a24dc667802711e612dc3b98937096e10ac3478be114b2226a031c10b1252017c4af874b030e199405686e30dfa0b540d6802701f6024c15380071c2e01d41338ceb00c61b1c36485f1014d042e494805f12be1b8c33280ad035a009c03a810b023a35ac3ac829d2406024c2bb85eb055d0476483802711e625843448067199e0af438f8891035a24a402f895f05aa02b440685468217009c47989610d1224a402f895f00ce19940d689370856333c70f8d0f0f7103ee3f6826711d903be3ae8075053503264488ba52429023620483fd0ad9021e5f886d708e601a41124027811a1ba40e380c9050a0234062895f038e1ba4295866900ea10bc3318087004e094412280c91bf6284c2328033199e258405e90870af6147c8dc84b50b6503260138245011a03144af808704a2333c0e386e90a5619a40198961003a0ae416b8025019202f46c38a1308ca042c28f9086819303144af8ccf0066258470c84b509b6119407d4087804e092c122808d018a257c66781c70dd214ac3348075085e198c0198961003a03042bb8579210e021c15c82d723b6009446e887d1c323bcc48340878af2421c63a4027811a03140e386e90a5619a403a8033004e219c23b86cb08ce006430e87c1088e01c6162921a804f14ac04681c70dd219a403a842f0cc6047406480ef0aee15e40388027239e021c363813b0896445209dc08d038e1ba4295866900ea10bc3318579210e0314019846109c64a843b140878aee00cc062811d08ca333c4b0808723b222445ce83a2823b19a403a8473276631fc36540ef811a03144af8465199e071c374852b0cd201d421786630066258400e80ef0af6421c5e982b905ae009470c810b896a03ee3ff887d144e2a32077c0c9011a071c374852b0cd201d42178663003a01c42be90a306aa0722064c08d018a00cc295866900ea443c12780c9058a) (ReplayFast.packedGroup 6 0x1c3af40c1800e258a05fc0070ecd02b6003891a814f001c246409f800e122a04ec0071255025600388de8123001c4574087800e1a7203ec0070c0901ee003895680eb001c300406d800e25a202fc007221a23d41c9890880b735dc9c24033838e00cc16d805b0dce01d202dc699038e0b6c1068215009a1b9c222827d050e4834033887f12bd01365f68699038e0b6c02d820d04261b9c026819b0c460f84036815902b6017c03d807d15ea009433a835715de0c2c24b406d809a071c16d86e7050a038434c805b041a084c0198271000200d403680870cea2bbc6248090810f001c01986e7038e0b6c34c828504e203840008737006a01340cd862307c25204143805b041a08544af8461010d024618582f300fa0e22036c58b0b2e198a026c05b009a01b402fc699038e0b6c10682130dce170c0ad805f009101b6003805b038e0b6c34c804d1f3e1b9c14280e1050e083410a821312be00cc13886050002057c01a8023034e434c88f830b0ece152c37f806c809b071c16d86e7050a0384143869900b6083410a821312be024404f81590482312415b804d0c4a0254097800712ba25e443989dd123250e44aa4095806601b2048c007038e0b6c373828501c20a1c34c805b041a0854109895f006601f4048827100024104869807b0e6e447c1e8854b0aa2025417c8086812b1a640e382db00b6083410a895f00661694339806d80da019a048c007038e0b6c34c805b0dce0a1c106821512be00cc2bb807b0b4a19cc043c06d12b901f634c802302be18bc2bb81d1223d01ee0f0835a80eb105413e406d92f221b4527863480cf001c4ae40638af2192c19285aa80bf0c2c026405b85b6071c3738285006602fa026c00716aa0fdc3a440498d323b5a015c479074900a61178b2d113d009e36f8114803b1b0c481400d8cbe033a003c0490052257c667802b003a02442328095001a01340e680270e5a001c4628e2b12aa17640a6894c805300740248027009a03146b582b90b1d00760318906801b018c4838049001a0e4449484a301390036024804d039a018c0158027235219a402d847b08ee003402f890704c202444b080870dd2007401480e908a6439425e90e51ce20324431405f80b611ec0248063120e09843ac84a30b02326202dc6690092009c4798063005646a4667805b12be031449b805f03ea019c13280a7113d019e062893700c6017c216802b120a01240fa80750d921d2c4e2405f80ea098451b405b8cd20124031802b00ea241c1308c2d0d960b244a185d303610126026802b00ea02b4024805f0eba016c49482610cd236f202dc05b009a073403d866908e6019c37487131b7d019e03a802b015a0134024807b0c82174c01391a9199e24dc03e842d00ce337c5b7894a80cf01b44b0802b00fa1e7c056804d009201ec02d875d199e009c47985c500ce030203ec937085a01d401580ad009a012403d86410ba601b44b080272352333c615407b812a02b202dc04d015a017c015804900da009c8d48ccf00ea37449f881ad10de327c49385d3148501360318907009a02b402f806d12c241bc015807501de016c46d88d308e619042e991030a0a146449b8dbf1b0e354a02dc0ad00be01d42db8928809b018c483807b012241bc46e8c8f009a052402d8029126d013612b8075009a1b2c013802b08ca024466785d30e5901364af805f012200ac0268929128611dc1cb404d92be017c048804d00fa24a4217849a80fb333c015895f08ca258402f8067004e23cc494807d0181013623b804c818346a40cb941d1f15024601586e70ea60b2c68340638182017c03181ad015a0242060c92900c70304031857f05ce00ac01391a900ea019c06a80fb015a0ddc02480e70fde1e8a07dc0630afe035401480918056009c47980751286086400381830b3e257c048896081ab019c0608063004e23cc06a806d037e258206ac02b00c6077c03380c1004e46a466788f31286119410c872d0b5a01a401989371a1a213a060c02b12a9018e0318961006624dc03680c112be009c0ec409185aa0242060c2d5004e00cc036802b00ea024660182b90b5d018e0158ccf00c602b401388f3057a257c9028891174a46a4798807b85aa2372031c02711e60af401591a901f622445d2887b004e23cc15e80fb11222adc031807b19be00ac03a83a7012206f41e4409185ce009c47982bd01f6224455b806300f6337c1d3802b001a51040d580d480f7337c02f86eb004e23cc15e8719005606b4493886f19820fec469928f0056327c0d6802700ea4fd42084063804e23cc15e805f00f60b9c01388f3057a03ec031802b1f12009c47982bd01f6223c6678a4f132e02440318891021623740608473173a2e9401388f3057a00ac6678075074e09e40f2819702ce1f92085c2e7004e23cc15e80fb111e333c52789970122018c4488b9d0dd61c6401591a902160e9c0a6929b0fc226544aa410b974a009c47982bd05ce00ac03a88db11ae059c10b8aab116903ee01580272352308a031c05f004e23cc15e806300f706b47bd892080c7223c5278ca1186a0a1c25a8ccf132e22445ce85d300be372c375871905ce01d403d81c305e2018c23980fb0ec61b1a07dc02b004e23cc10a80d5974a0af44e58cdb115501ee25a802b11b623643a383f111a1018e07d894c80b7))) (q (q (ReplayFast.packedGroup 6 0x2a4870802b0ce6194432b865f0af2140402791cf14ae404438a812f02de0254048822d0436038406482fb1f2d05be10a803b02d60bec106412f8ce6045c32b838d015215e40278a570e2a0a1c87085010072019c10e88dc822f008401590e1022e0bcc09786ff02de019c4b08445207625e44358a2708ca4bca0b7c32700cd04be2fd90e10682447403390e10682068432b865f0af21cdc0b781e509e204bc0cd828283cb008408b82f300ce00ac1a88673065225e4097832e82df08542bc90e1068206848e787370cbe195c32885fb03ca045c015803b041e05bc6b98f5505050d0608b82f3004200ac1a8867308e2019c194812f065e0c9c4bc432f92c240ec4358a2707b20e6a193c32711b90ca625a8067018a183ca408f55032a0ca44bc816b042a20ba194c961207621b44358a4f144e30d48e4839a822f17ec87083510ce6045c18d865f0b721184137948085e707142168067065200840e2903b05e50ca646e802b0652024410d803311e50ca646e803324a10c9e11a88ac805717ec01080090055042e1a7841d07ca0a240e3810a864709846104321896a397c136430b8eb6060a184c2430fd509c6133827100350c1e000873682e709fc33082c8828305044b086d902e50bfe1368ff685fb0ca46c842bb86c60aea07dc1ef03e6052407d42f984ae0ebc387828113650bd62bb85ef20c50ba606a81ba842723e47ba41db855e076a01bc2c3006d082e2bc866283b70a0400d41bd80360b0c0a8419d8af6012a0c0c47914ed048e1a3804a82170b0c14240f5838e0a8c3e140b18546070c7f9400f91ba183c9068a11120e1b7c031894300ce003c0368699038207144aa894d16a200c4435824315663bb403282db041900c645684651286019c173823b21ba2a144358875096e00c2031c67109e5003e373800e808f23142f38918801f0b6c019802d001e019a016c74d05e9003e019860f11ba003c0168027087207048a181670d3207148708ef7001a06f410a86a910d621d4018cab30f4a20dc3408943129a241c23288ad085a508c309812702461e142a18c550f363e3c1c08046805b450c4948719136e19c40e2802d096e250a016c92902ce33bc43a883710d62acc4368a2f0382110401c88790486250c0ce88ac801f23740e09143006619c430786991842062c21390e105d21d3c01684c704860a54961820d15d6448c96087170e9243dc19780630ba633a4007810b1bca02c425a803900ce33bc4368a2f088224a2016c03311ba183c174874f0382062c61090e1038a109c2bb91430ce200c42f68985069e03d419a8325262a384c01684b50c1a08540c080e1012202740af80e716f22a9c5c2418192f221b4517843f0a1e248c4518507171100c601988dd0c1e0ba43a7818b184243840e2869900621d242828067128622b44838181125100c646e86990c1e00cc610857703820714018818b2286170c1058213042a0194033897910d62acc0ed8919153a23120edceed114d00c687086710382168c1928af900621c540ed820c85d315dc61086710d3228343a187410b46170c5f3400d8af6070412192c105d2003217ac69707be1d0a179d08d12f1087e2fd85a6823f33bc25f898c804715dc0118345023e415c2108b010c9607ea074c53d0192087c074400d8aee0032115c05f26d502062888080805f1a640174219858a08aa101c4ef0431005600a82028403006410041f5a1c207d2011c62f004503ce2af80f2804f1d3c01341cf8af2073a178c2db078d01863a7806083771b8c0dd42ef891e14da172c48f09f90006247800085c7123c1de42d7891e0eea16ac4b1126d0b3e2548936859312b449b42c3a10e24da05dc0bb126d0ade1db8936856b138c49b42b189ce24da157c4eb126d0a9e2538936817b02f449b40c3818624da14dc4e5126d0a261da8936850313a449b42798a5224da139c525126d09c6270893684db137c49b426789ba24da132c4db126d09864dc893684b71b8449b42578dd224da128c6eb088a32da127c2cb17a9092e3448ffe848b1b6c2ad42318d0e1de2017c6e7005d08ae124885a829b01b40a6411d823a50b2112d24500cd0886337843284331c0c2c04155848e055210bc67115ed080e0cd93cc840319c46e240c1964e03020fcc4710de907d60d184128047008c25541e580420e9202ec67100b904c609887be83c715041cf408b8546022a0f0c687099503ce079917883bf096470441dd99de03020ecc6811059009e337802683a319bc1f741cfa23612ba0e4d1450809050e33a8142831317d40c441bf838e0e0a0dec57710c901861568060837719b424a41938c92064a042c74f010906c63a68e2c81eb19c407a411f8bda047a0d6c431050106ae3718d8e834f096420041978e52019a0c5c67116b5010e2bb8042830f19c462641838cda0e520bfc2a3088905f60fc80e08173002405c416b91ba05a61178906817317d40ac80b90a92062c7628c6c800f001c4b840a5800e02920b3c00706e5057e003820082bb001c65f415b800e495a0abc0070f99022e003808a82a7001c3dd414d800e0bba03bc00700ed050600392708277001c6d0411d800e484208ac0072361042e003848481f7001c13640ef800e1d82074c007118d039e003894481c3001c48440d5800e1d92067c0070911032600388f4818b) (ReplayFast.packedGroup 6 0x54c34188f2816343840a080b108ea13bc33782eb18c9050600781a102ba0504064417d91f236bc167415d816211d4277815d21c208820aec00f0342054c351886b144e2584197825b016211d4277866f065e23e422c8dad059e14141ab40b18162019a0adc6e31366171a058c0b108e2003c0ad8145828a33c20adc4ef0cde096c47c8459175a361c11941518cde23e40cd40b180ce02c400781a112f205164358a27025f0cbc4b040b1801e03d4058412184661182058c0b104b613bc33787110237267452b80bd11f20b2411991548163003c05880f591f2096c277866f13660bd44f78e0f1b560b52058c00f04b613bc4ce81530c1e4b9c905886b13462d94533400f8546003a049c167031201b2045d2cb12c100c601882f680eb3b4445940318236048200eced112c1003e00e80670cde02c40458fa1001e015c23c81fd21c2117c19a81671f1a2532007c0b11f42022c0e28067039a19bc01880750382003c0f7824102ce024c25a8b651152240c856893e812702c40458075006219bc0e081ef048207cc36f89b5133901d601880b101161b7c00e815b0cde43844ce8461069a0d0c310911b028900c6058808b003a057462c84f721c2115422780311f420704198812f00162bf403a403181623e8487080390116071403380f5039a054455988f302fa01b435488750f4a08ac4a1809300622d920becafd038627ca0aec0b10dbe2674045894d0c1e019c058808b0cde1b7c0ae817d00da2d920becafd21c22fe20aec0b11f42183c01c808b00ce03d40ae816702f905760588fa1003a019c04581c501ea068c2fa815d0cc2446c0fd89fd07ae0b5a0d1c0390c1e01b40bec6a910ea1e945b2822a82bb2bf487089f282a321ac67840b180ce03d4058829b268625846648ed0816b25e436d80b481673324181407580ea3652058c66f04020074277830c803b02c40d1801d0166015c62c84f709de10940a984f90536019c07a86a910d62acc4a186df03860544a1390d913d60b7c398873300020b8c205835f284502ce05881a3003a054c03381cd0166003c35d40b38166056c05840b3803a02c436f84f905364b5c93b8d5d05be000200ec0b10346316414d84ef096a019c07a801d00ae0acc32d86a910da21ac4108a270dc60544a1380b305723b444a481138a0e1b74668401d816231640d1829b09de12d403380f502ba0cc432d86a910ea20dc089833503ea2b440fa8f8d0039044e05884ef21c219bc08980a708bd044e05884ef034631640ae833121c20a6c07a80670cb61aa44358ab310e627741ad817d0226141c21688c30dba02ba1adc1c10cde1a6c57e8f0682b7068c27b8c590cde056a0aec0b103460a6c03380f502b905160a281f282b7070c1028145828a056a0bec38708ad05760be896082272454871894a8163044c36f8fa1133a02c487081c1025e164409d40b182261b7c4ce808b1f42019c07a866f0162054c35488750f4a21b453e860f02ba00e411590e11e3e04ea0facf8d127d044e371866f0e220354089835b21c226740fa85bd038219bc1ac836086b723e44ce81f50cde0d6c1b0cf2508850d6e47c81bf02df0adc0b741138dc6044a0bec1530d5221ac513832e822708340be806701ea26740fa811306b62582089c05708ea31c4089845a86b7054c354886b134622b44e588f286af1b6408e432f8db6146408e41f5890607d2192c66f06b50576053815c82fb019c07a81a902fa240c47d899d0bc2183c5b1430d88e20c32106c66f04030354741415d82ba1174089c3251e4902c602b86df038602c424e8201029d022e0c5808a81eb08541ab81c106c20da427b80f521c20dcc36f812f065e2bf496b82db0d3208348518e2902261d221b9c36109ee0da4337835d8dc60d721adc0d50e210cbe337835b065d03d607a835686d314cc1b18066847708ec4834363920e08ec456436180ce0d5c0e082150cde384c1bd81ef23c6016400d814506710d7606a934686b719bc0f78461069a384a1acd27702620002159c2b306b90d5e02f821505463d4a074c0e912ea0382103c6870a42081a080c1011f91048609089aa85eb23e417a8d8705aa0b241e9915485eb23e422e84610aa20f4c16742f38cde0bcc17a835318b228ec4ce40638dbe018a1aac50d131d0d1e337870d21e61c3a1a0c68108ca425a0fdc34303f5084641584d882ff0a6c12d88f90e321a0433780d50e220a1c0cd85050e4205fc0b581ab0d4a072a0cdc25b0e1a1c440cd82cf04220b22197c0a708b90b8e1ea82e2865311b45fe43278cea501a17dc4bf17d10bce2bb8a0684670b246a782d484370a6c4ce420f8582342a103c36108dd07969018316835b06dc0cd931e8343182c03341778ce611d487081ad086d05be13982ce81cb21ac513850b0976039209bc6df05a5045e05e82d48153099447c86fe809f08cc462403b80420d4433990e10bf600ac08b8b83071a02a401c804f0f4e0c6c2d486191b0e081c01d816f012a02440af8177090e258436c813723b105de07380e105d207142168a6d11e62dfc6e6817682df00ec08b838d0152013c1a885fb063600e437688dc825f1a6477b403b8056045c1c680a90bf60d44027831b1b0e04bc01d87e702d504be0158117071a02a42fd8351009e0c6c6c38095012208b410d80e10fce0322027c117071a)) (q (ReplayFast.packedGroup 6 0x1242031c0030dbe1d340c58062824b07041208170823b0474091c3c5000504760078003038a1a04483892911e62174538410b8dbe1d34031c21700c61d3433886df038a0a8c0e1871118ae09bc6ae927702130b7c18340e990da13fc43540b792f202dc43640d5920248c448240038006019a061c6db0edd022e036808a816f1a0421d40038d02000c06a8961023a03a436d842b016e0ebc0c384b502d625e45c0886d10d621d44108a27106e0c0c46e8ed1120e250c38d8041057e356c12287ab1ba502de08e80e90856000c4b086db01aa02dc25a80c301ea05ac4bc88dd19922e044358ed1120e010415f81f081eb1b8c1518cba818702dc63383e3018503a600180d501d219b41d782f9055e295a074c0030dc6035400780b7055e0a044d980c319760422061c0b7096a047400787090212006c0cc89b3001e070c0f98f5f01ea00e410a81670d4d02de0078109000619c41ae40ad807e0872051c6dd06f9027e10a81a1219e03a204ac0c304f20b22046c22311ce1784477400380ce000c05180b702d6071c37182150cda0a8c04a81ef03da0ce40299277029604c40dc80010119000e033800312c1025615183268007028c05b80030db225e44358a271566025428c83030f524764312835f0bda301204ac6d9016e060c37180a30b6a19b4001826d013e4bcca4c8505057202b404a810b136504760078928814702dc00180a30342017c0d380e88147019c05189608237275c078408b90e6277404540b7816e003c084c06712c224a446e86d902d243aa05bc0b700cd03d615181c30ce21b8c08440b7816e03d417f896100da048a084ceb703da09648ee40f5816e183c4a68b2512a902de05b82ff12c24d0c36d85b5001e47dc687801c816f019c05b896081bb0a8c0e186710dc6315c136826f06b207a48ee40b78c1e000c4a680b702ce2d9205bc00f12521b6433885f508fa065c87540b18a4601ac3b5409584b609b438a400380ce2584001800f012a1b6c2da88dd23ee05a44d240958006025433680b104ee1b8c130811b0342028e4bc86d9014502c636c80a319dd02b63718a570e0a02f40b940a3801e16d48fb8b1a813f19b437182610235000e03380950306003c04f800301461b7400789b719de21b42da8bca813f0a8c371804704ee077c0a4845124ed000e04a85b500061b6474f8cef10d6289c15186e329320ae45e18303011b01d417f400399de0254051886b144e21b4517800f065e24a40018c570642052c3ef40038cda1b8c08d869b0aee070c1518ff714ae49dc00180b701ba0c4c2cd832b013e0232051c2a30dc60bfc52b80bd24ed02560078067129a00a648c8edd1251003e0338029001e05ac048c681005b25e4016886c808b0d4423c81ae805b393c0e2402980520ba4033802d038a1b74340800f02d625e40168f1b038900b68708961008a16d401686d9015a224470188970eea225441b802902be039c007809501c210e4375829b023a0244116859f024e03240e38125057207fc05140ad8db200a40af85b502121c72022c045001e05ac05a4045805200b4007816b0d0202b44bc886b144e03d40588045038e1e3c092411d8dc619bc0c0811c824b0a6c371800f0cde04944d9834d030209a2092c29b0419011636c800f02d625e443a883710d62acc513886d0f8e1a04016837908721c74609862b024a2394630898f0f1a1e5c3fd836703ae33dc02280d703a5049614d86e3005210e4375819f100620a409283bf023b26cc19240f5801e2372058c029128502b614d86e3001e19bc19282a513660d341ec402da1c200b2051c53f1b16084203dd4150229015605e823308c2116402a80a6805b00a406a8961001e1b8c1a3806702d625e4016886b05363d54513832f1da2071c595402d8cde00a406a81ab08c21b8c0168961001e05ac4bc886b144e01ec197830301623a7a03dc00f005205ac4bc886b144e0354371866f0e220a1c0a981ab08c200e403d802d08b2028c8ab896102a205fc28282b9023a02b437d8f74805b00b427b84f9053600a4053800f0cde1b8c4d980f508be3e0403381451eea050207acd871fbe171a016c029014e035433781ab08b100a601682f10051012e1a8844c805343840144031849a02e2014c029001e13bc337847108b20d0c5d6804b0cde11641a1834d1b0e056a014c06721c200c4277802908ea0882014c66f005a00c4371811b001e03d40ae889114ea2374014897882bb258474f8302823715dc7ba40f583761b8c277866f01ea046a03ac0bd14ad00c6870866f0062319401686e300ea02c40a0c15312c2048e74f8637060502c60ce8f7480eb13bc337803108ea116401686e318ca05f41398075024626ca056c15312c23a7c03d816b1af501ee29a81cb045e498203ac6e3037d00c60a9800f19de21dc3ba886b144e21b427786e321c200c44ce80f50b6a258436d8d9a8063319c01681c70dc613bc007866f00f60a1c07a8705136606ac1df83dd08c2361ca43909f0ae20bbc1f38285057201d411d80751da200c4486407b80f60f842308d87251501ee0e38283037e04c46c390b7000205ba016c0b1176200b423881d0805b40cc058800f03420504064815d015a024403481c50dba10b436f82bb06ea01ec15c802c82bb43843ed4141816213bc3a683af01623e84143800f11ba) (ReplayFast.packedGroup 6 0x15400481c508561a044c4895480ab002401fc6e705a500260048055007d002602a88dd001201d44a6400980aa01b446e81a1009e08d4456847f027201cc0d98009081a019401c8429029a3bfc1af83350742106c20e802502aa006c07580aa80eb01b4014402f999e00ba031cccf01f1015646e805d00aa254c667800312a225e44368a4f1b820186214801680bb068402dcf09009d015646e8ccf00aa159c479405580523c240b34051800600ca022cccf051e294c06c92608083333c4be400f949e003a01fcccf067e1df2017c38f099d00a666780b6804f333c5e54017999e25e44358ab3144e08c409e4015999e2acc5138429020a04a411889aa802321b49408bca801f000c667890303d62542001c0670006004400780151bea042a00ac0030022003c0308fe9038a005417280e3148d005600a80030022003c04c8003002e08fc5088fe918b206640ca82ad0ce21d3c7a282dd0d2e354454f865f15fa07ca00ac0030022003c0308a110ce23fa43a781c504a6005c01382e5003606b400a4027800600440078fe914220ab44e04017800628447f480850405003e00888dd0006005c013804f12f221b40b2800e804f004400b80031bea00a40b28719136e068403181c4802f0044001874f002e00bc0018011002e2ba436f86990e9e0b443a084091e8a0094087824e802f004446e8017009e000c0e2803f0c1e009c494894d0146231201fc1670dba026a00bc00300221d3c36f801705a21a64014805b03623d1c35c8e530b065152014c00315d21b7c34c874f05a21d044fd8003048e2ba40ac81e6802f00440e281a1002e01b436e868100523d3c49440298022005c04c8002802f004447981a100060714340813705ba250c065842d0dba2f2c5c882e110da0d7c03486a3115a174c0a9800900a23172008c96100520174008803f002e000c12a866d0fd618641408114802f000c12a82ad0dc6070c3f5927715ca04c400b830680271b6c43686811dde248a008c0af0026017403f8029007e1a0400182e70342250c47986d912f221b443588750f8e289c41b8cb100aa12d402083790a22356c29d853f07d600443c3404180520174022892911e600fc4a186d9034225e4436886b144e32c434080130f8e21d441b8055096a356c3c489190a2223746a4853f0efe0104069822480ab23740d0866d00060a7408a8a57026602f408d40458026017401488f9053636040098029007e0a6c47c825b0cda045402a8a56802700a401f868100061b6c009894311ba24a4285842b096e011403a88c51a821b8c14e81c701d101d60838d3d0e39011621586db0d0206844d2401380ba00a401f8003128623742858075009e011400980211d3e02ca022c03f0052250c027800300ba014428586db0cda01dc010804506a21cb40c6815680ef231436d868112323c6c5fa40758006017401f894300a2142c01486810076004c0d0897910d6289c03a80c280bb02bc014803f0d0223cc4a188ad04520174494897910d601ec46e807700060ab421584b70dc6070c2c9407b845225e443687c7286224a202ec029035200fc0148943115a1b64336868100062374596886b144e0d04371829d057201ec47c829b0e2a017452b86190a0a02f408b92f30e3a09fc17e85770c4a1954079830f0ba101ee45688dd165a21ac55986e511e501de12d8003055a19b40c3807b03860c0413f80bd284e295c0ed811480eb1b8c014803b0cda00fc00182f321c2186c52b861921a231dc02a80c709f63b4202ec003053a096c33682c900ea3a52014c0030052253402e8077055a0dec49486d91dba2464037816723ee25f203bc003005201744a6803f12860b9c37588dd00ee2314027829d0432378c065811910da21d43e388371b160a4a03bc00300523c24045405d805201dc0e0805c811701b40458cee80ef22b44a6800305ce1bac46e8b2d046a21b43e380dd115a2374596802900063c24045405d9dd2000a014c05d0006253403b80df25ba00a203bc6d900060a74371805d034201dc875892880ef02d40b3807701c2183c10d40b5807e250c4a6800304be02d414d899d0c1e039c19a83e10aa6188448c81b7033200240c785f51d3e267a073c8f9053619bc001805108b1038636c86810f61017602e80e1118a253401f856510d6289c371800306820ae464840e180ba33d40b3800305ce1bac903886d0f8e253446e80dd82c201da02ec00301ba094c02e807a81bb01740d0897910da1f1c49481a110a6237203dc003055a1b8c0e18af280bb19bc01f80030dc60a74064825315f6070c8708ae518b201ec93b813125ae33e402e8115000201b474f860f059e2d9428288ef115201a411488150d5103260d0897910d6268c34088f3168222b201fc0030616000c24c803e815f1264001403f81c203740d080c900062584494894d23ee237436c80af118a375401c803f115a04e428b40e181ba1a0406481a102a61a8c436896123ee3de206ec0c901c213d4001875b01ba03d2070c0030ce21d6c81440c980061d6c33784ef2051027628680f70a7d018e61f8978801f1a040e28719136e422a001c0670006071436e800f00061c644db806302d63072035c50906a9018e0918003038a047436e903300c6039c007809d096e10ac06480e102be2f2c43082e11066209c0358f2f075a)))) (q (q (ReplayFast.packedGroup 6 0x24a401e80168013013c0158003001225e443589a300e222b446280ef11e5013e46e8961010200a409c802b0006002428c806511e602140108047009e1a8a032c69b049229840e4821900ca43e43b592c112520dbc534408191ba02040148003001223cc0798085816a24a2040c02b000600a4124869b027229840e4821904ae43e413392c104c205ba015c02b00061a04456897910d6268c7848b4111e500ae46e8961000625e4436886b149e289c4d18f0911e600ac001800912f221b45278a2f005203cc49491f701b2005a027c86d10d6293c51389a30057039c34080d2805300cc01581c5009e00a202dcc8b17b612fc491404f80562374001805b012100a60d080288057237401580458342016c001402b91ba00ac4a1808112c100ae4a1802b0006258400489791e12002c0fb88750f4a21ac513887310021a0417380e3008a011c027407184ae15dc3398212809f22b448c88c508ca001484b8d831af21f8a022c577004217b406780eb04ae36541d48d972072415c1ed864b059e0b5408783d080572584173807f008a25e44368875106e21ac5138a4f005501164bc886b1566000c004857712c21a6c12481c714c207240328ee304c24b0412b836f056e0ccc1a4807080571a044a188f304a2306468584cd09ae02143c3400380661a044aa88dd013a013c17688c500aa21cc43589dd134600ac456939111e6000c022402b92aa237404e804f05da21cc4ee886d118a1a04015892921020714022402b92aa237402782ed10da015401586811c9e03ca04ec8dd12aa00ac04e81a1046a22b405280ed04ee33bc43989dd00062cfc4b040a580da02866778fb912990276340897910da0274013d1f7004d027604e897910d62acc02a808312c20714216800300764a5a04ec97910da00ac340813904be02744b081c50eaa0b2c8408319063a24a414c81b51aee061204ec97910da1a042f4808392f221cc4ee805512aa00ec13b8b3e808b40844b0402b80560114064406b8d02044c7678d1715a1011602888dd12c200ac4568b2d10d6289c232817a805700cc173802b00d601fc02281c5014a255446285dd01d101164b0894311ba02944aa88f3118a0bb42ee867f10da21cc4358875008a0b0452789dd144e20dc05b8787131e135c3b4406b80a200ac08a804f11b900ae01989430106071425d88dd0056068402a807f0d020b9c47989790d1a21b443588751252293c4d1883701ce322c5eb809d0076246425d840f0a1201ac3c385450ed1020e01988dd128600ac4b082e7034225e44368a4f04a221d441b886b144e01fc340895511e6032c60c878709ae342a040c68112f20284479402b80a2250c019811712c21a040158277021633ba015c2e7005624a40408cef12aa1a04232808316ae16c4620411792c21a044a1806d19de21ac5138511014504564b0868112f2042e4358a2708ca028a074cbf70d45034e06980e8820f1a845eb400f801e03a2080c69b225903fe082897910d629d4060931c81e7099447c80f281d7095c1a780ea81f30a2c4368a4f0f8e3b0c5ee83cf195a135207bc12b11f503d607a87e4811704144bc808b14ea4c7207ac5db117503ce339843481a7034c73b87890a3a3e72074c2630efe130c5ed40a190da21ac5278a2704a20284074877e81c721ac51384bb01c62902077c069049503ae87c8c2881d330643c08f9d0a2a1e22072cccf01c9039e66787bc809b333c08f400380060132071cccf028d038666787fe81bb333c52840d9999e4c42069cccf01fd032e667900a818f333c11840c5999e1f2a061cccf03c103066678128817f333c28940b7999e0e3a05acccf0acd02ce667838a815f000c28140ad999e2b52055cccf1fa1028e66792f28137000c9714099999e3f1204acccf14c9023e667942a8117333c6b34085999e356a041cccf1a7901ee6678c6080ef000c0774075999e1242039c0030189017600180be80ab253402a800900ba26045fb81c480bb000c02e895880ab002402a805d80da3fc202ac003001225642ea800312b2211c4b3404180064832004cccf001230bc0e240318a322f92004c9610006333c4af88dd0012241c145920d10fd004612b8094801325340088029001200cc667894305ce1a0423289790f2a21b4435887514ea293c5138ab3106e318c99187210efe3c24479833b041e1e241f98cf68013333c01980090a7210e44bc886d14fa293c66f8c350de2023c1e58588802325340148009087225e44368a7d0022337c84c8ccf12f221b452786f1186a21d441b8a7d0b12036c1e5808f0f0614443fa833c8023000c4bc886d0f8e237400880c080532fdc4bc400f9566289c340842d001e0404768401185ce0582007ca271cee0c0a004c06712522534007806d001223740088029006207142158040806308bc036894312c20204677402980ea2372008c003199e003c036868100220772007c8dd001e01740b5400f8006333c019800912f221b49718584801324a4004802911b205a44bc800f10d900a60048029199e01b446e8169016d00a6004802911ba05a466781c508563072014c00911ba05a4019802902ce054c48389610516015401888f301061afa02ac0ad115900a60b480288067000c4af40098006333c3408009038a00cc4a8920d05f500ce001800900aa00cc0d04055999e) (q (ReplayFast.packedGroup 6 0x118401b83530b42048a02dc0cb056a0ac409180e7003500de47c8057019603cc22e846102220d2c08c8097006d007e0098049004a25d403f80470d4621b452781c512c223e412b8057019603cc020808d186a0a1c25a84611b5a043400f82ce804b012403580f301a605c402080248093004c02e805b009201f44b0407585b204c202dc06b02a20a1c08e8075016a01140b08353008e196402d8128816b01ac045807582a2032c006811f21c209d47ba406b802601d406480b500d6013e252804f10d901ae0358075018901ae03a80b500da33bc016886d10d621d43088a4f10422acc41b806a816b071405a40c98026017405a804985b61a6424b8049026237aa05ac01312c201d403ec92912860aac4834075802601f405a897512f221ac0648875106e2acc4368821149e250c035c4bb1916044c0358bd70a0e10b406687ad00ea0f0c3c240c9838a03244b040b582d602d203ec14702a203bc092814f02a203b41438045030a011c03e813b0c1e0232092c14701ca02d602080b4818b03cc0c1817f050e09dc04d80c4800704940014191a3ba000a049c0930005063ea038002831b0ca400140fb81f6000a0c5c30900050036006800283134ebc00141878972000a0c2c1cf0005060e2508002830308dc00141118222000a0bfc1a7000505f61ff800282f712040014007800e0dc20b9c31b000505c60b8800282db0cb4001416b83aa000a0b4cafd0005050e0a1800282cb1c2c0014161863e000a0afc7eb000505761dc800282b71c0400141598ae6000a0abc449000505562dc800282a30dec001414d8b3a000a0a5ca470005052696b8002828f05b4001414183d2000a09fc193000504ee52f80028087010c0014139887a000a09bcafb000504ce297800282630a54001412d8e76000a095d321000504a609d8002824f401c0014123840a000a08fd143000504767b0800282373db400141199e82000a08bcf630005045693b8002821f33e4001410b98f6000a07fcbfd000503f611f800280b30164001405780ae000a029c053000503e64cd800281ef07cc00140f583de000a079c1c3000503be14f800281db0a8400140eb852e000a073c14b000503960a4800281c7094c00140df8482000a06ac2430005034e12c8002819f19d400140cb8cee000a012c0030026070c0c8849d050e009205ac0030026070c0c8849d067e02d202dc4b50189005e05d801319de21b44358a2710e62774527801700b6467493e92f9013208e4030405b99de21b443989dd149e21ac15f805b01ea08e4065405b944e016c49340cb99de21b443989dd149e032c04c80608197243c64e89948193289c06a837f23b60af44f240bb8006099447c92ae8117000c12181c30e4901fe00182570cee015c47c8479266e117c15882b5068606f2037c0bb12f10096046808b1bd9006600182590386174c19f8cd502b2003465e4013800603f4019800304aa070c14b806f0cea07bc01c84a125ba0064009825d01be011c677886d145e3abc49440138006006414b81c300de128496e82e700fe1a044b080c901be011c67780e500250066001825503860a5c037867503de07a43f5825704c20064133816f01950066001825503860a5c037867503de07a43f58289094200640f6822706920984199825712c201cc0648db5256a037c0969129008e33bc012831710d60dbc15c91da8197480c648406f810a01bc019408581fa000a037c94d000601bc042825d01be1db44368a7d02ce2c7a042c00300de059c96e82e70192037c04240c98006095414b82c51eda08640968c2904f6095c166800103d101be0198003000e01bc96e892905ce1db44368a4f01c21dec26984d1052102163b6886d14fa293c003808501c20fa48d6924901b60cdc14840bb90da293c070402d805a33ba05ac287011902ce4838239118902be20c85ed06da0d3c0f1408d84d633ba045c08d011502963408ac2813b232c11e88b2812b000c129817080f3246446288ad00f223ca01fc60f007d02460a98cdf0eed022e47d85e1120502162938ce28107000c33a860f015e16941a78345029602ec00d40818646000a032c16701b9016e06080be80ab00b44bc404f8d020692025c46511e62f9445640458006015c23c804a807f10ac2e6403d86ca24a2018c00308ea43847b884b501b900b64368a4f00b500ae003829080534bfc2b8401d8006052410f401585522312007c30d0005001e0e6800380ce23740198007000605a4340802d12c1001e003802907ea23ca003c015000e00a4001816912f202cc436886b098a293c007401580a22582003c1c512c2001c014800302d21a0407f8928800f001c001816900e20152004c01510d5001e03380330052001c00488dd051600748d481c5027e24a2003c03300060074003805512aa00ac13b85dd00762312015c8dd003a23cc2ff8028803b0144004c06712c200cc001816b001223748dc800312aa241c49491f70115002601988dd0872002429c801d0052000c0b48955118a0bb42ee86270ac6146407c40298006241a00ec00302d2020a00bc0f71209002603389610066250c001816b12f221ac5138e9f16ad000e0338009005200fc001400980662374022896111ba002402782e712f221ac5598a270d0222b400e842d0a3600c404a87e28013013c00488ad23ee) (ReplayFast.packedGroup 6 0x42c00a4029800a000413b803b0029001603680018066000437381c5006e00140288009241621b4527849f050e00a406780f3032203ea01bc005000200a4067800901e6014401e80370cba061c0aa80fb08c213b408e4037800a000402880290012482c4368a4f007a00dc143811d18de13b43078110807b000402880050012482c4358ab30096071201bc0290002014400486e7038a033c07980fb00b200dc0848114806f1b9c079827c800b0214000c033005200240798005042a000401b817119ea005c19c403780020014014803180120d8c10a8009019e03cc075810b01ea33d408d80311eca193c8e781888003001410a8029001203cc01b803d02e233d40008338807b001410a8029019e002401e8005006e00a400486810216027474f8519182900de0148037042a00a40678009007b0ce402f80e50266063c08b8155050e0d4c654808c806f095c00480eb021630a467a401781d6033c004869b01fa046c0b282c714c100160748004800303cc04a80eb019e1a6c07e82c5023605940ac8a61258644a48e7831504f6040c000400592c2001401b80290d4621d43d2886b144e21b45278a2f002e00f402283570a72009c06185210d464b9c49480ab008100f601b80190051009e0048a27019e03cc34088fd11ca227c06080d901621e2413187af18de018c143803d1e05006612b8080802f095c004802111f201c41ab8505000e099400c400788ca0d5a002c961000a1a8c4368681004d001601b8257005203cc00b809505ce1a8c43a87a510d62acc5138a75019e008447c80070a72002434088f3118a246403c88ad00d201ec00240078012029c232894300f233840034045801233ca01bc6a310d6289c01480cf01e61a0401b89611846028c15c92e7010e146412b80f904c2082c1614037806e2584351886d087221ac5138a4f0052033c34080a30a32095c0188907008a002451388ab120a07640608105018626aa01bc96112521a8c4358a270052002434080a31d3e1414181825711f2012401b82650152006616482cf17a20062024c8f904ae033c075811b02ca050c8a4873704ae0ad414482ce808b1a8c4358a2710da293c04c887313ba3b0405b82bf00831e244c78263060a037201ec03901f500de42391c6806303ac004840302c900be1e6802a805b032c00488f904ca0044955845c805302840194005800a081c044878901a21ebc031401f81d6032c07980e321c204fc802401b84ae045200cc0770051005e07580090d3603f40ba401391f2095c06580df00263dd409f82b50239004e47c825701963dd40b4857b05860482006c0cb026e05ea004c033001a00c400d8009002624a40cb84bf0621003600c85d3002e007c00980f301aa003434d802d005e05f40af807500060f742d0804703c604040578c5b08d500c600d80190ba6002400b801301e6183c01780410aee04b4027402f8032174c00b8013001a00b406780030316168c1a78046805b03540b380b902a5006e00c801f01e605740b38045008d00660048013003600b402688fd003223a42168223011d00b600c801b003e004c079815d12ea00c200cc009003200f200dc009002e007c00980f3120e00f40ae80b30d4621ac513801911e638dc4b08697008215dc870814c8033007c079815d02da022a004c0190012059c00f85d3008e005c2bb801b002602ec0798257010212944368a4f0c1e2f6c63780db013e07144b080611251006e06785a30b4a0d3c073811d04e2006c05e8053026a03c2004c01300320024252886b134607144b08907118a43bc479400984ae005c04080410032007c05d81c50026258449480b30011006600b80f301a605c400981c5003e006405d819712f221b4527804117b624a4269802580c2258200cc01701e6034c0b8801f0176004c05c801919de21b453e8090802f0094024803d009200bc0e28055003e00b40c582670026071403b802f004a258405980171d3e158c23f841d0d9d00b60168049006d00b60e28025005a0124494808d19de21b45178e5910d62acc513842912c225544a680c1018e133a024c02f004a00b400f8013009205b44ba80dd096a05da024c01f08ea015c0178025005a004c045805b12ea12d422d83350da22532017c02f003e03cc0ae8037804a00b40268928805f07140174009811a33bc4368a2f1cb20022017c0f3004a00b40098961120e2554677808d10da21cc4358287051a27745138183018600bc4a64025804a01b2016c037007a00dc0168049038a015600984a510da21ac5138a4f12ea2584483892923ee0264061813c809300dc01e8041031600b4307801f002603cc0e2826700ee258400b847f069e10741f2856b04c20a2415381410e4d00de0168041003e05b40228013118a2554479852d123100b602080cf0c1e03cc06980e502be060409385ab06920502012c27702fe005200fc01301e601ac024801f006e00942bb805d005a01542e9809e80bb007c01b8025009201ac009860f0086013a01bc013038a258400f807c804b01240098041006e2f6c4418a750049016e009897500c900de00f809a804b065c4bc401f802601240128975006e011402386a310d6289c00f806b01e64384104812e806f007c0248013004a25d40b386a310da293c0208c8b1285007e02b80cb00d623e400f857700b6))) (q (q (ReplayFast.packedGroup 4 0x10c07f83e1031a048a003ccdf000e24a400680111bda01bc06d8024802300241b1400d8002001c4948009000a054c2e980eb01c63c24684886d149e038425a84bf04ae098404d80150022006c324864505860dac0b78558800f00240068007028a032c66f800102a600142e980df023e43840ab812b05720a1c07681f9238a02944b04007801a01dc0008153000a00240098cf110d6289c4b08357000e1414238802c801b032c0008153000a174c07980eb026e038c0ad8139021e0034870813f03f20524039836b03f6460c1d8817903c900a65ed8da901ae00ba00ec009114623f46fb892e802b03ac00480f3032203d2002c033000a00540004005803a071400280cf001203cc08580e5005224a421584bf0062220c0288eb100be0a1c5c0803901ed00a600082770076001200ec033000a033c0008681005200dc00a8929003a00c444188911d620a1c4b0818f25ce308a018c009101a29d47578cf1007204ca00ec029000a000400a80e504ee033c004825700620074133803d823a0644091401d81ca033c004801d023a00f4091401d84ae00042e9834f02e6007432e857905860f5c16a4031800a000400a80e5005224a413b80cf01e6250c4b084c9006225e40838b1510da0a1c3078a2f01ee058c00e403da7c6006a01bc001000a) (ReplayFast.packedGroup 3 0x28bc5278011097e3ac40148eae802300240018007000a003400b8cf501d6003c0088961020a00240018007000a003400b8cf51bda0b9c007897910da293c51780d90055004612b80010006011c00280070aee174c0418114801f24a4006c007000600140008021008d001e00181670001000e002800900061b9c00380cf01ca010c07f800d07c200f2003c003038a001c49484bf010a004403740078002054c0018093000a0714004801f19be33c44368a4f17b6322c25a800f1285000e003800d019e0394002804301fe0f8409180390012042c0018cf110d6268c4368a2f023a064412b8eaf0039003606780e5000a)) (q (ReplayFast.packedGroup 2 0xc0058339000a001c4bc88750f4a21ac5598a2710da293c517800f001a15dc06780010ba6258406080ad0852031c00880bf004d004600380190009002e0008003008e003400380cf0012002c00285d301e6005c00886e70df2052c1698023006900460048003000e0014006801719ea0b9c007897910da) (ReplayFast.packedGroup 1 0x670066001400085d30012000c0038577001e002c19c897910da28bc5278011038a0032008c0cf097e00fc5ed400d8012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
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
  intro h17 h21 h44 h53 h56 h58 h64 h107 h120
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u93 := (R (R (R Z4086 u29 29) u56 56) u120 120)
  have u43 := (R (R (R Z4128 u56 56) u107 107) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1347 u19 19),(R u71 Z1999 71),(R Z2695 u120 120)⟩,⟨⟨Z528,Z3875,Z528,Z528⟩,(R u93 (R Z1478 u85 85) 93),Z2268,(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨(R u7 Z706 7),Z4094,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1620,Z2379,Z3197⟩,⟨Z993,Z1806,(R (R Z2562 u49 49) u58 58),Z3373⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3733,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1381,(R (R Z2061 u72 72) u120 120),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z568,Z4020,Z568,Z568⟩,(R u93 Z1513 93),Z2309,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨Z751,Z4114,Z751,Z751⟩,(R u65 Z1670 65),(R u43 Z2399 43),(R Z3234 u64 64)⟩,⟨(R u71 Z1144 71),Z1847,Z2586,Z3432⟩⟩,⟨⟨⟨Z440,Z3780,Z440,Z440⟩,Z1403,(R (R Z2140 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨Z619,Z4041,Z619,Z619⟩,Z1553,Z2336,Z3097⟩,⟨⟨(R Z790 u72 72),Z4141,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1720,(R Z2459 u64 64),Z3259⟩,⟨(R u121 Z1246 121),(R u6 Z1909 6),Z2625,Z3515⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3837,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1419,Z2168,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z667 70),Z4061,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1578,Z2359,(R u121 Z3137 121)⟩,⟨⟨(R (R Z948 u67 67) u81 81),(R (R Z4164 u56 56) u120 120),(R (R Z948 u67 67) u81 81),(R (R Z948 u67 67) u81 81)⟩,(R u43 Z1751 43),Z2475,(R Z3312 u120 120)⟩,⟨Z1306,(R u70 Z1950 70),Z2661,Z3606⟩⟩⟩,⟨⟨⟨⟨Z187,Z3707,Z187,Z187⟩,Z1369,(R u71 Z2004 71),(R u53 Z2703 53)⟩,⟨⟨(R Z552 u44 44),Z3879,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1493,(R Z2272 u107 107),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z721 71),Z4099,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1625,Z2384,Z3201⟩,⟨Z1000,Z1828,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3382⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3742,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1385,(R u57 (R u43 Z2067 43) 57),(R u53 Z2818 53)⟩,⟨⟨Z575,Z4025,Z575,Z575⟩,Z1518,Z2323,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z760 u8 8),(R (R Z4119 u56 56) u120 120),(R Z760 u8 8),(R Z760 u8 8)⟩,(R u65 Z1679 65),Z2412,Z3242⟩,⟨(R u71 Z1156 71),Z1851,Z2591,Z3441⟩⟩,⟨⟨⟨Z450,Z3786,Z450,Z450⟩,Z1407,Z2148,(R u121 Z2932 121)⟩,⟨⟨(R u6 Z635 6),Z4046,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u93 Z1563 93),Z2341,Z3101⟩,⟨⟨Z886,Z4146,Z886,Z886⟩,Z1725,Z2463,Z3263⟩,⟨(R u121 Z1258 121),(R u6 Z1921 6),Z2642,Z3566⟩⟩,⟨⟨⟨(R u43 Z484 43),Z3854,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1423,(R (R u43 Z2191 43) u44 44),(R u121 Z2975 121)⟩,⟨⟨(R u70 Z674 70),Z4066,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1588,Z2363,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R (R Z975 u18 18) u19 19),Z1773,Z2481,Z3320⟩,⟨Z1315,(R u7 Z1965 7),(R Z2673 u56 56),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3713,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1373,Z2022,(R u53 Z2758 53)⟩,⟨⟨Z557,Z3883,Z557,Z557⟩,(R (R Z1502 u22 22) u29 29),Z2297,(R u121 Z3026 121)⟩,⟨⟨(R u71 Z729 71),Z4104,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1629,(R u43 Z2388 43),Z3207⟩,⟨(R u70 Z1095 70),Z1833,Z2573,Z3388⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3758,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1389,(R u121 Z2098 121),Z2850⟩,⟨⟨Z579,Z4030,Z579,Z579⟩,Z1523,Z2327,Z3086⟩,⟨⟨Z775,Z4132,Z775,Z775⟩,(R u65 Z1685 65),Z2424,Z3246⟩,⟨Z1190,Z1879,Z2600,Z3471⟩⟩,⟨⟨⟨Z457,Z3792,Z457,Z457⟩,Z1411,Z2158,(R u121 Z2936 121)⟩,⟨⟨(R u6 Z644 6),Z4051,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1567,Z2346,Z3105⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z4151,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1733,Z2467,Z3296⟩,⟨(R (R Z1290 u18 18) u25 25),(R u70 Z1935 70),Z2646,Z3572⟩⟩,⟨⟨⟨Z503,Z3861,Z503,Z503⟩,(R u93 Z1455 93),Z2260,(R u121 Z2979 121)⟩,⟨⟨Z682,Z4071,Z682,Z682⟩,Z1595,Z2368,(R (R Z3180 u58 58) u64 64)⟩,⟨Z981,(R (R Z1794 u67 67) u107 107),Z2485,Z3335⟩,⟨Z1319,(R u7 Z1976 7),Z2681,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3719,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1377,Z2039,Z2796⟩,⟨⟨Z564,Z4015,Z564,Z564⟩,(R u93 Z1509 93),Z2304,(R u121 Z3038 121)⟩,⟨⟨Z739,(R (R Z4109 u56 56) u120 120),Z739,Z739⟩,Z1636,(R u43 Z2394 43),Z3211⟩,⟨(R u70 Z1102 70),Z1839,Z2579,Z3415⟩⟩,⟨⟨⟨Z421,Z3763,Z421,Z421⟩,Z1393,Z2117,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u93 Z612 93),Z4035,(R u93 Z612 93),(R u93 Z612 93)⟩,Z1534,Z2331,Z3092⟩,⟨⟨Z784,Z4137,Z784,Z784⟩,Z1707,Z2435,Z3255⟩,⟨(R (R Z1212 u72 72) u120 120),(R (R Z1901 u69 69) u117 117),(R Z2619 u19 19),Z3509⟩⟩,⟨⟨⟨Z466,Z3823,Z466,Z466⟩,Z1415,Z2164,(R u121 Z2940 121)⟩,⟨⟨(R u6 Z651 6),Z4056,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u93 Z1572 93),Z2354,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z933,Z4156,Z933,Z933⟩,(R Z1743 u66 66),Z2471,Z3303⟩,⟨(R (R Z1295 u18 18) u58 58),(R u70 Z1944 70),Z2651,Z3578⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u107 107),Z3866,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u93 Z1466 93),Z2264,Z2998⟩,⟨⟨(R u7 Z695 7),Z4076,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1614,Z2374,(R (R Z3184 u58 58) u64 64)⟩,⟨Z989,Z1799,(R u121 Z2522 121),Z3351⟩,⟨Z1328,(R u71 Z1991 71),Z2688,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),Z3689,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,Z1353,(R u71 Z2000 71),(R Z2696 u120 120)⟩,⟨⟨Z533,Z3876,Z533,Z533⟩,(R u93 (R Z1479 u85 85) 93),Z2269,(R u57 Z3003 57)⟩,⟨⟨(R u71 Z714 71),Z4095,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1621,Z2381,Z3198⟩,⟨Z996,(R Z1823 u44 44),(R (R (R Z2563 u18 18) u49 49) u58 58),Z3375⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3735,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1382,(R (R Z2062 u72 72) u120 120),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z569,Z4021,Z569,Z569⟩,(R u93 Z1514 93),Z2311,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z752,Z4115,Z752,Z752⟩,(R u65 Z1673 65),(R u43 Z2401 43),(R Z3235 u64 64)⟩,⟨(R u71 Z1146 71),Z1848,Z2588,Z3434⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u9 9),Z3782,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1404,(R (R Z2141 u44 44) u58 58),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58)⟩,⟨⟨(R u93 Z622 93),Z4042,(R u93 Z622 93),(R u93 Z622 93)⟩,(R (R Z1555 u23 23) u29 29),Z2337,Z3098⟩,⟨⟨(R Z791 u72 72),(R (R Z4143 u56 56) u120 120),(R Z791 u72 72),(R Z791 u72 72)⟩,Z1721,(R (R Z2460 u44 44) u64 64),Z3260⟩,⟨(R u121 (R u93 Z1249 93) 121),(R u6 Z1915 6),Z2627,Z3545⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3839,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1420,Z2169,(R u121 Z2945 121)⟩,⟨⟨(R u70 Z668 70),Z4062,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1579,Z2360,(R u121 (R u93 Z3138 93) 121)⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z4165,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,(R u43 Z1754 43),Z2476,(R Z3314 u120 120)⟩,⟨Z1307,(R u70 Z1951 70),Z2662,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3708,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1370,Z2005,(R u53 (R u21 Z2715 21) 53)⟩,⟨⟨(R Z553 u44 44),Z3880,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1494,(R Z2273 u107 107),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R u71 Z723 71),Z4100,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1626,Z2385,Z3204⟩,⟨Z1001,Z1829,Z2568,Z3384⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3746,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1386,(R u57 Z2070 57),(R u53 Z2820 53)⟩,⟨⟨Z576,Z4026,Z576,Z576⟩,Z1519,Z2324,Z3083⟩,⟨⟨(R Z763 u8 8),Z4120,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u65 Z1681 65),Z2416,Z3243⟩,⟨(R Z1158 u85 85),Z1852,Z2592,Z3443⟩⟩,⟨⟨⟨Z451,Z3787,Z451,Z451⟩,Z1408,Z2154,(R u121 Z2933 121)⟩,⟨⟨(R u6 Z638 6),Z4047,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u93 Z1564 93),Z2342,Z3102⟩,⟨⟨Z889,Z4147,Z889,Z889⟩,Z1727,Z2464,Z3291⟩,⟨(R u121 (R u93 Z1261 93) 121),(R u6 Z1923 6),Z2643,Z3568⟩⟩,⟨⟨⟨(R u43 Z493 43),Z3858,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1425,(R (R u43 Z2193 43) u44 44),(R u121 Z2976 121)⟩,⟨⟨(R u70 Z676 70),Z4068,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1589,Z2365,Z3158⟩,⟨(R Z976 u19 19),Z1775,Z2482,Z3328⟩,⟨Z1316,(R u7 Z1967 7),Z2675,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) u22 22),Z3715,(R (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) u22 22),(R (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) u22 22)⟩,Z1374,(R (R Z2034 u8 8) u56 56),(R u53 Z2759 53)⟩,⟨⟨Z560,Z3884,Z560,Z560⟩,(R (R Z1505 u22 22) u29 29),Z2299,(R u121 Z3027 121)⟩,⟨⟨(R u71 Z730 71),Z4105,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1633,(R u43 Z2389 43),Z3208⟩,⟨(R u70 Z1097 70),Z1835,Z2574,Z3390⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3759,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1390,(R u121 Z2100 121),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z580,Z4031,Z580,Z580⟩,Z1525,Z2328,Z3087⟩,⟨⟨Z777,Z4133,Z777,Z777⟩,Z1687,(R Z2430 u107 107),Z3247⟩,⟨Z1191,Z1880,(R Z2615 u49 49),Z3472⟩⟩,⟨⟨⟨Z459,Z3799,Z459,Z459⟩,Z1412,Z2160,(R u121 Z2937 121)⟩,⟨⟨(R u6 Z647 6),Z4052,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1569,Z2348,(R u57 Z3106 57)⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z4152,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1736,Z2468,Z3297⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R u70 Z1938 70),Z2647,Z3574⟩⟩,⟨⟨⟨Z506,Z3862,Z506,Z506⟩,(R u93 Z1457 93),Z2261,(R u121 Z2980 121)⟩,⟨⟨Z686,(R (R Z4073 u56 56) u120 120),Z686,Z686⟩,Z1599,Z2369,(R (R Z3181 u58 58) u64 64)⟩,⟨Z985,(R (R Z1796 u67 67) u107 107),Z2486,Z3337⟩,⟨Z1320,(R u7 Z1977 7),Z2682,Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3721,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1378,Z2042,Z2797⟩,⟨⟨Z565,Z4016,Z565,Z565⟩,(R u93 Z1510 93),Z2305,(R u121 Z3040 121)⟩,⟨⟨Z745,Z4110,Z745,Z745⟩,Z1637,(R u43 Z2395 43),Z3231⟩,⟨(R u70 Z1103 70),Z1841,Z2580,Z3417⟩⟩,⟨⟨⟨Z433,Z3775,Z433,Z433⟩,Z1394,Z2126,(R Z2857 u120 120)⟩,⟨⟨Z613,Z4036,Z613,Z613⟩,Z1540,Z2332,Z3093⟩,⟨⟨(R Z786 u72 72),Z4138,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1710,(R (R Z2456 u44 44) u64 64),Z3256⟩,⟨(R (R Z1213 u72 72) u120 120),(R (R Z1902 u69 69) u117 117),(R (R Z2620 u19 19) u49 49),Z3510⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3830,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1416,Z2165,(R u121 Z2941 121)⟩,⟨⟨(R u6 Z653 6),Z4057,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u93 Z1573 93),Z2356,(R u57 Z3117 57)⟩,⟨⟨Z942,Z4157,Z942,Z942⟩,(R Z1744 u66 66),Z2472,Z3306⟩,⟨Z1296,(R u70 Z1946 70),Z2655,Z3579⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u107 107),Z3868,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u93 (R Z1475 u85 85) 93),Z2265,Z2999⟩,⟨⟨(R u7 Z700 7),Z4090,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1617,Z2376,Z3186⟩,⟨Z990,Z1800,(R u121 Z2528 121),Z3352⟩,⟨(R (R Z1344 u19 19) u25 25),(R u71 Z1993 71),Z2689,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3690,Z161,Z161⟩,Z1355,(R u71 Z2002 71),(R Z2698 u120 120)⟩,⟨⟨(R Z550 u44 44),Z3877,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u93 (R Z1480 u85 85) 93),(R Z2270 u107 107),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z717 71),Z4096,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1622,Z2382,Z3199⟩,⟨Z998,(R Z1824 u44 44),(R (R Z2564 u18 18) u49 49),Z3376⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3737,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1383,(R (R Z2063 u72 72) u120 120),Z2806⟩,⟨⟨Z570,Z4023,Z570,Z570⟩,(R u93 Z1516 93),Z2315,(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨Z755,Z4116,Z755,Z755⟩,(R u65 Z1675 65),Z2410,(R Z3236 u64 64)⟩,⟨(R u71 Z1153 71),Z1849,Z2589,Z3437⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u9 9),Z3783,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1405,(R Z2142 u58 58),(R u121 Z2930 121)⟩,⟨⟨(R u93 Z625 93),(R (R Z4044 u56 56) u120 120),(R u93 Z625 93),(R u93 Z625 93)⟩,(R u93 Z1561 93),Z2339,Z3099⟩,⟨⟨Z882,Z4144,Z882,Z882⟩,Z1722,(R (R Z2461 u44 44) u64 64),Z3261⟩,⟨(R u121 Z1252 121),(R u6 Z1918 6),Z2630,Z3563⟩⟩,⟨⟨⟨Z474,Z3840,Z474,Z474⟩,Z1421,(R u43 Z2185 43),(R u121 Z2973 121)⟩,⟨⟨(R u70 Z670 70),Z4064,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1585,Z2361,(R u121 Z3143 121)⟩,⟨⟨Z951,Z4166,Z951,Z951⟩,(R u43 Z1763 43),Z2477,(R Z3315 u120 120)⟩,⟨Z1309,Z1952,Z2663,Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3710,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1371,Z2011,(R u53 (R Z2721 u49 49) 53)⟩,⟨⟨Z554,Z3881,Z554,Z554⟩,Z1497,(R Z2274 u107 107),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z726 71),Z4101,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1627,Z2386,Z3205⟩,⟨Z1002,Z1830,Z2570,Z3385⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3749,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1387,(R u57 (R u43 Z2076 43) 57),Z2823⟩,⟨⟨Z577,(R (R Z4028 u56 56) u120 120),Z577,Z577⟩,Z1520,Z2325,Z3084⟩,⟨⟨Z771,Z4121,Z771,Z771⟩,(R u65 Z1682 65),Z2418,Z3244⟩,⟨Z1163,(R u53 Z1860 53),Z2593,Z3446⟩⟩,⟨⟨⟨Z453,Z3789,Z453,Z453⟩,Z1409,Z2155,(R u121 Z2934 121)⟩,⟨⟨(R u6 Z641 6),Z4048,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1565,Z2343,Z3103⟩,⟨⟨(R (R Z892 u66 66) u81 81),(R (R Z4149 u56 56) u120 120),(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1730,Z2465,Z3293⟩,⟨Z1269,(R u6 Z1924 6),Z2644,Z3569⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u9 9),Z3859,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1426,(R (R u43 Z2194 43) u44 44),(R u121 Z2977 121)⟩,⟨⟨(R u70 Z677 70),Z4069,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1590,Z2366,Z3178⟩,⟨Z978,Z1778,Z2483,Z3331⟩,⟨Z1317,(R u7 Z1968 7),Z2676,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3716,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1375,(R (R Z2035 u8 8) u56 56),(R u53 Z2761 53)⟩,⟨⟨Z562,Z3885,Z562,Z562⟩,(R (R Z1506 u22 22) u29 29),Z2302,(R u121 Z3029 121)⟩,⟨⟨(R u71 Z732 71),Z4106,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1634,Z2390,Z3209⟩,⟨(R u70 Z1099 70),Z1836,Z2577,Z3412⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3760,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1391,(R u121 Z2107 121),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4032,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1526,Z2329,Z3088⟩,⟨⟨Z778,Z4134,Z778,Z778⟩,Z1693,(R Z2433 u107 107),Z3251⟩,⟨Z1194,Z1883,(R (R Z2616 u19 19) u49 49),Z3473⟩⟩,⟨⟨⟨Z460,Z3801,Z460,Z460⟩,Z1413,Z2161,(R u121 Z2938 121)⟩,⟨⟨(R u6 Z648 6),Z4054,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1570,Z2351,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z929,(R (R Z4154 u56 56) u120 120),Z929,Z929⟩,(R Z1741 u66 66),Z2469,Z3300⟩,⟨(R (R Z1292 u25 25) u58 58),(R u70 Z1940 70),Z2649,Z3575⟩⟩,⟨⟨⟨Z512,Z3863,Z512,Z512⟩,(R u93 Z1458 93),Z2262,(R u121 Z2981 121)⟩,⟨⟨(R u7 Z691 7),Z4074,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1609 u64 64),Z2371,(R Z3182 u64 64)⟩,⟨Z986,(R (R Z1797 u67 67) u107 107),Z2487,Z3339⟩,⟨Z1321,(R u7 Z1978 7),Z2683,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),Z3722,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23)⟩,Z1379,Z2048,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z566,Z4017,Z566,Z566⟩,(R u93 Z1511 93),Z2306,(R Z3050 u107 107)⟩,⟨⟨Z746,Z4111,Z746,Z746⟩,Z1638,Z2396,(R Z3232 u64 64)⟩,⟨(R Z1105 u85 85),Z1842,Z2581,Z3427⟩⟩,⟨⟨⟨Z434,Z3776,Z434,Z434⟩,Z1395,Z2135,(R u57 Z2919 57)⟩,⟨⟨(R u93 Z616 93),Z4037,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1541,Z2333,Z3095⟩,⟨⟨(R Z787 u72 72),Z4139,(R Z787 u72 72),(R Z787 u72 72)⟩,(R (R Z1715 u2 2) u33 33),(R Z2457 u44 44),Z3257⟩,⟨(R (R Z1214 u72 72) u120 120),(R (R Z1903 u69 69) u117 117),Z2621,Z3512⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3833,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1417,Z2166,(R u121 Z2942 121)⟩,⟨⟨(R u70 Z661 70),(R (R Z4059 u56 56) u120 120),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u93 Z1575 93),Z2357,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R Z945 u67 67) u81 81),(R (R Z4162 u56 56) u120 120),(R (R Z945 u67 67) u81 81),(R (R Z945 u67 67) u81 81)⟩,(R Z1745 u66 66),Z2473,Z3309⟩,⟨Z1298,(R u70 Z1947 70),Z2656,Z3598⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u107 107),Z3873,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u93 (R Z1476 u85 85) 93),Z2266,(R u57 Z3000 57)⟩,⟨⟨(R u7 Z703 7),Z4091,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1618,Z2377,Z3192⟩,⟨Z991,Z1802,(R (R Z2537 u81 81) u117 117),Z3353⟩,⟨(R Z1345 u25 25),(R u71 Z1994 71),Z2693,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3696,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1365,(R u71 Z2003 71),(R Z2699 u120 120)⟩,⟨⟨(R Z551 u44 44),Z3878,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1481,(R Z2271 u107 107),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R u71 Z720 71),(R (R Z4098 u56 56) u120 120),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1623,(R u43 Z2383 43),Z3200⟩,⟨Z999,(R Z1825 u44 44),(R (R (R Z2565 u18 18) u49 49) u58 58),Z3380⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3739,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1384,Z2064,(R u53 Z2817 53)⟩,⟨⟨Z574,Z4024,Z574,Z574⟩,(R u93 Z1517 93),Z2317,(R (R Z3076 u44 44) u58 58)⟩,⟨⟨Z758,Z4117,Z758,Z758⟩,(R u65 Z1676 65),Z2411,Z3237⟩,⟨(R u71 Z1155 71),Z1850,Z2590,Z3439⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z3784,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1406,(R (R Z2143 u44 44) u58 58),(R u121 Z2931 121)⟩,⟨⟨(R Z628 u69 69),Z4045,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u93 Z1562 93),Z2340,Z3100⟩,⟨⟨Z884,Z4145,Z884,Z884⟩,Z1724,Z2462,Z3262⟩,⟨(R u121 (R u93 Z1255 93) 121),(R u6 Z1920 6),Z2641,Z3564⟩⟩,⟨⟨⟨(R u43 Z481 43),Z3841,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1422,(R u43 Z2188 43),(R u121 Z2974 121)⟩,⟨⟨(R u70 Z673 70),Z4065,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1587,Z2362,(R u121 (R u93 Z3144 93) 121)⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4167,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,(R (R Z1769 u3 3) u33 33),Z2480,(R Z3316 u120 120)⟩,⟨Z1312,Z1958,Z2667,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3712,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1372,Z2016,Z2753⟩,⟨⟨Z556,Z3882,Z556,Z556⟩,Z1500,Z2276,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R u71 Z727 71),Z4102,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1628,(R u43 Z2387 43),Z3206⟩,⟨Z1003,Z1832,Z2571,Z3386⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3756,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1388,(R u121 Z2096 121),Z2849⟩,⟨⟨Z578,Z4029,Z578,Z578⟩,Z1522,Z2326,Z3085⟩,⟨⟨Z772,Z4122,Z772,Z772⟩,(R u65 Z1684 65),Z2422,Z3245⟩,⟨(R (R (R (R Z1187 u8 8) u22 22) u23 23) u56 56),(R u53 Z1866 53),Z2594,Z3469⟩⟩,⟨⟨⟨Z454,Z3791,Z454,Z454⟩,Z1410,Z2156,(R u121 Z2935 121)⟩,⟨⟨(R u6 Z642 6),Z4050,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1566,Z2345,Z3104⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z4150,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1731,Z2466,Z3294⟩,⟨Z1281,(R u6 Z1925 6),Z2645,Z3570⟩⟩,⟨⟨⟨Z501,Z3860,Z501,Z501⟩,Z1427,(R (R u43 Z2195 43) u44 44),(R u121 Z2978 121)⟩,⟨⟨(R u70 Z679 70),Z4070,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1593,Z2367,(R (R Z3179 u58 58) u64 64)⟩,⟨Z980,Z1784,Z2484,Z3333⟩,⟨Z1318,(R u7 Z1974 7),Z2677,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3718,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1376,Z2038,Z2770⟩,⟨⟨Z563,Z3886,Z563,Z563⟩,(R u93 Z1508 93),Z2303,(R u121 Z3036 121)⟩,⟨⟨Z735,Z4107,Z735,Z735⟩,Z1635,Z2392,Z3210⟩,⟨(R u70 Z1100 70),Z1837,Z2578,Z3413⟩⟩,⟨⟨⟨Z417,Z3762,Z417,Z417⟩,Z1392,(R u121 Z2109 121),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u93 Z609 93),Z4033,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1533,Z2330,Z3089⟩,⟨⟨Z781,(R (R Z4136 u56 56) u120 120),Z781,Z781⟩,Z1705,(R Z2434 u107 107),Z3254⟩,⟨Z1200,Z1889,(R (R Z2618 u19 19) u49 49),Z3475⟩⟩,⟨⟨⟨Z463,Z3803,Z463,Z463⟩,Z1414,Z2162,(R u121 Z2939 121)⟩,⟨⟨(R u6 Z650 6),Z4055,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u93 Z1571 93),Z2353,(R u57 Z3111 57)⟩,⟨⟨Z931,Z4155,Z931,Z931⟩,(R Z1742 u66 66),Z2470,Z3302⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R u70 Z1941 70),Z2650,Z3577⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),Z3864,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u93 Z1460 93),Z2263,(R u121 Z2982 121)⟩,⟨⟨(R u7 Z694 7),Z4075,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1610 u64 64),Z2372,(R Z3183 u58 58)⟩,⟨Z987,(R (R Z1798 u67 67) u107 107),(R u121 Z2516 121),Z3341⟩,⟨Z1322,(R u71 Z1988 71),Z2687,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z3724,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1380,(R (R Z2060 u72 72) u120 120),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z567,Z4019,Z567,Z567⟩,(R u93 Z1512 93),Z2307,Z3052⟩,⟨⟨Z749,Z4112,Z749,Z749⟩,Z1639,Z2398,(R Z3233 u64 64)⟩,⟨(R u71 Z1142 71),Z1846,Z2583,Z3428⟩⟩,⟨⟨⟨Z437,Z3778,Z437,Z437⟩,Z1402,(R (R Z2138 u44 44) u58 58),(R u57 Z2921 57)⟩,⟨⟨(R u93 Z618 93),Z4039,(R u93 Z618 93),(R u93 Z618 93)⟩,Z1544,Z2335,Z3096⟩,⟨⟨(R Z789 u72 72),Z4140,(R Z789 u72 72),(R Z789 u72 72)⟩,(R (R Z1716 u2 2) u33 33),(R (R Z2458 u44 44) u64 64),Z3258⟩,⟨(R (R Z1215 u72 72) u120 120),Z1905,Z2624,Z3514⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3835,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1418,Z2167,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z664 70),Z4060,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u93 Z1576 93),Z2358,(R u121 Z3132 121)⟩,⟨⟨(R (R Z947 u67 67) u81 81),(R (R Z4163 u56 56) u120 120),(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,Z1746,Z2474,(R Z3311 u120 120)⟩,⟨Z1303,(R u70 Z1949 70),Z2657,Z3602⟩⟩,⟨⟨⟨Z527,Z3874,Z527,Z527⟩,(R u93 Z1477 93),Z2267,(R u57 Z3001 57)⟩,⟨⟨(R u7 Z704 7),Z4093,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1619,Z2378,Z3195⟩,⟨Z992,Z1803,Z2541,Z3372⟩,⟨(R (R Z1346 u19 19) u25 25),(R u71 Z1997 71),(R Z2694 u120 120),Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
