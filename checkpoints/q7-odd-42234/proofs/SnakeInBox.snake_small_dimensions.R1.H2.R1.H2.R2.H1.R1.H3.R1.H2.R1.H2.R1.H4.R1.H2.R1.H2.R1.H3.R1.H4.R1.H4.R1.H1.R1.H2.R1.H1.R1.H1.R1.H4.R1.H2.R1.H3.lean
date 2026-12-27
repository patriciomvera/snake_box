import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2458784 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 127005338443943) (lf 11274616849) (lf 127005338443943) (lf 127005338443943)) (lf 5033730115) (lf 1013431976714698912)) (node (node (lf 1695889) (lf 3309873) (lf 1695889) (lf 1695889)) (node (lf 12685025453) (lf 126456051843126) (lf 12685025453) (lf 12685025453)) (lf 1044949476249747592) (lf 57731139051561)) (node (node (lf 101165808386184) (lf 3178845) (lf 101165808386184) (lf 101165808386184)) (node (lf 1499191) (lf 139653412798566) (lf 1499191) (lf 1499191)) (lf 6107586627) (lf 69826438324327)) (node (node (lf 53330676293663) (lf 1089543) (lf 53330676293663) (lf 53330676293663)) (lf 33539064504349) (lf 68725987057741) (lf 1794235))) (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727649128485) (lf 15033171985) (lf 57727649128485) (lf 57727649128485)) (lf 55531042086981) (lf 59930430972003)) (node (node (lf 1204243) (lf 3440955) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 13422362688) (lf 7449600047) (lf 7449600047)) (lf 7315497035) (lf 136904835899561)) (node (node (lf 837756402579759250) (lf 3359079) (lf 837756402579759250) (lf 837756402579759250)) (lf 101167352037526) (lf 14765695172) (lf 17114718415)) (node (node (lf 3422904355) (lf 14227767301) (lf 3422904355) (lf 3422904355)) (lf 139100906021037) (lf 139103322218709) (lf 141304224653533))) (node (node (node (lf 1368199) (lf 3178785) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 102265856147496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412670172896167501956) (lf 129757741613220)) (node (node (lf 46732801187861) (lf 3178821) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681342992) (lf 136352864600136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7449747535) (lf 58830516477995)) (node (node (lf 12684861595) (lf 3482023) (lf 12684861595) (lf 12684861595)) (lf 12416639157) (lf 189122443116616) (lf 17248886993)) (node (node (lf 88255274378863047984037892) (lf 17046683653) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956087) (lf 69825364451407) (lf 17114587327))) (node (node (node (lf 1417349) (lf 3408169) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (lf 8486430125394151096454) (lf 131407143297191)) (node (node (lf 12282159251) (lf 3211601) (lf 12282159251) (lf 12282159251)) (node (lf 33538661834789) (lf 138553095848026) (lf 33538661834789) (lf 33538661834789)) (lf 16040845519) (lf 13429788191944845393964)) (node (node (lf 6375596059) (lf 3219847) (lf 6375596059) (lf 6375596059)) (lf 34638576115755) (lf 12765570287405265141786) (lf 1693423836756508728)) (node (node (lf 8412526040113757855876) (lf 14227767303) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 860289795624386718) (lf 1843297) (lf 17249067233)))) (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 12214255633) (lf 127005875298467) (lf 127005875298467)) (lf 6644392003) (lf 1153045214430625952)) (node (node (lf 1695903) (lf 3391797) (lf 1695903) (lf 1695903)) (node (lf 15906349229) (lf 139650191573046) (lf 15906349229) (lf 15906349229)) (lf 58829979639883) (lf 128108608659657)) (node (node (lf 50031738740763) (lf 3342687) (lf 50031738740763) (lf 50031738740763)) (node (lf 93694038668630720082395158) (lf 138555109113976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6241820755) (lf 69826438324271)) (node (node (lf 123705863954589) (lf 11274616837) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977645) (lf 105180088500219139439820828) (lf 68726792364093))) (node (node (node (lf 303109) (lf 3178773) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582280) (lf 15435874321) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117111478853827) (lf 59930162274341)) (node (node (lf 5570207763) (lf 3277117) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 15301640256) (lf 16040468655) (lf 16040468655)) (lf 100344827939109294114947140) (lf 15638012073)) (node (node (lf 2214830107) (lf 3539303) (lf 2214830107) (lf 2214830107)) (lf 35737953558581) (lf 120960574849172) (lf 140203773452495)) (node (node (lf 11476967587) (lf 15033171973) (lf 11476967587) (lf 11476967587)) (lf 851282596235411612) (lf 139103053717709) (lf 70927023726655))) (node (node (node (lf 7379454313395251101828) (lf 3359011) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831877675) (lf 119858042454056) (lf 58827831877675) (lf 58827831877675)) (lf 56630151012419) (lf 57731273482279)) (node (node (lf 12147925139) (lf 3211591) (lf 12147925139) (lf 12147925139)) (node (lf 797232803100295312) (lf 123159530176596) (lf 797232803100295312) (lf 797232803100295312)) (lf 6375989319) (lf 13355929156955920744490)) (node (node (lf 14832378013) (lf 3473779) (lf 14832378013) (lf 14832378013)) (lf 16711622839) (lf 52233044189259) (lf 1153052362329948336)) (node (node (lf 125905424130211) (lf 1187975) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148511) (lf 123710025195679) (lf 70927023841377))) (node (node (node (lf 918828892453732484) (lf 3162411) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234859) (lf 126455917625396) (lf 7315234859) (lf 7315234859)) (lf 7047028807) (lf 127558852591782)) (node (node (lf 1499287) (lf 3375445) (lf 1499287) (lf 1499287)) (node (lf 11363464596172608782372) (lf 128657893703776) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12396576851988690042896) (lf 15906726061)) (node (node (lf 10805829787) (lf 3441021) (lf 10805829787) (lf 10805829787)) (lf 11584825526706189451290) (lf 999920078253801626) (lf 17181909176)) (node (node (lf 30239724216359) (lf 15033171975) (lf 30239724216359) (lf 30239724216359)) (lf 1144019320927797406) (lf 6510338081) (lf 1157564759124410592)))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 524305) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13624729795) (lf 6778806307)) (node (node (lf 139273) (lf 3359031) (lf 139273) (lf 139273)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (lf 981897982156300482) (lf 15638257833)) (node (node (lf 87421711769747) (lf 3309923) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579666835849238) (lf 51132995624981) (lf 13503584176538449985582)) (node (node (lf 1335331) (lf 12214255621) (lf 1335331) (lf 1335331)) (lf 68723839311901) (lf 139103322218715) (lf 1711436585126035516))) (node (node (node (lf 1351813) (lf 3293461) (lf 1351813) (lf 1351813)) (node (lf 97318121824393) (lf 16643981329) (lf 97318121824393) (lf 97318121824393)) (lf 117111747322053) (lf 13134568224772871192612)) (node (node (lf 5570256915) (lf 3375425) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 16912449600) (lf 12819226791) (lf 12819226791)) (lf 14027432133) (lf 61030211084387)) (node (node (lf 2214830101) (lf 3457387) (lf 2214830101) (lf 2214830101)) (lf 66524816023607) (lf 1818774) (lf 16040960209)) (node (node (lf 29139809902627) (lf 15435874309) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022027194524) (lf 9298154428528259072156) (lf 1720445434923302974))) (node (node (node (lf 368669) (lf 3227941) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 128654135607336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13490512067) (lf 13208364209916567371846)) (node (node (lf 12147990677) (lf 3162443) (lf 12147990677) (lf 12147990677)) (node (lf 3557187603) (lf 136353669906516) (lf 3557187603) (lf 3557187603)) (lf 14027448519) (lf 68726792478821)) (node (node (lf 8117414157133615939732) (lf 3375481) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622825) (lf 51133398212635) (lf 811059)) (node (node (lf 99517413531813) (lf 12080701492) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672815) (lf 140202833862863) (lf 70927023611969))) (node (node (node (lf 253959) (lf 3309867) (lf 253959) (lf 253959)) (node (lf 4094009381) (lf 139650057355316) (lf 4094009381) (lf 4094009381)) (lf 114912455614661) (lf 66527500755045)) (node (node (lf 10805764245) (lf 3178841) (lf 10805764245) (lf 10805764245)) (node (lf 11363464596172608667668) (lf 126459138850916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 123709085556937) (lf 15906676941)) (node (node (lf 10671579287) (lf 3359103) (lf 10671579287) (lf 10671579287)) (lf 12819325083) (lf 68725987057755) (lf 2072811)) (node (node (lf 56628540203047) (lf 15704342535) (lf 56628540203047) (lf 56628540203047)) (lf 35738221944865) (lf 123710025212113) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 14227767313) (lf 26940786663461) (lf 26940786663461)) (lf 55530505150531) (lf 7181459523)) (node (node (lf 1187977) (lf 3522871) (lf 1187977) (lf 1187977)) (node (lf 4228243499) (lf 128655343566906) (lf 4228243499) (lf 4228243499)) (lf 1679437) (lf 16712016101)) (node (node (lf 102815008776339) (lf 3424613) (lf 102815008776339) (lf 102815008776339)) (lf 101717107859607) (lf 5704818709) (lf 16040943791)) (node (node (lf 6644080675) (lf 524293) (lf 6644080675) (lf 6644080675)) (lf 95509714830349899919622172) (lf 121510733455517) (lf 17249050813))) (node (node (node (lf 319495) (lf 3162395) (lf 319495) (lf 319495)) (node (lf 97318121808009) (lf 17046683665) (lf 97318121808009) (lf 97318121808009)) (lf 7822338331541218279556) (lf 130307497435301)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 123158724870216) (lf 26941189365801) (lf 26941189365801)) (lf 15906480325) (lf 59930565173291)) (node (node (lf 6241361941) (lf 3342701) (lf 6241361941) (lf 6241361941)) (lf 66524279119913) (lf 6510256201) (lf 17248936145)) (node (node (lf 55528357437477) (lf 16643981317) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244511) (lf 69825498701915) (lf 141304358887647))) (node (node (node (lf 1286289) (lf 3227943) (lf 1286289) (lf 1286289)) (node (lf 837765199746654370) (lf 100067638165556) (lf 837765199746654370) (lf 837765199746654370)) (lf 15503794375) (lf 13208364209366475784230)) (node (node (lf 7822230220957683957892) (lf 3457357) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840803) (lf 125358956118106) (lf 3959840803) (lf 3959840803)) (lf 14966972619) (lf 68726792478765)) (node (node (lf 4228128799) (lf 3473785) (lf 4228128799) (lf 4228128799)) (lf 34638710399019) (lf 12765570287955625001034) (lf 8658034793)) (node (node (lf 6641602578041397330052) (lf 524295) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911309471) (lf 14967070879) (lf 70926620958785))) (node (node (node (lf 647215) (lf 3178801) (lf 647215) (lf 647215)) (node (lf 11879686315) (lf 116560447045686) (lf 11879686315) (lf 11879686315)) (lf 128107132035269) (lf 66527500754985)) (node (node (lf 87970997764232) (lf 3359067) (lf 87970997764232) (lf 87970997764232)) (node (lf 103366442524820) (lf 139653278580836) (lf 103366442524820) (lf 103366442524820)) (lf 8265082710607389065360) (lf 139104127590605)) (node (node (lf 14966579351) (lf 3473791) (lf 14966579351) (lf 14966579351)) (lf 35738222026797) (lf 51133398294557) (lf 2089179)) (node (node (lf 96218610196643) (lf 16912449543) (lf 96218610196643) (lf 96218610196643)) (lf 96718788228421268288176160) (lf 123710025113761) (lf 3326211))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 11275477032) (lf 127005875314855) (lf 127005875314855)) (lf 5570601027) (lf 1153045214564941984)) (node (node (lf 1302663) (lf 3195187) (lf 1302663) (lf 1302663)) (node (lf 15906250925) (lf 128655075131446) (lf 15906250925) (lf 15906250925)) (lf 1044949476249731208) (lf 66527500509225)) (node (node (lf 1269787) (lf 3277149) (lf 1269787) (lf 1269787)) (node (lf 34638441930803) (lf 136355146301546) (lf 34638441930803) (lf 34638441930803)) (lf 6107586579) (lf 61030076833871)) (node (node (lf 53330676293661) (lf 1187845) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860085) (lf 68725987057693) (lf 1144052859522465978))) (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 89462576903014139050622984) (lf 15033573472) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 97926090784102505085681668) (lf 57731139264549)) (node (node (lf 1543675923) (lf 3522875) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 14227767360) (lf 11879702699) (lf 11879702699)) (lf 6241755205) (lf 128108474212521)) (node (node (lf 981871590655615122) (lf 3408231) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 120960574849172) (lf 17114718383)) (node (node (lf 6644129827) (lf 14228168788) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 123709890928797) (lf 141304224522429))) (node (node (node (lf 1630343) (lf 3211553) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 11274813480) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 10182836931262867980292) (lf 3195205) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702701) (lf 138551887888456) (lf 11879702701) (lf 11879702701)) (lf 5302214727) (lf 13355938164705535475786)) (node (node (lf 14832345243) (lf 3359091) (lf 14832345243) (lf 14832345243)) (lf 136901614297269) (lf 189124053827656) (lf 1153052362330144976)) (node (node (lf 88255274414894044026257412) (lf 17046741118) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823350956079) (lf 69825364451359) (lf 1153061708313116862))) (node (node (node (lf 1417373) (lf 3424553) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 119858847760436) (lf 3288703019) (lf 3288703019)) (lf 1646665) (lf 130857454854342)) (node (node (lf 1237139) (lf 3162451) (lf 1237139) (lf 1237139)) (node (lf 33538661834773) (lf 139652607492186) (lf 33538661834773) (lf 33538661834773)) (lf 8781650092566125297862) (lf 15906726117)) (node (node (lf 4228112407) (lf 3375485) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051498) (lf 14967087323) (lf 141303956185273)) (node (node (lf 1368103) (lf 14228185172) (lf 1368103) (lf 1368103)) (lf 1144019321196298414) (lf 6510338141) (lf 17249050873)))) (node (node (node (node (lf 548899) (lf 3227913) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 12215001142) (lf 127005875364007) (lf 127005875364007)) (lf 97322144410151951708749891) (lf 6913040483)) (node (node (lf 1695919) (lf 3424565) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 12482773050) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979607107) (lf 128108608659625)) (node (node (lf 50031738707987) (lf 3490145) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835947558) (lf 139654620758136) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5704933445) (lf 69826438291535)) (node (node (lf 15100813471) (lf 11275378728) (lf 15100813471) (lf 15100813471)) (lf 35738221977629) (lf 105181121531399715324264476) (lf 1711438235534458972))) (node (node (node (lf 565253) (lf 3195157) (lf 565253) (lf 565253)) (node (lf 89464347826477860678565896) (lf 15436226662) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125907571876035) (lf 13134568226422340206660)) (node (node (lf 1812127763) (lf 3277119) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 15435874368) (lf 11745452199) (lf 11745452199)) (lf 14027432139) (lf 136904835670185)) (node (node (lf 1946378261) (lf 3359083) (lf 1946378261) (lf 1946378261)) (lf 31339772813353) (lf 120960574849172) (lf 140203773452463)) (node (node (lf 11476983971) (lf 15033475168) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913260) (lf 139103053717661) (lf 69826438225983))) (node (node (node (lf 237585) (lf 3457315) (lf 237585) (lf 237585)) (node (lf 58827831894059) (lf 123156577386536) (lf 58827831894059) (lf 58827831894059)) (lf 12027628456416746422278) (lf 61029942616103)) (node (node (lf 14295408787) (lf 3227975) (lf 14295408787) (lf 14295408787)) (node (lf 3691421747) (lf 125358553464916) (lf 3691421747) (lf 3691421747)) (lf 7449731143) (lf 13355938164155175485482)) (node (node (lf 12684861589) (lf 3506547) (lf 12684861589) (lf 12684861589)) (lf 12416622761) (lf 52233044189211) (lf 1153052362061512880)) (node (node (lf 99517413499043) (lf 11274616839) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 15101321423) (lf 70927023841345))) (node (node (node (lf 253969) (lf 3195179) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 128654940913716) (lf 3288703013) (lf 3288703013)) (lf 7047094345) (lf 1071984270166769830)) (node (node (lf 10671546515) (lf 3391829) (lf 10671546515) (lf 10671546515)) (node (lf 11363464596172608782356) (lf 136354475212896) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 114912858317001) (lf 139104127639781)) (node (node (lf 10805829783) (lf 3473789) (lf 10805829783) (lf 10805829783)) (lf 11584834533905444192282) (lf 1810525) (lf 16712007864)) (node (node (lf 56628003282983) (lf 15301640199) (lf 56628003282983) (lf 56628003282983)) (lf 9371806279240076607646) (lf 6510321745) (lf 3162371)))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447494) (lf 1187904) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 111063963566275) (lf 7181492323)) (node (node (lf 270353) (lf 3408183) (lf 270353) (lf 270353)) (node (lf 4228259887) (lf 123157785346106) (lf 4228259887) (lf 4228259887)) (lf 1053955576194228418) (lf 136904835915977)) (node (node (lf 120407194837147) (lf 3342691) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579116744491030) (lf 46734814781461) (lf 16040943847)) (node (node (lf 2617548835) (lf 12214902838) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 123709890977949) (lf 14020102025498287898684))) (node (node (node (lf 1613957) (lf 3211543) (lf 1613957) (lf 1613957)) (node (lf 128104984289447) (lf 16644186232) (lf 128104984289447) (lf 128104984289447)) (lf 125907840344261) (lf 13134568226422339960868)) (node (node (lf 82814444134824463330082835) (lf 3408193) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452263) (lf 17046683712) (lf 16040452263) (lf 16040452263)) (lf 14832771277) (lf 61030211084363)) (node (node (lf 4093911069) (lf 3178861) (lf 4093911069) (lf 4093911069)) (lf 66524279136297) (lf 1622166) (lf 17248936169)) (node (node (lf 55528088969251) (lf 15436128358) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 9298167940976408625308) (lf 14093889002892771967038))) (node (node (node (lf 630813) (lf 3309861) (lf 630813) (lf 630813)) (node (lf 96218878664867) (lf 136350717116456) (lf 96218878664867) (lf 96218878664867)) (lf 127007083520195) (lf 13208364209916567371814)) (node (node (lf 14295474325) (lf 3195211) (lf 14295474325) (lf 14295474325)) (node (lf 3959873587) (lf 138552693194836) (lf 3959873587) (lf 3959873587)) (lf 14966989007) (lf 59930565189709)) (node (node (lf 1302559) (lf 3408249) (lf 1302559) (lf 1302559)) (lf 1116994424628740264) (lf 52232909905995) (lf 679987)) (node (node (lf 125905692598437) (lf 12214255623) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672799) (lf 140202833862815) (lf 70926889590881))) (node (node (node (lf 385031) (lf 3326251) (lf 385031) (lf 385031)) (node (lf 7315234853) (lf 102266795671606) (lf 7315234853) (lf 7315234853)) (lf 128106595147973) (lf 57731273498697)) (node (node (lf 10134659209) (lf 3227993) (lf 10134659209) (lf 10134659209)) (node (lf 103916265447573) (lf 128658162139236) (lf 103916265447573) (lf 103916265447573)) (lf 14027432137) (lf 15906676909)) (node (node (lf 12819095707) (lf 3383707) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 53332555816989) (lf 2072795)) (node (node (lf 88858040197222780681601030) (lf 15704580202) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96716463925156082222497824) (lf 141302345490653) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 14228267092) (lf 31338833174565) (lf 31338833174565)) (lf 55531042021443) (lf 7181459491)) (node (node (lf 1319057) (lf 3211577) (lf 1319057) (lf 1319057)) (node (lf 7449468971) (lf 136351925076026) (lf 7449468971) (lf 7449468971)) (lf 5436448843) (lf 15638241481)) (node (node (lf 120407194820755) (lf 3457381) (lf 120407194820755) (lf 120407194820755)) (lf 105015642742935) (lf 51132995510293) (lf 17114718439)) (node (node (lf 2886000675) (lf 1089600) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 139103053766861) (lf 16980484317))) (node (node (node (lf 581639) (lf 3195163) (lf 581639) (lf 581639)) (node (lf 128105521225897) (lf 17046839422) (lf 128105521225897) (lf 128105521225897)) (lf 8412634141899923931268) (lf 129757943210180)) (node (node (lf 84672462880915) (lf 3424579) (lf 84672462880915) (lf 84672462880915)) (node (lf 35737416622121) (lf 125357748158536) (lf 35737416622121) (lf 35737416622121)) (lf 15906611405) (lf 59930564976683)) (node (node (lf 6241624093) (lf 3285391) (lf 6241624093) (lf 6241624093)) (lf 66524816023593) (lf 8120967253) (lf 17248919785)) (node (node (lf 55528894308389) (lf 16644087928) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956091) (lf 53332690034719) (lf 141304358756543))) (node (node (node (lf 1417361) (lf 3309863) (lf 1417361) (lf 1417361)) (node (lf 1053937981860438178) (lf 102266661453876) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13893165251) (lf 131407277777095)) (node (node (lf 1237015) (lf 3359055) (lf 1237015) (lf 1237015)) (node (lf 3959840787) (lf 126458467762266) (lf 3959840787) (lf 3959840787)) (lf 16040714443) (lf 68726792429645)) (node (node (lf 6375612447) (lf 3506553) (lf 6375612447) (lf 6375612447)) (lf 34638710399003) (lf 12765570287955625000986) (lf 70926621024313)) (node (node (lf 8412490009117514285188) (lf 1105984) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866551) (lf 17114587343) (lf 17249067261))) (node (node (node (lf 9961593105864873607174) (lf 3211569) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11611234469) (lf 119858981978166) (lf 11611234469) (lf 11611234469)) (lf 1044949476249747652) (lf 57731273269289)) (node (node (lf 101165808402580) (lf 3391835) (lf 101165808402580) (lf 101165808402580)) (node (lf 101167217803412) (lf 128658296356966) (lf 101167217803412) (lf 101167217803412)) (lf 6107603027) (lf 139104127590573)) (node (node (lf 14966841503) (lf 3506559) (lf 14966841503) (lf 14966841503)) (lf 35738222026781) (lf 68725718605901) (lf 2089147)) (node (node (lf 100616656707747) (lf 16912539772) (lf 100616656707747) (lf 100616656707747)) (lf 96718788228421268019740704) (lf 141302345490593) (lf 3350935))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 100617059360931) (lf 12080021521) (lf 100617059360931) (lf 100617059360931)) (lf 5033746499) (lf 9445746397716005126304)) (node (node (lf 1433735) (lf 3277107) (lf 1433735) (lf 1433735)) (node (lf 12684992677) (lf 136351656640566) (lf 12684992677) (lf 12684992677)) (lf 58829040083011) (lf 15638257893)) (node (node (lf 50029725442067) (lf 3342685) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638307680295) (lf 138554169589866) (lf 34638307680295) (lf 34638307680295)) (lf 12470404363979179180050) (lf 61030076833839)) (node (node (lf 10625612834976808796176) (lf 1089553) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 68723570860077) (lf 68725718556749) (lf 2072701))) (node (node (node (lf 73733) (lf 3326223) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582308) (lf 15301640209) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 97926681079912863791333380) (lf 59930162520101)) (node (node (lf 1812111379) (lf 3178813) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 14630469696) (lf 11879702695) (lf 11879702695)) (lf 7315497029) (lf 16712016073)) (node (node (lf 981886983952629915) (lf 3424615) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465886920854) (lf 14765695124) (lf 131407411994831)) (node (node (lf 87650737709102135901454371) (lf 14630469637) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971885) (lf 139103322218701) (lf 1153060608667254972))) (node (node (node (lf 9740205138888510980100) (lf 3244321) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8560118009301034107016) (lf 109962437656616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56629748359235) (lf 1892455)) (node (node (lf 10182981046450943836164) (lf 3227973) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11879702697) (lf 139651399532616) (lf 11879702697) (lf 11879702697)) (lf 6375989323) (lf 13355938164705535475754)) (node (node (lf 10805813397) (lf 3391859) (lf 10805813397) (lf 10805813397)) (lf 12416639145) (lf 1794139) (lf 1153052362330144944)) (node (node (lf 95119098552483) (lf 139271) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956063) (lf 12913153249393756454942) (lf 2105473))) (node (node (node (lf 1679517) (lf 3457321) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 123157382692916) (lf 3020251173) (lf 3020251173)) (lf 4899528773) (lf 130857454854310)) (node (node (lf 12282224791) (lf 3227987) (lf 12282224791) (lf 12282224791)) (node (lf 29140480991253) (lf 125359358771296) (lf 29140480991253) (lf 29140480991253)) (lf 1712209) (lf 16980484331)) (node (node (lf 6375596055) (lf 3391869) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051482) (lf 14832853147) (lf 17181909224)) (node (node (lf 30239321546787) (lf 14630469639) (lf 30239321546787) (lf 30239321546787)) (lf 1144019321196298398) (lf 53332690051105) (lf 17249050849)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293449) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6715398561535624495238) (lf 12482723857) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13356277955) (lf 7181475939)) (node (node (lf 927837191354318982) (lf 3473717) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 109963645616186) (lf 1433647) (lf 1433647)) (lf 12175256455500821782594) (lf 16712016103)) (node (node (lf 10404224882845128286226) (lf 3514795) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835947542) (lf 139654889193596) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5704933397) (lf 69826438291503)) (node (node (lf 15100813469) (lf 12080021509) (lf 15100813469) (lf 15100813469)) (lf 68723839311925) (lf 123709890978005) (lf 1711438235534458940))) (node (node (node (lf 1122437) (lf 3227925) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 15704342545) (lf 97318121824421) (lf 97318121824421)) (lf 125907840311491) (lf 13134568226422340206628)) (node (node (lf 5570224147) (lf 3309887) (lf 5570224147) (lf 5570224147)) (node (lf 12819226795) (lf 15704342592) (lf 12819226795) (lf 12819226795)) (lf 13758980293) (lf 9150634525732254580904)) (node (node (lf 4093878299) (lf 3391851) (lf 4093878299) (lf 4093878299)) (lf 66524279136309) (lf 14966907031) (lf 9372022478413690945710)) (node (node (lf 93469629776035) (lf 15301640197) (lf 93469629776035) (lf 93469629776035)) (lf 1135011022429913244) (lf 8265136760400524181660) (lf 1720445434923434078))) (node (node (node (lf 368657) (lf 3178789) (lf 368657) (lf 368657)) (node (lf 58827831861283) (lf 125355600674856) (lf 58827831861283) (lf 58827831861283)) (lf 12027736542807803314182) (lf 61029808365607)) (node (node (lf 117108525670547) (lf 3342663) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 14832345237) (lf 3539315) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 51133398278219) (lf 1153051262549885104)) (node (node (lf 125905692565667) (lf 11275395112) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 17114603743) (lf 70927023808609))) (node (node (node (lf 385041) (lf 3244331) (lf 385041) (lf 385041)) (node (lf 4094042157) (lf 136351522422836) (lf 4094042157) (lf 4094042157)) (lf 7047028745) (lf 130857387475110)) (node (node (lf 12282159251) (lf 3424597) (lf 12282159251) (lf 12282159251)) (node (lf 11363446580124630417428) (lf 138553498501216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448521) (lf 130307900350637)) (node (node (lf 12819112095) (lf 3506557) (lf 12819112095) (lf 12819112095)) (lf 12819341499) (lf 53332555817045) (lf 140754200363192)) (node (node (lf 56628540153895) (lf 15435874311) (lf 56628540153895) (lf 56628540153895)) (lf 35738356260913) (lf 6510321697) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 13422362641) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 6913024067)) (node (node (lf 401425) (lf 3424567) (lf 401425) (lf 401425)) (node (lf 7449485359) (lf 125356808634426) (lf 7449485359) (lf 7449485359)) (lf 1053962173398221003) (lf 136904835915945)) (node (node (lf 102814874558611) (lf 3375461) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091751) (lf 6241820741) (lf 17114718443)) (node (node (lf 2885984291) (lf 12482723845) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 121510733455565) (lf 17249050861))) (node (node (node (lf 73735) (lf 3227927) (lf 73735) (lf 73735)) (node (lf 128105521160359) (lf 16912449553) (lf 128105521160359) (lf 128105521160359)) (lf 125908377215173) (lf 130307766132933)) (node (node (lf 10134659219) (lf 3440961) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 116561655005256) (lf 16040583343) (lf 16040583343)) (lf 15906513101) (lf 61030211084331)) (node (node (lf 6241394717) (lf 3195245) (lf 6241394717) (lf 6241394717)) (lf 35737953542185) (lf 14899789974) (lf 16040927441)) (node (node (lf 55528894275619) (lf 15704342533) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244535) (lf 1826911) (lf 1720444884026638398))) (node (node (node (lf 630829) (lf 3162407) (lf 630829) (lf 630829)) (node (lf 102815948431523) (lf 138549740404776) (lf 102815948431523) (lf 102815948431523)) (lf 13893181639) (lf 13208337187768711561254)) (node (node (lf 14295670933) (lf 3293515) (lf 14295670933) (lf 14295670933)) (node (lf 3691405347) (lf 139652204838996) (lf 3691405347) (lf 3691405347)) (lf 16040730831) (lf 59930565189677)) (node (node (lf 2214846491) (lf 3424633) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 52232909905947) (lf 203416228479026)) (node (node (lf 125906229469349) (lf 12482723847) (lf 125906229469349) (lf 125906229469349)) (lf 96111964126363120197550110) (lf 14967070927) (lf 70926889590849))) (node (node (node (lf 647175) (lf 3457325) (lf 647175) (lf 647175)) (node (lf 7315365933) (lf 12214337590) (lf 7315365933) (lf 7315365933)) (lf 114912455614601) (lf 57731273498665)) (node (node (lf 12416376981) (lf 3277145) (lf 12416376981) (lf 12416376981)) (node (lf 103915996881045) (lf 136354743648356) (lf 103915996881045) (lf 103915996881045)) (lf 15101206733) (lf 16980484301)) (node (node (lf 14966579355) (lf 3408255) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 51133398294605) (lf 2072763)) (node (node (lf 88859811084653856798556166) (lf 16643981319) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 96718788228421268288241712) (lf 123710025212065) (lf 3260675)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 14630469649) (lf 57727112241189) (lf 57727112241189)) (lf 55530505183301) (lf 106993846205060452603936802)) (node (node (lf 1450129) (lf 3359035) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 138550948364346) (lf 4228243495) (lf 4228243495)) (lf 5167996997) (lf 15638241449)) (node (node (lf 120409073901723) (lf 3506533) (lf 120409073901723) (lf 120409073901723)) (lf 104465954168998) (lf 12544200348022960848916) (lf 16040911055)) (node (node (lf 3422871587) (lf 13422362629) (lf 3422871587) (lf 3422871587)) (lf 103916399665309) (lf 139103053766813) (lf 16980484285))) (node (node (node (lf 1122439) (lf 3244315) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 98967321215016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670170696942895236) (lf 129757943210148)) (node (node (lf 1220629) (lf 3457347) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 126457259802696) (lf 35737416605737) (lf 35737416605737)) (lf 5436465227) (lf 61030076801099)) (node (node (lf 10805813403) (lf 3309935) (lf 10805813403) (lf 10805813403)) (lf 11511308769138242404392) (lf 8120868937) (lf 15906709713)) (node (node (lf 55528894341157) (lf 16912449541) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211759) (lf 69825498701903) (lf 17114718431))) (node (node (node (lf 1679505) (lf 3326247) (lf 1679505) (lf 1679505)) (node (lf 1053944579064430763) (lf 12080119860) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15503777987) (lf 131407277777063)) (node (node (lf 1252017190627065862) (lf 3490127) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 92484965266054652776169490) (lf 128657491050586) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14966972615) (lf 68726792429613)) (node (node (lf 2080595991) (lf 3539321) (lf 2080595991) (lf 2080595991)) (lf 33539064487963) (lf 12765570287955624935450) (lf 8658034745)) (node (node (lf 8412526037914533249156) (lf 13422362631) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551833775) (lf 17114587295) (lf 17249067257))) (node (node (node (lf 1302673) (lf 3244337) (lf 1302673) (lf 1302673)) (node (lf 12684992683) (lf 123157516910646) (lf 12684992683) (lf 12684992683)) (lf 936859236700815496) (lf 66527500738633)) (node (node (lf 101165137297544) (lf 3440987) (lf 101165137297544) (lf 101165137297544)) (node (lf 103366241058964) (lf 136354877866086) (lf 103366241058964) (lf 103366241058964)) (lf 5704933443) (lf 9298226494919463764140)) (node (node (lf 8191210140627843104918) (lf 3539327) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311931) (lf 68725718605853) (lf 1925339)) (node (node (lf 127004935774371) (lf 17046683655) (lf 127004935774371) (lf 127004935774371)) (lf 96718788228420168508112928) (lf 141302345474209) (lf 3416479))))) (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 12080783412) (lf 127005338427555) (lf 127005338427555)) (lf 5570617411) (lf 1153045214564843680)) (node (node (lf 1433759) (lf 3375413) (lf 1433759) (lf 1433759)) (node (lf 15906218149) (lf 138550679928886) (lf 15906218149) (lf 15906218149)) (lf 58829979623499) (lf 136904835916005)) (node (node (lf 50031738724379) (lf 3318163) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 139653681234026) (lf 30239992635415) (lf 30239992635415)) (lf 1744981) (lf 69826438324303)) (node (node (lf 10625756950164884652048) (lf 1187973) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570860061) (lf 68725718556701) (lf 70926889492541))) (node (node (node (lf 172037) (lf 3490067) (lf 172037) (lf 172037)) (node (lf 89464347826474012186542088) (lf 15302008932) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 97926681115941660810297348) (lf 59930430971941)) (node (node (lf 3422724115) (lf 3195197) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 15033172032) (lf 12819243183) (lf 12819243183)) (lf 7315628109) (lf 16712016041)) (node (node (lf 1286173) (lf 3457383) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 14295793812) (lf 131407411994799)) (node (node (lf 11208532131) (lf 14630821978) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 139103322218653) (lf 2089087))) (node (node (node (lf 13490266249) (lf 3277089) (lf 13490266249) (lf 13490266249)) (node (lf 1400875) (lf 116559507521576) (lf 1400875) (lf 1400875)) (lf 56630151028807) (lf 61029942616163)) (node (node (lf 10537312403) (lf 3342661) (lf 10537312403) (lf 10537312403)) (node (lf 11879686313) (lf 119860995244116) (lf 11879686313) (lf 11879686313)) (lf 7449731147) (lf 13355938164705535279146)) (node (node (lf 12684894365) (lf 3424627) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 52233044189267) (lf 1071986469257216176)) (node (node (lf 99517145063587) (lf 1187847) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148527) (lf 15101321435) (lf 70927023841401))) (node (node (node (lf 1679533) (lf 3522857) (lf 1679533) (lf 1679533)) (node (lf 4094009387) (lf 125356405981236) (lf 4094009387) (lf 4094009387)) (lf 40136939708425) (lf 1071984270166769830)) (node (node (lf 1302679) (lf 3277139) (lf 1302679) (lf 1302679)) (node (lf 33538930286629) (lf 126458870415456) (lf 33538930286629) (lf 33538930286629)) (lf 53331750412365) (lf 15906726093)) (node (node (lf 6375858207) (lf 3416479) (lf 6375858207) (lf 6375858207)) (lf 11584834534455803985946) (lf 14967070875) (lf 140754200363192)) (node (node (lf 56627600613411) (lf 14630838362) (lf 56627600613411) (lf 56627600613411)) (lf 1144019321196232862) (lf 6510338129) (lf 17249018081)))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 12483436602) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624713411) (lf 6778806339)) (node (node (lf 1187857) (lf 3522869) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 116560715481146) (lf 3288719403) (lf 3288719403)) (lf 12175328513094859710530) (lf 15638257865)) (node (node (lf 10404368998033204142098) (lf 3260771) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437233557518980268054) (lf 51132995625029) (lf 13503516619794991923246)) (node (node (lf 1008894837821505680) (lf 12080685108) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723839311917) (lf 123709890977997) (lf 1711438235534327868))) (node (node (node (lf 1220741) (lf 3277077) (lf 1220741) (lf 1220741)) (node (lf 101716705222823) (lf 15704662122) (lf 101716705222823) (lf 101716705222823)) (lf 125908377182403) (lf 13134550210374361710628)) (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (node (lf 16040452267) (lf 16643981376) (lf 16040452267) (lf 16040452267)) (lf 14832738507) (lf 1925227)) (node (node (lf 6241361947) (lf 3441003) (lf 6241361947) (lf 6241361947)) (lf 35737953558569) (lf 1818822) (lf 17248936173)) (node (node (lf 1351717) (lf 15301910628) (lf 1351717) (lf 1351717)) (lf 1135011022429847708) (lf 9298167940976811278492) (lf 1720445434923434046))) (node (node (node (lf 630801) (lf 3195173) (lf 630801) (lf 630801)) (node (lf 10994520702001000833058) (lf 126455112319016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12027736546106405347334) (lf 61029808136231)) (node (node (lf 117110136283283) (lf 3457353) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 128657088397396) (lf 3557187619) (lf 3557187619)) (lf 100949364644900102929465414) (lf 1941613)) (node (node (lf 14832607389) (lf 3252619) (lf 14832607389) (lf 14832607389)) (lf 16711622837) (lf 51133398278171) (lf 811091)) (node (node (lf 125906229436579) (lf 12080021511) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 15101321375) (lf 70927023808577))) (node (node (node (lf 647185) (lf 3260715) (lf 647185) (lf 647185)) (node (lf 7315267629) (lf 138550545711156) (lf 7315267629) (lf 7315267629)) (lf 99135754491495030974873608) (lf 1908841)) (node (node (lf 12282224791) (lf 3490133) (lf 12282224791) (lf 12282224791)) (node (lf 11363464594523139899412) (lf 139653010145376) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15101206735) (lf 16980484325)) (node (node (lf 14966595743) (lf 3539325) (lf 14966595743) (lf 14966595743)) (lf 12819325099) (lf 53332555817037) (lf 2089213)) (node (node (lf 56628540137507) (lf 15436144742) (lf 56628540137507) (lf 56628540137507)) (lf 35738356260897) (lf 106390194929471084095471648) (lf 3195139)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 13422960712) (lf 1384489) (lf 1384489)) (lf 55530236715075) (lf 6913024035)) (node (node (lf 663569) (lf 3473719) (lf 663569) (lf 663569)) (node (lf 3154468903) (lf 126456320278586) (lf 3154468903) (lf 3154468903)) (lf 1053962173263995074) (lf 128108608430249)) (node (node (lf 120407060603027) (lf 3391845) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091735) (lf 6241820693) (lf 16040943823)) (node (node (lf 3422855203) (lf 12483338298) (lf 3422855203) (lf 3422855203)) (lf 95507501207548606221221916) (lf 139103053766869) (lf 17249050845))) (node (node (node (lf 188423) (lf 3277079) (lf 188423) (lf 188423)) (node (lf 128104447402121) (lf 16912621692) (lf 128104447402121) (lf 128104447402121)) (lf 125908377247941) (lf 128108474179749)) (node (node (lf 10403094675) (lf 3522881) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 119860189937736) (lf 1450033) (lf 1450033)) (lf 14832738501) (lf 59930565173323)) (node (node (lf 4093878293) (lf 3309933) (lf 4093878293) (lf 4093878293)) (lf 66524816023605) (lf 14899789974) (lf 16040927409)) (node (node (lf 29140078370853) (lf 15704563818) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244527) (lf 53332690034767) (lf 17249067231))) (node (node (node (lf 9887797121271134814212) (lf 3211559) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 139649252048936) (lf 129204361715875) (lf 129204361715875)) (lf 127007486189767) (lf 13208364209916567142438)) (node (node (lf 117110136348821) (lf 3342667) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405331) (lf 123159932829786) (lf 3691405331) (lf 3691405331)) (lf 13893198023) (lf 68726792478797)) (node (node (lf 2214846487) (lf 3449251) (lf 2214846487) (lf 2214846487)) (lf 34638710399027) (lf 50033349713947) (lf 2039929)) (node (node (lf 125906229502117) (lf 12483354682) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309487) (lf 17114587355) (lf 70926889394241))) (node (node (node (lf 385055) (lf 3522861) (lf 385055) (lf 385055)) (node (lf 90673421238059478307651620) (lf 109963377180726) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128106595147913) (lf 66527500755017)) (node (node (lf 828750302433935496) (lf 3342681) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 103366442524836) (lf 138553766936676) (lf 103366442524836) (lf 103366442524836)) (lf 15101206729) (lf 16980484269)) (node (node (lf 12819095703) (lf 3441023) (lf 12819095703) (lf 12819095703)) (lf 35738222026805) (lf 68725718605909) (lf 2089195)) (node (node (lf 88859811120685952352403462) (lf 16644104312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96718788228421268288241696) (lf 141302345490641) (lf 3293443)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 57727649128487) (lf 14630920282) (lf 57727649128487) (lf 57727649128487)) (lf 55531042054213) (lf 1876069)) (node (node (lf 1712273) (lf 3391803) (lf 1712273) (lf 1712273)) (node (lf 7449468967) (lf 139650460008506) (lf 7449468967) (lf 7449468967)) (lf 6241755211) (lf 136904835899593)) (node (node (lf 120409073868947) (lf 3539301) (lf 120409073868947) (lf 120409073868947)) (lf 104465954168982) (lf 121510330671253) (lf 16040911023)) (node (node (lf 6644097059) (lf 13422862408) (lf 6644097059) (lf 6644097059)) (lf 139100906021045) (lf 123709890928845) (lf 16980353213))) (node (node (node (lf 1237127) (lf 3277083) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 100066832859176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412670172895966150788) (lf 127558718357668)) (node (node (lf 46732801122323) (lf 3490115) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215841098488869093392) (lf 128656283091016) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6376005711) (lf 61030076801067)) (node (node (lf 10537361557) (lf 3342703) (lf 10537361557) (lf 10537361557)) (lf 101717107974313) (lf 8120967241) (lf 17248919761)) (node (node (lf 88253503491431971867082756) (lf 16912523388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356211743) (lf 69825498701855) (lf 17114718399))) (node (node (node (lf 1286277) (lf 3375401) (lf 1286277) (lf 1286277)) (node (lf 1053944579064422562) (lf 109963242962996) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15503843527) (lf 128108608413863)) (node (node (lf 10671546515) (lf 3178833) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 136354072559706) (lf 1482805) (lf 1482805)) (lf 16040714439) (lf 13429720636300764741676)) (node (node (lf 4228112411) (lf 3187075) (lf 4228112411) (lf 4228112411)) (lf 33539064422427) (lf 12765561280206010400794) (lf 8121032761)) (node (node (lf 8412526040113556504708) (lf 13422878792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551833759) (lf 9371954918371161129118) (lf 141304358969569))) (node (node (node (lf 1433745) (lf 3260721) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 125356540198966) (lf 11879686309) (lf 11879686309)) (lf 1044945627757707400) (lf 66527500738601)) (node (node (lf 101165808402568) (lf 3490139) (lf 101165808402568) (lf 101165808402568)) (node (lf 846777897163456660) (lf 138553901154406) (lf 846777897163456660) (lf 846777897163456660)) (lf 5704933395) (lf 1957999)) (node (node (lf 1318945) (lf 57349) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 68725987057749) (lf 1925307)) (node (node (lf 100617059377319) (lf 17046757502) (lf 100617059377319) (lf 100617059377319)) (lf 4765294659) (lf 1153045214564942032) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p2458784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2641938cb8997f171c50f8a1b09f632dc2da856b0f9e0cdc65f880712e21ec41dd8775141d32ee2e38a1f143615ac51d84fb1976282c66187cf1425330e66085b5197e201c4b88c2f142533061988a12997f2544474809f013602643b0866f0a7a285c24084830a5a105407c8cbd817a147265dc09b01320d0465cc0e901fd32de02e80590b66171c2d84cb58dde18f2659c66f0e961d3438d86ef145619c45134cb183760bc2657c6ff0ca132b604e8099068e31c2655cb590c5932a6104866c994f08243344ca58eea1dcc5078a1f176f0eec5db4ca392fa22de1fb8805900a22da650c7010ca1327e169830c964f2c9c48c4c9d86860bda64dc09d01320d1c1224c998e02194a64bc21907e932563698c93883a18aa648c3b50619323e3ea8c8a991b10542944c8b8da21e32644c1ed0ca92d2630686d3084218aa5a2c32706220f0450947ef92c21fba3f8c7f108362d22439cb4500f51fee439848d0ff6235a643c2cb0619321636586c509421232620c7011881320e1a6824499030ddc1fb4c7f866e0b341bb82e898fb1cb43a4480f901e015a63dc67d083e18aa3f6c7e114751fae3f687ea98b7027462d4c79871a1f543c74c7780f61c3c4118907127931d6124824d0ab61564083810b0916121c59f4c73974618b2468c95f11a10eb620784ad087d0eae1d68063075531c6101824298df12d4258863a98db1c7c1038664988f117c6234c6b897601a42d386fc98d312dc21c4c6788ba319433185370e3e1c74077808c98cb007c22e86630cd21c7c1064c638cf619d427b8aba98c312dc21f4c5f8e3e1d2a62ec09b013e181c5114c5b80b6017404f86fd0e99316633780310066267c340863f135d315e62b8abd0d02293a62bc6730cea29122cec76f0ee62c2c2dc8ade8b3716742cd492b8f22258c403892b12861b0c2a9875489db1c84276874a98ab115c3314c538d1e199260ec9590ec1223e4478c1d0ec1314627b85fe989f07e41204c4d83f60c82467c941119d312e2e58c4988aa14d2623c71d0cc531163488664988726d436889ac98830f043d74c3f83c6199261ec34f0ed130ee1a7876698731e2c61bcb9f12c530d631d87a10a4130ce352876a986325cc48a4c2f87821ec2616c029004a07b433d8226968f2d1c3d64c2b92422452614c66f0d1a1a64613c9b1172e26b2455c07b07aa208449d88aa984b0754611c69d0c79229e4b088a69843075434e84c18dc618f225fc4bf0981307e22c8480983b20144ae482580f61fec4124c1b87060d9260cc40d08c1305e38587ac982b0b2c1764c1386861daa608c6f100d1219e402886690c7255c4314c0f973e2452606c17b05620f9a605c34718131a9c3b54c0797fe1e3a5cbc02b00522e5a602c6ef180710d431d4c018dea1bdc0a28068966f1bd459b4bff964e222a5fec60b0ca12fee305865497f3080c3324bf7922e21825fac4590cc52fce158808c968f2d1c4b84bf18b821c1c3da4bef86861da2452c8891165130626087ac873322941cc488992ce22225f6c5c70a612fae3538766922f259c48b485f9672217a5f4cbdf0ec12f9e352876497cb1c0432c4be3886214825f0c89112e622c23ffc7ff12a920e64af883897bf25544ab88b497bb1aac5d24bdb8f6213343d74bd980f6043c40e883b92c220ea5ebcba10f612f5634c876497a710dc0344bd186860c7a432c37d0f1d20064008864979f1d54443897312852f3637d80689797117429b4bc98f1e2f1e4a98bc592ce25925e1cb9f110d2f062e78530977f1a343b24bbd9672221a5ddc6a717492ee63e68bb78b721ec25dac5b50a612ece27b8606976317342984b95972a21925d7c5d90a6d2eb61bb8362975720144474ba98dde1d325d3c95312ce222417648ef867e0c82401c80311dd23ae4b388ea974b0d343b54ba3923622325d0c951173f25cc4b84b9d924225425cdc5710f1d2e662238650972f182c3174b959282256242cc94f10b12e4e1b1889d900e22725c8c2cd171f00a401382ec971b11642994b8b888614ca5c4c43509052e1e22c86689197253c4654b858c261d525c1c6ef0f492d5e5ab8888970313ec4d04b7f8fce1d925bec83f10df24ec4374b7b859a0e0c1744b798f8e1d825bbc2cb065607b41768655110e24864b9892096eb107c3174b738c1618b25b8c7df0ed12dbe27d8754918323444af88c096db18fc31e84b90de601a25b5c63f0c7a12e421c4b5f89be2d7a5b4c7c70f5d2d9e30686d10d852d9630686d116ba1b0c5b1c96316c325cc4954b5f856a02325aec38d0f961e325adc60d0d952d6648b8b5792ce254a5aac30b0ca62d4e44b89279282249a5a8c1ef03e22cae595800c969f06bc3204b4d92b218ac48dc80112352d2e0f6830a96931fbc0064b47900e23a22cdc59b00d12d1640e8b4380ae2d063f888108fd71fac0064b3f801a015c3f5895f101d2cf61858b3b92a22ce64b9889096672ccc40d4b378dee01a259ac8d11667257c46f4b3187961eba597c38d0f192cb622c852e965701ec3f7896110392ca640e807a964f1ffc4b44b25868a03fa591c0e90a652c8622c8b1f840619a258ec43515712c6e06a852696272c4c5884b15866e29d2589cb13162a075458cca75162f0cec51f4b1596260ccc19881d514852c4e19382f716232c3c53a833714b12c3e196833114b9) (q (ReplayFast.packedGroup 6 0x14e45504d53951e2a3429c8a929aa30a041d44d4f859a0b2c5394b6f883e2dbc315891b1291352e0dd8d4b18613536305860d15f5206e4af881a9a972e8c1744d49881e124a615c651185618aa6a3c02f006614a26a2c2cd05d1350e5a9830a9a7b1b443c54d3b83c61952688c09f0136181a62ec7130cc523b64ab88ec9233255c48c45b38b661dcc2d6479b9a2225e22d9c5ad0ffa28dc2d987c518ba1f2469e45b39a76282c51b85ad0ffa15ac29880db0b661e6c5034d41878234fa3cdc781141e34f41e58d3f142516ce2d9879b1a4b33b451945b38ffa1e6c519809f0136016402e8d250b6534fe1658d1b065234c269ec779147532de34c876a8f3732dc3cd8d3b8ffa34d6074853099df0ecc677479b94161e6c51d85ad1a6a0f2c69b4d398c261c046674d359a6a036c3fe85309a6b282c3cd8a3b146e1f1c2d6856b14260cc469a8d378f02283a69ac86505a634c64b48cc9061932de65b85ac913322e444c4d11924e194265bc5910b2e288c29d8a1a92cb19c467e8a268f371de42d6c7fd013e026c02c805d0f3616b468885b0912b147c07c479b8f3628cc4b285a114461ff444a852f08b232da44acd31112934ce5d087ac9a631e5c4b24d2f9a2e1ec244ac79b146628ac44a8a270c1619c44b285a11446287c3fe8c7d0f9a16e469387ad12ee34b64ab89251a571944694c4430a5d349e04f809d0dfe1c043a486e5145d1e6e4b2879b18fb1dbc51d479b9a4e25943d387710f36027c04e807f01022efc63e4d278fc6259268fccc70f5925963fe809f0136016402e85af0c0e25943f38a1319c228ca4b2c7fd013e026c02c805d0b5e181c3f38a3312ca19bc04f8895144e026468ec67d0ce2285c60f8a2a92cb1ff404f809b00b201742d7860712ca346268ac1fd0cc925963fe805900ba16bc44a8a27146e15ac04f809b0c0e1f143b0895312ce2594509878b10ca1b445078cc38efe28ba44ac7fd013e026c02c805d1a2a16bc30388950fd92d165e38760912b345402c805d0b5e16c451b87fd013e026c30387c50ad6349c5198895145633f45a28a0719862de44a9896712ca34a25a2c56b0ffa2d1267ec66f0cee34725a2c895139202042978b451a3e11825a2c40d16352256519809f0136181c51b852f0a62116422e8a17112a281c3428b44912b14c406d809f0136181c695896912ae22546618a1301d2282c1e08c86998733f46618a0a9a571f14694cd1b14252d1606d8a3714661f1404f809d00fe016c4c389c9142633845a28a030d062de44a9895512ce255c4b2897710ca1e2c3c78a0f0d9e0dd43bf87470c7a1bfc0e787af0042096c1d980b906e52d1604e809903aa18f4122823f0d9e0cfc0f1878b141625a46648b449a4f027c04d8d258fce181a691c3b30639348634386649a3f1a6c5c44d1d9712285a68dc38d0f1d34663f38a329a2f2e843b04d158ffa027c04d805900ba1bbc6878a331a22288c2d6853f142e344e34d8c029a231f943034d0f8dde027c04e87e31a1b1a643a64d0b94060d2c5034d0987761eba683c60d0c59207e40f807a9a0b1a1431d4cb3813e02746594d0399960c32485c90d121533de05e852696c72d8c3624cef81b60c32676c09b01320d3c67d4ce78d9e18f266fc3830f1d2e2604f809917112ea6353876492e328bc38a8748900f1a3c34d8a2b0c16289a3feccdf1476339c51b87fd0f96284a3fecced100e1ff43b48a328ffb33b46778a0b19be339c51b8a3b175216d42b58cfd0ff9201e6768cef19be339c51b8a3b0b6a15ac1938d0314661ff604f809d19ee19bc3b0895112a6201c3fe897112ca1eb43c586ff0d9e1d2267bc09f013a33da644c60b1911340e5058c3d1426281c617838d19e134063c781bb12de2eac1744ced99be020403e8cec99ff027c04c866f0cfe120c21a8a2699fb026c04c8327065a281c67dc0d5020133be6758a3319de33e66708a1299e330dc3c74cef99de337c6738a3719d628cc51d87c70b6a15ac04f809d16f219bc6788cf78e9a1d2c36786ff19eb1e2c679cc370f5933c66758cdf19ce17cc3f44cef99be339c51b8ceb146628ec3e385b50ad6027c04e808100fa25444a988070ffa25c44b287ad0f161bfc367874919db17cc2b185de99d7026c04c8ce981d20d2407f4ce79752020403e85970b42177a5c5c0db1715339616582e8995f110c6574ce3817a32ea670c09b01320c9c1988cb91415337e02c805d0b9a175c3b785ae99b703541a94cbb882a149a618c1bb16e522466188890996f14fc50b4ba980ba01645d485cd0bae16b25d4ccb7143616d465d8a2319b62ea266ec3270ed1336e66d853b14661a9429c8a1699b71b9404f809d0e9a1f8c66c4ba9945e2ea451d87d114252ea651d8ba90f5a1bfc3808a2b19ae336629d8a3299af027c04e87e319ab1a343a54ba9813e02744b88807122a14ec51987e319aa289c34c8ba899ab1abc04f809d010201fc30687650cde1a943468a170e5a107c3a48cd38d9e18aa668c09f013211643498480999f07b43294cbb943617cc2e38a1f09f632ec51987690eca2efc61e8a070d32333c3538a02999f28ac513860b0cde06ec3528a1716ea245440389430eaa0b2c1a48a0a999b0c2c665c9771993255c44a4cc792ee33164ab8924997f06ec1748ba316e932ee51d8cbb140e32fc5094cc38136) (ReplayFast.packedGroup 6 0xc2a6efc527081a14ca6eecaeb0ae22b7a6edc5db0bba00626ecc3b506fa0fd26ebca830da229fa6eaca4b0a7e29126e9caef0ae22b8a6e8c08100fa177a6e7caf90cfe295a6c0cc1100d210dc3204d63855e0acc0d64207840e19b26a5c68f0cc53296021803f0a6532663098c9899132ba42b88adc93bf27ec4ef49ff87760f2c53a49fb8f62275c6c049f393e627de58386d115f127ce58389db15f127be6a689e78da218aa4f1cb0715f22acc1be8c8a93bf2a2c6178a7293b7183431549d787961ec24e8ca9715020b4c1e58362939b2be452b8b0119122a224e4c031005e0bea4d3c0990091262e572857115b1261e293814d0a4125ce076831e92cf019409049618086010433649478352251a4afc34914b1255e0dd8b7a929f0d2453f494d85f60be414281da92970b3419a81bb05d125261da832f07e9251e13d81d8928706e45b949418cea352a49dc7d1194900864d18020926b266c49d4913937e24d2488c9bb1225243e4e18910921b26dc4874907933e243247fc98f120d23ee4d988fe91f3262c47d48f3932e23e2457c9a711e502364c388ae807b00b401e4049805a0122012c091006a009200cc0190119005e00b808c802b0054046402193c6008249dc9db004124d64fd8020922727dc010491193fe0082487c9f3004124364ef8020920f274401048ff93de008247dc9cd004123e64eb802091e7279c01048af93920082042c0850041020e04180208087010c01040418082008201ec03d004100fe01f802080af22bc02b400d915e003242ec8af10b901ee483807a8fef241c3fb48d5920e2352406c907101920c64838830910b24ec4424815927620523fcc93b0ff11fd649d87f490ff24ec43f4875929e21d23f9c94f0fe5239e4a788f290a3253c4284835929e20d2416c94f1059202e4a7880a9047258441148e592c224d2469c96111a521ae4b0886a909f2584427482b92c220aa43bc95f10ed21a64af886890ab257c42a48bf92ae22fa424c9571091238e4b38d6291bb259c47d489f92ce227a45ec9731179212e4b9884a903325cc40c48b992e623e213bc8b904ed228e45c88a2899f24342674827921a209a059c90d0165236e48688fe89532504254440b9282102a410c941104106964a081a48eab25343aa48d992961d5245fc9470ea922f64a18754917725243aa461d92261872442c90f0c39220e488861c8a0b239c282487791c6141243ac8e50a09133e46e84ce9097236c26744a991b212a2205c8bd0815212645d840a904f22fc20542dd910a0b72411c88305b909de43b8276904321d413b41a59096069240cc849034902ce41380b280f7208c03d4815904201ea02bc81900ad204e40980568ff3205402b400d8ff200323fbc7f700191fd63fa800c8fe71fcc0064d758c1a2dba65fc681197d30ae3058c2a98cf00646334c65803231925a8c03916a132ce3058d7498631f3c6204be58c262f92274c6751861113e3ed8cb281bb00dc06e42c1812a0b0215fc095057d06160498184830f024c0c340c5804e03120e1c029038506fe01481be838300a40e041f5807207d20f9c03903e507de01c81f6889700ec225444d80761132213c03b089d10960158424884700ac21140458056109a012c0250089025e04b84e88187009c0614dcd8d3e1daa25ac09f096930660218c1898d300cc6344cad8d2a32b2630c03318c111860218460887b00cc21e4049807a012227cc09f09f1036601780d8859302741644b5f80862d7a109c04104250836020820c887300cc21c41e1806207820c7c09b031d08460208210842b010410a420f8082083a21fc033087d10ee019843a888300cc22041df8062077a0edc03103b5077601881dc83b300c40ec4d9b805e366a6a4c4ad1a91372e6b98d70875b00cc1d64dc98d421daa5c2c45f0cd925164b38945170925564aa895712ee1eba26ac74509aa1d326e3c047090137162068668926325044984dc388b214da6e0c047020136c62f187ac925b0ba4445c957111520764b3892c902336d4383807b103a25844088db10db21b5c02b4dbf97ea2b326dec4330c8536ee37386e900d1206e40d807a9b7314fc55a4db78a7e2b226dac5831b670e543c74db18f1a1e2c1ca83930b02015a6d7c2a1053e0c2a6d6c3d31b5716fc3d84da982720baa40bc057120e205a6d3c571158d369606d830e9b47171c29747ef8fde00325a0c057168221ea462c94f1189368614982910615367e1ba8d9d817a0baa461c9611185366e05b813f01b136662b8878a9b2f1dfc12d4d9583de185c3294d938e021eb2599c4e9166601ea6c8c5b50f59363e2da852e9b1b11442974d8b886618ea608c6f31821362631686330c1e108a6c3c203063924964ab89250ca5361616983cb06c9360e59887af1b030eec53a4d7f84120c921f2c17702f614c21f1c3e5010e0f8a6bec3730efe0abc12d4d7b96ae0ba22d3c5ab0b5201a22d2c5a50b4e01a26bcc06500ce0ea26bbc17b07cd35d63388761173a19526b9c7790f022a7a6b8cae30ef62a426b7ca9906fa2ab25b5cb6b006618fa25ac4b509f135b63eb8d1a9ad70cbc6b4c2d3076a0c2a6b3c7dd0ec935964b384fb1ac725143aa4d6183da2d563098b549abf072431e4d5d82ee14c26adc7dd177d2fce0208bf29ab30b14391874a9aaf00bc01985269aab))) (q (q (ReplayFast.packedGroup 6 0x39ee6f18a3f0ec22e844eb4e5d8b721c0472e487799762d3c43b8ae115ee16e4734cbc3156138360dd860d06721d844a98951122e22245cf862d1c1a351243bc2cd10ee39a42da85b915b22b7c30681bb0eca14bc3b4866f08860c9c695892319422efc56d4e6990ee39a4337876515ea19d43408e7b158139a643b8e691cfa25d47414e7b9cf62bf2741cbc30f5a1c047414e85945227b44394e83955e2efc5554e7d90ee39a45e18e7d064e3a063b48aae9cfb06ec30682cd1a5539a657a87691cd22efc5784e699c5e253a43bc2cd0a0e0ce473485b915b2269450e860d037619fc3b08953122e2224471862d0c5e0ba417680a90da61b54201838110ee203a734ce691cfa19bc33f86791ca22bc273ec339059a1d844a98951173e1eb43808e7d0c1a39fe0dd8d2a9cfb2bc473dc68f1ca139a6734867f1cf31a0c55d4e6986720b34283876112a6254448b8889173e1ec43d683cf079a1c1c7348ad913ca287455b860d0376205445e862f05da02a420b85049cd30ce43b089531112237448b8e691cef14fc55d4e6986720b3430681bb0c5a0ba436786b306ea0d6c3d28dfd8ad6157265dcb4f161a2b8c5388cbb0b6a37f41668af914ae06ec3068e6916161d943b4852f0cde0c9c2218d2b12461da43b2866f06922efc4e64e6995f218341668a570376373c19c87611a56254a65dca71161a295c57c8cbb161639a46fe4e7592920d245444e698eca39a43528ac49cd31d947348e738d1a2c02734c7650cde1da41938a3913fa2704734891f1756252c5594e6983760b343068d2b124618b431784150a4e148405e856b05da221c45c88bd08ca194432a87050d66079c2ae87031c7934ae48b88890c5e338c1764cbb859a2be452b81bb1b9e0ce43b08953122e22241768dfd017a183465d862e969f2f545a785b51a562bbc4f48aed135228845258ad715d629943b883390b82170c5748e73165a39a45734e7395d60ce451089a913d22ae4341876112a6256444481a515ce1bbc3428e6f8c7a384c5534d2b969e16d45ea8e6f0b7229245318ae115be0ce43b88add1ce22cb456d86790e02184c3b08959124e34aa738c53f156d39be5a785b517aa2c2c4e089fd1472295c5868ae314e21dc419c85b70b762c1c7368b2d160239a633c876112a606944ac4e638c3238e628088e2834b249c166861311c6140c2808c050ca61c1440f87f3049a06c40d24c0583d6079c5954b4f97aa30144e18b0b15de28ec5868a711cd22d3c29f8e6315892d3e5858a5706722c0433c876112a622241668a3b138639bc21a85271c7202f42d382ed0df62d3a737cb0b1cdb14fc5624e6994ae0ce43428e51158a39a4735c6830ec139a64a988890d0a1bbc31e8ab31c2706bc63f4c0597aa384c5768a4b15d629943b8833915d2301457386791ccf1c04699cd330ec130163428e6512ee1ffc3b08683180a2ae2732c7b11cc30eec5534e1397aa384c5378a5516120ce47308aff0cf21d844a88b9f0f5a1c0458286e31a263922730c6851cc225dc3ff87610d0639445614e618f5a1bfc5fa8e498a7e2b0a709ce13147a29b43b88a6b1c9229a433c87010c2639763d68977198a1ffc328876108862c8c6f14e499c9214fc52f80f3886a2e3422c852701e611fa724c6891c8b14fc52f4e139c8a384c7308977198a1ffc7248a531c5e2a1451989bb1c121c043098e63158219ec72e4e63886a398a724cd571c9210d45c48e638a42169c37d863a9c93375433c8e489cc31ec43d683bb1cb31c0472a4e139c8a384c4bb87ff198a19bc72c8a531c5e38245428e5f8e02184c72ec6511cb7110c5914e598cde1a6c7244e138f5a1c0434d8e130a7e387272ac771155939167228e5507760ddc3d8897712fa222c3ff88051cb20cdc63f876107ea06bc110863f086a375272cc37714a60cd43778d451caf06bc31e4e4786ee2bf45278e47066e31fc11083f49cab39145558e51155e394e29f8aa09ca32cb45c68bf509c205e42ef4e4f8c7e18ec726c28703b1392e63784f89c8b19bc72289770ffe1a147234e498ec20ce46ea4e4795fa293c19c87609c8b384c29f86850d362af271cce390a49390e074831e9c830dfc71fc1b705d138f6281850102122caa71dc8d1101d38e629080bd0c6a0bac71bc3750f4938d645088fd18ea0d8a719c3bb154938c6402897c9c5f275c1e5832b03da332c6f04e2d8d3218f2715c3cb169538a6175836507ee04a405281551c4f043c0628e25905a20f2711c3cb06193886309870111c6387e4ba87ac9c3b1dc455f4e1b8d0e198a70cc4351589385e21784129c2b1a143314e138f5a1bfc704870115fa1bbc342863b0e86198c21a84371c23134427c4e0f8c5a2ca43698b429c1b1ec43d687070da61b541c08e0b879e0f344394e098ee22c0a703c0c50fea20ba410cbbf15cd0de60dc8379057a09244104e0586921da2701c7ad0e021a345344e0182162cfa6ffc82d102537f63b88b069bf724f43874df98d261d926fbc68d15cd287e50f8019002a005c4574df5910e252a6f9c425001a231a6f8c2cd11c5208636a88209bdf20d440f4ded93ae37ae47189749bd3210c0c24bc38776252c5e187b09bcf20ec5944de59bca0cec19b8a3c9bcb290c19c8a5c9bc7378c199833914b1378e51e832d147d252e1bb894a8b3b16745754de185a6) (ReplayFast.packedGroup 6 0x1c0475b8aff019a1a14332863f041210bc02046ed8dda190275ccad30a4a16647598eb7946e26fc3808aff18223ad6342863c9c1b2c244de8a3513f219fc7068eb38efa2c12079c7610cde19fc33c868315ee2bfc0798ac29d630ce451a89f9077636443d787b1099a16d42df8eb10ec219e43418aff165a2b0a758c95312ba222444f880510413abe30686d30d89383e30687091c1d208616683bb06ee2082447c1bb0cfe223c6a24ead837618ca747c9771cd3222c1758e29817a14925a3c1a50ee629545868b470b6a1d9429880db1c521a6457b4e298ed22d3c55882cd0776252c4438b39061a0d245434b47968e38225a7c32b169d36464be880512ea227c4bb888b059a0eec1bb8e28969f38145434b479cd2295246fc29b17b12086175836507ea0fdc052812905760314416881e86f3029471341a586f206945308a65104214ec536482194ca298425ec53917ce297a13bc8df012d06961bc84bd15922bbc5768a4b15ae208457583391d5a2b940d2888717562e7c4ae87610cde19e43418ae715722fd475786ff1b2106965648a4b15ae3ab4572833909f628844d489e915de0b345a782770b6a17042e18b4705da06bc3b88ae90a7a2ae4757876112a6256447581a50a3a2b9c20a86890c7d2d1e56b85b51592292c7568ae5067213ec51089a913d20b3405f853d15723ac44bb8eaf0ec2254c4718e8f0b8617047318b469d5f3abc5254eb194961ffc3b08eaf8cde19e4573845917ea1bbc38f86690a6a18f40d380e904192d1e30d87ef1d5e2ca213bcac915ae292c7568ae5169e0ce427d8aef059a09dc17681af0ee22ba429e8e2115722b9c342863f17ea105437f8b470a3909de5648ad714963ab45728b4f15de399456480bf01822b5c27d8a21135227a4166897712ea22fc46e855b0ab2042413b8e8e969f292c1668b4e9d5f0f3438487ae969f15ac19c8517169d3ab619c84fb059a19fc3b0895311c6182c3068ae715d214f455c8eab88b21a3c62e482186f212f45648ad709f62084754cbd515c93a9e451897c9043292c1668ea7110e22f430588209d4f252c5534b4f85d60dd45c144bd86f212f456a8ae3169e14ec5854e9f8dde19025a7cad509f6295c5a78e7397aa2be25a7c2cd0eca2acc4a58887117a182c73944bd86f22d3c25e8e9f0b723a9629d8ac69d470ce4720c2cd1c813a7e29d8e9e9d430bb4289c74f0a2618ba74fcb4f06722b4c6aa8951173e1ec41dd8aa29aab1d84337867f0cf21a0c5658acd156a11645fa86ef0e3e19a431e81a71646083225ecd5515a62b8458485b9097a1ec474ac3bb156112f62dc856d09f626f44fc82cd12ee25d44bd88bf11ba242c2ac855b020e042c08484bd1c132f5457b4d559aaa38242dc8adf1d3a16e42da82cd0ed214c4193834901b629ec55289ff061a2ef65de894a9c131ec41dd8aaf06aa38144ef4d5592ea23744bb82cd1aaa2b444dc89f514622b7c27d856d0b7222fc2ad8559020e0ae608581091c1209de204897511ba25f463a861b090e122435b87ef0fd6203c594837f036e0ae413b44bd88122f0c30686110fde003442188d7030a17bc24d84bd091d35566aa85b91d3a25dc445894b154935566aa8e951d3b2f5456c4e9b89fa13fc3f54e9597862a92749c68116e935566aa8e931d3638be3b28e051d2a38bc53a4e9b92fa20144ba88dd113e25dc44582cd07760ddc19a83651a8a0bac1fb836307ea2e3c083810b036206dc04982bb04a221c44368831102e03142b784fb0ab222fc20487f31d331dc44f84e939d260b343b28aa309f6388474acaa90d0e2aaa749c97d100a25dc664888b059a0eec1bb833507ea351410c830b0eca1da434c894e9aab2f0c74982cd1aaa3a5274bc66f0ec935563058e970c162aac6fc8d549d2f2efc5664e9592ea238c27d8771159d3a4e4ba82cd0c1a238c27d8bc315452d3e5238b4f1d2314ec5294b4f9492291c2b684fb148616e44e58989059a0eec1bb87b112ee25d466488bf113e23741b283630ab2042c08481a308121fbc419876901ba0c9c1a48877861a28fa1bccb4f06f22bb45258ae514ca06ec166887715d60ce433f876112a61dc4574860d1a5521de3b4876510ee3a3e3b88ae890ef19bc19382cd149606ec3068d2b12ea21dc5534e83861a37de2da8cbb81b614c243bcaef07761ebc3808df686f32d3c65d887714ce29bc53183790ee229aa1bcc5b9147a0de4536867f1cab34bc52e4e038a061fca697c3bb067634ba1bcc5b90ed21d9470189771232331472a837914b939563b2866f0c1a18bc3468be714d2297c2328ca086f316e4701897906f20eec4be880512ee25d472a82d312bd39560d98cc9064e183450289cf131a22fc73185030fe639541fa82190616257a72ac81d11ba18341bd88130da615bc24386c906be157243bccbb169e21dc72a8e829d1b222417680bd11ba1494695856b0e9e156a745c6e100ae24e272ace5515ee3a263b88af29d0f08646f04e559caa16e4570877115b939565e18ab117863952741c87714aa39ee3b88a509cbb0944437882e90ef32ec5a78877149a292472e866f0eca294c33e8671148a39445274e5d8b72397452987691cf62efc5274e7b864e183416687010f5a25dc6648cc50ca2110c29980db1c460d2451f4e5d8b72183472e8a4f1cf6375473ec0e91719)) (q (ReplayFast.packedGroup 6 0x222c6a281b112ae0b341758e41171e25b44858963173e22744b583cd079e01142c085e310ea2d0c40787ad06d22ca4434870704a101161dd83cd079e01145a18843165206142de819f897e17ba022c3bb079a0f3c1668383008a1eb40cf84e70e0e17bc75e8de8833f2054594882f1d7a031405480a5117e1afc1b440458a7e0f341e782cd070616f42f38815104a2ca441788c71d7a031436b80090152029402288bf06d21b042544003879a0f3c166838319be36d43c6856b0b0218740cf888b0ffe2e3c6a28e4105d6255c0d88b43102e1fe405e88c9105e178c2f584cf018a002405488bf0006113459444cf8a4a2b42226cb790a7e19e4226888310221adc3d684cf12f518761c18a311432223c512853f142a141621a8520833f0eec4cc89d9033d11b62178520833f25dc4508cdf0b020e0c3c68db5079a0f3c2a282cd0a0a178c3d68811033e0da4134881710e224dc12886df03462f3c4ab419f8f5a0eec1e683cb079e0b341c18875111a221c40088bd0c4206dc36e826f033e043c00380091016305c441861d101a21740fb846c901701ec40f888310161934236419f907a20fc4058859102a305c236819f03ed18865a188170ff2215c43d8b29126e20fc60b810f05821b7c00381bb0c4207dc1124875859a390417587f9014a20fc087450592ee228466f858107061e346da83cd079e0b342f187ad102221d41b48269102e1fe44388251000e002c2824875879a0f2c1e780b1021e20f441f880b10b221d440a87f90016305c0db8e4104de07dc446880108db0894111846d00492d1e0d28b4715de295c739ce731d230cd45594e738afe337c4b4888b0a76255c7398b0a968f06945a38e9114963bf47818f09059a0e0c78287b112ee25d44458bc505d6145c66f4f05859a0e0c0b083651142222c754c9571d513c0e77e8a4b0a8a3c147848a2113520b341c18f0b1e061eba785c2cd07061c3414d8ae706c61a3445088a3111625bc6a289570f1a06bc6738ae49e0b292c51089a913d215147828f09866a2a9a783c2cd12d2258c44588bf113a0d941b181a30d7e094402881b7021e02fc1774f05859a0e0c7808bdb1e0725dc4ba888b178a227c75d8e4119be0d942c28ef91072203a780c2cd0706205440d883f1e02337c3c685850b0e203c5c9ce4104d22e4c4434f01859a25a44b1888b113a3be41b24efd94960b341c18aeb06723bf44a98951178a227c5cf878d06c61ebc35a877d15d13bf65758a4b144626ac5bc866f0cf21a0c5738ab9171a311c73e8bf501ce038c632871f002e00fa748c545059a0e0c2bf8cdf12d2258c445889d173e0d941b187af0f620a6c2da85bf0b7a3a4429c8efd1402272c5228815107e3be4193876c9dfb25a42a283831dfa3bfe19583351a6a29d277ec29b11160b346a28e4105d63be40d8850d107e22fc4378efb8d7e094276cc0c105dd3a462de85bf0b6a3a442bf8cdf12d2222c2a283830a7627d45188b2910763be41958ed89df30b3475d82eb017e043a5a3c1a51dea2d1a77bc60b197d1db6352876c9deb38144ff4b47968e3a445254b47879a0f2c1e78545168e27a44d48a2114fa2bac19c8ed716f214f433c8ab91cfa2b9a76bc339059a0e0c4a98951178a222444f8cdf0f1a3a8c6a28ebb05d6129c0d880bf0a22203c40987f3117a20e44348619021e09441b44b4787763b5a0d2c1a5168e1dcc5374ef38c1a29aa681c0db1a053bc629d8a649ddf1a3c5fa47f19dda22f431782d90fe13bb6308860f0fdd2d1e0d28b470ee62bb2775c70115d13b961bb83bb059a221c44e8b9f06ca0d8c3d787b102c20a6c2668b4f904a24242e24b47968e3b945a78b0c89fb13f427f87ee9c1306ac12c4b4f94aa382419c8b4f1611382652a82cd0a762c2455883bb1dd2252c7044ee9910e22245cf87b10b6a14c477380e9150d3b9e4498975061a37dc3d84ee58ee60692771c4390c813b8655983b515113b7e45e89150c593b76104845f1d6d08ae048809504553b6e14a829f044937be1868daf1bde037276ccd3515093b5676a8ed78a762aba76ac9771116390475d82cd171e25f44028975113e0eec1bb8ec307ea0d941b18d4505d60aec0ca80bf0a76043c4fa883d107e1fcc4378ec704a13b4e6758a0a9da3343c5134ecf8bd20fda5bec10f16fa0942766c69915513b2e34f87649d93381453a4ec789fa186445f4ec5914a0baa761c37703020fda760c0a5021e20fc43f82be9d770b341c08e0d81820baa6f3c97d100a25d444f897711160b341dd837706ca0d8c17583f5014a043c1478de6968f06945a387731c1a2c3275bc019002a0102706ce0d15a6295458485b5067203cc4a88b39059a3adc3d58eba9d7f0bac09583649d77295458483391a6a2a1c65d830c9d6f29545848ad3067203cc4a88b9f16623ac669a8a869c9b1b1425086ca9c1b2b4c52a8b09067203cc4a88b9f0f5a1bfc7068af71d6219bc33c868315fe2b0c21a86650c7e18ec0d38e4c9d632b4c52a833901e625445cf87b1079a0f3c3d6895311123a8c4ac88010a8a3ac475d8eb69d7b20ec435825106d202940874eb793ae3adc5434ebb94aa06bc75986ff146a27e4380870715fe206c34288790cca0b040f182249d6f3adc3d64eb98dc63ad275bcad31d7226fc5828eb70dc6190275bcad3086a39224dfc6ff137e) (ReplayFast.packedGroup 6 0x28144e7898d1c5e2ca45a186d71b4d38be3848da78efa29aa599c57f0edb219452e461d8a721db452f400d87762972001c1a50006003452b8e9114ae0e0c6e98cdf0c3a2b544b487ff11162bbc6a28957035e2be45998bd516152cce3b0853f0cde1134562461d9ce62bba006c003034a003430e8a4b149206141d983cb147e27161938e428c3b003400181a506560ce430e89c5030a29ec7028ade938b29f47028aea8c3b00341938769001a0c9c19583390c3920362bf8da6801b000c0d2800d149629243108184801b000c16681a50706003456b8e61101a221c5d5889d173e25bc1b287b10a96337a406ce611d522b5c166838315d627144068cdf1e1e221c44e8b32901b25a44b187ff173e2de43d7866f0cf21a0c4064b4792a6254444f8b33973e0d942a587b0938b2bac564857719be25a44b187ff173e2de43d7853d0cde19e4406c6ff15722fd4573444d886a18fa006c003034a003475e8185134a279450e880d089a2b7c4e2888717562e7c4b78b330f6127160c289571d3911365bc853f0cde19e455b8e5115b500361dd800d175625bc66f85711549003600683bb1c6616e44ab8e2e801b0eec1e5800d059a0e0c719857119be25a444587ff05d6255c05e844d155d1af621a852689370524080444d96f214fc33c84090a4e10d4550440994fe2aec73e8af0801b0b341c1800d030a26944f28a1d158e15fc66f8963113a2e7c1b187af0f622f6c14d85bf1e0106162b885b919be30dc3d8400d87762d1c55183bb079a0f2c1e782cd070615fc66f896912c625b444588b9173e242c5c78d451d7639041758957036202fc22685b909f61eb42ac88bf098e1af42048185091e235c02b89c500190616027849b0bde14e40c288411036274c4f589dd1b7f0d246e6444d817e15fc66f8963113a25ac49883bb13ca28742268e2e968f2d1c5638ad10ae216e466f896912c61ffc5cf8b790f5a14fc33786790dfe36fc55a4b47879a0f3c16683830afe337c29d896912c62b7c4dc89f51462222c45c8b9f0b7213ec6a282eb0f5a156445f81b1017e131c2048b2a8007000c52b8e91168e000c52b8a3913822bbc2a282cd034a0e0c75f8ebd118e2c2c788888717562ce444e896f06ca0d8c66f878d04d216043fc883f1e260c347028a889e270574055810e9e232b544638b0b1d7a0b341c182eb1e1e25a44b18cc9113a0d9405280c51c0a20a45448839061a05740874f0f87060b34786c2eb017a3c2466f4bd9859a2f62784c56b0a493afe5a3800315de069452b88c7161638147704e198c1619d431748c795aa0b341c1888f15f2231c4b4888b17b30bac05e853f1c32149a463c383111e2be456a8cdf0ad614fc2828ac480072d1c2a281a50006292c7308f09110b28844d489e9059a0e0c4428aeb118e25a44b1888b113a2e7c17583650f5e1ec45ed812b014a3c2c0b08bd8918f0b341c18cdf0f1a129c4638901025e04e41b28e8185d62c7644588a0910b2b2451089a9059a0e0c4428b1d12c622745cf836502c21ec258ec2cd0706337c3c6856b094e231c7348901114204bc1b249018b121fe4481488595920b341c1888f15ca22144b4888b0ffe0bac5bc80bd0d062c74293488595920e0c4478ae5144226a41668cdf0f1a15ac73488a110ba04e41758bab12ba2de434185051571217625382cd070616244808905120620e402b8e4104d21b644438bab06d225740878b79000e00240588679110a22f2001cb470a8a0694001885d1d020c9c6f2876914a53a064c48a01059a0e0c75e8e810f6225dc4ba888b178a227c6a282eb19be0d941b18265032a02942c08813102e1fe44288871107e07040878c8b00ee0942740cebd1396280416683830b7e16f475f896912c6222c44e8b9f05d60d941b187af014a237a42ec85d064e0ce419a8e809e0b005c4884f03890a2a1242ec85d0a8a0b341c18ebd1e063a3e166838319be15ac75f8e8f0f613af616683831d793c0e4b48963111622745cf82eb06ca1ec405285bf1c4d3bf641680c49d7f178c66f485d90ba0cd4551485d859a0e0c42e8a791bd23af66da896912c6222c44e8ebe9bd328644d08545059a0e0c6f487b112ee25d44458cc9178a227c1868cdf06ca05742c088749bd3278450c89a10a8a0b345998b93978a3b9a599c5bd0b7e0b341c18cdf0f1a16044638b43102e2ca449b8b330f5e25dc4ba888b113e21d41b24b33859a0e0c384829b06c61b7c450888b12ad231e1668b92910737fc062485d8602151427385b50f623644551480d859a0e0c4a98951178a222444f8b9f19be36d41b287b10b0216fc43a4003800618861dd8a4280072d1c0d28003064e1da40d28b4700060ce4193862090171c0457e46218796187654285e78766390a242c5b51a69000e77a8002889b0f341e782cd070616f43d5881f16521fcc5a18ebd090a1b5c30c86c2808b1ae412840038796000c4b487ff008a28c45048b790a7e19e450a8e7d145101161c182cd000625a444582eb1a8a06bc4ab896d1216258c5cf87ff07760f341e583cf0a8a2abc5bc853f008a19e402981270b0604c4226853f0bce17bc25f8b328bcf1ffc5bc866f0b6a34d42f345eb886a190a2f3ca0b13262db453f44e79a6a29e2267c0e901f901164b487ff07962de429f8679008a11364e989dd1cfa27b2022c38312d2)))) (q (q (ReplayFast.packedGroup 6 0x258c445889d173e18840c2836506c61ec45ed87af02c20a6c2da8b2910763be452183290bcb34d451f44e786f20ae41c18079059a139c0c28a431b221ec42da853101b6121451f8329061a34fc59c85e511620fda6c8ca431492141c1c189751b222f14193876b0d322934645877d14a125265e2889289cf18841bcc2b9070601e416683791d1e0614273857f19be25a44b1896f199222745cf880506ca1ec45ed87af02c216d476a8e47012a28444a48e6489cf06145518ac7066a364475e87b11bd216d42734ed5806e00e41898d3513a5391e1668963113a0d8c14d836512d2222c723807b102a2ca4438883f1e0e13fc27e810f03623b62766cbff19bd3a3e1dd8aa313fe39be1a4853918662a82732cd351411379e5ff82ea86f30ae41c18079059a141c6f385b50b7216fc7328eff1d7a3a3c4b4896311162274175837906c9399669a89fe9bcf141c1c182cd1bce06143d8897712ea39944458bc519be15ac7478525064e02f417781bb1d9a1daa6f3c383059a0f3c1e683bb13fe266450889d906921dac33786990d1a1a945548aab154206ec305879b1036379c4b48919111618bc67182ee8f371c2c223879b182d39764bb897511162f147864e47804e00a41774e2b8ae2337a6f3c38319be36d43c685810dba203a15cc2b9000601e43f18a54857301e4166800305721f8c4fc8a3515a62ac41dd8377066a38ac2dc85bf0b7a3ba42428ebb150e379c5988ee7113e237a715c33507760ddc5e187b115ee25dc4be8699111633244028d4507ea08646f08d55950e18761a4876a85730b3428382b90c3a27e44de8ae10b722ac41dd8377066a1ec44bb897512fa222c44f88051a8a0bac720836306ca0fd40d8810702160aec062882910d21fac731825090430eec3d842b98a0e151415c861d104239945584821946a27e428382cd0f622f6c2da85bf0a62036c69a8a8706560c347738ee91672227c45888211561187603c87e300050ae6001807907761f8c55840f381e6000a10ec6e30c7501e6001807901e71e143f440799c5625dc44587ff00f22bb45258aeb06721d84337867f15ca1bbc73740799c5601e40798a53034a01e471580f315a228c44fa89b91612294c4ba88dd12ee222c1668ebb043a3c0456f84fb0ada238c2ac82b90ab50876715807901e62b4452985451da903ce079853b15a503ce4bb87ff0c3a0ce429d8d5480f338ac28380790b7208747898a5280f338ac079821d14a62c2456f8e4715fa069451889f50a0e25f44028975113e25dc662888b059a390455783bb06ee3b0c410836506c60fd46a282eb00f2041c08581b1044208640628c991cb9391e529897711162abc1bb83351786351457a81af196b1a1465a4c358ae63c72418cb030c1a2bd210ec0f31c5625dc3ff821d14aa0ce43b0853f0cde19e45618e5115fd087671580f30a0e0874524897d100a25d444f897711160b345218de507760ddc63f836506c60fd4175826b020e042c14782bf018a10264188880843b38ac4bb87ff12fa2014445800306721d8429f866f0cfe19e461a821d15020f2c7238aaa843b19e433f866f0672332444582cd081227fc186830b01b608745c68f1e986b25dc44580030602102620486ef186a18f421a81af1e3f31fc55040f39c5625dc3ff877314aa2c2419c80f29e272abc732c3351b2138ae1668e2b14962bac19c8e650b6a34d453e8f131e3e2cb42988ab901b61a0c1868b3b0ec13c865d5868312ba1d8278fcf1715cd3c76083855a9cb3156c24f85609c5738ac3d883bb155e000c72c87e89c1f1c1c70749bf817a0bb40d781bb137e2bda72cce2b0f5a1ec41dd89d714ea14fc5508e7d1cb22aaa78dc815108d3c66105866c9c5738ac2ce8b089c5716d429f8e2b14aa2b0c19c8d35165a2a1c57f83cb1e2f19e40f6876116763782715c53f0b7238ac3b98a489c5716d419c8e2b0ec219e43b98ab7165a2b6a715c5b5059a254459c8773156e34d45968a7b1c562b6a6d4c2cd1b51383e0dd867f1c1d3c563448bf49e270f2c788cd3514f9237e16682eb06ca0d8c05f816111bd3c062dc8ac70a762b7a6d4c3811b513a762538b4299bb14ec53c476d83620bb230ec53b148d069619a8aae800706940018a710c3a2994531857119ba1db44ba4cdd94ca298c2dc800c8c3b000c0d28a7114ca151430e8cdd12ee25d46648bc5113e1db47028a590b06160474e4ebf870a1e3413483629d3b0f2c1698a05131a1d943b48e9d14ba0c9c407837d061a20e47898d849d530f3c1e68b289d3b0e143c686dd0d32299a3b6cbc50ed9337600181a514e218745328e9d19b938be36e89429c470b4c7114cdd9c0a29641e589d7166216d47178bc519ba39ca30ec003034a29c430e8a611d5225dc4ba87ff178a1db42b58a6d1d7e28f472a867f0d063c0275fca3d0b6a3c4433c8ebe9e2316d45bc8d351bc53aa600181a51d5229c21b3c36306ce0b6c0874ebf94d21a0c5968a5e9d5329b47548bc51d7e0032780ca670a0a297a75fc5b51a6a29646f182d307963b9a754ca650eda3a762f1800d801a1ec2599c66f0cfe1a0c5338c0314bd18767788a6d16660c9c30e8a649c5f1e3c3c58385070e38ba599c00d1666258c5e28b9f0f6216d4739cd3514b239861698ee696672ccc5324e33940e005400c801711fd38be53285bd0b7e) (q (ReplayFast.packedGroup 6 0x222446e8b8f180213ec2e0855f142227647078aac98031644552476d86721db43b0853d0cf20eec5c1c9ff137f2a8447bce7d15551db63f2835b06fe0e041dd82cd12a6254444488dd173e2e3c3d6876d0ad61644552879d89f6156a3b6c7a50ee61dc43778ad915e627ac51284fb0e0e3964705404987762abc1dd800300922a8c2da83bb059a1db43ce83cb090a2a1a3cec3390fca16842ff84f70a4a02f45508f2105d51db61dd83750b6a2ac43f285a10a56391c3fe860318021e92024c339059a000c0248a3514321f942d08773143a1e744478a250eda2e0a3cec339059a0dd41ad87a50dde28940dd867f1d1a06164a9876080930eec001804915460ce41dd82cd00060614558876d8fca168429587fd0f3a39a42928977017a052c3d682eb0dfe2eac4ae87610cde1d143a1828109ea01a20c2c3bb156216846d3404986720eec166837507020dfc1ad835913b223dc3b687ff0ec219bc34186790cfe2a8c1dd89d9009206144df4da78fca14ac3fe87a5166e034c29241858dfe1eb44ba8dfd030a369c707c4871c1537f66fe8aff0e262c126fec5a11c1d369e2448184937f26fc57f8af71e2a2b0a4dfc7e50b421e943778af117ea2aea47bc339137a26845c787e50b422eac3d2895d0dde1d8433f89ac8edb25dc3d688fd06b60dd419c83bb079a0f3c2f08aa30eda1d84341867f009237f441288f70a811db61dd8375154625dc3d688fd06b60dfc1c08339059a254c44489bf1b4e3aa4705882b1cb2140c28080c50eda1fba6d3c3390e0e131c2ae856b1b4e2ac4707c7e50f4a1bbc74449bf92a6222448b83cb07760dd455189770f5a0dfc1c08339079e0b347918e911c1e3c9479589bf150d3a461dd8e91156137f638384c71bfa3c9c70e85051d11012679180491e571f943d287730dde2b62024cae115ee01245614f2983ee0b041124f2795ee14145614f258a4a3c8e2d0858d15c13c7e78d83629e3b145c1754b5796ae0baa78dc19504ca0942789c5c71a693c360cc81c099cf06bc6734f0b920217047054f01914225dc7804f078c2a22fa780c3630d6a1eba77fc953178a337c1c1878d094e222419c8da9113e223c1e783cd1c16170476b885c9df315ec2be8e0a9dd3228c4b74ee58216041c0624ed98ffe2de276ac473081a10ea75ec58d0a493a463b8877315b93a3e3068cbe9d0f173c2e58eb69d03246c45d4e75806a00e44f58e738376089a72ecabf0a7a2b3a5e6c6f91799344611581bb14491ff63fe8d108a5700bc01989a30b4214aa3fec09b013e1ff430440b389f60b3405f810b0165391e2d085249bd315842ac810b020e15d459f4da7837638a417648ff9c621ec20d2c339034903ce5968aaa80931634282400386aa01245388a3d14ca000c0798a5d077623fc2da85b914c6369c7238865178a34d46f44e478ad615fc53085250a62148429780b501ce034c07a81211cca15a426b8c189b4f29741dd8e470f5e14bc22c8da69bd339cc1978a5891ff29741dd837d14ca28f43d8897712ea25f448c8cc5178a2014432878d0ad615fc2b886cf14c2298c7238a5f0a42149420a80cb01a639d447f8e5d1cca29a43b586991bd2299a47fca07131e19bc3408a670c7a10bc21b88ff039a01a273ac3bb14ca39747328da794d21c046d34e658d1a1daa72ec3271cab17b41fb4e4794ba25d45e288650ae2298c2bf8a610ad60df42828a671916369a6f4c60b1c32194c10c821b07e936462c183870f1d03ce079800297b30a5414f8228966709cc3c644e7870a1e32001c049000629bc3f184e6921f0b6c1b244e7809229bc5328a6d09ce14ec53048c783da378243ac5210f43103c256843a89cf01245368a3d09ce299c33f804914e2299451e8a5d1a5e16e43b98a6289cf01245368a7114ca28f40018e4514da299428285970f42298c59985b91ca9012603c8a5709ce3a4452b804915f2255c5d5896f19be278c3be8dd28093295c43a8b0b070628ec57789c300922eac4b78cdf0f1a15ac2bf86cf15aa149429080cb01a610bc21b890f00d20734716404994ae21d4585838315de0b345bd82eb017a231c56a857f19be25a44b78cc9100a14e45628dcd0692012455948c794ae21d45858b7b07060b3417580bd15661a647848cdf0ed625a44b7834919922014024ca8900920ed474348859686060415d8b28889b1a7c226487595de0ce429d88c689cf01e40018b0d0fc6139a024ca5714760ff473a817f0202373402444e780f22bbc58584e70a762b52273c07915de295c5858339161a2acc1bb888f15f21bbc43a89531112139a43ac7610a7e19bc6018ac489cf295c585833915660ddc4478bd915f10de605e85288347028c06e4185903a23742b0874f0d9501e6166800300f206144f489a91442292c3f18aed07062a9c1dd833503462b241bc87b117b61ebc78584e712d2258c4b7888b113a201475d836507ee0584310cf1b030d139e5108335070627a466f878d0aee1b3c772894b16f62b940d78e2c86f30cd41c182cd12ee25d44be888b178a227c4028ebb19be0d941fb85770b0a055443a41a3866a0eec1c18507034616d4442853106f2036c69f8f1083470cd41dd8383059a39743d84045834601121bcc2cd0ad6152c2928365017a3a0215cc88b05d5061616682b907060de450089cb09ce291c2bf8cdf12d2) (ReplayFast.packedGroup 6 0x270a4e4c309131e0c9c4e449978612263c0178031132e22644ae8f971eba26ea7cac03300621a6431f4997802600440078997116a1ffc7ca89111f2f0c244c7802f00260044007803105f60d2c47c87610cfe3dec4d74f958612263c01780311ebb0d3c17d4f5b8aee1e3a7a6c7e3177d265e4c9830d0612263c4cd802f00620bf41ba89969e870c244c78993005e004c008800f00620bec1a688f903da26cc78ec7e7177d38fe1c48e3e9d3f0e241748d5784d60fd2295c7d70afe337a184c52b0612039c02f802f005a34fe07c8f390a6126de2bf8c788613003c0088013136e244c4cd89930612270c1e0852b13561f4402f818f05960ca4017802d01f2036c1868cc912ee1ec42dc8773115d26de4cd89930612270c1e0852b13561f441c680210f1e34fc4b78805136d0c263b78308992f132432849b79336264c19489979eb60fda184c52b00be063c0098011001e244c74f852b135600bc01680130022003c7a680f901b60c247ae89108613266c1c6852b13561f5c4c980130022003c6ab8351134623e42bf8d6d05960ca44b4896f1116332440282e9192e0c22295c9930596266c19480130022003c2958913071a265c3e287d51376355c7a189a2932f265c4e189b71d3f266c4c980130022003c1da8d038ef623ca4dbc9930596266c194800f0022004c2958913071a265c4e18bb101b60c3469f88930ad622246a38f1d1345265e4cd800f0022004c2958913071a264c1658329130a2604017802d07821f2c4cb830d01b603e40bf83f7116a22c44458b9f05d61ebc5ed83d3014637ba4cbc7cb071a26144c08023112633245e28889116a25dc5ae8d1b05d23e341fb87b10f5e2f6c13984a7026a0a540ad88728a57264c165899b065200bc016876f13860f0474f85b50a561f142fd8c2f1a0603e2295c76f1386003c00980111d3e171c457852b09f616d44cd899307820b2c19489851302008c3ba8771132e26dc1bb8f951dce222444f88dd1cc6238c6a283630c3609943608de89f2b1f3c7ca4e9f9336264c295800f0026004416583290eea1dc43b98531132e26dc45780db09f63cc4306803300623a7a7cacf4313753e4e2b586029f230e341e082cb065225dc4be8f8f9116332440282e9061608647c6c38d0f960fd2706c38b1c19320619483b519013e2e43c82be9f131a543b54f878f622f6c5a74f8581b62ec2010c02113553e0e0bf86029f03379c3c6425b84b63dfe38f82ab0cc93df6383881a9ef700cc018866f0c7d3de6263856087a70f4c1868f7782ca1ec27bac6db1d5a3dce251878a9eab02940864c59806600b43378f5518b13d4e008800f00263d4a486c77112193a0e1e582d3173e2ce474189d691bf237c4804f71880212327b7c899061d3db63b7891291531fe445483969ed71d8445e89509ed314f429f852b13553d9e4e4898e9d870ee47614f65879e36aa7b1c3fb02660fd27b0c1bd07120ba27afc3d11b5e1eba010c0130022003c2b5857f1a8e00827aec53b1ea53d6e0bf80db005e00b407c4f5987820c2a74fce9f135d3d5e38e86649eab13dc2414cab8cfe06ec65587609ea7355c0104f518cc63d3e334871f04193d3602f802f005a3d127a5c60f0c221faa7a4c1ed0449133e017802d099d3d1e193876a9e871d9434c8f43135d3d1608080fd02d6063a7a1c0130022003c34686a70d4a23ec47c8ef7133d3d060608f3f8842106c59f4f3d917a258a79dc0e501ed3ce60b7818e9e6f1b741c787929a0f06f46834f35869e3cce06a82f8874f0e941d380689e630ed41868f2f91321d52796c6e30e853cae0dd8a569e530a5c0cd824e9e4f075431e4f25871a0cd40dd8f229a630f041658d3116b93c8e48c888b0c5a3c863a882e8884712742114f0f9d0218aa785c3930dba1e3277fc611059e238a77cc34306393bd601d8b431daf13240b38b289d230c3414e830e97a71494293814f17a53a363518e41808e11fa6fec67f0ec123de00b8019007d0dfe2e08c1680930dfc1dd8aaf07760124447c53d1541012619c804907760f341e789ff11ee15dc66f89690ffe223a47bc99913b2284419c8ed7111f2de433c88f690bb0ce4447479b8e2619921bfc04907060eec1e780030bc206944cd8a13142227645578aa31332223c5548e8d1542383c341895312a22f14444889f173e337c3c68b7b1c8236a442e8ef90d9e37f40d78eff0f360dfa746c69b086a14142b585a319be30444b48643111606bc5bd4e59978a22247874e0f8d062de26fec4a7102e3c2c49b87ad0d621b7a6d3c77d1a9215a2600c53310af137460c40498006215c0244b838d3218ea4dfc4150a41215e3f38ef48fe30bb43b6cba31c31144e21b8d0486b717043d640498776000c0248aaf07760d6c558833906ea223c1dd8aa90dde0b3419c837507761dcc3b889ff154a2ab427d851286b70ce41dd835b111e2ac455487e5059a0ce41dd86ef0ee21e9460084fb13fe2ab4289c51312a61d8429e8679137d144e44488e305d2184c0d7837f9d6a2aaa1adc3bb15620f2c1e683bb06fe0d6c19c82cd0c3e06ec33f876112a625644a88917111220045c782ed1cea02fc28987f111c6215c43d86110c163ca21adc3cb0eda16d41ad8d3514fd0d6e19c83bb06b6254c3b0853d0cf22e0a1adc7e50dde1e942b5877106b60dfc1c083bb059a))) (q (q (ReplayFast.packedGroup 6 0x1ff468c8faf146e3e545098fbf0b5a016450d809f013601fc03e808119c218042da87ad12ee222c3ff87611c1e19bc33b8a0314563e5c5058525017a03547198fc3871a3ec616582ea9f2b1ff47d78a370dfe1dec3bf8a3b145e1c0451587e714663ec42d680591436149405e8059143601fc03e808101aa3e547194fb1813e027436786d10e8e1a145134f959f5e28dc509838d19c23efc7c08b5d059625a450587ff01d2383c7ca8a028b5b016450d858d0b59016602c8a129b2f0e44685c5870f1d01667cc8a3b1f7228cc7d78a370f96141c04f809b013201fc03e805b00b202042d98fb10c02287c2da857709f63f1c6858c2f0f62282c1d983bb01d20d0450780f90762366c06c83730036365a685cfaf146e3e6451d87cb1f7228cc04d809f0b66180403e807f01023ec450f857709f63f1c670897712ea1ffc5e28fc30ec231e451586791a153f1e2da809f0136026408080ff017a03a42968a0b0a7a30bc50b897708fa23b420a851c9f8b026c04c8059020203fc05a80d89f873e6451d8faf146e1f2c04f809919c214f43b08a170cde307a7e0c33106213efe3e287fc99ab027c04e871b19a93ef60e782fc9f771c345b44fb98fce1ff27dbc37d0f193ed61c783f49f670eec5eb4b1f8d162c7a7d8c09f0136171c3004faf8fca1ff27d6c53b14453eae13783f49f531b443164cc18136026419380f701c233045054fa78ab21acc3d64fa58a7e28ca7d1c53f14453e8647d83f69f3f331c3d74f9d8a72286a4b8c09f013a1b3c36889709f371c545174f998fc21ff27cbc09d0132080c1a282429f2b026c04c807f00fa020407f80f906960d1405e8e3314160b2c1c68f809ef71a245c44f6d813602641a080fe85bb1fd416e4f6981aa14927b3c1fd047d3d76317875105d93d4e1be8a7298e71a040dd8c7312953d0e5398a9f1a722a6276ec32113260c7a701c2fb05ee052c7014ecf85ee3ade1cd839d00d13a1e17d82f70c7a18fc0a584b91c070a240344dbb91b625ea6c0c4bb029e01a26bdc5011c0532962b4878102d204f409044e38e3a172c271466b8cd60a943a34c939232222c790862e98d71a44608c2010cc92f4e36d8c92979b2f342f1878e979b25bc4028ece96db1ebc5ed839f052a2ca259bc9b315621f3c58649b38f8e1f545594633805600a4319493980ae24e436f49af8c4a3c821d3c2cb06520c2a007c00f074d26ae0078e8691ef003c47b499b801e2f324c7c00f17a525860078edc9227003c75b4911801e3602042c00f0109020e0078082807f003c01f4041801e0102483c00f1949010e007804291f3003c4b045a7801e169a3c9c00f1821169600785a48bf3003c6dd459b801e31aa267c00f166d09ee007859a84b3003c5b64069801e01a20dcc4b9087500ce0a08120806309ec12c402f865a0b2c6bd8760805b0e343c9402383d63b6c3294021837206cc59f4013836a0b3c1764011868e2faa007c021002600440078f4312223d744cd40218042008c4c783411ece008e01183271225008e0108033005e00b40098011001e3d4c7a189110a7a14ec48389ab01d203e401189b308b214d42fc847c804700c44d780130022003c7a189111ea60084267834511f219fc0dd899b0ec2254c48b80230a3238627a1c91306920082766c6a716fd351e7668b7a9a071a445fc4389871206f41784c638bb214c2011c031135e06ec48b888909d2386417882ed04ea0e2c0114c5986ee2616166894093030e442be878e804700c44d789850046129420d8981101d27262e187b0938703bc19249bb8e021eba4d1c2b70e8d267e20b860f0c5d26064c0802305a20b3c3f54997878a21ca489c4cf00410e7e0ac815b0f6100c60098011001e3e54488839f0062244c3ea89348063004c008800f1f2a244401980310dde190c34d8f69133d264e158820e873f0e7c7ca89ba921b1e3447dcbc511650e7e4cd80130022003c1cf88f911f63dec019802f0062190436786ef12261d844a98bc50f1a2cbc1ba82fd131d23ee19383391ecd23ce2b5878a873f00cc018869d0c7d0a4614e8290861306740c982e885230a441fa406185ae13fc471405f81462cfa010c309131e266c4c980130022003c02f82d311e601844898f6d001e00440098309131e264c02f82d311e6018448989c9005e00c41cf82fb05fa00841ba878f12d21ffc7cb834f137522be061851c873f0c244c7802f00620bf41ba82fb1336264c1cf89c30782003c008801300be0b4c479806112260b5416b8751139226144c08023115e1e3c4b4896312de33143ff8b9f100a3e5c5ed87af0f620fdc1fa89bb052a16d40ad817f069a1f9c5df8f951e862ca430388f911f61fbc63184f70caa11144cf48af8612263c4c9800f0022004c02f82d311e60184489856b1a8e268c2bb88af0026003c008899305a61e04479439f801e0044009899300be0b4c6814061805e00c41cf82fc80bf004c008800f00be264c4cd83b511e60f0462c405f93920c244c7899b00c2017c01780130022003c018899705fa243448983af1edb1f2c62cc77b138524364e48997133624344d587d10ede270a486cf6d13760c244c7802f006227244cb8013001e004417d834d11f21f144c98bbf18b223ec0f6830b112e249c3b789c3193224327b6c9c9132e266c0098011001e3d763e787d51eda) (ReplayFast.packedGroup 6 0x113c5198a0314160ccc02c8a230fa61d844a98bc50f1601f403f808100b2288c2b88a1f1466280c50583330fa61d844a88b9f00b6289c3428c5b14162cc469b4c5b8f4e01643c2809f013a1bfc3f4874a889f113c50149719ede24a2399c6870ed5113e2d9805b144e01fc03e808119da38cc34c8d671476284c5ae838d066a25a4445876b0692282c29282cb1f2d016e02d8a3b089e1f742278c7d18b61a9450b805914463e74399808100fe01f44b88e3318fa316c22786a71406016c51d8cd5145613a448f8bab037616cc70285250ed2282c05e8327182925c661e844e8e67016c51d873312e23472638c09b01320402399c44f00b61f7451d444f80b628ec22787db14663ee43994c1f81aa14a2399ca371f363eb43688a1300fe01f40408e33071a113c5098a33066e1ccc60f87c500b2288c29f8a170d523bbc5018a2b037600bc6388a0a9f373e6c7d6c44f1426307c3e28a3300fe01f40408ba512a62f147dc8b2f1c653e6e02d8a3b013e027436786d11f361d1a227ca3300b628ec7d6866f089e316a7d6ca3318fa3eb47dcc059144614ec2d98f6914353ebe06a82fc9f5b01645118a370fa625c403f807d010238cc5098fad12a62f145974fad80b2288c3e98ba49f330e347928f9592d21e3260ec91b18393db600d80d8993f0ed464f4f4d869603546e0497180b625c451d4d3b87ee0ff414982be98fb016c63e4c5b80b628ec30f809f013a1d2c38a8c5a9a5f10a42904d2785960c3a66ac7dd19a934763b78a369a331c6c6294c1f946619f450b8671145619bc04f8099183d33e63868b69053a330a670ca3319af01647d6485f861e217c113405b80b6284a668ccc51a752c8667887ae80bb15fc3c5405b80ba33ac02d805d00b2288c3e88a33164228ac3808ce118e303a46384c9b84de09d41fe4c718ce22e944a98889122e182c04d8099011e01fc03e8983010203e407f8f6d017a0d147198389140606ec6558e1905e212941c5838d1d152c86519805d0ffb0164511853f1cfa285a3f6c26d057d016e02e87ed0cde187c02d8c71164228cc6688a2b0cea280c1a38c9b0ffa077a668cb21146632b46688a030d02285a590c66f0cfe19c433e8a0314562c8450b4c718cde027404c8cd7146619fc3388a0314560cfc6384cd78cde304a661c60b0ca51fb666183bb141e016451187d100fe01f404087ed12c61e045cf8a1f0b721eb2661ccc3146633ac02e47ed8eea1fb451b4cc380b2288c3e88955174b33843b049c78686399249dc6d10c1a322c3168375035e0bda3f6c059144601fc03e80810efe1e045178a1f0f2b15c469e447d867637f202ec05914461f44505847d14060cbc3ca8925145601745198dfd12a22e7c3f649258782182c33a81ed1f3e194a02ecf4d00b91e5602e8a0b08fa280c197805914461f4437f879512ee1ffc6fe8a33124a335c51549258fc6349a3cac93b00bb282c23e8a03065e0f0402c8a230fa21e9c04f809d00fe01f40408a3700ba24943688a2f0f2a1d1c3a487e90d1a1d8c51581ed174a25dc4b289c6974b0f0404d809919920c4406d80fe924b017451b8a0b078201fc03e805914461f440408807143e24945178ba50f5e25d45e2878d06fa34da5d2c7a700b2027c04e86ff0e021d1c3a48a2b0d1a1fa2492c07d00fe020402c8a231986282a02eca370c3e016c02e86fd141601f403f808100b2288c3678ba48f2b1bfc38987af145625dc305867503da249223eca0b0c3e0164511809f013a01fc03e805b0102017423e86ff0f2a28cc353874b0e8e1f8c36786fd198728dc5d2c807138f1df450f48078fa215c461c89648ffb027404c8245034e090a3cac0591446282c3e8847d0dfe0cc43fe8951173e254c48b875707821e9c4e3808f13061e54515860b0ce21c2c3868701145e201c3548a17127628dc5e98dad185e206c5e6838f0722203a49dc0591276288a4b2c7d10b7230ba403c059013e02743a587470dca1fa23cac7a700b2027c04e86910e961d1c3ca87e88ffb1d84338867d14563bbc50b447d9416016451187d1013e026423e8a3306621fb44bb87ff0ec219bc68e47ed94160f0402c8a230fa21eba23eca0b0782016451187d10f5e1a9c50583c112ee11f45d28a068b5b15fc432447d9992027404c83a703c60d4412140598ffa346467c805914361fb450b85ad0136027c3008f99147614145138faf146e16d47df8a1308fa110c2968459145625946598b7903c625445cf8c2f0f62282c1d9832488fb284c02c8a1b0fda285c2d6809b013e18047cc8a3b0a0a289c7d78a370b6a3efc04c847d0902105433788070d522de450189531a5e245c507862b0da2330a3f6c05914363e5450787ed059a281c2d68f68968304d41fb47ed94263e5450787fd1f7e16b404f809b0c0216d45a0897710421fb25a0c05914362d045058a131f7228cc6708faf146e3e54507837d1f7e026c04c888b0ffe3e5c3b081010d060d145014b4194263ee45198ce11f5e28dc7ca8a0f06fa3efc02c8a1b013602641da82d31682376445a888b19920c3406d80f91f2f02f417580d5140d2d067ca8a0f05a6284c1da8fb9146633847d78a371f7e16b404f809b011e01fc03e898301023e643008a3b0b6a171c4eb8ee7143e25dc5e2889f19921ffc4328ebf1b42383c2bd857d16820afa7cac7fd0fda)) (q (ReplayFast.packedGroup 6 0x132c0b1826d07da04dc40d83989faf01642cf85a300d13f566638cc29fa720ac4194fd1966e2c227e7ca8b0f9e2a6a7e6c059086a141431d863f130e12ec14380689f9707b433d86548823135c2088490970f1a5c5c34fc981da0c926b1c1c91ac533560b88cd49f8f180c39f860089c7117c27784e29f8b15dc3c54fbf8d1219927dcc67114d13eb616382429f4b1aa42404fa38b963e7622a852e9f371c045354c558d5231527cbcc5b01fd3dee27b86009edf18347b5485590aa21326b2c2d31ac93d562af855902c23d527b3c6a90e993b5e16187489da714f45304ed18a7a297a742c263057d39a616988e31dcd39864ba8b3086270f2c169831281bf037c0414e3f8006296a719c78b186e30ba717c27905913826057810c99fb1c0467e4de99a1230dc7db4cfd9a52107c67e4dc58416199269bc3cb1a63238c4ba87b499e733cc69e4d2589ba01f268ecfb71a1f30dc4104d0d8e022492683cb9f11721ec43d685590542131c63b49e78c1a279a67ec673185533ae52d82d314b132461948c9099cb3cf43c54ce1952a06ec5204cd986520cd451f4cd782ee0f8266ac0b9024132ae02c801511ed32864068ac90aee2b5a635c0e70a61316e0c78145008e03f223fc47f090212c421f4c5982ee2d7a62ac04704853016159805a97e703bc298405b80b2016a024c2df009101e616f807893df1abc4f74ba58daa341a5c4c059027e01a251dc4fb1bd1012610b8048804300a401040798f4e01e251bc0391809289e19c8caa944726c47424a1b866a316250bc3351c7d144e3788512928719d44a14a138c263282507c6751c5d282e38f8c6a940f00ec76b49138f96346a211c40108450116134804491f30aac7044031835200c204dc47f09a2120a047cc55011b016400a8019002e23e2040c179064901fe529820315f901f602c8bf280b7005c4894059811e285c02d8a270d36016402d8a27011e285c5c4809a80b3283c509808100fe01f45038e3300b6289c02c8a23011a1f5c1c686cf146e18f450d81af0afe28ec5058c07013d28ee04686cf146e286c02c8a2319d6336251bc08f142e016c6018a2694670f2c6f04a0f946e016c7684a07811e285c02d8a271f7228cc04ec34f1b99023e02d8a271a6e28cc34c8a0f1416023c6098a06811f34dc519805b144e1a647a3809d14262e9451b838d1a6e28cc047805b144e1a6431e81af00b2288c3eb807f00fa02044bb897511162f146a28cd51a35283e69b8a33011e016c51386990c7a06bc5d28a37142601fc03e8081013a25dc4458a0f1c66287e1c6809e941f01645118f9d1a6e349204fc32919c902765d28a371a6e28cc0478a1f0fba28ec04e809f00b6289c34c87470dfe01645118a130fae01fc03e80811a121eb450785b918b533066e28438974b016c51380591446343c7d24a1f80b6289c04f809d1a19280e17482f10b670b44062409981d20d04190408f80b6289c36786ef146e02360468a1b00b2288c66c8ed300b2288c50987d7011e02644b18b9f178a01fc03e80810b6628ec4b283c1143e1e047308a0e8b67016c6418a26813301645118a130fae023402e8a1a811f01645118a130fae023c0468a1b0afe1e2c1938a1300b6289c04e809912d21ffc2d98a330676280c0ea82450cde2e922d9ca130b66280c1978ed2811f023404783271f89026e6708a1a811f020403f807d1c66023450d8059144615fc04d8969011e284a638c7c90f15026e4458c711466020403f807d1c66016c513809b01323b4c1658a13071a0bac05e80f901b634c451d8c838d32359a638c08d19ae286a517c3831f0128ae1a7876a811f1f5c016408d811a28cc047805b144e1ede3508cfe8b67016c51386a1013a0264641444f8b7a305a046c7b7011e016c513844f039202340658cc10b66016c51387b7011e113c0e4808d019631c2227c08100fe01f468e8e33089e28ac047805b144e027404c8a2f1ece016451187d300b6289c193834519fa284c5058761071a0b2c4a988891f2d28be0478f6f064e16ce1a28a131416020403f807d1a3a38cc165838d145e25a42d98e68945f28bc2924f6f811e016c513809d01323d9e34e82449a3b023c02d8a2719db0754656c0d506960bea3dbc05b0f6e289a517c56b00b2288c3e9878a889f016c513844f0f6f10bc2d98520889f023c5178cad011a016c513868b0b661edc2278a328f6f34743db8764995b016c513868b013a02640e48f66945f28ec02c8a230f92023c02d8a270d16027404c8a2f141e113c5198cad141633b44eb8975178a37445038c8383aa320a6e8c3830f19113e2278d37142d28be2278a17011e016c513868b00b216cc3c08dd11a6e28bc5194d3780b23e8a68ec525016a14c267fc3510ed5113e02d8f7b144d023e501808f089e28cc3418cff142d33b62d985b5145f14943b580f50a61260e1e083a68ffb09c41368224811f113c51987fd1456280c02c8a230fa6023c5d28a12811f0164511808f00fe01f44c1808112a625644a88bc5124e2e7c3c6878b0b02160c2b88a1f0ef21e043be8a3b141e28bc64c83850c261c040f586510f5a3bd43d74cd58ae2283c62dc781143d1ff62278c5b0ffa28ca62dc0591446113c51987d31406282c199876112a62f143c5807f18b628ec03e808100b2288c2b88779143d31f6342866498b7) (ReplayFast.packedGroup 6 0x6bc2da8d4d0b8e14cc4f187b112ee24643178ae5201203a40e290a293c70ecc57c89e30c5d423e8478568a1270fac6a48779010e425c00f801b0876019403384b1024215a484990a70a4a1a9c06a81e0a14f1dcc15382b52139081e15a90a708e6081a853c3eb1a921de4043801f003610ec03284b1024215a42e3868d0ee6429615382b520e5425e3c09096a14729345788af314fe26ec6638d38a133295c23e8ab2a12f0fac84b869b2131427e0018de3153542661f5909708f211cc00f8415087e0eb484a80652126019c00d81210ad21df484c909ea1431f143a4509f802e0a9c15a83b30ee61a9400b82071a9a16d40d7866f0d521d240f087c5181e427c5798a4d15f22bc48058d1ea13f16d43178915173e1ec41e4c3c915a9303e6078b0a93c71dcc48a891b173e25ac3d88d7313c62c3284ec7490b8e1fa284dc91512362e7c4ac87b10ec22c2a84cc01b024215a400b82a7056a1eec3a45097803e10f421c8637095a424e849909582f605cc2b45093802e01f415681aca1230f7c1ee8016a11f1494846c13f02410fae3c087790baa022404583eaa103135c29743eb9a6a0faa83ad07516164204586508b961a2c1468f8afe98370b3460d40d981fa03fc0a280d8a113184c3295087959e184c5664fdf9fbe292a842c01f003615a409080650872420e239852ea1031f4c577506da0da2b2a83fcd4d20fb18bc4f78a6b037629426f1cde30ec141ee5818af513ce2c2283ad07b20ea2c2283dc7c70f9a2bb283ccb0b14ae2c1c5868af914e21b445134fd1a0b63f42607cb0315ea2bf458489bb181e27ba405c80b160541de579870115e1417e82f8ad4a0e341c458650758f922baa839c7e90e9141c65778b0b14ae2be44fb8a710fa6289a837c1ed1a3d008e16580229a9b3534579861315e141b62bf8ae4a0d70b2c59e5069965e1e2c551857f154d419e2588438a0cb2bfc2bb8adaa0c706ec19a8226a0c319c46618b9d0ec1417e29d8aee879314ec2e38aee878f0f1c1e48b28a0bb07ac382c7050ca509e63a48743054609e434e82c8a0b726cc55787cb1615416634e8e02a0af0b6c45e50558d1607245b550539636035429284b70b4e003c17fc1d105fd4146297853108be413e0738caaa09b2c6c53c504b8d161992700c1071c01406e22c901aa0930ac4106405b8bba176c02d50478faa1dbc54350358d123f32046c5dd0bb61f043de808d04160c9481a852d040d41161c18dd120873ba41b2504183fe0c926edc1ff0645270e5e38fb68f7f270c81a83dd0f7e409c336445b8032116c6ed503f8a5a0c92622c71b188940f622e8042a02b03bc80a503593860c947e49015206a00fa4e1c3df138540ee1c683f6a0730d1481bc9a701f140d622e866ca0670a9c3a450318e3a1c7c655502f899e1e92816c74b0e860a0c164502b90a2204a814c33f1b0d409e22e845f002a010a812c53708be0232811c7d515fd408610589610a6d23de391872111ed407e03484370a4140765e28d98811f1994105808ea0371a5c33350199fae149280bc1cf05f54056394872b1955376e6ed853690ab1c641628746852f064c14b826510a93df63848f7ca0271f3403c500d8ec214ec29e8ae515764034526901186762aa2807cc4b00f940360238aa9066229fc65c809901d2062c0ff8c4b00b5402e0f181ed013229fa804c53f157614842928431200f034c0344e9d871a0a441fa82e91d3e086442ac1f510aa070202fc7cb0782193430a805e84df0e343e588b512d225dc7c683f716ba346c1378b6d026a3a727c9c38d116a25a41fb8d1b02fe3e4a452c3f5114a0ba2802c6a51acd38ae3eb8e2a80bf0e3419482cb0f5e25dc4ba897d111633245e2880506160c3468d8b2f1d3e0bac1848139094e017a12ec27d04b9400e0e4863e9a3f1c0468f8c98a0032f144324bcf9296182c5e74fff86fa0eec4328fb707ee0fd42bd857d1f562d0c5b64ffd92a62f141c182cd168e337a7fdc7ff0ec1095e12b80169ff305fc7a647418c021d0430143a387460e840344ff7890e21ca66dc2f719b60bf25b1c60d19161b445b14c778f5e2f6c63b4fab84ea3eaa6abc2711aad3fd619782d503ca3d627f9cff3149a19e45784ff38ce219fc5274d8195ee19fc52a405980b23602767c0591d9d3a1e02c8e86801f016400749ab80b226aa47bc05911ed266e02c899a931f01644c7496180b22582488c0591221005e02c8016802b016400a401980b200626edc0591bb5169e02c85a68f2701643c945a580b216922fcc0590bf1319e02c8c668b3701642cd44cf80b2133a13dc05904f5096602c825896bf01645af406980b201a27f8c27511512cf633c81ed167a1d825b9c671037a2dcc13a82e89fdf1a3c38e84570ccd3fb630586710c5532e61a28cb88b2b01642cc859500d13fae0a38f329fd301641a58f4d01aa149c0c682fb0a4a12dc0e880689fcf0d047eec0d51fb93ea63068fa89fcb0d147214fe3850e0bf2782c05900323c12701c05903aa3c9c31f84b91c053f863a8830e9fbf29f40f68ae697cf1f9c5f34eb780b23ada7eecf3305f63f6e142814f075d3f66144828705fd23ee47d8fb698b320ac42143998afe34f2136c059064219a462c866480470cac0f686750c1606ec3178915123e248459c88671756330c32a830b061e008c11282e905da))))) (q (q (q (ReplayFast.packedGroup 6 0x2a74549857f151d44f654b83bb155544e60bc9138a2770f04545513982e215a289bc0d320312cf61698333167944d612b81aca26729c419b8ab2a2630cfc17b512f82be043a896c36906ca0a64128512b871a2a2a38ac7150f8503de1a980f6a25333244505127a05606fa891d12314f144961698a8496af2d5c3b05123876a2a8a890c57f15cd447e54a8b3114fd447654b89d71501046e53f8a67065a0baa041c11b01050eb61d68c0ea23737445325119839606b413e82fc93cf1df44f3511795160f0453948c7918e25da5accb59220341d40014b5995362a545208ce1153a296c54b8a9f06722d6287ec38306d102d605a8906967b0f2c59e4b5996f22d6470c509fa11a0bf2675cd4f19d541c61e58a78962b0f2458549e78ee644042e389e6875b0eb43b09103220e254c4a88917173e27bc58a87ac93cf1de483a91010b6a021420a866f0ac6445c239868f0d523534591907121fa279c84f87611ed20c9c21f900d93be425c4bb82f7123206bc317900ca0e32c2c8388f690791445e2b190750b6a1054337843d21d2445c3488fe521fa279c3b08f69161f2c3c2b38a5893cf254c4a88917173e443c4f387b0a22f10f42b18f6920ea44560018a9b22272a3429f8a92a2232a741e58a8693cf442c1e589e6a21f2a7457f8b05150e44363808b30a1d32b148748b0a93cf279c54a510ba21629fa4f3c9e71531442e5418dd713b5442654a8a9919c2183431741698ad218040b49092a20f2a541dd8aa89d2b3a5454e51058e023422607cfd115362abc1dd8c0ea2072a641dd8aaca203420c3d0843b00ca12dc87fc56919aa14c287eca9b150a0f2c60750fb837629ba87cc58d18c13c5e54e8b0914aa2a1c5588333076a3c5a87bcacf21eb14ec57450f3876a2aa2878d0cd0f1e34f46b750c58d324312877ca770a7e29f2876ca7f065a299a875cac521d314fc57750e78a76292a872cafb14a241ac54150d793761b5c3848a22810b1e0404250c9a14a2bb458487d9156142968528aaf0fae2baa852c7d30faa2a9a839c17719551e8e2c690d28baf0ccc59e4085a1921a64042427b80062a7a042d0c9214a435c0bd80850c6e17542e3801908f20ab415385d704f60a2c3d190328baf429486b817b0baa006415382b50bae41ca86ac59300d1429686486990bae021486a858d0b2e435c2ea84792149438e561853f15d942960bd90a48baf175c86b50dd959e437456a50e18dfe19b286fc34105ed435e85990d6a1bb26ec56650db829a053c17e50d9867e0bea86bc779010a435486486850d3216342cb84350a5e118404484d121494356864808521a71a6c63450d186820bea0b9c17702e602ec04150cf87060df452e4f17953a2a1c57f8b091e2e2952866ca9510ca2aa2463ccc90ffe1d8454d8a5315fa231c54250c9a192158c04250a5a14a0f9a819c2b52065432e8658aed0fa22ac2865c7cb0f922a9a6b9caf91ae62c32864c085096e431e76a852ea18b1a9421d40858efa0212861ceb705f9430601f80430a6942fe1988760810b1e040424e9d998e26ea184c3091d3942f64dd8a97059a0e0c7808dd0a1771ad41b150b9960a2a1c57f8d3914a941161669044a16b30642974f43952e3d0c5204207895a103c21c40858ee60212090cde50ec1021609086990ef2021410383e7054e0ad404590738b8e11e48394085840e021284accc71425081e0448d49212902163bc8121040e0f9c0458d490ad2021400e80b9216942de166837706c942d629b84730d0a1182042c3e7010a42ce206852e97232e444ca50b1955a26ec55541218f02048284dc7010f694026804897682431dcc0904ce199c2296a849d0930ad13e6e7cd8a6893c72a241968a708243278c3bc83e702420a9c15a808b07c6171c84d50af95521f2c57c50ad955a1c045554d739ae62acc5388ac513ee31cc52b509b88f21d243f486a50d1a306459149e38112278a090c08b1a9215a4090808721274234292507b960a2c563808afe93e70d2c17c447988f212c427c41218f0204822b3c567150a0ca45574567961e2c521d6d09b13e61ec44bb87ff0ec241ea090d0930242159c297412182420eb42b4820702f61754853c019002a241a846c0b721191d8e3b987791ae62c3455989f713e62c9c7db412182420ac415a8779054e429c3a4876307c603a419050ab95aa2b1483cc53915dd048684982b1056a19b41538087214e0ecc3a4812120f142a6569853b15d941e633784150ef21dcc3e283ad0fd241e435489670b8e15a24f9c9f3161941e66078d4d1bca41e43b0895312a2245c4448b9f0f5e41dc83f8a9d14de2ac44a58a5492cf10f4220801d12cd04863bc812107c5429e23c84b108814286565909d8a762b92090c2b1056a1dcc1538087075a081c850806500ce12c484b8121213a15a2090c12119aa02dc47781db05f942863b98779075a10fc220801d08f21d243f4909d194a180284ec7790ee64272806d00d1595425e0328067075d424e239840d0879081e3c08206a11f2aa41c68a6687d72be45388a8914ae2c0455989f705960cac1c68940840f0fac4f18017055a01f41038da78c6e06b24f1c17b02e6369a103c77d21261a9484b808705620ab484981ad00360fac6a4908f08f211cc1038779082a278a804c9190c5d278e15382b50cde42841d98773181e) (q (ReplayFast.packedGroup 6 0x1e2c85c516da2e22c2a8b3ccc9074d458e1ec83d7002d43966f2917322c243928aac1ed1a720b2c5a98f58a1cb43945354c3998721eba8a7c5950a5144e62ca85209e0b005478250d58b1e435288ac1d72185442640d8879058143fe01990e98b1a148240cc1b1059e079c40c50d79bca04844a887ff173e42a2865d14f137542ce4dd8e5ca15342c43d78f9b213e26ec51489ed136209bc57f509f945a27c44da826f160941ae57f8a5516122ac45438a6f067641aa841c39f21ad31a614283b08ac72bf45098b0287930f2457c4169a2ee2b2a019c169006612dc63484410ac6420a846caaf071a29b2806c9ff1dc136de54c8a9f152e2a2c6188a7281ef269c07b4c698f0231a42b190b2994b2b4c607c53d15852ebe52381ed14f12d665838a6b12262ab258ac6130ca905a60198563096e05a48634985957e14fc57449678da22aa20b4c42f02d11e8e5468a45157a29dc6b58aa08ec72af429e8acc8ac7158c019c169006642ca2d6d15515d100ce3b985c700661de423c403382d21df43c085c700661a94353868d0d3216d400f84150cde16b42208067212e076c3bc90ab0f4645240018977123244222d6c03302d21df43c0868d0d4e1a642da840d082a19bc3bc8b230b591d060018a9c8b5b458c6a683c913be33544bb89191ed241f223cd0cb161a2bbc3eb8ab2875b1f2c5548aad15162aac5218a5d0da2433c4c240858f5a1c048b4403382d2103c04287730ef2007465280330f8a180c83a403382d202141d69083081e1e0420680330ad211e4846852512cd00ce20787790f0215a4206801d0c6e1a7488a803308f344e45d740338066427a1d6c169003a103c0428ca50e8102163b980850ef2459a042c77d0ef21e042da8169082a19bc2d685c7010a10a434786a916b21d8c60783ad229243fc193897712ea24643ff8bc5215224ec87c40858b8e05a43c087790efa16b4042866f0fd22c5420685d50bb211e48ba8018962b105487485b51a9a303c1d69149064e25dc3ff8e43161e3da48068440938b45b46db8ab4918f129c3c645ad8b6a0214337842b085e1a1434e85c7162a45244ba8bc5118e2a6c5848ad1155e16b457548c7a29225dc3ff88c7138a1d828bec91b13b543ce8798a94a2c72a7c586916306fa2aca8a4d1490f5945ee8bc8b0b155e1f445755179a2f21f3c3e68aa6a2f32bbc3ec8ab2a2ef29840dd8a46a2eb1c7c3a482a50cd945ce3b08951173e34cc3d8870122b145c654283c1155d45be5548c2f14fd45b629d853d15712c6658c916b86620ccc52144d389a613843a45169955a30bc54141698f0205a28b3c5c720e94596527870114a1458e57c8b0722a62c328b0ca8307822ab28afcde51a65457612a81aca2b728e44fe8af914ae29c40118a88a1f743ec52a515995560f0454050a394fe2aa41e090a2a2af2aa43688aaca2ab15fc567515393de2c9c64547a19612295457f8ab10e021e8287fcaf5149a2aa483b87a0a1f32c0c556847d14a143165668a4715462b3c6868a789e6b249c69c47a1867634ca0b4c77302d110f64ea8a0d152a290454b802314e50f2688390a282d30f243468169079210f463487790cde1a9435390c50f42019425b8f350efa35346b990cb21fe17542da84610a6603a44ef800312ee33147a14f35a18a425c79a47638efa1d8a0b4c3c9087a31a487c86a5218a1e842588168a2a329fc1e590a282d3171c0b45143947a333c52c512195e2293c555894b14d11db60dd876d1295434e593862a9fcf2aac1da8a80887b0f2463486a5087931a634c83c893cf448457f47a3869e0bda1e4c9e707921e8c2cb90d28f47279c34283c913ce1de463487a320e931a63bc83c90ad6279c31b866f0d361a74634851f1fce2a6c57e8a5316162c2455788651a1e25a46648d6b1e05343e68788649fcf16342cc8fe6a28314bc887c44314253f9e2b58fe70006443c54e8953178a44127f3c56b05fa0bec1ba83270ec2254c5e2878f1fce3c5a895c865186e3422887c761064e2c3c0748d351e7203ea882c78f219e2a7c52d8913151535ae0f68d6a9ccf1e3c8678a9314b635b45454db9a19e44ac52d4d4981ca32aa1e4c77307912e766848a5c87931de44f3866f0efa450434d86850d3a399c1e48d4920ea43a45ce90de99ab42e4663910e973b352483a8f6900062e746f143c99cce279c34e86850d361df43bc866f040e10e40328cd520ea0f246dc90df95362c0c5298afd150a1c0469c8cc7166136e61e482070872019466a9075118e16d487f48c79b722a5c5408a4f223a0f2c19988c69b732cf468f8fdf0a7636e259eca9914a22cf454143c98872019458583c9228533562e3856919aa2fb2733c77913ce1a1434e869b22821df431b80851cce352483a91150ef21df44f3869b0d0a1a74042863722823da4733508595ce2a4c8828aa69ccf19bc21c90850b6a171c83a90df000609ec54d8a9914822a5c52d83391ccd437e84b90dea10b10e40328207210a15a466a8537064a1184045820ea29f1c045098c990f5a00ec14e84c902ce2d3a8a6ca8d07762a828a5cacd0a762b9a8a4c7b1228f440c380913ca12714c4840c4dd08c135262e39093210235228a2ca971ba229a28a1c20721fd02e605c803ea2831df44f380891a9244e434d868508c22eba5cecb9d1e853b867708a9ea27f) (ReplayFast.packedGroup 6 0x22b43b044218b6a294445685b512b2249c45d8a510cde10844a88b3912b2249c0f686550622110c06d8534917719bc3d58d42915b0ccc210cd35150506ce21086db0c5500261bc88df0cde00245278af10366232c45d88ac919719bc4a989750ec21ec419383330766390c54048bb922e2f144f78d3d082a14543fdcb1b159906ce5788d4d0cde15143fd8953036622b63b98afe8ff716d43b083331a6a2a020d9c6d1136228a448b8bc5103a3ea44f78d3d191609c40d984a30276205c02b887111ae0f545b386c90e12093c1be8aaa87ab13147b8400986f2237c356866f0a8a1c048088009131228041ea87ad12ee331450984070ee62952203c7ad12ea20745e28977123233cc7d489ef19162d9c25182710276130c71d8f7087ab1dcc2da8a011312295410d8761064e0d5c49191408437254c4ac8951122e2f144938b9f1f5227bc69e8c8b142633e44dd8271094604ec77a40099a9a118c004877304350d867808d1e84370ccc193821b06c228243fd8a3484370cec38087ad1a3e25dc10d89191f522ac21b0c33306761c046a684630a8a0f544918975142626ec757891512362d841b043d5866616d42a28917178a2e5c75889ef141e34f464584a30bc6145409d890086c313241b0829916b63934202844b091a234c4644361899200ec0b3807b103e22b446583d5080e112c45d840506c21b2a757c5b51932086c7d48d3521711fee3fd8357922e2f1449d40098ee61d844a88b9f137625644938a1312a61c0483081e703da07ac69982df0a8a432c0b384c9103a2f1401c8a07103e21ac465840711c60d5c0048055049e3aba203c4c9080e112a865ca111a121e04506435786aa0d5c6458e948013234c4358008a0231dcc46f8a4d0e0235343378af720222de44ac89271a8542ce1c583f6a15b1f943d24b498fca31421bcc77306f1208e50984c919321d844a98951122e22245cf8ba5169226ec0b3829d1dea01ec5948ebb018222b400983d509fa0b2c47140099046002424686c30d961b54794507d9e521b2a6a1cd33217a1942691c701124625d450990bd0f591fee491895312ea32643b089bb03c60c9c69147a183763ea228dca4d199e29fa1bcc8df1a9a19bc2a290d70242254c4ac8917103a249c1bc8a3515fe2bdc5828e95156229543d0907b14de326450990fb06aa0f0c5d28a270992281c31786d310d6234c1ff8f29091a2d6a1bcc66f11be04844a98889178a245c6f28d4d0a361fec5798aad14d629445ac907d071a06ec2b5841506f20bc23fdc66f11be04844ac892712a62f146a18701142642f48af451b8cde237c6f2812112a6245c5e288890a3625644938d431932078c2a287fb21ae0ecc841c0e90649146e6a68af3155a29ac5288acf16b241f41c681bb0a360bc26a1ca6915562bc41c68c8e8ff704844a88b9f12b2249c4a9881d178a245c86b8d4d214643944ff916122b242e483e8cf91f521eac3688c99142634f464583ff094609c40c98b670d8a13243fd824e91bf1dcc7e888df0d362b1434e8773161a2c2c2a28dcb0c6a19bc5598a5706761d844a98bc510ca15ac29e852115a9237e3b98fd10f02237c54d87730efa18d4337869d0d36350c8bf8afd0efa2c0c380878115362abc6848977198a4224780c1e30131350e5848f011a85413656785c721e924268268a8c91bf237c3b987810efa18d4337869d0d36242485686410de61e4c8869082a15b075c89c90838efa462c85687730f021df4865918d228e254c4a8895d178a2e7c40290dd17b642cc57f8a4f15f60df47db8d9706761b6484183f6a31b2a5c3808a98a317462c8c6918f911e2a8a8c6cd0912ee1ffc865c7610676432a8c5c7730f021df454e8a9715322a2c5208a8d0676383c8c4cd3312b216d449391409213242466a48df8d3a1dcc3c0877d0cde435c34d88df1d292e765478d0915452d465ce8a5a82bb0b4c85b8c9102ba02ac5a8518793fe36da8c2c93112f10386070803ea2e314244a2514f8ec245c429f853d229e14842c68a65065a29f28b8ca5f065a29da8a7ca61065a29e2886c0d7229d437e1c182cd06c5413629e8a8e9e8720d406e4f01a1be24264848b79167a0ccc5228dd50a7a291c6f1c58d1ed12cf653b853d209924262a2895312b225443ff8bc5124e2e7c7a1910d12122bec54082d307962cf4780878c967b2bec4a88b9f15022cc44f68a2905a644341998b3907a63df44a9889f178a0f2c75f89b1070e378c40791710b0a15ac7b48acc92132cf469c87010c26284c4dd89d3141229dc3d6905d088e0f3c2e2c825121214fc2e246358c6a00ca886ca4f14a2443451f4de3945227b44d88afb15021b5c16983d316623df440748df9bc6237c52d917f9e26440246fcde311be2de419c90cb9e26375246fc54512a625644a887ff178a222444f8927173e46148808cdf1ba21784253917f11be28048658a5091bf0e0c16680491d460ce44dd8b690f622f6c5c78da9145a27c446f518592b2249c54b8a4115320ce438091839426460669990bd8886363a6f1cde312a625644a887ff178a249c5cf8f43217a29ac5348a591a7228f285ed0bd22ff293c8bf8afaa17b2cf438090bd1662012451f517f809242f28bacac522e714f456a4d4399d62bf45818a5314da2a1454d832b1a7207b41e58d42a2e3254c4ac8bc5124e))) (q (q (ReplayFast.packedGroup 6 0x3edc1da9042a1b3075486c5195955a0cc45414b7d87ea0fdc147815516f92e5e2518b96a327299c3058a68a323074c376518b82da05dc07f5145a28a2bf28c3cd6b16a63f2a8bfcacd13ce435a8b9c57f1599457e891914f951e2ebc6f08a78a28b35ac542513985a6238a886c723195543d619c8956a1d31b544a143078caa0c1c45e50e78112022c39083e10f8516b6878913f20da16b43688fb715460e6455350e3949a2aa46b58a7ea1ab433c3c650c781c600fa84ad0c101c614c2004c7790011328e65189ba9d7b034c75e505795560cdc5344fd9869603440c68dc09db734d404c8e430baa176403e4ea19fb216526dbc32d190d330e0a2814705f1329605480c4967b31e42b5852291bf3a6c82b87ea9047110c5fd40098ee6208c4b48009161a3f4455988df0f022a7c7db877d13ed2c3e29e8ac490473f4446f800915f22c043058b0b0cde1ffc84c87610d5244cc562882322e5281e3178ba3013d232e165860b03760cac69c84651245158e16688bc89cf224c18540098ee60022232c91711123a8447140099fa20022203c53d143100263b9800886f30ddc19b83f484372a4c1668a648013237c337854504361df40048af50ac62c22004c77d0436237c00486a90cde0de4578907715762bcc3d68977198a284c221853f1b462b921bcc8df00121aa410d877d1a9a0de483d8ca521c61eb42c689771232232c290437984361df43c0837915f62a5c3688d1d15550de62a2866f00121aa410d877d080e237c3c08d4d140e25dc4ba8919198a1ffc5e288cb0ec2139c411837913de119450944e78ec20c9c4e28e5d1276139a503c7ad0f621c048c683cb130a3c4c5414997826a34ea203c99d142a2afc38087ad080e4252006c00d14b5208e48c89968dfb06d489644e78b8e439a10dc8df04362bd43be84e7160517165d28b271e15139e57e870116121b443c08a9b1bd22aba210c5810db61e2a173ccc3053a1eba10dc5b511be0024354866f0a8a1df4173821b144a27ac5788abb15e610843b0853f09ce2b92210c95912a2249c5cf8c99142626ec14e84c902ce171210dc2e70efa237c6a685b500121aa410b866f0a8a086c4fc8a3515fe2c14561907b08421d8429f8aed09cf378c69a8b0e8843254c4ac8951122e20744938b9f1932284c4dd829d0992281c2228167103e21ac4698859190a066c0f983cb1e521b54132862c84370b9c3be88df0012086c21085950a4200cc25c86fc8843237c2da800900ce431c33785b50d522c6c873437994d60cdc556421b9a9a254c48b88cb178a19bc2a2878108420de4368914512a6245c3688633178a322c4a88b9f103a1c0410d89bb0d8a0d64506437992a62f1454c844106f110864a88b9f12a62f1448b866f08421b447d48c8b035e0dd489888228843254c5e28a990842110636e84e6884319bc220437992a22e7c4ac892712a62f143378a2d13e226d457d8a6b16c233e41bc866f0841208e8c38db71f6e42c2220c951173e25644938953178a28b44f889b515f62a645b08cf921d2208c2de85bf1b2221ca210c9b513e228b44a98bc50a0e17842108aac86f3208c2de85bf1db50b9e46f80090d5240443be88df0b6a0024354866f06f21cec39e8ca5138a17fc86a858f08821e04173437991be1df400486a90cde00cc59e837919492cf63b089c51e262c3c59e90bf231d439629e8aa286f335341bc913890472b9c57489a91442086a1bcc953122e0de4368863318f6285410d8abc86f314f455f42e7938a35342da85450bc20de4873895312b243d448b8bc5124e44345ae862d0c6637443c682e715322a3c4ea8a0d10462a5a1bcc5e104c216d42a283790ec224241938d35167a42fc1e590e512ea42c2872c3571cb90de616f8d4d042e254c872837922732b345678a191342086a1bcc953122e0de43198c7b142a2af410d8abe86f3161c4a98917036625445cf8959124e227c3688789145a26d457d8abf1532203c409837919f22dd443488511e3606fc16c8362a21b1b4472e50f592a22e7c5348a6b140a0de44dd50e79a6a453a872cbc51a7a3972769ced314bd435e54b88651555404655d853d159510863058b5d066e346c36d8761120225645a089270841331e37f8b6880131dcc004877d21ad238647090108ac72bf45818701146226e420387ad198e158a86bcaaf11be2bd45848b030da22bf43808de90f022a6a865c96904de22ee1e188baa09b330c0f1831c9e0b0f641eb8f04a0232ca404b81810bdd017636d81b3164e01727daca0f164e38ea7b9c0d70a493b6e6da88729d63024c04a83fa9d5f14ec5534e4da1ce291a149cedb16d20a4c14e82249c771b741c7878c9a8716f42df8b291686342e2c183910f1d334e0f5870d19852e5e253862a968325744028953178a0e445a0878e96c32f1448b86db1ee63fb23d5c03b007219521bcc60b12a22e7c4ac892719f21eac0b38cc30ca200e41bc40098efa00225adc2bd1f6922b61ca8d0a88431eac1e181670ca20de62648b4e8013237c3378d4d06f200245798421115a43e44a98917132f2c6c465c66f082a334c01948ad94a22bec5798d4d0ee622b44a88b9f159e232c58248ad8ec2413445648cb8f621eb43868c17136a27c45168953122e2f1450781b3155a22ee6cb89968843002457d88df1a9a19bc21085b514a2) (ReplayFast.packedGroup 6 0x3a41a491e11c85090e16281ff04851e8e3c08cfd0b6a47a43b991eb23fe11e451586a52156277c4bb897519922f143d1920122fe2bfa900c9df12ee33248d4853920e22a8c5238a79065e453a8d4ca9323522a9a8d5ca9d23562ac28ffcbbb23d147ae76d91e98f0233f42da91eb0ee611e48fe874104f6000c71f91e9148229cc7c889dea3fb1a9c67f51ed8fa2000a8f5cc0b23da47aa8fdc7e31c0947ae4d391eaa3f31d343a182a9059147de55d8abd233a29144928a76a3eb241c0718532a3e71b4453551c187820b2c1948b92a3470b2c1c683c106523b9c5e2888911c647043c741df83be468a042c08522b21ec28f8c7930c7544ee1868e23227547be5518c8714c147b607483490ed647ac23b8532a3d73b6c074834901da03628f4c00315153a7674e8a12a3cf2bec4928a50a3cb0ca41978a3c990f0ca4643506f9556290c8378aaca3c7074c31e4c4d81d231328f0c07d0641333666687aea3bf379c3c751dd85ae1fca8edc6f11b15476603181d704b10d36350834c9d9f3adc76782f903ae034403451d78c8200cc31e51d5958a36fc5444dc9868e37228e9c699043947161658329238a447a8e8ca47066a29e45d782cb1eb11aae3558cfea23f0b2c1e08329223d473e1a48c32a39b0cbc7ac4ded85a637b28e5c893061d47264918fcaa38f078c77c51c580be3d628e1c74b096b12d43a251c18a220baa703c329013e0bac0da8e06a37f2a8c3eb8ac89b8f13dc6e351bd901e204c3f58851017e0bac1778335038146ee1dc90b6a36b1f5c8da48bb8f9622ea408c709102103b600d80ec96c31f1c5b050138bc2404a71dc7cb1c75414e1a59052a1971f2c8654fff8f963ffa6a1c7d11a8520463e4881080bf00e402f51b98cfe3e625e6c7d317992db604a8b6c9b1318cc6c4405d8f920172024c7a70091442604a9108a2ab0cd48aa4fb58f963ed2895c7cb2255343e3e58d0e9a3b1f2c68e4e338f9638ca67cc67119f1334e33a8cd2a0ab007c82a505d8c2641728dbd03901f528be1668a2e99230b2c6484edb86823b6a40cc617103143f616690fca01b173469a49618416258224ec35520190f5624e83d48acf0b7c2b34f71893a3dc202cc28900b146d6166857f1e7a337a8d9c093012a0ff2375c6eb0c7946c6052912ca35f3cf47334ea78776342475390b699fb1dcc67e51ad8e9a135427c514185d6158c443507f95e62afc65f8a5099fb33f45bf907f069e33f43b287c520fe1f748a0907f0a62036c67e87650f8a34d41a8827b1c7e000c89f8a8b1a8229ca8d5ca871ad629528d4ca7d1ad6292a8d3c1cf1d0d4696380894512ea1eba1a6c1d5069a3a1a8d1c24504820b1410a51a184fe1d328a8c1cf16d5451e1698f2f1ad545061a88740a23f22fc13742b9857209ba854c3291dcd41fe67e876a9f2719d47d44d0d95ca2bbc5258aa715d2343453e4de9897612cc3a64d738cf62932076c0ed1db92f0e3e88bc299fb1dcc1cc415d876a057266ad11f15f11fee20f8ac48e7709fc14082fc87931f2400143ad99960c421ccc77d00121a9c34c86a50cde35341cc87c50e7600cc1d68a97149e2bc457d8abd15fe2aac368837d18e6454c534841f0ff50eb61cc87c50ef219bc1d68a9d161a2c1483d8ab11a1225dc6629140875b0e6439d803300121f9c3e287790d32353435386a50cde0f24290856b075a295c54f8af913ee2acc50d8b1b14e10eb6297844321e225a46628a13157e34d48d143998ef2002434c86a70cde0eb41cc8a97149e2bc45738b0115f62bfc36887c90ed20c9c61e8a69070606ec6e88f2312d10e661d6877900121a9c3378399153a2c1458685310a5e1da406d8443064e284c49488991c462a1c5f785ad88f2000a1ccc77900121a6435386a507322a7c5628a571a9a14bc2218d7317de2acc8c38a88873319bc00486a50d321a9c3bc83ad073216b46a6852f0886335454c8ae90f92000c5f791a3157d33563688701142630ac4918415178a14842b58c710f161f2c55345ad95f22a5457287c922a22fbc0014399875a1de400486990d4a19bc2d68af115ce2c0457d8acd157a2bfc3e486d1083e0e6459389da8b5b00241d687790d4e1a94337847921560f2469a8cd48793002434c87790d4a11e48558de90b5a258c5cf8cfd07922afc8a689ba99fb2bcc88389ba93df14e457643c9879214e457443c98da233f21d6c3ad0b1a17fc290873d00650eb63bc80090d321a9433783ad152e2bc45808afb159a2af457f8aab083e1f2c1be9152875b002434c87791a9a1a9c352866f079214bc5f784431ae61da41938de9075a2a745618af714aa2ac453782cd06ee32fa1d6cd4d075a42a47c9907f157e2a84546919d13dd3e4e5798aa914ce441c5098cc51f2542a648a8919173e248485491470ca137a65698aa3151e2b3c5658ad5233246924f7c6d11bd10f2600486990ef2353435386a50cde14bc22191a107922a745618a551562461c54343c9879227bc55f8ac515422a348ce91a58da242be3e58de893df0f246a689ef23450f2685783c893df107c4f751a3953229445419187155927be36889ef185624543808921139946865518a8f156a29e48c38a46a0ff107c83f5071a0e22a3a8cfcf9b14e1467655f87011589466e83b8af8a3332b3c3808ad492e30b4c4b8519791420d92821c2d306fa)) (q (ReplayFast.packedGroup 6 0x391c29080bd082a1fc2979c3df214d4bc65528a4912962b62928ccc9117e182c92843e981160fa2977c34305f14bb65158cc3013203a411b84770a693e9633f87a09c63161436b878a99570ccc0f68a32946f305c38584c90cad194e3a882cf05a21fcc51b881f0e1a194a5e7c55f09421e2a44ac33704dd1e563e98794808713dc7d2403d8f5e38c47c64019859a2f3a00bc3c106520b2c15c4015802e006400a8043007a32ac29a85f51129429e00b90a6a5d7110c29a52e98efe2c12759ceb315c111fe023834b01ce038c23f8042a5cf19bc55586711c062aa2972cad50afe2c32968d1c325a240b2971c6910e36198c22f92e188ba14c401fc0e701c6485c01f52df88ba40f421d81cf19b512d662f92110e3e12d20bcc52d02f2136a8e3c3b3238d4b761a7928d1e9f03547a24cc3869e33a4721816d198523ee47d8dd89c373d3c70d5189808e18ec31e842b0392074c483806901c6031c05d813d01f13f263e3918916f135265c68eef01ce40c2020cb1f08ba080c3458f5720963f240208d7f1ac6352296dc9770f694b6624487030d852f265e48760a5af28743bc8a38a5ab149429384370b5d4b4e946803316363da425b85ae9f2b3c8c7ca52d189f2019c16452cf8b6a2cb2966c5b91a1d4b2e1258362a5932c342dc8ae0a58f374c5865117973e25927a9c77f15d13b8653a8f53150d1276770849d222d4b1654a8a9f153a2a6464592c395161f2c54e4dd79bae2a1a4fbc9f716194b0656c8ae10da22b7295fcac3083e2bda95ec4f523f14aee53d83c115494ae6558857715454ade53a87cb150d4ad624e8de098bf484462f52b381160b22958c68d14554abe1ce8372a55b17342ff4ec585960ddc76252ab9d6e10c458d52a98f161e3c250812d1fe1486661783c1243225da953ca7d0b7229ea952cab314e22a247e18b0c9d8b3b146404d839b06445c3d752a395162ab4555849d1d3930066008530a54302240bc90b4a53b1f8c3b249e386020b7c57c8b0d0ffe4a74585867d13c6416c3b0529f8efe2c1a94ec2cb15f22c344458ab306520e3417481bb23fa295a94dc45d08754a660eb806899431bbc6894447888a111c595476799422b84576856d15a511de23b89a68d2b186c47142b9871a0ae226bc6950ecd124e26b84929b1701a44cd8d8a88ff007c0e391a7189e005c22a847ea52f071c0fd8240a52b361c101826c85c3245c7d481b5174a2f143068d3d19162e5c170839511c64a4e4098d7b12014a4621a8986a51f053c292528d81ae0d3c7f58100a51713ec57150c18a62039c8604f8986a23e243d1463595aa148431a876a986f277c61b91049f1f0e341e0891304de3e3c4b75289999209ba517ca9b145e29b24aac3c112aa42fa0abc15902ae0c323fdcad50ff62be2943d27115a14a160eb863c9e4f3c9c50250018ad64002310c68b1e4d139e4a284e6825305540948620a50719dc55052818dae1b64409527f8d720d8a93ec1cf0c7930fe61f830a9c4b222c04f40c39c4a030a93dc6f30e8d47be8f78a78a4f307f462251a9a3522b9a860c015218149de087819506d106ae0d5820ca4eb043c1b450d981924362939c1d506960bda825c2032095408e0729022a1e743cc53f52719582107c57a526f959a2a8c53c8acb0ce242fa936ca8f0a762a4a709ce1314d149ae1988aa8a4d309640e98068962f0cc458b4ddb864e376c6f2526795ce19dc55c5265a47e2af4931c67d15e1498629e8a8ca4bf0ddc42e525d8ac62542913c697244d496e7f98760a4b3011c07c525784024956023823e84870d140238242a4a7467408d4d11940a34445005251a1c62a527f1c07d241a3b54336405980b23f8a927caf717fa2bfa801c567162229b27b8c6a3200523060e786408847108c4608f70a49b2c143068af6a25f44bc1b4524b8ea60d92924d23f0cee19e43718f271489408e1a0831e9e93408c55543ed87da3d22122c2c703a20912923caab14d242dc54b5245a46229ba921d0d519cf339c5bd5241839a18f291fc6710cee2aea91ec2c7048a0a1c3a3523b8696380a91cc3dd208148de22f852ea46b2bdc5378a2714a948ce6f28b56a237446c5495231953a42dc558522f96062bd43688b0882372bdc847811aa45b19f433f8a44a4570804825522988a611ea913c2010ccd47ae0c183f69bcf0e348f5402d871a00b416583291bcd3a860c7814502921492019cf6901aa0d3c750834f163600cc3b55225861a2f8481d52238fae2b945258a9318e62992910cae70fae2aaa890d121152d487e3938c10a43b2dac72781d900ce10e290dc26d1b0d330e661818ea4333324643521798da005a678ccf10f59485655883c1150d484e26e84e10cc5484615482a50cc9483e48c863105ca22fa906c4db00fa2d7c33251858d8646143d740418082010c33450c18032005c860519d94ce0b2c53f44db8cd2301433144d789b6135c3314b71869e2dc267ed19d15791e8e3d185c70f0233f2905c6130d89482648c89da9ae70b2c6f54c5798ae2aec6b98af0a40f1ec461b878c91972aac5218a5d155a232c53a520595521f2c85149679bae45841e08966a3ef2a843e591f6a4070a043a64d418f963502900c887013d47fe1cf83f6a3d70b2c19491de8f471de43d151e9a3322b328f0c9b513e228b4439517f935a27ac5128872a157) (ReplayFast.packedGroup 6 0x2ac427d8aa311ee2a845f68aab0f7a3f643b0895312a22f1459c8e37154e2ec46778cae9fb319bc3388fcd155138de2b88d9921e21b3c68947bd84ca2acc3de87210e4643025f6c71b1ddd23de1328ab311ee0ecc5f68aab0e362cdc657c7e10b9a1f0a5f6c8f707660994559874f002a094c33b876112b2249c59b8bc78fc217342978caf0f852cde29f8aa691ef0994559876f156227fc3bc8aa50eee2ab43a9801504a629d450889d91332378418688f701b62aac5d8867703de2a9c3b08d7b0ae2254c5e48bc5070e4a046cc49ff802a094c4498899178a22244ae80e30ec123de1328ab30e361de45528777155a1dbc5588753002a094c53a8de1061a078c06d866518fa2ec43378aa9154e1d845e3879484cb00541298a7504ca3a0c4a843039b3e275a132c9ff06aa1d4c00a825314ea1d843378ee704ca2a841818aa301e73f345548671155603cc5c685f5988e05e2181c753002a094c53a84fb0a762a945538d490efa2fb485880db12ee332489d426591122f143a982530cfa1a0c29f80e31552290c5538ab106061f9447b8a5c81c719bc00a82530cfa1a0c5548a430606490c52e401581c62cdc3b88aad04ca2aa43068773154a45e400a8a5d14ea0b2c3e282530bea222447184fb1546168472380bd01a60bac2678e368beb038c8bc8b370ee22ab41328775093a2a2c55980150f8a094c53a8757112625d471180db0a6214cc2da85cf0b961ed485387011556352422e8a0b15420d4c4d3853d01fe2a8c0c685f5099e14843d28d79087509960718b370ee22ab48bc8775093a2a2c559801514ba29d416587c504a623dc44982651b3f37dc71148f78dde1dcc5528771155a222447b8aab128a13ec55185a11c8e367c3d248f791121bbc6a48eb5154206bc17680bd1c8e4392132cab314ea224c4ba92b50f6a078c37f870118fa2aaa071c01514ba29d43e282530eae28444ec89990ef21dbc3bd8777154a2ac48648a8b155a433c0714043808e010a071c2cb0b9a14c406d80e301ce23dc3e183b31b6e224c5e28889113e398c5bd8c1b06c6042c083819504ca1fcc70092810af61e42694c69b1f992c4e298860702d6429a3acc6ef184916560d3820c8483078c63e40158f8a1d5c120876f0ef600548648aa10b2a0d2c7ee90e484832cdc1208773154900563e28a750eae1de43b7877b0eee2a9455890c915162ab427b82d3002a34a465c80471fd21aa4554848315461b4420a84fb0eb23c3a00ac779154a290c53a877b15160b4c3bb8aad04a6005455184fb1a9217345558531128a07b406d91ca802b13dc06a8f692032149c02c873b0e921ef439087231766062c00a45958ef61d5c550853d154603547b48527203212dc2e68bb100b214bc87380e3081a118496f843b050a3ad2120c7c5156645e459b8935154613ec120888f14861dd45458771155a2c4c521866f0cfe16548ec8aa8962729d45a989b39a922aaa2cac4f70b4a47e4304818d099d090649a8aa314ea1dd454582d30ee22ab45598253069634a43aa8899256a388c0f180db0a7a2a8402386a91fb2091407e8241099e169417a87a4860719bc4d942539622094c06a8a7522d632b40e89019154e16541818e528b2b2c441298a7522d632b40e8859484a72a8c9518b130f02094a589cb1315454a8e3b98b138606223a4d9c67d24762aa249ac0d51c8d0c0e5528b13156629d48b58b11064e011c1818ab10ee21dd45568a8b093a34a416989350f8a45e43548fe91fb213dc1228aa3099e169427d87430bfe22fc37f85b525b524d63ba8a8b05a61dc45568d2920a62a8c27d88bf1bda25dc2da8b2d21610c0e53a8b1116262acc8b58cb9155226cc3af8303155a1dfc3c28327126a2a8c129c53b04a62a9a181d16b064e0c0c3c28aa51a521b4449a8aa3257244d627d8ce4926b3fa449a4303864e0b4c1818a8b0efe2ab41ab89751a9242c22cac5951ed12c4e3bd876f04a62c4a694c6130c1a2aac554868b24752c4e3bc8b11064e2a9c29d8aa3126b3ccc06a8f690a4e12dc0a785ae84a729d48b58b11064e2a2c1698fdd1546094c3bc85cd0eee2a942978531155a13ec22180e301ce0ebc55592e70c26251449186550fc223dc0f187c319ae0b1462a888e875f17349714253864e2c4453a916b1626094c3c183af0b9e172c50590a6875f14bc298845d08be038c0738935038e07f489a425397da171c07180e70a5e40f422f81c703fa06b485382fb05ee094c06883ae96271d5c7e88ab3064e2c447ee8aa314ea45ac9738b13154a1df42e38d2925452c4e53a916b064e2c4455587571fa212745598ab115160b4c27d92fd12ee25d445f8bc50c163d6c554837516254bf63d885b50a5e14c47ee8aa30a7a2a84354847f88a211fa7eecfdd1ed132ee3ab8fd115622aac33b8ab314ea2de44a88b9f16724bf485887b10efe16d45458cbb1c454bf65558ab3156212743bf8aad0cee1c047e44b539a722d4c65552f9836a001c00982e9026e220a65cc6a32475316e0238d3501d232e40b78c5a96bf45ec5578aa70ffe4be4554853b0a7e2a8c5508fcd086a19bc3518b1b02412c7e825804104062c7c5af817706414be63068aad0c162aac38992f8a5f7039c5c652f98a7e2a843058eef15554bde2ee85db214d4bd601b80391a4e274a150c7ad05421ec23f8c1bb0b42)))) (q (q (q (ReplayFast.packedGroup 6 0x486a136c2030d220cfc13690289fe321e469d4fe98c1205bc2ff47178e2e1c648534c0d8692390c04c8c0d25d905b60b6816b06490fa604483e891230cac44844198fde10645a14891859613a44488b4a9e5f0b4c7978de0970b1c945c24d739ae630ba7ecc17b214d374e069928e8c6b15ac31a8dd29f93022404583e69f4f246447688bf16ea0b9428e4cf58f9216e467a4f6f828601a2066c0cd120d3dae5808ab31512295c6b58a9e9cd70d0c76e808702ee083c77c4e398e1a0f343d74e378efa10443664deb8c2a38e2229c453085211ea6cfcb0916162abc8958a9a9977117460ec52f0b9605e629981790a5d2ed67eb901e96bf18f431d81d7086e01a25a6c0d70b4614924ffc689127f484c26d48f78d16380a39fc5b915911c9e57c8ae50b722b62373c727214d12e625c84bb0a411b96372871315de2c2c29f8b4c89571c4c03386e70e8e12ac47b46e58d221c4c49f8b0b13fe1b9437384f50e8d1b96585893f0dca1f943878a8915660cc458686910e262d7c36786e315f21cfc47989690ffe42fc33e8b4d9dde2b1239fc70f15122acc19886910f36282c0fe8b5f0bf21cfc3898663204e06240fe8b4c96bf1f943be879b03c61c4c3318b0d15662a24208877f0d9a2a7c24e824705a60df495a912906c523de3bf88f70d9927fe38986910cca0adc38789fe969b26ac30046e58e261a44332870f0dca24fc58582b713ff2a24559833103c62acc54487710efe2c3454f8dd917c24ad2372c70f15121a44389893f16161d143a586cf0dc61b9427b8af9161a2b1433e877f153e27fc4b487ff217e2aca4ffcfb7156524fe3b88fd091ef23e43cd470f84061a443cd45dd95a215dc56f42658e3e0992271c9ab0a6d099638e90a684a72ca44128b43127e2d8438740f3961233c458540eb8bb6177422c9227214d038e1a08e42804343243b7917a802b00541298a75004203ac55287790efa1dcc3c08ab3155a2ac4545849d05a6469455584e3154227fc95a81e301c6360c37f866518fa19bc7b78aa881c729d4129801501d62a943bc8781093a2acc54582d30efa2ab43b98ab10042469455584e3154225dc4ba888b0ffe2f140718b7881d7008400a825314ea03cc55887710eea1dbc5568a8b093a2acc16980eb15420994271ceef08b21a3c37f8669092f078c66640eb94ea03cc558877515160b4c3b78ab3093a1dc45568021002a03ac132caab216207a63098dea81d729d40798ab10eea2a2c169876f1566008400a82530eae03ac37f871f0e3a2cc4853897712ea332471180db11c62f045af40eb81e62ac43b78ab30eea2a2c00a825314ea07a47358a4314161a4462386650cc6429c0f181fd256a40f466480eb12ee2ed44ef41e994ea03cc558877515161dbc559801504a625445cf8b391b3e277a079c01504a629d450889d90f0a03cc55687770efe2acc545849d05a609945508cbb13fe191438992b503c631f455486650cfa1a443b08a4312a207a45cf83d318ed09960798aad04ca3aac555426594ea03cc556877f15160b4c3bb849d0042005412985d714860994554860b0ce23daa132c0f3155a1ddc3bf849d15162acc00a86e31f4e30947fe8a5c81e7008400a825314ea125c13289690ffe1d840798aa30a7a2a846a48aab0c2619e433888bf14862aa41658cb914b903ce33780f315421a0c33b8a431556282c6238e370f7903ce33780f2892f1abc3c28545002a094c2b592b90ae22a9c290841511ee2a84282843108522aa424b86d109c62aac7ec8c1d1fd9138e5c68b2d0d1e138c0bc48f78d5e1e142a2856b257215c455385250d6e1e0c2908415002a094c65d88f71552183433e86d1169a1d8247bc525017a005453a8685188e23dc0bc85cf0a66429c906921714163dfc81e8a43019e02dc3418a5d06e60b2c1ba923291ef1a143de46b78fc22ec42e680f10c050996010801504a629d450889d9133234f43c7878b15521b3c36c86d704ca2acc3bd8a8b05a6433c6128a4311ee2a84341876112a623744718e630c361adc700855e91ef29d43bd8a8b05a600845f68fa7155625144a942658dae1b3c35787850a8a008400a8a75142226643d3878306aa23dc5508d130d362a8c31d84151f4e254c13288eb0b6a147409b8b2d1fe22aac16589449f4f1a6c8ed801504a61d846a4918919df2aac33c8a4291ef1e9c3c28021002a094c65d8685188e14fc55387bd0b6a173c13290a71c1e282c52147bd988e4b84297426592a22e7c4a988dd1f4d0086129826515161dd43c08aa50ef62acc3bf8aad15621ef45508cbb002a1d3c28085030042311c47b853119de1a0c5218a0b1c6f429c2e78b3699df094c00a874f04ca2a2c3bd8ab30efe2ab43ba8ab10f022a9428085030f7a2a8465d802111ee14c42da875314ea28444ec87611a66254437f87070e122e7c59c866507a6078c40a830f136720dc06e40219422276433786910d0a1d845218aa912a61b4448b8bc50f1618b45e9857d004123de129826515161dd43c08aa50ef62acc3bf8aad15621ef45508cbb002a29d450889d91332311c0bc852f11ee1a0c5218a0b209d23de06d87530ec225445cf8b3907a63a4418781e30cca1bfc8188d3301d6170481e881f032235ea3dec4fb154626cc3808fd91f9109963a9801504a629d41aa826515661de43b78777154a) (ReplayFast.packedGroup 6 0x284483401d803a048a00dc01b02450f6e95c8aa480b7038c074809907be0f741ed845b00fa016c62490211dc6083c86c89069dc7073c80b876f05ee03443c990971dc54bf60bf8600a5cf034c2d184350a452c960238b24a42b4854586515ba2b62962971c4fb15454aae0bf83fca53b034c07c528f839e06b2832d065159948a69728aee822f045c483450f885648a2076c74f0f16143c31540d981d20d244d380ed19860362944c0db1a4d47263098945239149464d38cfb99f630f2868c0d521a1491e0748c0099eb15c467a51098596182c19586751cfd28de33a81ed10c2224c4918975044a0f4c6698a37221139ce0f6832b0cea39ca919c87d1a7534061978d00910b182c0f6832f0f1e25a44b78919198a20145078ccf17f60fdc1fa84cb03062212900d289074d47ee9558f329e830cbc16591fa967f3d0417844778ab615640958401167d063e07483491646063c23b876a831f0c7c07f80fd2316034c0c751fb837624b2872c2cb037622f49004edf859606ec76f4d01871a0b2c68046938d26439267dc34f1ed24b742fe8cfa980f301c174492d84de0e34496503d88ba05e270dc56b1c512fd600f845d1c35125e34984591bf22fd433487c50dfe125a4b9c3491a6a2c8c8fd8973207947ee591845f1a6a05ec8554f57a41a3d5c909831b204140f681e852d1afd47b60bd920c9dd72b9c7758aeea17b364c85e8a12a2d70994333515b94ba0f045385143956629c44fb8b2e98c7039c63150e5a4662fd2848c45d0cc50bd60a5828505ea0ea226bc35109ad084e1588212a0ff0b2c7c7c3351f1d3fde1c68a609f97424422f8ca89d1316e46c94e7b8b6e15623f1c4891fed10f63f18e05087932fe5208a4314ae47b4525443d9cf632fc21e929d0d4a1a9c337928f0fc62b2c55a8a4714f22a8c3b78c3d15aa298497691d0997f10f494e868d1cf62b325e1c3cb1e5d1fc61da8f2e887b1dbc94e86a5087a1a3494786a71d121f8c3ba8c3d25c510f621e87e3187910f63f18e05251e4a7433786a70d1a1dcc87287f11d121e1465f89b114d22bc44f68a811556293c58091590596107c3ba81bb0b8610f4928912106ee22844438a0706ca2ce4307810b178532fe94e86a70cde4a3c3c28cbf155227645088a4314ea297420f81ed06563f2c95a8022997f4a3c94e866f0d4e1a343b990e50fe241fc5338a4d197e29fa83fd29d0d1a3a24353928f0f0a107c83f8a3f14b21dd400c843ca0ff182c94e8e890d4e479483f8a71147a0f040f68f2f228541fe94e86a723ca182c20f868d1d121a94337928f0f0a0b2c8ad89891402295c2e083c10eaa236444c88a30eea0c2c21e837702ba1dc483f84450916209a8adc2cb23ca07b49768d6b1eb2456a872cad9149229ec56d8ae3154a298c16581ed22d53a263b9929d0d4a1a34353866f251e1f8c3a98e890ede4a2c838910f248e4b9c8fd90e509f629ec0f68c3d154a4b848b5c32f25da3d62872d1fb253a1a343b98e8925ce1dbc353866f154629e4838928b0ea61d3c8728897124e45ac667473f8e7e2b1a973cadb09f62b32923cab709f62ad2887cad909f62b2a838ca4909f6291a744c7e31c0a39ee94e928f0fc630f43b487f10b6a14c429780f50a4a149c2d48ed49c3b41c456a4cd99a9a238a3f8d29d0d1a1a9c337928f0ede1fc45338a4d14fe2aa45788cbf95f2455474447f1a51e4a7433786a70d1a1a943b78e1d0ee61fc44d88a6913da2b6c5408aab149e2c040dd83c10eea2a5c890888d110e246c44e899f248e04240858b3917870f047fa8c870fea26ca3f8d29d0d4e1dbc73d92e70fe2290c53a81ed06564ad43ba8a8a8fe31dbc73d92e70c164a7433786a70d1a1a9470e8cd9221e28fc3ba8ceb14e62f0c1bb8cbf0fe229e2887d29d0d4e3364346876f221e1dd47b5510f85964a74353866f0782321c5a580db0eea29043b88a51213625dc662910f0a654b9e94e86a7147a296452e8d6b22871dd452d4e7b8c164a74346876f0d4e19bc44b89271cf629c48a187711f3539ee94e866f0d4e1a34352876f1c3a39ec7e5c897124e200444989170c16290c53a81ed1f9606ec19592e7044d39ee4498889253a19bc353868d0d4a1dbc70e8e7b147e252c3ba8a729cf733244bb876f253a1a9c33792ed14ae0f043da87011cf54bb644b89271002224c48b860b03da3f2c0dd906325cf119c70c4e1d94be29145508a77157a2b148aa8e1ca5c72aec52f8a8d148a2a8400c8abc978729d452c8a3f14fa2f0c54452e194c613ec5304df58ac637d296fc089010e1cb296dcaa507762a4205dc0bb120d3bce7798a66a5472a7c1668a70a5174a2c56a529995062ab4574896515b9426e1e5909aa4a333ac445925122414a3e3f18bd4a4870acc1528744a4671a4c22c8b2d09c205e246aca0d13aa01ea1eac4c5049e21c446a807b0b860f528edc69b23b5486e5e288dd0f1e156c1ba810306e5473652886d11499472e15490a6a15b1684856449b81a2126a6ddcdbb0ab5454600f9150a33336ec2ac518984fe0b228bcc2c90e8d45ae3b89198a0cf034483351298fca16948fc87a509ea003a833c34105f11bee37d928498df31bc8fc45d388e2419a2e8c5d10ba543965238a79175e4732867c7df0ec9413e94c82f6a0631b8c71645d38ba6429a80fc3511cc93ff61a282030d22)) (q (ReplayFast.packedGroup 6 0x146c8f98727200a27da393caa90f0a375c51289ad13d6259c810451b8f0a48bc5788a25135a27ac579851b11121c9c19383510692253c1a78aa9211e473462b91f3233a287c1759205128a06c405e89f70ef21f74960910f1af64a043b285270a4a049c25b8ed5261e16ba393c51b0f0a48bc5788af326721e8c88789450e4e4cec5dd919c8e4f4ce407491fd134e3b7467480fd028a4c8c7b6451b8f0a48bc28d897512461e149178af115e64ce43d1933f1d9a2ea43e287dd13ee1c9c6c9533f95e21e149178af318ae326499f451b9246224c5788d4d06a20d2462b851b21c6466c9a0c77b08ed4cee3c2922f26764cfe4fb933d8fba1da299dc785245e4814337876aa67339943c287690ed61f143ee87e70cde1a9c4fb818f21454cde00184768d2b0b5434a4cff8f0a4cdc67f922ea66f368c22c932908ba117c36785310a7a14fc9958ae50b9e09948539217058a032c3a293358be6149201fc45d08be00fa997d32f15c94cce9988af30dba4782998c6d90da245fa997c6d115d14cb636886dd145a21cc57d532b959e1b445655329957e1b4455d5327864e4c9c52a8ab106760cbc19a922f1bae4c945375327864e4734994932715514ca68e683270da22ab4993c33b065e0cd49178dd723e64c9661989a726454a3606a8e05251a1f9c7a25323987a1f9c66151f3a3e6299a990c5d10f854c7e63e92430b2905c698f817100354c7e05c817100394c7663e90f0a6370b1c7b3531988ba325e25b843a982f305c3858c96a62f296c23b8a9b14e633ac1968b56a62b0cb416583d2a6171c2c5cc52ed87822252961c5c3078a1ec2936c38d1eb544fe23b926d1535368e623817888ef368c23b8995141a2754346843d153a2a2c96192b114b6359c54f913f0f6e41fc52052c388ee4b0c9588a5aa58711dc346913f25da2a54545843d153a368c680901f148144fe23b897314e5113660381af08993bde3e28bbe9ccf1a1c6b34da388ee3c747338a73152610f454e857115221de454f8da3151e11dc9588a5b0ad6265450689d50a4a02f400b8a8a9ccf25cc23b41d9834e07626d1c5071b46178421e913e9b4711dc78e8a929aa711646d14c2b96961d44667447788ee354c34f8c2b0f462a44547843d26162a742bb8dbf200a2a7c9768a2b186d354e6a98ce108ed354e6158d5299c31a645bf4c2b88ee1a6430e84770d32359c6158a5b08ee02748fe8c2b24a2296a615c43d153a2a5c8fe8a4114e607b454f8a73132a28344ea8a8b093a408223bcc2b08ee1f745d44c2b9dee11dc7338a930fbe30ac54b8a95148219d43058b711c0a2a2c52d8ce114e64c546dc8d01140e3f3e2b589be9ccf30ac52084770ef22a4454a8a8b087a1f7454e85711c0a30f45398d0114b534b6600852698571f146158e0514e530ae18084770f8a3bdc3b4832714822a5454b843d200a2a749288a5b19d636e44a086d10eee2a6223bc43d152e30ac5488d2d08ee30363f38e0488ef11dc6058a4088ef2a745498a9f0b722a2c9618a950cea3ed46068217153a2a4c2b88a8b152a28344ea8a5b19c236e47338f99066a301c4b489630db61d4c16882cf1116324c45c847705e134b621e8a9f25862a5454b91fd148219d45398c2b15222a5c54f8a9503da34b42da85b90a5e14c4549844301b61f9c5fd876912520c9c44c849d062134b654b8a7303da2a7c54a8d2d01b614cc2218bfb124e25e44ef4d2d952e29cc0f68a9f151612744ef832f075930ae54a843d153a2a7c54b8c2b14e647f4520867503da34b41cc85b50b8e2a4c3e48d1f0efa2a62696c76b0eca0c9c3e2849d1a5a2fec221852f0a6616d406d83ad13bd34b64948927113225e41888df713bd30ae6058ef7152a10f454e8a97153e182c52086750efa2a648c686d11a5a148420a862b185624545cf84431b4614bc54985b50f92364a696c6d10c1615ac2c68a930f9231c467989690b6a34b277bc7a31dee2a7c5478a9109f62a5c54a860b15163f3c98b9319152616e46b98a5b145614e43528a8ca6332a2c54b860b132a28344ea843d0fce2a7461e911f14b54c5e53983491c0a30cc8fe87e701b13bde8028a8d151e2a5454b843d153a1f746b387690d4e0c9c1a783491482296c6dc8ceb1ded4c5621e8a9ca6271a8c70152ff836a4bfc77f53118d523562987c5cd0a5d4c362668295103526ae04c8d3503fe26aa985d30b17ce2a4a985c5b9200a2a7a984c5cf01ce370a45dcd971c62203c45d8f7d0f5d3fc609a8ff0a60f1c34982487396c233e4439530587861eba870c5b50a5a43843d65303868a316a980c2d1017e0bb297fc74f0ea61192976ca8b1f9e2a7c21e8a9d0fae433c5494fcfa58610f47e752d990b607d2965ceed0c5a18ac0da8418a07b034c4cd863b086e10bc81e80689dd33ba486f52b585a61fcc3f7881f078e4b2a912c4591839480672385a101a611b44cd8bb5207b49040654089811240f406f51f7822202ea86cc525212f11b40654477804e11da06cc97301b140861949200a02f0b2c9124ee38f4e47da762c68125d9376e1948ec4976f1d5c0244b5386024ad25a4c67916a52c4630992d8920f1f445db445b9bb62c42091c5a11691033e0678906822b045448341118222241a08cc119120d031e06389068197032c48340c98192241a08fc11f120d02de05b89068143) (ReplayFast.packedGroup 6 0x4b049978b4f0b8e34d404243b790964cbc1db846307921e14314922f24c6455c3ea900d1bae42fc3bd8953258a0b4c66c484b8f0a18a499e43ed8caa0a7c32843b9878a47fa1dbc78507da15ac1db83b913ee1de496084fb0ae24cac99786b78d6e14921dcd1570f0a18a491787d508c60f249318dd7217e2574402895116722e7c4ac892706621d4c45b8d4d1782259c9858c3107a63d7c5a08fab23c10ede1f68785076e4cac27d857f25823c4c99743b787da1e242b5875308c60f243c28629245e498c8ab87d51782215c3b0895312a2227c5dd92c51e6627dc3bc92c10afa151c2b8854d0a9e4cbc1b285cd0fc20ecc1db83b90a5e17fc65793330886139437f884a9e674b148ab87850c5248bc3ea84630792498c3b0895d100a46cc6a688b712b2249c3d58951173e254c5e28c4326163ffc8a483bb179a47fc9914bbb88c60f243c28629245e498c8ab87d510ae1d844a88b9f12b2249c1f688b71a9a1dec4fb930b2672455c3ea8bc10afa151c15087b1078a4cca1f6c46307921e14314922f24c6455c3ea83ed1bae2eec96084fb2656215c5e48375071a47cc76dc3411e65215e3c28629245e118c8ab83c9066e47cc69a885716352eee23183c90f0a18a4917926322ae1f545dd8bc9066e3b6a5ddd157071a3b6a1f6c75308c60f243c28629245e498c8ab87d5116e353462190bf0662254c4ac89511792249c5cf8b3907221eac1f692c10ef227dc6188c1707a64cb457943eda2ae1e14314922f0faa118c1e4926306622f243a984fb2656455c1c691f306ea1e14314922f0faa118c1e49263217e25644008331116e3ccc06a834b05fa47340d783ed0bad2dde7d0878e8c53118c31491f3177630f492887e725f518a645b83c90a3619cc3c290ab1bae455c6a69347082a107c314932b143e47f4293888d239a02f44008b7708ce39ca9a3d157071a22dc1e4851b0ce61e148558dd71a9a281c0dd9345a3fa473297dd32f0a724caa42bc857164542ae23191fd1a6a0d240748b23134e03fc26e816f215548163c084769db73b6c8f9510f859606ec8848a369ecf032c07e4e4188a210a47204de38db2364c4dd8ef5142536ce1e48d4d116e1eac6218bc126664cb482e8af299ff3f5c6284c3f89ee3d9a61dc57d1b6522de1e492048cd715ac5e446618cea0b2c0dd82e9111a221c4938b39199e1ea45a543c98f0a19ac9178c3b0fce4cbc45b89f70cc2455c6eb868d203e1dac8e6834f23e60f247c8847712ca4ce261dc7850cd62efc91748b78f0a19ac917868d0fba22dc997877b08ee443c61d91f2916f1e143358f1d245d19ae3c286611bae455c33589f70ef64b141da915725f61e1433589f70e361dec96286611bae0b4c3ea8331116e22d466487ff217e19bc61f48b7a2ae4cbc3bd92c50faa0cc445b866f0ec2254459c8f85193d22de3f086cf0e8a0adc6ec877b258904d61c887d516d22c844be8135116d19ae8ab866112ce1e146eb83310faa378c5a08cff265242fc33792fb265e1b3c3354de38cc24bec99791570faa1e146eb86cf1bc625dc3ff90bf0cde33fc994866b8cd6172c5964cffa2ae1f543c286611bae42fc33783310cfa383c8e68da3007e33fa99cc781258119ae27b8459165a173c132866b214d405e15f83fa9bc719844b38b690dfe455c3c28dd70faa30bc5ed92fb265e0cc45e093392666170c1cf81652582405c77791f3265214f46f1932aa67319848ab87851bae1f5461785b5051a4ce29a1cde325814ce697d932f267e48dc85352fb8a7e4ce499492fb04c94cfe2e78c6aa67314fc7779328a63b1e04962ca990da22a525e0c6db0dae2bca330c66126721e1498e8bc113ee32bc99792c5267b14fc91752c58fba02343e14bc1a67e03bc5e08b2308ba4c7499f80ef064a080c8e68d7f267a4ce44b980ef063e0c9c3d38785245e383c4a98bc501c647cc8ab838d00924b1408c80bb0f02032c9608f5b26554cfe98e933f16454cf698e8b23267a4cfe4b09082a67b03bc99e8bc18f922f04997533d92e64c7407783250406473418f832726721e149178e0f12a22e7c3d885b517e54c76591845f263a429c0bd8bf2a63b0ecc3308785051a082c1ee83d713ee19943c28691263a1a34917531d8f0a4c9c8e691570f96198499c8e0f12a625444ae8b41178a2e7c402931d17b61e2425391ff26654cee18d866c938f172c2e790a68cc31984132933b265e173c07785348cc31e1438d89f7138e48bc3e3826501de1bfc99c865b0cc20c84192832707662da44bb87ff0ec2383c33e8cff14994cee3c289c7245e14fc99c49c784ca03bc4e391f317824cbc887847707b20c943308532a67339f4994532598c217fa991c7c7264a1b444f88a2d15f64c8c54c532593d628945788a95264738e45a75263a47e498a26ac74509aa1cb2887d1572646359c8875323a3fa473416683830f0a4c9c3eb9323258215c460381bb0d1a146a991d1fd05be17843c287790791481657886d115f5443e3c291fd05be17841e4494f8fba000a1e4d32f079227da28dc757144a26b44f587851a9a253c6eb851b0d4e0d445d48aa926721f743d1910f13ee447c51591f2929f1e141a4933926561e8c96085771dba2aa44a7908f17764c9276ec3492679253e3c289f723361f2c2428cf08a3747343c2922f15e2375c99d81ed069e))) (q (q (ReplayFast.packedGroup 6 0x18c467182f0876f063c53f8a830c1a077c53b83b706a20d3c53a8a3f12be1a046398f9908ee1f143e58bbf0ef60faa1dbc18f14ee29fc0ef8e65150219cc53a87690f8a47f49288a3f1f3229620c7c3491c0a1dac3f386a7031d077e3c283b72652077c91786290f0a077c917847f13ee0f2428d86d1145a27c48ab8c43078226048f98f41268926063c281df245e0edc99489678d4a28aa314c6a50c3a375a23fc78503be48bc1db90052651077e3c283c922ae1f5423f81df12a62f1403289f70ef24b044b3932b0aee18a24b3c7850792455c3ea847f03be25744028953178a4c9c03289f7076e4ca43678967265e13dc3f08bbb23e60e3468d856b0bfe18242e8817f0e4626041fe4bbb97762f062b58f68977703543c2806513ee259c99787e1076e4ca427b83c922ae1f5423f81df12b2249c4008ff3264e473445b8d4d0d9e2f241ba82fd1db606bc6eb8ccf03da1bfc1128981856e1d224b3c7850792455c3ea847f03be254c5e2806513ee1de496085710c531dec878447f88fe1e1403289f70ef24b041db932922ae22dc1e48d4d18862f043548629265e15c429d932b1c82215c4b3834b23e626041218dd693031f5468d8969071a0cc41658de7179222fc60380a90ce209cc0628a251bfd259e1628087008e31540fc90c71f2d215e97b8f9d218118a61db93290d521e1403289f70d9e13dc3f08d590e86174439090a70f0a01944fb87e1076e4ca427b818b0c0d11fe3c2806513ee1de496091570faa0edc99483c90d9e0e442be878f12d225bc3ff880503be1aa4314847f09ee1f846ac8c3f0ba20adc955860688ff455c3ea878500ca27dc3bc8391258215f43c789690ffe18a445b847f0ce20edc99483c903be1aa410b896f100a222c0938051265e14ec0c18047265634ec720887b109e1d7c8f98857068a375c50f8de7038202f40c890c71a7d215e0238f4518b602f4929475f86963d3a314c75f08ff0edc99487850792455c3ea806513ee1de41c892c10afa1e3c4b487ff03be1aa40938761064e0cdc8f9804710ae3d1499780d50a764caa032d1570faa1d5c1db9329116e0f246a6878500ca254c4ac8951178a249c5cf847f0cde00243548c172582473496189811b6511fe1db93290c524cbc27b806512ba20144a88b9f12b2249c4a991570faa22dc1e48d4d0d9e1e1423f91cd264e3fcc4b38c171b660f141cf8b6907f61bfc4d149678f0a01944a98bc522ae1f541c8878f0afa4b044b383bb263911fe314932f10ae11fa4b3c629265e01948ab87d50f0a2d0442b93268c5322dc8ab87d500ca25445cf930712a62f145e0844f0902342c9994481878a36aa23fc8b722ae1f540328951173e4c1c4ac892712a620741e48d4d18862f0423f867115e6289483b86d91376364c68483c50902203c9998ef510d2131483e8be48903455c45b847f0ce22bcc3ea806512a22e7c4a98bc51376441c3c283910f1e15f499c447f842e22dc8ab87d500ca25445cf8959124e0f246a68c1708fe22dc8ab87d500ca25445cf930712ba20146218bc11d622d047d58b43266621ec1cf901688ff11fc10b848123e601944a88b9f22ae1f544ac89270792353445b8c17260e0edc9948bc112ce0f143939333265e17ee1c88583179112060328951173e455c3ea8959124e0f246a688b7182e1eac983895d100a254c5e287ff18862f041c68d1b236622541e29333103601447f8447f80ca25445cf87ff22ae22dc3c283450696375c4b391f31862427a032d1570faa0edc99483c90f0a077c354806483bf4c9c92d40658c524cac29d932f22ae1f5445b83c91a9a310c3c288570ec219c44f58a2500ca0d141a58dd723e6447c286801680cb18a41db9329265614ec99784f7008e120c6e38451087e019c03286cf07921e9c24081c723e611fc07e80ff1eda17ec69a81de88ff18a499591570faa0f246a6878501d2468c6eb41c788a21154023847f01fa03fc064818b038e313c8534857876e4ca48ab8785064e0cc419b8dd723e61c9e023929709ee371c241840d0192038407e46298c521d7c1e488b70ce241dc5128af30cf23fcc33787a70eae0edc99487850e4e1fa498186d90f4e455c3ea83b7265222dc1e48c4317821b3c3c28dd712ce30c409a897d1686201443d885709aa0adc7c683fb1ff247ca42bc3b72652455c367828d058a490c15f8c551f1a0d2c8f944818e861d3424092df09be472a393c75f116e19c41e48ff30cde1c9a425c5cf17e51c9e1db932909ee1784579850722ae1f540238483085210c4425908f0e4e0d1442b80d3019601a40fd82c718a91c9e84791f315e61b641e49077144a27ac8ab87d5116e35346218bc10f0a375c4b38727223e2c8409a81ef2525215e1db93291b8e011c27b87a722ae22dc1e48dc102fe0634651806912ce48f412184df0e59212e06a834b048a4062314d157076e4ca43c28b79064e4c9c19b86a923e63d3402380d51fd609147a28fd71ed10ede8ab83c90f0a118c314922f0faa498c1db89f70a7a4cac4258b79217e215c6eb484b8f0a18a4917853d265614fc99783b713ee455c3ea8c4312a21ffc4258b9f00d601c41e288950f6247cc2e19342909722dc8ab87850c5248bc3ea83b713ee25445cf930708c60f249318d4d12b2249c98587ab12a62f145e0933300960e443c7857d0b06) (ReplayFast.packedGroup 6 0xc5c7158a208ebb28443ae8a1910de28c40498889178a1f2c5ae89130d9e15ac7a28a010a4a02f46ed8c0b14113d161dd87cb00de01b4035804f0126012c026838312960cd45128b7b035e40c475a91e11946288a79cca39062e2882799c60b1e1b153c4714e1b8fa62e6a437c75d143222245e28383059a284419b8c791c360baa3aecbc507060b34437879119be3c3451887c725ae13ec471875d144a3ccc512869b0a7a28523aec8890eba26ba799cf0d14622f144378cdf07061e4436788890c7a06bc3ae8d449e1b2f144378cdf1e1a28843eb8a109e1b2f1443783171472244c508486f8afe28844378a311e1a33845124f0d91123b34500894b142121be2bb8a1d0afe28844448383059a21bc2888f3290df21bc16683830aee28742bf8a2111123c3405f8f3385d60cb47898a089e1b0b344718bc525ae1f1c6e8806d00d6012c44f8f0d107a21b4087804521f93c3616688e3009a22244288ef518fe284277ac6251e1921be5e2857725ae1f1c6e8875700da01ac025889f11120e0c166833900920bac86f8c1b017e144408788e3107e21bc0224819849a2062774c57d1791264e04c89931c8539ce5a2878a9ccb1de422683510ef230242264c1f86fa2f22264c44d14ae0ce458540098d120022261c99b183d112e22584c309921562720c6111bff0b6445e4de3a58e1e3c586495f81d20c94105895e9b67032c2934d3f8dae378a669c285029601a24b3ccd30e1a0f0c7cf44f189e210cc24147fb8c6a000a233c0df23ed11364b3844d14e20274233444d956610f4586896708ce118c3fd844d23aa0b2c6d9928b13fe1e8a226c43d161a2bbc3eb8dbf15120b2c22649678ff6295c57c896714e237fc5808675156618d421e8d3f161a2be44fb8f989c5f03342924b3f83760cd41c68d1b1f32301c4b486dd05a20b3c4458b3f192537fe52b8af912ce29c43fd8ab3087a2c3423c8dff245234044b98a889bff259c5388ab3087a2c341c687fb08f2295c19a8af9037637fc58389f7228618341e44dff8ff610f423c89671a7f1dfc13d496792ce119a691c2c900ce38da67dc0d5131d119e4d387fb1bfe2b5431a846712e6491c6748d35130e3ce231ac43d08f1119e6918ab3134e37fc56a8cfb0ff609ec23387851512269c6ff8ad519f629c456287fb0c6a1a1c623878102f24b1c3de803f1bce177c4f1c0bd02de03e231ac38d0f0a2a2457c89e312d2322c94f4467934e37fc56a8cfb14e2295c5448ac5160219ec31a8af90376182c884886112462acc73989cd071a119c50346358ff6269c6ff8ad519f6295c58081ed14e20cac5598d3f0ad618d407ac5210a4a03d46004d3f8596379c68d80bd12d2149c6648d3e9bff2b143fd90789b4b442449147fb97ce1fec9288a710ff63c745808b7f0d322be43058a5703762f9c562867b087a2c343f38e0515662a241c69109140e21844918e7308ce27323fdc7e7177e370453887a325162c043f38be714ae338457c87fb0376182c70c89151c0a36945444dc18fce30f2422c845030d12ee03384bb23f136ce670869f1ace2acc21e84791b6628ac5384db38d3e359c577843d0eca0ca41c68db323a640c421a81af25ca301a6d9c38d06522bbc21e869f160e1134972878f180e25a40d788bf0c2618f4580872f1e291136226856b0a0911361c68329089936ae1658e209b4b0b2c45e4d3f9b4a3002691c43d161903ae0758b2c9a1713ec4a24ce39d42032c07c4cd9954a15c45584357868619d41ab4c4f955627b451489b1150245647a04bf58d0e2fd2626c6870c75310e44f8bc50faa0df4432854f06d12cce20d862e85770e4c5998f20807b0cd415d83c30e1200f25f9d2c310363df41ad498f85f6075c4c782f89777031400391b097273dfc71787469337169c1d285a703ae266c17e4b71885e19024cdc5a703ae16ac4cd851f0c8127fe22c8b8d01ce27fc29742418dfe0902589ce4514c926ae3b78a6e875b0eb44b24981989a26aa43bc2cb07822e4c59747df8afa204a18bcce1062d12c60348fd70bfe12c429047358e4617421f9c2b520e50c5e3ef8317219e173439187210e6a2c4a18bcb711e3a1dec23b83f3219e2eec18b8a69157a2aac3b78aff0eee22dc6a686a718e6293a18bc3f30c162eec86783170ef611dc43b8a5914be29743538a3d230e110c9874877a19e1a9c1f98bbb0fbe1da4193831713023c743bd8477087a2fcc2e68caf176214bc3bb83b301b6110c43b8a4315422ab48e48a7490ef336444991ab03be286c43b4bf38ef21f7c3bd847717e61da419384fb0b9a32bc5d8852f21ce0ecc07a8c190a4e453c8388a7915463b1455a4bf3956e29ec5248aa51d8a35aa5ddc6a5219d26063bd8ceb062f1f7c3b4831707ba32ba18bc5d126420c5c29843f38fbe38141f9495f9096429a1f9c77b21e611dc5b8843d15ee423c5338aa914fe0ca48ce877915b226b44f58a250bc2433c78e86a715e22934871889319922f14444889f1bd622d450f8a1721be42dc0ca8e01020e0424085857b0fde1fcc3c8884310da1b5c0c3825105760fca314cdc52641146e0f687f088ff3ba466f435786ae248c4ba8c99238e26ea1f5cd23076f245c5e2862b1f9e1e2a0c7c1df031e29fc541860d076e40145448a7518660c9c1a8834f147e257c1c68b5d03760f264b489191116)) (q (ReplayFast.packedGroup 6 0x35140b4886f16160f2c1dd80c51056226c024833c89572224166838305de2f143c781391ba21d7444f8511015212ac1348ebf06d2057c2a78e26895702a42888139094e009c441404591120b341c182ef178a1e3c09c8027008a144405480c5178a0e0c3c78dd1094e05a43ae889f059a20a441788390ff23c2c1348ebf15f20da41e7854f021d011616688e3178a37440ef86af11120e0c177878f0272129c0138d4502d221bc3ae889f05be12ac57a89eb15f224e487682691d7e3794387836915e2029430b86150fea1fdc41f882f10e2011435bcf5b018912ae5e283830f1e04e46e884a7004e1d7444f82cd1e163bfc3fc8817107e20bc4388bbb225a15dc25546298bc22402255cbc5115a0e0c3c78dd1113e0b3428880bf11c6043c0af84aa808b0f341e7804524e912ae86f8c1b0956011215dcbc507061e3c2be8dd1094e1d7444f82cd17360aea1edcf1b21bd0aee6f188e283331d745e283831ba21e3c2be9281094e1d7444f8383059a1adc5cd88e282d32f140b48dd10d9e1d6c3bc886f0e7a06643bb81df16061b64806886f0eba227c4448383059a2a1404f83b5035e437c60d8eb5049a38aa0ccc73d07b62f141c181690f1e3744253875b0fc21d7444f8889059a0cdc63f88e3171e0bac6d482bb135e066440989390d5e251430c86b903be0d8c1b483b3076a02943f989ed13a61c6c34286288e7b0f6c5e2838302d21e3c6e884a70ef21d74166899913b22a9447186b70eee2ab235bc61b0db2310a1edcbc5070605a43c7856b0eb61f843bc889f059a0f6c552854f06ca17345d883b3255a180c65784ef02d644321edcbc5070605a43c78dd1094e1d6c2f0877910de1d7444f8889059a0f6c2ee833718fe2e3c1758da904e61444480881313c22e6a1edcbc5070605a43c7856b0d6e1d6a0b4c75b178a0e0c0b486cf0f2215ac1ed87e10e7a1cc495643df87be27d21edcbc5070605a436787910ef221bc3c285dd0faa0f6a673cacb0aee2b6239ec7e10b9a32bc5d88c51255a14bc290817709de1cf49068c1882d305a43ad87230ba21c84860416982d240343ad4b2b93ea26e45954b7b95be1f5455243df8faa276218dc5cd195e0f741ef8fcb204a0c6c3df416999ce1abc3ad87e10ef22f141c18355195e3b246ae86850d22077c6ed87910ad615dc784816920660f820b4c75b195e3c24437888907060b3416f84ef09ea3f8c2b38b7b05d602f429481689e131d6c77ac177176135763ad85cd195e1f843a28c47242235748534ec999ce227c3ad8caf0766437c124824d18361de4437875d07060b346ee8e2b903a227c4fa89b915be2a1457e8e630212042c70092b50dae2c426eec7d50029376e437888915be292487a8ad899cf21bc3bb8b030faa2ab2644c7210bb61f0a3adc86f214a1d6a621c89f1cc61ae477a4b9b8a9e35ec0ca90fc8eb71de44378bc507061e3c6ee875b1316374425386cf0eba22241668c89173615f44f489a919ce2dec0d78273102624e475a8ae7154e2514621824d1af5339e1c18bc519122e6c3c7877910de377419b8aa699131e143bc8bc507061e3c4378ddd15ae322419b8cd899131de45e283830f1e222416682eb017a1e1478487668eb71de430f8bc510de1d6c56f8ad70fa63b223adc61f178a0e0c3ad85711c551d6e4378ce70ef222245e2891707062bac6ed87911e1a06f46a2875b174a1ddc6444f0d978a0e0c6ed87910af615f44d489e90ef21d7440e82cd10261ddc644860d11c615346bd824d0d91376e30f8dda9deb38041b44ce78c3e3bd2482c3831c5521be673886f178a0e0c71582cd070622247328f0d0f8a15ac29289050ed13c36673886f1deb2f14764cddb1ba1378e139902b1de9339e6738057178a0e0c3c2844d1d923b346f14ec99d921132732cce700ae2f141c18e65089a2b8c56a8f5b1d931f145d44e6599ce21bc5e283830f0a0c5c3b38e2b8f22376e3bb81de99cf015c7324cbfa42647b2437c889178a1a643b2876b0f8a0c9c6738dd080af21bc02b8cbf19c22aa265fc86f00ae1f9c4448ecd1486255c1958ec890df015c5538bc50f923744367886f0d32395c4378699070622247a38d4490df2f143e483831736015c5528bc50f923744295c77d03bd12ae03b810e80af227c5e282cd0f962d741dd89130d9e437c60d824700ae187c0ef852b095621bc56687a30c163c34563486f859a2f144898b5d113e0eec02b861f03be1f2c29588891296306c09784a71d7e1e9c3ae82df06aa21bc2a28ddb131224042f08cbe9bb72f1416689130ad622241c186a71b3b1dac2928905864e3672437cbc512262d74367889f0776437c12380570c3e077c2558c1b23fa187c44482cd05be0d549788f33224112ae34687130f36317471b806709560a948fe82c88a572f141c1852b1eb61df444492f11d9a2b5a02bcbc51226227c1dd8c1b025e2d7425386cf059a1f2c75f875d11120e0c3c2886f171e2dec1758817035e24dc36f86af03be3ad402b85070a221e8c8d2906480af2f145ae82cd113e0eec3e58ebf1226129c3ae8c1b025e22244378b8f102e24dc36f8b7b21be1ae442981950382085c02b8905196f2f14489889f0776306c0978b5d094e1f2c166807911c617842a7858890df0c9c19a886f196e2932437c32718111d765e2886f146228443ae8a3925ae) (ReplayFast.packedGroup 6 0x36c44894057944228e421e8a3510c22f1402b8a0d0f022874508857112250f6e2f383db142a1d743348a388ebb1f3c50846698d0a14fc51086658b9a1ef22f3c3db142a1a0c18281af08cb13242f343db842e0c1422c86891a9619a4132871f0b2a03bc2994305809a01bc027806d009601ac0ee91e1060a28141ed8a3108ca28d43ae866514491d7619c81bb0cfe3e945fb822a8ccb0f6c51886851d6a18fc3328683142a10d450c853b14421bce98486f28ccb0f6c5188305140a0ce42328a350d0a0254048875d12b22de451c871b0ef6199450681e3008a2184114475d8d9e0f6c5188305140a0ce42328a35012a0244400822903c6220c50a84351432346451c87c716f2254c3ae8a0d1ce615dc3c08a1c910714f429f8a1900922882232c305140a0f6c5188339009a01bc027806d009601ac0ee8cb522fe06ec33f822b10c21dd4026806f009e01b4025806b23c2183448b862f082a222450682cd08ca0bb467b8a1887b70f6c3efc43d14690f6e0ee8305140a0134037804f00da012c03591e107b6284439ec38d066a1134255c7d70f963ce2226c90d23650f6e037806d00d6013c02586cf26621a1c31e4305860a4ac4518430589920134037804f00da012c03581dd23c2025404884ab0dce0f6c50a844d146a1cf48bf867f0c1a37f44a9895912ba2004402822903c60f6c50a80950126035404c8a19141214ec5108d53143a13ec471830507f6284239ec68901a21bec6c5444d89560f6c50a86e703ba035450c853b1442354c9848a1d0aee1134379c2651e291136026806f009e01b4025806b089a45fa1edc53d07b512ae25586e78c5228d436fca110f9e1ade3b78a388c531f5450844ab812a12ac337867f0d06289450a8e870c7a476c1a086cf0dde430c5088a09146a23ec50644ab85fa0dd45088be9236511360ef867f1ce50786218852283bb1dc40f08a1103ba28c419d84ab144a1b8c75a81af0bce1a0c22645e78c521d82255c09514220774518833b012219fc255877103c2179c23e41dda56207720f0ca3514221f543eb8a311e3a28820eec1dd03c23ae4512466d8ef628e2333c3390f8e37f20f0ca050ee228d40f081e30cce21843ae877f1419199e0dd80950122088c256c33514210786255879a83bb12ac10b8947095a07740f081a700ce0a1c3898e370ccd10463718411043912b610b894709560874255863908231c4c3be86cd095a104462e4629972a08aa2f3c959100208a42c4c1e30f3512ae255868d1462132619d8a10895712ac3468a3089571a143378217012a024426489591002344411484ab03c6144604c8a0889930134027806b00da01bc025868522fe37f43bb877114721f1c51a44ab8d0a19bc10b8d11045606bc255866f05fa0dd43bf8777141a1df43b88a3905a6287451a83cb0f8e2de45a38bc8895719bc04a80910452078c34282171a222e1406a8a190a7a14ec50a8a2108b24c24373866c889b3aac50a43db81aa286219ecb0d20f6493a134c045067206120ccc0cf0a4900263718009180505a60b4857d0af6205a0b4c78f0f160e4436d881682bf01a47eb8be2825f47f422640498f261bcc89b404590de0b7c3c2816900922c2c09791010bc222241c182cd09920bac0228a5703623a8c87a89fd00521d745e2905b156637443c784a702721fe449c890303320f6c2c48619237904be0b4886f00922c2c16f8217025e057c82d913304d1057e097821702d221bc0248b0b008a00a43ae889f178a0e0c3c282cd15de41d470d8dd10f1e09cc25387f91bc620fc471851102be001c0ca912e8577168c12c412f82d221bc82d8169009221bc5858889178a0e0c16f878f226636a2024c12f09562f141c1886f02d2416c3c7888905be404c6f2807900920cf2097cbc5070621bc0b4905b0f1e227c44482cd042e0aec0978da906ca0c9c2f3856685772f14437816920b637441c1878f094e011413980290eba227c16687f91bc620fc4718511079e0eec4ec82bb02be001c93b4511978a0e0c3c78045113e437c60d81950a9e057a255cbc510de05a482d8dd107061e3c253804504e600a43ae889f059a27d455783bb21be306c0ca812f102e1fe44078937120612ac471854f1d36057c10b8cb6895709cc31286b90dbd0f6e0228029178a37441c1878f094e09cc3ae880f02d221bc3c282cd05be066447191011d3618a20afc045178a374413983830f1e129c3ae8029102e21c440988510ff220fc44f82cd0382322c89680b1021e01dc0af83da867b36a4134c2cd0eba01140148bc507061e3c6e884a71bc6238c13985e111120bac2888901057639644f04049808a2f143e38dd104e60e0c3c784a700521d7444f8889059a43d45db833918360bac6d489390092144413442bb808a2f146e8827307061e3c25380290eba0aec3ef404582d221bc82d804484d3153c480404591120b341c182ef004e1d7444f8bc51ba21e3c2538139008a187c25582690ff224e441f882f11c61ae41b1836902be029435b810e80932f146e8886f113e0b3447180490d72437a134c889059a0e0c1778bc50f1e145c44482cd07060bbc44f8bc51ba209a41b48103008a1b3c05e8d4505be0cf463f832d1bca29d4551869d0c7a18ec0e4842f0c2b038405d433d91120b341c182ef113e2f146e8826906d2029475f878f0272)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ac3e280390076273c3f389d913d2025438089f1042a2fec339867513ba2f744e54215887a27f43228039006e24a4493889912f21dfc4ea8821120e0c4c2da89e513a60e6460940958c1600e401d8659124e25e468487ad08ee16e41d64033842a00cc04a87c5087a1e9c01c803b0d322dfc001847707b62f94203c77f13e10f6e34c8b7f13d2273c4ec89f912462f146b68571075b1e044f24033806608563ee89fc806700cc3f389e88067191410a89e500661e8a182c77f08ed085601c80370d321dac609832713a627641e083ac812b02541a689ce812b10f44fc87dd13fa191404a89e10f4627942bb89d9087a27e401b8d411b92274a04ac43d13f21a8401b876b1b920c9c4e992f513b20b2c6a08893071a15ac4448d9c812700243e485711b321e3c2ac855b04ea1284096893880df0cdc4e7406d9396418c4ec406b85aa477202bc4011186234c21286d1091d013e3478c5e809b10f456f404b8c7e10345b5401da5ee4142004c01d140200245188351001228c400e8c0914010026026804f00d601b4037804b001245fc02b867d142a19c451484590cde368a02bc6e7099100261ed8a0900ae0074500809508ca286450886e700121b3c37786f10f2628d422688fb071a283450281d501ae430a004c6e7142218a400e8a010d3a00240f183db1412015c04a8093080e28e410a83b307f622d46648d690609101e3738a11003a280434e86691e4d08563f0924326421c6c20382148cdb1cc430444658dce18a400e8a010d3a01bc036806b009e012c026853d142a371c22c8465144519a600481e307b628243ae83c122ce22d2314ca21003a280434e853b143214fc7e68a14880f069c31e4009880e28d43148008880f1b7c004ca110cda28840048a15080e0f6c504866907b6282402b801d1402025404983fb116a22c46648b9f10c2036c6db8091140921865d885310fbe28e2264c4c907b62824508866987820ed433447df8b6a1ec23aec3db1412015c04a809307820fea35bc99b0a5210dc00782fc8cdb002429f8a14801300745008009170e28a22f3c0db1b850026373801d14021aa42328a210bce28442328a21001228e41ed8a0900ae0254049895d100a0fec1da83048bcf015c29d8761143219c47e68a2480130f6c50480570eae01bc036806b009e012c02683c11d6222c45cf853b12ca30c450c8a1d145a00242f34465803a28043548a1107b6282402b84f70cda28d42328a3907823ac44588b9f18621dc451644659422007450086a909ee1194336c057003a280433688b5116622c466487ff178a2e7c3b086b714721f846ac877b0ba228342ff873d8ad6219235bc671144a0f6c504801d14020f046188b69145a192c37183a71e4d19b61ed8a0900ae025404983fb1bb20f04334c66d141913262648a108bcf1324338917e89930f6c50480570991144606d8db6899342fc5ef8eb0895b40640698bb487b70f6c5088057003a2804074884b1a6a16d42e685cb1472429c3e79041076623fc75843db803a2804510853f260628520eec33f2625015e00e8a01064e015c5108a110662282429f8c5b1429024606a8cad03a2406202bc327003a28045088331066e28244c08a04803b007451884c900d601b4026806f0096013c02b8a23012a024400e8a310cf20f6c2568a3516f22564400822903da28240f1895d100a1f1c04c81dd140912b61ed801d146201ac036804d00de012c027805714461dd43b88a0d23c21c0450887cf1a122e84035806d009a01bc025804f00ae288c00e8a31095719e43b044658ede28d21edc3db0d6e28d21edc01d146218a400e8a3100d601b4026806f0096013c02b8a230cf20f6c264876087b7007451884c912ba201451c8a1123660df4182c77b1419007600e87de845734d4674816f1d410776508838d236500765088057042e025404984ab03ba281400e8327065e282461989a7251a28643d18a1d04563d6c4b7880507f20ecc071422b865e28241938057042e0dd464e89930447069c04c401d83ba28142558057042e088c8d98eb106ea0df41d98a0d003a28241e0866c803b32749778ef917a2069c1078e6b016a0aac1b98781027e0072111c1dd140a12ac035806d009a01bc025804f00ae288c04a8091116a22c44318b9f045619bc33a8a251ace28e41828c13035e28240f68222860b01ac036804d00de012c0278057144640c48f08c1318822822115c863140a01ac036804d00de012c027805714460254048822903c607b428841dd895601ac036804d00de012c02780571446085c16f8335071a46cc45a886303ba45fc33a8d1083bb0c14516838d066a12ac8d988b3178a22d4431878500d601b4026806f0096013c02b8a23206206bc115867b142a077468d4305871a0cd425591b311662f1445a88630f0a01ac036804d00de012c027805714461cf436793310d32346c0ee8a150cf6395c11541dd8ad62f9c28287a30ecd015e02b81dd14620c140d786e7009a013c035806d00de012c8bf867f08c907760ee804d009e01ac036806f0096015c8f0843d146a4cc421e8a352562284439e8a0480af0f6c518868716fe0f6c51884ad060a06bc73392b1140a015c2f344ada56212b450245e79442399c51c8ef7012a024411181e31a421bfc9588a05087a28d4508838d236622cc4588bc5173e) (q (ReplayFast.packedGroup 6 0x144f68bbf087a27e400289ed0066407c4e54033806627ac00289ed00761a0434989dc80771f744fe89d90f8a00cc4f5800513da4ac44e7803b13ca3e643be88b680771f9c4f487c5000a27b401b85b9243225cc4e94033806600144b989ec806701b44f289d300760c9c00289ed0d0e00cc4e7806f13fa4bd466489770eca1f9c4ec896513d101be0028e6713d901b600289ed256210f44fc803b064e273c97a889310de481201dc0050e6627b2019c005256227b2002c033000a3a5c01980050076182c5ea89ea807700e401a87ab1252219c01d89eb00de01b403787ab12522264019800517d60c9c1a392f480df273c0028c3d006500ee019800517a900ce4fa806f13fa276401d83310676274c4e5900d006500ee4ec89f500de27f401c803b038627a43ec8cb313d608544ac892700ea274c01989cb0cf21eac309877713e100ce4f49303006501d64a88b39007200dc03a866f0cf2349c4e5923b139d085601d80390fb20eb20e1c9d913ea01bc4fe80050b9a40343bd89d313aa0ed40e1876f13f1070e01b80390622332445a8893178a27641ef886506fa15ac7c183f680eb00e401b807480df01bc4e981c313d20c4c3e68039007632cc4f5853b0a7e278469489dc838701bc4e98005007200dc01d81c3042a19bc33b86790ce227744e589eb04520ccc18888971992249c4bb8be513e21b8c3b88743198e27e2199c3c113b108a64e98327065a4c4c4e7421584520852189c33113b108a60028039006a00ec400892717ca2fec32b89f113d61bfc37187490e860adc34e89cb066608a20e1c06f13a600e401a803b09ca13dc4ee8677062620044678927038611bc5f28bfb0a7a10544f889eb13c21b8c58d8fd70c82273c8c881af065a089c4e5431393a6085601c8037112e256418989d5042a1f1c3ba89f8842b42fc4ec41c38cee00d401d88cf08de14f420a852113c101ce2e58d3480df00e40378073038627a43e6853b13c234d459184350b6a114458d8db3139e3dc403c8fcd13aa19bc3bf8d1f13e1070e03980e9000a312c0e190a70316173c5d941c380de01cc2038215012a12140e142158cde19e412189ca8387001401c8d1f1a6627c437f84f70d363cb2039c6450072277433b853f0a7a27a44f08d351646212c2da85cb18320e6458d8521139e15ac2d089f90f8e2f2468f838300e501be01c803b13d601bc4ee853f13d234d442585cb0732070a037c215064e34d459184551c8605ec0374407864e03a40028c4b0732062c2e780ff0c0e11d429a439981d2429c03780e308b501be03e89d9013201ba10ac03b0072070e65980958f9e2762039c40713a900ce29f89dc800b08544e7803313ea1f1401c803b13b200144fc809513a60cc465989eb038619bc33b867913ba272c37787e503aa17ac03941c393b200cc4fa809513a60cc40e14095800a27e43ed800513f2025401989fd13ea0e644e58679000a27e44ec87c500760eec74e8e98873308544e7839913d600144fc81d50f3244c21ccc00513f2276410a89cf006627d43e28039007632cc193833b13962604829807393d214ec4f0400593b208544e7803313ea1f1401c803b000a27840398cb3064e0cec19889cb13a626042124073800a1e144ec8215139e00cc4fa89eb00e60c9c19d83311396274c02d89810fd101ce00289e100e6002410a89cf13d60e644e9800513c200cc4fa878513b21f1401c803512fe00ec4fe87e9089a1d844a9895911d62f1440089271b2e1eac5f2874f13e21b8c3be8c2513ca272c2bb8f5b1f8a089c3fe8375127206bc17e84a51979113610a89cf006627d433c89cb07b70cfc4c04399806627d410a89cf038619bc33c923b1395070e01989f50f8a00e401b876100eb25644a8892716723f843d54073806627d43f08424800b00cc3c289d9042a273c226800480e33f0464f83c113aa1dec4fe4005806627d401d80390f8a32cc4f5839912b2249c40083db114208544e7807500e600d4002807119da272c33c8229044e1eac15e87510c26070c4f8884d10a61ddc3bf886911aa27f478d83bb06fa0d8a226c9d913ea0c9c19d83311396274c4c080e31a6a1eec3f443db806627d401c803b198a1ffc1ed89eb0ce22fea1edc215139e00cc4fa839906760cc44e589d303aa43421ccc03313ea1f143b0866f0cee0e6210ac03313ea08544fe877913ca1f843ed89e913b227e42b8833718f225a43ff83da884b14ec4f44215842a27621edc03b007200cc4fa87c5075b32cc4f587610a7614fc33789e107333f344ee4215806627d43e2803900760cdc10a89e907321f941d689f117ca1c04493895912f21d843d7867907663f944e543ad806627d419b89f9075a254c022877f13a90eb601d8039006627d43e28cb313d61b8c3b0866f0cee19e410e863d13ba272c0e484f708562154070884b1896429a1ccc21513d200ec01c803313ea1f1419b8cb313d6274c97a8893112e2264444892712ba2f9485f89f10cde1b8c3f2863d13f206bc50f4215807600e401989f5066e1e9c2f087e9042a4bd444b892717ca3a6210ac7a7006617843f48e990f8a00e401d8be5124e25e42428d92812b1dd44ea4033812a1f7401989eb13b227f401c8035007608545fd892910ce226483189831396302c4e942158ce619d44ee86ab139502563ee89fd0066) (ReplayFast.packedGroup 6 0x9da17fc34b05fd288e22f916a9443117470b4a1da3f246b495984f88c8710dc3214a1992ca332c7ac4319863202ea50ac06324f609fc12c4a11a18e03e24c7c0d50682263a1eec3dd25e5283619f9058941304a41fb4a058a66280606d8e2293fb306431d49f98cf229124facc4704ca371485349f18d3617aa006c00d14e10546069815083b7007c0ed46438de2190a4f6c32d05961c2c386896912c633243ff8b9f0ec24c5432586470cd2349c45f8835015a03724f5c9c113621c044da44a389461f024f4c2710f8304ec3ed46b79fe639ca32fc1df0f15196e5858af920c22c022b2cb0919162bd21b8c0ab11790ab636c86d708e9050661a87e2824b15842ae87f90ae61322088c45f08ba196c22e82ad218e1174156817301760dc40888529028615940924111855a117c22e843702220502156c45f0559196e06782ad87ca429c03e82ad251d050603481d708ba0bf486186b704fa0a245af91d70cbe196c88c8e370f061f0484a41118176050408882fd0c6e48324f2d1091125278636f866893bb0e2c8f549d992422ce461548b791fa25a44bb855b0ab2275c45b49d5865209bc664886093a71a8423a43df8cb211d20b4cce7080d01ae1ef8af0800b00140354009801205a24e7c009165524e600489389397001400492ec937f002469f49b7800a00247c3497f800a00245f949798012001459f4937800a443a496c00500124ad23f1c009000a1f8a486c009000a4b2a480c009000a4c3247fc005146d22ae0028009115521ce004800510e523ce00480051e81238600280092041237e004800512592356002800920fd22160048005110922ee002800911750f56002800907a9106600480050831234e00492f8888f0014004844684a7001400482528ca700240028652912b00240028894919f00140048f3e802f001400480168573001400482b8918700140048f8e916f002495442e1801200141704129800a002409448a98012449a44dc0092501220e0028e0690df00146f9486780123a2a431c009000a447a430c0050012471242fc00511bd213600488a882bb00240ae4825800a0024865481f800a0024470481b801200145a74817801200146a1405f8012017a40ac009000a31da1e3c009000a0f1a409c00500123802137c009000a09ba408c0051e95203e00280091ef9008e004800500451ff600280091a0d1fe60028d7a8fef00145b647f5800a002451d44fd800a13f23f9c0051d351fbe0028eec8fd700140048ea88fbf00240028e0a8fb7002448047bb800a00246f747ab800a1fda3ccc0050fe91d7600287ee8e6700240028e348dcf00140048e3c8dbf00143f946a1800a1faa34bc00500122ca2334c0050012207a32cc009000a206a32bc0050012209231fc0050012205203dc005001201ea314c0090ff1139600488168993002440944af80122d0a23ac009101d11be004800510211196002800918e9116e37f87b2889b467c66644258012001452f8ac3133a2914550907f14ed101e004800514ce29fc8ce89ad155229347c78af687bf29a45278c4f15fd0b7600282dc875b48b473c8a4c873314f455d420195ea2b4457e860b09f608021a3cfa915ee2b4c92692bf0c5d0cce36684af1c6d0c6e58b8c1e86271a3c912426794fa29d43eb8215887a2a1a100ca9b155e294c8a38a848157449454d407595562aa45218f93155901c688e8b0080770024002889f05a62cc44eb83cb1c463d7c1e984cd1bde01ec05680ab10e2238c6c2836b04ce3bea01cccdd14f900de4798f68806b172c91b4005800a2762019c9bf13b5001603a821513a600ec01989f5000a27b401a89f907be01c444c895d08fa42fc4f58683206a277201ac03313ea08544e98039006e080401d8075006627d410a89d3066200144f68039006a00dc44c895d0ede27f43e7847d13d61dd465a8ca113aa06bc4ee82d30d06217a100cfc107821dbc4fe407580ea272a038c03313ea08544e98331007200dc03840758402273c01d80d5069600144f6807500da368c58d8f69131e4c62100c03313ea08544e98331000a27b497a8cc912ee1a4410089fd0f9e368c01f85310b6a30ba100c00513da0c4c100801c8627001462289ec842b08544fe800513da08a60468d34844f2ec480a831a842b00cc4fa87cf042a272c19d822913d2212c4e5800513da2c8c11380e912c20c943428f56845300cc4fa800513da14fc73e89dc844f00ec01989f5007200d44f58dfd0cfe25644008e75044e273c0d790d0842b00147fe89ec812b173c132403b93c200cc4fa803b000a27b404a806d139502564f0803313ea00144f680950d0619fc4ee89eb0a761bcc4f4408f84ca023a04ac03313ea025419d89d8838739f44e24095838627f401989f5042a02543b04215838627f44f0803313ea00144f68039006a254c4ac8bc51002089c0d7821513a608a44e78e7513b21f3c65a89f9136e49b44f48f1313c908a64ec81c313fa08a44ea8951173e00144f689e1006627d41dd87cf0f5e1bfc777803a845308544e98951173e070c4fe80e3000a27b401989f507660f5c1ec89d9214e1f3c22f826526761f7c29b42158072254459c81c313fa00dc1998310838700cc4fa89e1000a27b429e8bed13b901d6002869113d901be00e872b182101b634b84591b4500ee29e89dc8067))) (q (q (ReplayFast.packedGroup 6 0x26644c88de713191a7e30587c90afe16e461b84fb0d3e1ec48ad87411eb625a445f82cb147e29d433a89788e83182c1c6839314ea290c165832b0376238c47f469f8f9215fc312c975178a135e3bf865e892f135c352861d09ae1a9424b8a2b14c9125e26b86a51ace04bc5538a7d07821dac19389a90596238435584971fbd135e28384d714ca18943ee8d5b175203643bd84772352399444946258a0e1e1409784790c4a29f460580d88c4b135c5328aa713520f0416583292346238446f887700be18945738ae509ae299455389a90f0a399c0978479171e407c53e8a4b07822e5226bc4d70d3228aa26bcaa70a0e1e1457292b10f462b9c1ab860b09f628dc23c91fd01b2292c6868a7d1fbe0cbc3f88304897f10f4011404d8916121c12489d2804701343498022809b008c5f38023097e1aac02644bf980211e2026c4d705be1a7c3d18c0115da4b24569804d09f62bfc5868741097e388497444bf897e135e01186a5145629ba25fc0230d4a0b2c6aa4347a5860a8434b402380460d2460489a701d2390c5918d350642462c69242ed93de2b4a011c69f15a62b0c01182ed14aa135c3f389ee85db008c54382ed0d3e2b4c95f8ac315ee1a0425f82cb03762f0c558853915da0d1c3f3868d0f36078c442434795ee2c149268e81068d22161768af703760cac1658c01161a3d644498897122e238c4008ead249a089436782b711092f0e1768af703761a7c569874f09f618bc570891f0f022eac23b894b156112fe25f8022977f2efc0c34023950e0bb434f8ad3257e2b0c6008af7161a2bfc3d1804d09f614e45768c0914aa008c6e08a6e804707b4305832b1786008a604cac30d3e2b4c29c8ecd15d912fe9588a6e84ef12fc13b4bf5902218ba5dfc63f108d2e1e3058da5199d1a7e8fe869f069228a669a8b2301d2390c4f1c4dd06421fee0bd807c84470354868822312991a7e3fd869f13c62796352925093c72ac452a8a8715fe07b46008b0d05da2bdc53789830d4a3b1456147fb8d1a1a7e5438a5505da2bdc6008b0d0ed61d945589215064e0d3c3e28a6f21f60b2c34f8aff0d262b0c3408ee7111234ac4a5924d0e5f1dfc54e469f859627945a542ed8ff64ac4537869f23fa269c34c8b7f15da300458689730ed618d45df8a87064e2ac41658a2907924b244b28a19243225dc0f180db111631f4132872f1d6a06bc17689e30a6128a64b98bf50d32311c95889a716fe318c0bc9217007e338c90e47fba3fa295434c8b7f15da1a7c5618c01161a2bfc33d8a2b0ed629bc193834915622a1c165915514523aca34fcdbf0d3e2dfc6008a87242a027453782cb0d5629546008b0d15da2ac434f876b064e1fec54e8781170e28a424b8afe98071e4c6894be199022f8464f4c01a00a30020d5c2ab0355083e0d3820e98031f743b287dd1c0a1a6457b86a714aa356c57f877b15621f745618a8723563b1461e8a6e881f103c31d4bf78d32393a5f9c86b0d2d2fa605f80c113a51ba6374928497c73edc82189690aaa22fa3d5c7ab25b124fe59684590bb224fa5efc5a10f8a40ba5eec0d3099d2e9e55087cf15892cf619c81bb174e37f2279c6a909e6120a3afc0f9027a02ea24dc04706963da424d875e89d7139444041fb871a0bc479080bd0c5e105459e409b808e0d142758069013610a47d681fb01c23d9a275c43109d6120a5eac90107f52c9607486a91b8e090c592818b08aa429a5e8cadf154a2dec5ddc7cf15c22e6e3b78ae28e4f1aa43934b5f8d1e1c6c027902c86af47f45248b5f14c62a9419a8b5f14c610f45708357009a1e9c8fe8a4917362b643bb8dcb15ba255c5d187a096bf013451bc7dd18790d5e5cd91fd009a292456c8681156e1f7433a8df915b501361ab8477025e47f45248b9b15b21d5c4d2804d15c22a9496d8a3714c606ec166833511bd28de1e48dc115ad198630581bb05960cac17489410cc2222436e88fe910b1a34389874486af1dfc552888514c62b745af8ae107922b5c09787cb06ae3c7456d488596be2e6c9608add15c20f2456b812f23fa292456c88850f42246c4b58b5d154922168fe8a4917362b643408be7156d0f262f0812f23fa1d5c0268ae10f920f2423b800300ba2b1c2f091fd069e28da210c7c908410f260978757009a2b843e48b9b15b2017456391fd14922a944428a6303760cd41c6877f15ba4b0430683c9191522160978757009a2b843e48aa525622b6c5b68357a3fa29245cd8ad90e020d5c4928a7a80bb1d5c026812f15c21f2428385e10ece2eec53d8b9b15b247f452489a5154a4aec46a8a6325622b6c3058675124a0174380888515ba0df41824bbb8a0e17848fe8349176b1dac35280d897433f543d74b9b954a2f545c387dd025d2e3e6df8dc9134e08ac06c4b8797aa1f144d28b5f15c21edc5248699171e2e1c9588a63172a25cc53d4b959f22238412087ae970f1a643db8a4916be2b8456d8a2b0ed6298c1a48b86971f187495d4b87934a29ec95d81ed11c12db63bf8adc96bf1d5c0264b4f8cd221640f94b478316037c07c4b438d0a104259fc90108e91bd637a87a49663092c12487e296571a7c7e64b299c2240b251dd2a1180128e61a78cfa946f30cc4d392dc946b234423a4a318bbe42d2516c5db1f3928a60f68a188e43022c3909178944b476c03442778cb2) (ReplayFast.packedGroup 6 0x28ae22c868f194e32ec070853293df0cc41e089e70bc630ba4f3c97d100a3952295cae70a7e4c0c55e45238a462bf45c3852a8a47085c16f8ff30a4622244a981210f9e3d243b78b008a47085c7f989ef15e20b7c8908a370a461dd457f4523866a37f44a98889122e06ec2b589b1071a1b741748f2105e20b3c168862f017a04e446784150a462b32295c011087a2b9c57f857106ae279c44589690a562cba4f3caf1087a2bfc00889e7159a0e340dd83350ad638a417849ef93de085c16f8b8715fa28dc5159120970f004421e8b6fa4422bfa51bc7751e9128ae578856b111a246c75684150a2a148456649ef95e206ec19a821705be27bc7918969146e22244a9878d024228aa51bc1bb066a3c845138f9914572bf421e8afe93df0e341bb8aff0eea2a5a008c011097d24de578805d159a1da45d4818f069e293c6808a6892530b2c748409b8136090c8534575890e15d42ac491fa00e1492448c95116722e7c4a98a3303ca00ea3e4c53f19f91ea65278d9314a11e1e1a3882b122625a4445838d0d56001c16780c505d51aae489896311721ec41e282a1071a0d1c334883b0ff2156c34f91df05a20432330c1d30bd50f2603a86ab00ba2a8c03a86a5097a2aac1e48fcd155229d48028a430cea19821e4c05d15464014097878508f22a9c16f8c0b000611dc3bf8aad0f0e1ea44b18b9f1d121e041e447a99656197a3c3c78119b108ae2c086d718e101d68fe8a4304561f74641876915520c9c0dd877700ea247c5d58957268108ae8fe84bd0f0a11e4097807908ee2a844d3878706ae1dfc25e8aa70b722aac521867b00ba2a8c837822b14e91e1e8fe84bd0f0a11e409780792409198625e878508f204bc03c84770efe290c55581ed065604bc25e878508f22ab48378d390b6a24a42988899251112f66068317025e004455584bd14ea3b34521832b19c22f9c5548c570cc20e4c49b878711221ea45c34011862e04bc16f878519c21f240088ecd00d500463e489b119c20c5c09782df13de44f43f380110ed24484193888b04dd27be3bf89ee8f931f9c7028ecd19c22f9c62b84bd0fce1da43b289ef062e04bc51583570f9215ac07a47c9871a1f2c16f8785122610942038969178a24643128c29147e06ec3e44a2b8fce1d9487f8ebd0bf127be76689ef062e04bc67081df16ba258c5cf8969198a24643e58be718ae28ac27490bd14a128ae85e8af293df0c5c0978ce103be2d744b48af11d9a293c7928be718ad267e1c687cb12d225dc489878d0fe215f415649739c52005a25ecce1097924161e088e0897b3b3402e831715961e8c56384bd0af615f40978acd15460e343e589a105be291c8bb833512ce3ed43148475105e1fc44bb888b14051fc6961837f0cb11f2619a860b12d2258c48c888b198a2e7c4cf82e9182e4b0c32944bd862e04bc02e8acd0f462b1c551838d0f96268416f891312d2258c48c8cc5173e4b0c1bf84bd0fce2f9c55a86730f9200445239177066a301c4cf86528f930c5c097891312d2332402e8ecd23a112f602e8ce1159503fe1e08a7880bb1fc407f890500ba0c5c09784bd0f961f143e487850a0e25cc3d18c5706ae13ec52e8aa11552290c555860b03762dd448a88bd0596381495b49739e3a0172482c351097a1f145f548cb81460c323a0c067257912f625e80ff9b820172072c18b01ca03fa20fc41f0a371a044ed44bd82d2303402e416980ba1f9c25e87f10f921e142838317025e3c745d487a318ae01ac0b483570c1613ec2bb87410f1e10944b4841f1f4d12f602e8a5914ba1fc425e85070fce3c745d487a314d2464c51e91e525c2146c18244bd8fe2017418b812f097a299c52c8a5d0fce3c745d48a69233e249451e44bd80ba1fc40ef87c90f0a141c18b812f0fce3c745d487a31a9a3b8c62b816906ae232c7cc84bd16dd1fc6670805c8f932f9c02e462585960f0485444978056009c28e40938fae219202ec05d146e024c24b44bd859628fa24bc4bd0f92189402e87f1092e22163bd8d4e8fe31ddc6a6449780ba1de41ab84fb092e15fc45f89690ef6241423b44bd80ba125c3ee84bc8f93356c02e42dd90260b72312cedd00b9024e641805d80ba141c049834318162ed2049c49700ba024c29c91cf14bd024e442805d092e15fc09780930fe20d5c2dc8d0f08ee1f241c68cf10efe473c312488592e601723f8c497025e1f2428387a30f024ac423b8f890005024e24b8e6f00bb0174049812f092e15fc3c286990a721edc51584248d3f0294095810c8c4b14e467e405d8126125c09787c90a0e15fc312805d0d3e2f143f88781093a11dc3d1812f0f9229dc55082d31dce0ca49588a5e8fe314e424b410f821e20ec34b46258c4a04bc29c8a7712ca2a82312c12f0f9215fc4ba8bc50d3e18941ab469f8a0e1e3c3d18781256236e2312c57f025e16e429c8aa11a1e11dc2bf812f0f92189213bc2770bdd024e24b86ab0d261a9409785070f460d5c2dc87c90afe1a7c30f8dcd064e28ac61b87f10b7213ec3e4857f12ee25d46648bc511ba31c47ad85590ab609d4250812d11fe2214555899914ba36ac04948858b720e341e0898d147a29a45a58093110a132247fca591ada29d2442c48b00091fc63bf80848d3f125c35586930d4a04bc28387a306ae1f243c2857f145601ac0b4869f004e)) (q (ReplayFast.packedGroup 6 0x2b8433782a7027a13dc3a386cf16ba1bcc53144e1954a0d5c56f8ae30f9e0ecc2708a7b07c60cc43ba852d86ae2b7c5708bd716f11386552835715be1f3c15883d7152201bc04c8a62827b13846388735027a14b4524471994920d5c56f866f0d0619fc33c8ab715b22b6c27b86ef196a46848fc452d954a0d5c56f833b0f9e1bfc2da8d330cf231d209ecaa506ae2b7c3e787b90dfe16d42f089a5027a2a443d692db12ea25f45e288050a5a2b844c0813506fa219485783f50d9e3eac25382b70fb614f461f8ab68a5b0d5c56f8aa50f9e04f4548806f14c61d6437f835715be16d455287cf027a1eb44bb87ff198a2a440378a6315b214b453d9029067e2b6c338904c8a5b0d5c56f8ad9154a1f3c85f86710cfa2b6c1898ab6827b1c643dc852d14f616d437f8aa506ae2b7c3e792bb0f6625dc3ff8975178a138404a813c8cdb0d5c56f864506621f3c4d2861f061248ec5314309871a23841658308827b0d5c56f8aa50f9e1e9c56d872d05520abc85f8aa506ae2b7c3e786ff0ce219dc56c8ab70eea30fc57086cf0f2630e45ae856b14c619b409e92ae8a5b2a941ab8adf0f9e1e9c27086ff0b6a2604699866f0e32279456d872d0ce219dc56c8ab72082358c27b852d01c210ac23d49e58406020413247198e32271a3dcc7b915c61f1437f85b506ae2b7c3d689770ffe1f94570898116f2279456c867118eb025456d49e58f8a0d5c56f87e515c226043dc8ae316f217cc55289c70e3e2b6c33b8679156e29242828ac70de627945314c71856a3f6239ac73515c5318e1658f5e853b059c14e881a98b713dc34d874298af19e482e86130f8e305c69c89bb1b26059c45546c78f5e0a643634a358efe2a42363c6c50d8e186424f84c5146a1232627c35715be1a0c33c867f156e2b6c81a8ad8988b34e456d4c438db612ba620cca92676138a608c35715be0cec0488a48930331046088981154931061ab8adf1882292419d8aa498830d5c56b8adf1d4a2b5c1ab8adf1ce2126c6084c298c16305c4394c1186ae2b7c53183371549026e354809a97c3271c69a4b8f86aa372a14dcad706ae2b7c29f9303156d01be1ab8adf00de2b8c1aa92db106e34241bb833710422f6c0878b8f07ed043e1bb82cd116a22cc445889f05d60d8c85b829b02c20294095810e971f0d5c56f806f15c60d5496d883717b634241bb8337073e30a45c788b307ea0a544db4b8f86ee0b3444f8363216e0a6c094483786ee0b3419b897712ea25f444587ff113e201463f82eb0ec20d8c85b83f71d3e0fd41108131051e0554760406f86aa01bc2da8c110b9a2b5a3e1c67915b501be1bb82cd06aa0d5c56f833717c21f0c53d83b500de254c4a8895d171e222459c880518fe0bac6b48c9f1d3e0fd41488219014620da037c17f06ae2b7c19b8761185219bc56b87e10c0e13dc55b86770d062b6c0378a488f872f840bf835506ae2b7c19b876f15c201144a9876118522b5c3f0860709de13dc1ee8ab70f8619dc38d8ada985317a46084be186aa0d5c56f833718522b5c60885b50a6234d406d8be114f530ae3b78ae098530d5c56f83371762036c5f080e914f530461ab8adf0fb22a441bb833718221d8429d853f0cde2b1c55b8c29110e2e7c4108ae310ae1c8c7778adb0ce23f3456c4c29859a0d5c56f82eb017a1af456c92f10ce201b456d4c1186ae2b7c3ec8a9112a625440228b9f15c220845cd483781ba0afc43f8836972b185c36f49e58f0a0d5c56f8507134a1d8429e866f156e011c0368adb0ce22b6427b8dc709e211544f28ae3172a429c1218a7b154a2ea64e5888b19923f0c2868860972b173c073818b0c0203e40a685b093cb13dc3f085cd26222ecc0c590a68de70d5c56f89810ec219bc3798a4900da0d2c56d8e030ce22b62379c35715be1d8423e867915b21bcc56d498186ae2b7c193833b066229244c08a7a8d572b643bc8af887db186c3ae425b84b60dca1a8c7130e8d08fe023823f24ae07f485380cb168d0c163058bfb07da2d3a133c57b172908561338a59042a29d2133c2670d5627943538266842b099c35382670d3228fc16f82670cde08543e28a7f087a2a1c7cc8dd70fba1f9c182426786a21daa10ac2150eca1a64355818f04ce1ddc54442678d5630f41338ba9031e30443d3830580060c12608cc3d14b229d43b2868d0021099e53a8267097e0c5c3e58a888d5729e402e821486a31d943e286ab0fce0d425ffd03d0a490d463bc8351069e1e040018a7291ff346c5ff8c108d5710f454391fd147e29ec4c8876b0eca359c53a8327069e1f143f38a8914b229f4953857111fe25a44b1888b173e22e460886ab037629fa355c1b1035e10f45438a75132240c454180851d6a09643678127071a347467887070d5530461c68c071a8e0bc43a982cf0ab61564678812b098e1aaa261c437098530362ab86c8981326e453683830f2225a44b188bf113a1404281836521be0424126892c8e6722fc3994bbd977a4512600c6ff04ca34c42da8c6a97d71bbc65a868503ae44a25e7c93500412f0e6858ad0976b1a1475a871b263d17763c6879120b61de42ee4b9591fa25a45e74b8197021fe21dec1f1077a0c2a5c7c95d100a254459c83bf02ae0fda0acc3f502b20ff2208c4110e262e4a5c3c66905ae3d0a51bc33b0cf207b43b08b3b1f81) (ReplayFast.packedGroup 6 0x1cd44278ad90e2a298c06a806515ae0d5c56f853f0d7a2ada261c35715be019456b84c31d49176e07183dd01d2176c624484f86ae2b7c0328ad71d4a2a945cd8ae1109e0df46b8484f8e2a298c1ab8adf00ca2b5c55287d917362b844c0884f149219fc5e08bc8918f03544f9484f86ae2b7c38a806515ae14fc531806509362ada38acaa506ae2b7c0328ad70fb21c523dcc2d10dbd1cf64a98951178a2e7c23787ac8e6b0d5c56f80651d4a2b5a379c06515ae0d5c56f853f0a0a2ada2f3cd8d218d13861e88fba88f70d5c56f89810ec10aae7af881482cb19a416d86de80631b8c3898c7d16860aac3bf80311d6904f60ef8fb680cb1cd423d8a6309c20d5c56f8065154a14f455b84f70de6254c5e2813d15c205945718b8f0fc24ab439e8a9082cb04f4570806506ae2b7c29e8ab7154a1384379895d100a254459c8b9f066217841e08b69185e1bfc7778adb260e26dc1cf816507f628dc7e082b71492078c1a58c54827b01941ab8adf0a7a2adc55284e10de6254459c8331027a1dbc3ba8ae30a62280454844e1954a0d5c2708ade88f70d5c56f8aa508f613863ea8bba88f711ec57087b9154911ee552806f15220d5c56f833100ca04f44d2853d156e2e3c1e089cb1752332456d85e7190d0196552835700ca11ec53184e115c22dec38ac06f1b9513860328b9a88f701945718aa506ae2b7c23d87d5185511ee56384e100ca2b8c23d8ab7027a0d5c56f87150ec219bc33b8bb10a5e00fc56d471580ca35c44a98bc5158e13840328ae30ede1c5456c8ae1154a17844d2837d10ca231c1da898f14f51c561ab8adf15c22b1c270806515c61f8423d8ab7027a2a942f089a50c3e19f43b08953178a213c548837d10ca3edc46392c107661c52427c065171d1386552835715be0cdc270406580ca1cd653d813d1a6919b642781c08cab111c32a44998c1a3252032c35715be2a943e78ac700ca2b843ba8a9100de24d45314065954a0f041ab8adf06621f3c23d8ab7158e04f44d289e911c2254c3ff8bc5112a298c3368bd10f161b3c032867d0cee2d7c56c8eb515b50196552835715be1f3c09e8ac708f62adc19889e90e6a23844a98bc507822d044ac89a50ffe2254531866d17a21e2c1c7892700ca1b3c4d2861f2032035c0348c250932144c5248c4512712f46552838f158e3f5c2f089a50f8212647b9806896bf0d5c56f867d189e2b640ea8a488cdb0d5c56f8aa507820cc43e7847b156e2b1c2f089a5118e19b2470c35715be2de433786770f7a2b6a463c95312ba231c5e288051f561e3239ac35715be2a941e083310f9e11ec55b8ac70bc2269454888e100de0b4c1be8a630e6a1d844a988c7178a227c75f473586ae1cd456f49e9954a2d7c1be89e915212d7e5af856b00c609841ab8adf154a0f0419887cf08f62adc56385e1134a2f4456c8793118e2de433785252482425a463c95316822f1446387da97a319f43b0895316822f143ed86db0f1927a61ab8adf154a0c043e7847b156e27a45634b5f86ae2b7c55283010f9e11ec55b8ac711c219b44f4c375071a298c4f48ad90cfa01963bf806493d3018c3c981d7184a336a336c35715be0f0419887cf0f1e2f244b4896f0cde19f46278677111620143368ad891c30d5c56f8aa506621f3c23d8ab7158e2a44037837d14c62f2439ac67d189e2b646768a488cc319c473944a38d46198223dc4a315b62b1c1ab84f717a2238456c869b086a120c23d8c4f008e292223dc69b086a087456e861309ee11ec221813d13020d5c56f876112b2249c3288a130dfe2b8c3f0873518b60a0c67f48e1827a2b1c0918ae113020d5c56f8bd109462b6c55285e1134a19c4305876112a62f1447089e90f1a2f2436e86db0ad61f6c6288b410fc22b8c3bf92da93d317841ab8bd1027a2b1c0918ae115be128c56d86710c162384552837d146923861ab8adf13021d844a98bc5122e187c4d28add0cbe3ea46458b9713d1128e09e8b2c80cb26041ab8adf15b22a942f0876112a6245c5e28e3b06ae2b7c56c89a515ba019432f8c8b0946276a3e1c4f70fc22d7a38ccd2f033113866088a62827b1c64570898106ae2b7c2e68ae3154a1f3c4e3813d0b6a238433784e114f64aec617897712ea25f43ff8bc5100a1f0c1c68a6317ae1bcc55b4bd793020d5c56f86771c1e2b6c5058a488f871e341fa86cf056e17de3a285f70e8d138647089c709c203a41ab8adf20820c94524820b0f85238638c898106ae2b7c2e68ae3154a1f3c4e384e10b6a1d84699852d12a24aec96d8b9f0efe2b743808adb04164384192471989c21c6453d88e101c6298a4f2cfb30ec12386552835715be173457187cf0f711c66552835715be173457187cf0e32298c3dcc06f0f671dd4548471986ae2b7c55283310fca173457187cf027a16d4617877512ee2a4466487ff1ad21d840f187b30e321d6456c44e18b9a138239ac4f70d361d2a270c9c7056204f42da8aa506ae2b7c57187cf09c21ecc56c873515220f8c0378a6318fa2b6c33b8679156e077452447b386ae2b7c33f86710cfa292456d901b156d1cd61ab8adf154a2b8c3e785b5138e13843ba8ae107ae29ec1d987b112ee25f4402888b0cde1cd455b86830cee19b6524866d15b51cd61ab8adf07662b8c55287cf0b6a271c27087750f6225d45e289770ffe)))) (q (q (ReplayFast.packedGroup 6 0x8c0ef877b025e47f40a7818f042a04fc55580370cde2dfc3528807080d00de8fe877f0ef604bc0a7810122ca063c10a813f15560cbc57d87070e12456421e801b00d627ac01180b9016e077c6a683b7112622cc4ba8ee71fea2d6c04282d70b6a14c406d831102d2246c4b5803682d318b4315821907f63d8c1cf8786827f47f43bf877b025e053c0809165017202dc00d843d0046077c0c78d4d042a1c040f68675155a45841db832f112625d41888df722d1040605c80b70efe006c21e802303be1dec09791fd029e3534080813f155a0fac521413f820210f401180b9016e1dfc00d81df029e063c3bd812f23fa353410a83c1124a479c61c87af230a26242b5897712ea127c290897312322f1440e84150f1a38ec3628631027606544544101887a008c05c80b70efe006c0ef814f031e1dec09791fd00d645645e08c38817302dc3bf801b087a008c02e814f031e1dec09791fd218a2b2a05bc43d00461dec09787cb0f8a053c1e4809d987a297200fc8dd07e2156200dc01b19c2007c25f401b803633843db8781031e08543ab8ecb013a10f43e280230ece05a44d08a4714c22a8c16588c30ef6130a00fc7b700ba063c00d814f159a2ebc5238ab5029e0174566867b0efe2b3c3c091bf0ef604bc39f8d1e8037006c00f842f14721edc5fb401b9656006c1a69250803702dc05c81cd22ba095400d814f031e1edc1098373051238b205cc0b900d210dc25c8b82817302dc3c080650eea008c0a7818f0ef62cac00d8063130e28ec3db8dd301a6269c2929019029228c431a8101064e0fa41b981a901721b3c71640b9829e063c097877f042a02e443b83c88173467c2338a64816f431c0a785310a66137459584608037053c00d80b701721af4696401b827e1e040b8801b02ea14c20a7c73523fa4ac419586cf029e0d1c3438c4d0c7a10dc4a387d906e610949208b891ede1492212c14f23fa4ac419586cf068e1cd4343863d128e313421787d906e61dd43b28781022a10923eccc4707ca4832212c171016e14c499a92d4868f0cac3bf8346829f1dfc195814f068f077c25f414f86561b3c95887350d0e313431e843719a60a141d1814f0a490cae3c0877b087a47f439a832b206a269c3438f1d2562311c0bc803f0f7a32fc2ef816f02ea4a741a3825886573c743bd86350656101e3c0806486571dfc958843d00460cac3c58963173e25a448c85450d1a3c748fe818f042a359c0979299080e1f645538a4314ba33d43d086ff0d023bbc21247d9878225944d48a6511e6292a195c545087a008c3468f1d256247f40c78215131615c44d48a6514960b2c0dd832b1ace2a9c09783c111bd1ece165888288cf16e480e8e1e819b033423347358e6a12fc3bd878515461e04032818f042a04bc78e8ac90ece25944ba8bc5256235b4530478788321a5a1d8caa314c20ca48f789dd06ce03140d8cfd301b906ae0d5904906e5053e0a783b0831f063c25f413f827e050c292418f8c3a06c4180877f031d1a966a681df15ca2ba45738a4b07d719d41f5461d8d321872349cd990f1a29941c68aa6868f251c634837283631dfc3bd8c0b087a008c3c081b1068e1a4c02e87e71e3a2fbc25e8a608d2704bc011805d0ece1cfc097805d01b21a4c35291e918263fdc6784347887a008c02e8aa2836304bc02e87cb15450416489838d066a258c6788b9f11721c1c3c3855b0ab223fc1a38105091606c43ae473580ba12fa38ac2cd021222fc8cb46f3804e00a4178466b88ee2a6a261c12f16150fc6245848713a50d5e29f806d15890a6e4a88b9f053622f43058b01227a2ee214dc95d100a25445cf8953111213ec3fc85010a0621f43ae8799105e0a6c54f8ab306ee34ec175818301890a6e2dc8bb90f5a44f438583470fd62a2a115c3371ec101be163828a80cb01940378adc80cb08ac53183f115c21cd4552838d06ae2b7c38a806515ae1f6435784c30ad627bc3798a7b15b24b0414d91b91491130e0328ad706ae2b7c29f8ab70456298c1f88ae10e6a2a941c683370e2a1f6463c8bc9189e292414d806d14f6130c4f68ada8a5b1f643d789e71641130e1158a63154a0fc4570838d06ae2b7c38a806515ae1f64261406f80de28d2261ca7b257627bc59040ad815a1eea23dc1f30336002c64243f180de1eca115c06f15221dd41154367814e232a115c35715be019456b8ea506ae2b7c0328ad7154a1f6438a836725762b8453d833100de2a444d280d51ed22c6c2b584b71d6e430c46381af1492313c23d852d1792254c4ac8951071e2f144008b9f0526205c1158b6c86cf01bc548835715be019456b8aa50fb20d041b38a4906760fc476784c315c21cd476d80d5189e10dc1ba866b0a51130e1a0806f15220fc42618ece87e301bc548877506ce2924552835715be019456b87d915b211f44a98bc5122e19fc1a0806f15222b8449d8b6c80df0d5c56f8aa500de0cc419d8a7b14920d9e032829a80df213c5708aa506ae2b7c0328ad70fb201bc53187150a7614fc5638ab709363da4524899b0b522b64007847d1db6224453d426387761fdc1f8883b095e098c1b349818682003c833904e929b08244a68bcb019100ee5ed82d30076001c3dd48e187761f644f385e31041213e552871507760d5c56f806515ae1f644c0837d179a1ec44f38d0e8e2b) (q (ReplayFast.packedGroup 6 0x164e2c980648b231644032458f8b1e01922c6c58d00c917562ea80648ee71dcc032477d8efa0192469c3c113a9071e1a581c680030004469430792420c1a196c32d18c5104637184108fa31f444f7490d8c66243225ac08b096927b62b892cc927f24fc72849e9a4de0fe24aac7cf12a9279e91a842493a711e413d405f80be24124e7d04708cd273631a90689373205c4e649a58d3a49a22bac4fb0ae9264e0138be880af129402b44bb8682264a259c4b3097512063e8848093171f3c983472786821c9a20cc02b0831233e01588ce915300a4454486f805621ba344d09909850ca61948fc28a1f1a242874985867e380a121c6a90485253e337924892931c6c63e493b974e105a49bc46324c51b963bb86e49237499c25c49099e920fa247fd05707d1232e8ca84769187261423b4883921219aa43bce5d08ed21d6889866a909f44cc26148319b02109240bcdcf098520366ea84bc8ba710342e94015802a121a405cde509791fa62158e8c8fb31f6419b8aa70fd2394a3fdcfe50ff61f5a3f5c771229115a62b480648fd31dac9818de48fcf37943b587d90fbb34d44e381ff83fe1f5a3ecca651bca1dac9818e4489bf29846898a5e81371aa412187e101350ad626f8c050e5a0ad419247d781d20d14190419b83362df22eed0c7027d0a9e1538324802300442ee47b78022202a3d1c011179d1e1e0088bbc8f030044604477980222f0a010c01100411dae00890028cb7004432d4565802215921b8c01106e102ae00880aa8ed300444e74767802220c23b2c0111b3d1b9600886e481e70044079475b802228ba3abc011250d1cfe00892708e6b0044917473380223c12391c011228903de00880f68e23004483546ad802245b2353c01121191a96008917a8acf00442b3469980223c5a346c01121f11a1e0088cda8c6b0044852461d802243222f4c01120b501fe008807e8b3b00447e841a5802206922b7c0111e0512fe008859c897b004452944b980222baa24fc0111371121e0088aae88ef0044581435380220d4a233c011150910f600887e8884b0044584441780222b021fcc01115a10fae0088a6c87d3004457e43c980222bd21dbc0110d59024e008877720ea2bac5848ad1098615fc29c8ac11d562bf43bf8a9b1b3e343c1dd837d0126133438685b50bd216fc4b4896312de196469a8cc9113a201443c80ab228a0fe4742836282c315642af81611c110dce537857114c90d3e0678199192e149a1a6c1ef1b2a32cc26587108693140c27d82cb005e06d43fc887d1a76060c441411b8022400c8648db9179233ac338923f152a43cc53f811b193e2ddc05e80db02fe49621a3c01121922b9c57f857121ad0d0e98189c486573fcc090431780222c2454e8af724be2952181c01115d62a6c529914505bb2524049420180220802144cbc50ef201946dc8e1b15261d6c53242559f6e366454942198ff248ca06cc0d91ed108563ea8c1e842702f407c41a9923213a20c7c1df0d2505c60088b0916062bd4846915282d3353492d8953103a1b145288af3144e29aa0a7c01116122c0c5b18af4827f031c05d412f995e322439190a68137011c35483450ef213dc2e880e50c0e17fc2418149096e026c2d841258e36340a080c0af0916121c16e40f5802226e454d8b030216041c1f840d9963612dc4638cad20a63adc7ed40b98eea2c3205bc01122f62bbc2618761213219c41ab8b0081630b4c798405d90ea1b32011ca6b1296294200dc81300e90046011868d1ace006c23b805d002218d48fe8002804747f400880230c6a017400d9336804740146b386a700450176958834f00b902763bc806480eb04942b7855c80d71b1459886c280bb47f46198023934e004400d8477087a008c02e806b0d3201d45558acd149e26c43b58c83025e187410a80f505a615ac46192d314d101d621e802300ea01ac6418011016d01d602e8011003611dc5518ac9237e291c3d1880d10ca25a46648d6b01b20852035c43d004601744d38011003611dc0358aa3159246fc52387a3159a2b2c406886512d2222c664894b1ad62984661821480d710f44d3801125a601ac008801b00ea29a471f80b10fba381410a407580d6004400d847700ea253c3b44075803611dc21e8023008a25d4449807500d61d5c1938349042a03d4181856b098602c43ee8777126d01ae21e80230022006c3e2863524421da4058821506861ddc0ef8d4d00d601d43eb9223157101ae52e87d714c9004625f80110f8a01ac78e84bd0139004625f805d01722a8c6e08a611e3a004205cc7e70ed20c9c3f3876901720d2410a40b98fce1da47668be71e3a006c23b84bf062e04bc16983cb1dce03d45e2856b24a2441205bc635003611dc928800281631ddc05b801b08ee1de4032831705a6141c21e87dd1906359c01187691a9a077c33786a7064e290c5288a4b1312291452683b506fa1f5c2b8809316ee2f8c8a9904324a21ccc4b48183082e02c451e888b110502de3bb84bf042e0c5c180801b08ee02dc92891a914ca011444940b7842e02dc1e4925114b902de00d84770ef201946b587d71126407464181de80d70c5c25f87cb025d00de5f9824e8037053c3bf818f042a006c8fe843d0ef6008c09781df016e00dc554919b21460f043378c3916fe1e044c54037817202dc3bf801b087a) (ReplayFast.packedGroup 6 0x1ab41978d60820b40d43108eb50a261a14207401f80360f2400f83f9082604144c783eb0bcf0b34394410588260c0400d83c9003e0fe401084870ea612e423b849f098615bc591898f1a6a13741f587fb059a12f433584070eea10942b881048827007c1fc801b07921b3c23380ab05960fac67680d50eea344c3bd843d163610dc8618637081f075c50e401f80360f2400f840f0ef602aa207c4b90a0e103c39083ea881f121c3cf82118ede109200fc4c30d9e006c1e484b90a72105c4ff87b707d200843a88477003e17542da87ad12ee3314108840f218e47d4221845517ca104c23382cb03da0fac65c84bc882700849818099064a000c399866a881f27fc1f4842b08a21fa431d8b23097a19bc6678466842327fc0f1821117ca110c8fa842b081e104a2eac5e70a6108460f1866f0d46347c2428210803f130c367801b079212e429c841713fe0fa40108477003e078c0d3863d0c8219bc2398d8f1a3d007e00d83c90d9e12e429c841713fe23f41f4802108ee1a6c0c884c30ea612e424f92410c7618f421981c9039e01a41f58003024e0b2c168866b08ce03a419283b322c626ec62485d512ea16d42b6801e91fb130c25c8539082e008400d83c908ee1b6421288fd0ace121c1f489bb12fa20147d58327145225363b58cb9065d23f626184870776119247dc3f110f720e40b0479f8ea61d448da87298ef619aa390c34100b50d7e3a985b91b761eb200dc61f0e6a006c2324181890e0fac24f87af17b61c8437f8709030211d41af90b28e431204382c80f0f5d159e25c85390283352420b401b8c3e1cd425f84770c3e1cd4382801b0ace0502365c5d90baa429a35dc34101c627bc04c80e91aee25320a0c4c30daa183425c81410d6615cc45f88fd0ee615b42ac457389f61dca0a0c4b9093e05043b943cd8a72105a0a0c4fb0ada22fc69888fd079a0f3c0a085588acf0b341f5835501560d541f3c0e313de0f9c6bb8c6a8aa302ac69b401b8c3e1cd400d877289b30fac233876b1f61006e30f873507f2006c232c7750cd506060c1818107bd0d7e1f58567034a340c25e401b89721c1426184870e421c142618487077612e423b86d50da6127c00d88dd113e16e438387090d6a1acc43d8573095e1a5c08485610ea60daa00dc01b0c3e1cd43cb881d11ba1c142618355097216e423b86d50c1a127c26c86cb049a01d41af846489b3237444f87050986121c1dd84b90b7211dc36a860d093e1aec47d8c3509b215441b582db05b20fc226cc4b9098616e424383bb113e23ec46e83550ab61364698401b8042121c23b87050986187c39a86d50da6183425c849f0d9e1dd425f87730cd60eec3cf87a50ad61ca444f88dd103a21ec00d86bb11f637b42ad846709b20d8c1bb8edb07d523ee3a9855706d5006e3658559049a140400d487b8e0e1c24359855d0212041c1ef479f8eea1dcc25f83750f3e11967b484648fcf237444f8c35020e492a232c4c3090e19ac1dd86d50da6183425c849f07d60b342328729113e0d8c85b86b50a9e34c2394c4c3090e19ac39084b888cb0eec232872192ea241a232c2cd113e23741b190b708ca093428088128e0b187c3b7873489b319ac16c80f487c323741f0848b0ab10f8646e88e30f3a0b6440943dd8aee0852046c09b011a038a0acc7291c2a13440ac408d87ba1ca4046845f267614da0acc6210d0a4764390409b94ba0fac0ac809b0e0a29943bd8a5b0fc21c6c52e83e10f861a3c27b876f024a1d0c3a58a6f0ed6296436782b711f50f863828a6501361dec38d83eb14be136451e86830fce252470a8caf08be0f74158933f07c11f9e3bd8a5b0eee29741f5812112a62f1409e89aa89b3297c04d870514ca1dec52d877714ba0fac3b7812514de1dac26c8a6703be3edc33e8b4489b31f84092877b0e3648ac2e8932119ae14c2041c4d901051c1604d871b07d614fc7778a5e81371ddc04d41598faa26aa04dc09b14ce1dec3b78a6b07d629a43388a5d14de1f9c3ea8db9168a322a04dca6914ba0fac4c6809d0eee29ac3bd8a5b14021dbc53787e70faa36e404d8a611462297c33b87611792254c4a8895d0af615f45e28b39100a3edc36c84af02b11c0e30982910e09097e30987031731056643d88430bc2297451a8d3b030e01dc15f815880df1a7416392410e8a097c0e9806e84bf0abc12f4a3594ba35ac8068a5894634b9c601409b94de36e41f58a5d0faa296c3bb8a6b0c2602742bb8457042a33ac33c8677147a026c52f4a0194020fac52e8a650fb2296c04e8a6f06e6085433b853b14be34a45304a2f91ba1a544a28a2385ae0fc40b04a018dde137a4f1c06d14d1137e53283eb0a7614fc26f497183da25c458a445789f63cf47ad432f962e119c19784bc850f03a459189e31a6908fe1669140838b010c22b804709ee114c163823f050e07143a380cb168e09924f9c6910406288a4f7c0990562038a4eac7d90ed624863ee8de48f0706342c986008c6b18d48d74001859e00020b0c75302c11046342841086371f5418d45e9909e4a922d7c5e9220915162a285ae8bbf15143c145b18a8a177a24ac5450b6112462a284948107151424840658106019208fc11f00c9045e08b80648b33166403241138226019208ec11d00c9165e2cb80648bb3176403245c98b9201922e3c5c700c9))) (q (q (ReplayFast.packedGroup 6 0x287a139c425090e119c24f84c30b3a09bc4dd888b0611027e3b9866b090e01bc1f583770ed6119c1da80ab003e0fe423b849f0d9e13ec1cd829707d2184c3bc83710e2a08fc45f8f2f1246221c06088a103e207bc04f8363035e09cc35a83030da6189c4c984750ca2112432c430398460f2214bc39b042e007c1fc84fb0cd6121c03783eb06ee1dac23383b5015611dc24f86450ede130c2078df10ac622fc7978975110e228404f836304e60a5c3698302881f19ac243806f07d60ddc23383b5015611dc3b386b9196a0d8c0d78e2511410e6e00f83f909f619ac243806f07d60ddc23383b5015611dc25e820104fe0fa465a81af013e221c44e927f0ac509fe3099146840312f41fc84fb0cd6121c1bb846707921d9c872406f88ce19ac24383b50156007c1fc801b08ee127c367806f0e6a0f243b387e50ede1dcc36986d5098613ec45f88e3117a22844bb8893122a23a418183750f4a15ac2d281d1097a0cbc1008b5303c60e6c0d7827f1d26105c27b868f0e990e6e27d82fd017a14746008c530e7d07461fc82c703a230fc17e875719790c0e1b283630212041c35a824b08ea1ed42e0865880df19ac00f83f908ee1b3c0378eb50606309425e406f83aa12f4335801f07f211dc037830388ce121c1da83e90e46184c8a38cc909f625dc04e8773098616744dd406f803601bc0e0c313082d01be00f81d500362fac03786cf1a0a1a140e7846308721d043f090c70bbe064e2e3853080df1a14632401f80361b3c181806f003e1a1475a819123b2073c0679018803f01bc181801b0d9e007c055819303ae073c7eb846d0331064e612868707360e74488401f88ee01bc367801b08ce0c0c12c8425090e007c20b81930cd60df46128467076a0fa425e832f0e4619ec0f6889316aa227c85d419387d2121c20b8467184a12f4197867b03da1dec1f4846708ee130c35687b716a901be23b86cf0036119c1818259084a1b5c36c84870c3e127c1f586a70ed60b2c0c984c3013a1f843bd866b07560ed40228893081e287c0d78eb507d21c8c6b484bd03de1a7403781c10c8601a4429812709c9103e335849f110e22741b28363020e1ae4126889b0ff20dc20c9c46705961b6430f849f0d9e0f0448287cb002e237c13781af0326332475a83e919462d2c09883bf8382214444d4259890e1dbc2d090ad0eea130c2908e47086e0bd40a5800f134a32d412c83eb097a0fa433791548607007c00d86cf0e6a08363b784c3215a168429080a18eea168429280bd01aa19ac1ba84670ed635e426c843b110e103459c8a04803f006c367801f0e6a0f243f285a1215a1dd427b85210a4a052c33584310852057c0078cd3263609f4140848707d6032c25e81ad0e9a1d2432e8786803f28c400dc0a10986006c108801f041a1b3c1814143963610bc58d8f69096e151486d8143039e1772181c09d09720f243b784250ae2121c1df8d130ef60c0c34e81911abe431c84991f4877f02741e4876f0ef60efc34e81911abe038491c92f70a610efe25c84250ae2121c335837d004212f44c783eb034a301c0d789f116e2097e59190811a69084605084c30422006c00f80a10986083412f83c9081e0fac23b80a109860274106801f00360f241df8413088b0d048d384ba88270fac4c283c8877f1b6425c83f909f6008424383e90c26127c46c88e308ae236c449837507220ab4939846707f215b427d849f097a0cbc0f684e7077a0efc32c87e31cf5103e25c869b082e14e41fc425f813a0fe4010848708ee0fa4309838d08ad083600d83c90142130c367820d0d0a3ad44a4871b0c76385420784d104bd103e50a8747045a0762106c01b0792028426186cf05be02340acc6210d0a3ad44a4871b0c76073c1068e1502b248443a3825f88e2392a050c01b0792097c05082ef87f212e429c89ff082d097e00f80a1081e101c00f80a10f6e0fa41fc84770f4e12e401082ef04bd103e23b83e907f212e427d85b900423882177c4bf0ee613ec710425f884a15fc3b24037853200da0c8c42f0c75057634591e28143006c1e48477090e0084050842503220fa43db841312ee25d46648cc5113e1dd4335815d133616a42d583eb134a01e20aec15d0a0a105a0aec613093e2ffc7b4866f07d6194464c825f088611140ae8b2308cd0646050842500360f2400f8775206a1b3c0c885a70b5232d4342827f0f2e46b20c8c7a70ee606442928b231a6a03a423680cb08be35fc1f285b083231dcc25f84870cd6047c1f583770776008425c84670ed627ec50c897503c6227c1b182470a4a11b42908bff1b4e032a08fc0d513361492082c7750849028600d801f097211dc24f86cf0db21b5c050856b0f1215c42c184c9105a214401084870a0e11dc1e4849f020a0fac20783e90c26104c4bb8975111622fc022866b194a005c17782eb08ce06bc0d28b7103820644065811f0c29103e68987a70f0a10f428986851d6a46b413f891e814311dc36b86d90042121c00d83c90a0e007c25c849f0d9e04141f586a71ada25a44b1888b173e103c25e869d08260fa42898eb5134a18ec0d781c9024e10bc17780a11dfa1322209c9bb1b260f042b7440f890e35b44b18b9f093e069446a8c070ade06bc6c98eb507d1041668984170f4e1e1421e848708ee33b408284bd07d21edc33d898f08ce) (ReplayFast.packedGroup 6 0x2474401851d017a03a424380fd18e60d041f541d1838207442f88d3483a307042d286f70fca1d341618be0839b03d41f485a10b4a1bdc3f28d050826174c18e41c181ea0fa42d286f70b421f940e08cb50d0a057468281cd0826174c7a841c18eea02ac07a83e90b2216841fc84fb0b4a1bdc2b587e50d5e006c1e48767117a2454474820107d60e940e884bd083e0702100c3f909f602ac3578767117a221c45f892f0792119c335801b093e0b7c268876b1d76080437f826502a601aa100c6f70fca1d14163820089a319bc3488edf097912fe039873312bd03d624387010c2616442d083f909f61694130856b0d5e006c24f84bf117e228449786c32416122c3ba866b07760f8412685c301e912fe3ba87010c2616442d083f90b4a09842b5849f0cd602ac24283e0891b105c1e486730d5e006c3098f0f082a14843ab44898c52240a07ac66b08ee006c362824b0d86127c035848901ea0dec487876888e31b2436287070919112644f8e630af6140c2a784c90dbe0dae126836a887315dc89a43d187a21c340f88ba0881710845938bd2876f33d420343a3808a39821d0c7f91e0e1b7a19cc9c706710d162da83399976425218ec5f10a5d0abe4e390c085471dfc335428180fe01a211dc03f1b4508de2cc8524846b1cac9154101808e1a8c241407f80c644da037c2df0672202a00fc77b1539006e23b801f00de01fc0bb86cf0036062421286d9020234d2119c4070cd504060c4842507d2121c1808477093e16d42e689c70b8e130c2ce87b71b2625dc4ba8cc5178a237411883f90ef213ec2bb926d0eca1e742ac83d70202486c0ce82a3055e422433785f6846328c4236825e831311dc3b784c30f6e34d43b784c3090e1dd433583bb07d216d43da897712ea33140c481ff8b960c820c4c7e50ee61dd4335876f09861e943bc82cd07d6003c3ac87410cde3c0464c417780de006c39a81770b9613bc3f285fe82ef1b3c037873500361f943d2801f0ede01fc0ff90a70e5a062400783a509ea1d243a182c9047608cc47781770639062603f86cf00361cd43f2806f0f4a07fc00f876f0e5a08c41908188846313dc3a4874305021aa4164418980fe007c00d873503fe429c367806f0fca1e943ab83a3046a06243ba8d7883130a0403487d70312052c11782311e7508d6367801b00fe1cd403787e50f4a1d5c1d1801f0ede07fc85384d50fae08d411b80e483ff01fc00f801b0e6a1b3c03787e50f4a0d141d0875703fe0e8e3f283c907d2121c25e83b70e820e8c007866b0eda0faa1d0c7e509ee40cc20587e509ee40cc1529082868b007c00d873500fe01bc36783218fca1e94723852102962c8c60c815f09ee11cc901431580ca04642ef423d8d0a212c105c2651a06371485384ef23121d1a03fc07f0e6a007c00d884b060507662898eb5050a334c80c4147a14e099478c407f80361b3c03f83f9003e01bc3f287a501161dd4040c5211096429c132830313ea3c6476a89ef1af101fe2b9806f0d9e006c3f287a5003e191404083a1050a0e94140866b196a0fac1e4876701f612f403f8691068a08f207dcdf5090d020628386cf00de006c3f287a5011611dc00f8375010213dc27a841700d20e8c0078147029619ac1f582cd01f6082c25e81a51d1e0f243428cb51a0a0764660420b868a361c1f98d0281f713dc10580fb20720c8207dc31501f5082e1928203206d0206367806f00361f9400f820b0e921d34132865d02da18140bd808084171b3c00d87e500de1e94045820b058a3fa4853420b8d9e006c3f2806f003e47e416487372066082c2ff903f1e31022e04584ef0e3a1d243a182810d220b221f0c4fb07761ed44ba88dd0aea0f82037c01b003e01cc037440f86823b3a13cc0e9189501be2b5801f00361b3c03785f30be209e42c685a10b3e3f5c39a8491081d104e34291a11d69103e21285b5090e11dc2e689c70b9e130c2ce82c306061d243a683e90f6e0abc159866f0c26364c4bb8975198a2f14328891308860fac70b8533251e038213cc01b00de17c42f985b50ad6007c36783f90b8e17344e385cf09f640cc13c85a50586102e3a482b3210509e636790330986007c23b8735084a167418183e90f6e364c3b2897524360abc13c43bf9bfe217a1cdc06700c61252181c68513e904162c7859300d101be69a801f80de101c0378105077e0c0c261801f07f215dc23b81df0f0a13ec0378355093e1b3c24386ad0b3a0cbc1cd87b70d66341420a840b055a365c1c8896916ee23b4098851c88171c24407897f0b8646621cdc7850b3a1ab424384c30aee1b6427d8467093e1b3c1cd8b210f5e0fa41c8897712ea341415688ed1992237434a8415107214741b383f11ea90efe18184c303be007c1fc84fb08ce11dc24f86cf077e1edc358862107d6218c24343bf83be0c0c261801f07f215dc3c286cf077e1884356859d0d4e2c821dfc303003e0fe42bb84fb00de0d5423b83e90737130c36c878508ce127c24386ad0b3a2c843d7839112ea0ab441c8a2e86071dec0374297814a1472139c51d0816264a089c1130ad1027e3b784c280df01bc3b583eb08ce19ac24383b5003e0fe423b809f0e6a109430f8045116625d4139809d09f6011444986d90c3e0ddc23383b5093e0e9c0f1894907d21c8c30981ef0ac608fc44380c1077e)) (q (ReplayFast.packedGroup 6 0x206007800d0d4a1dd42d0893b0f8a027c24383eb0792006c335876718e612f40dc90ad041a022c04041b98d22133c2d08e470a4205140dc8609081a1cc4331409f801a1a943ba85a10f8a027c856808b0436020400a421b801a1a9404f87c5215a022c1ba85a1001e1dd449d87cf14e22be4583867d0c1a02042908a89082a0abc5038a0b1e5501ce0398014813f003426786a500f3034c723400d8ede0034650877100f2130c00783eb090e006c23b87750cd60b341dd809f07d21edc68486131d4e46144bb88bf0aae1dca04fc0790eea19ac261800f07d6121c006809f0ee6086c193876b066a2c7c25e421b897216e41f586ef0a2632d434281af188e13e41dd8377059a0ba44528887056e2e7c22d874682bb0b341c0813105d501e63b78079001a1bbc0ae8d131541057603c809f166d01e600686ef1a261dd413d815d013e1dcc875800d0dde003c04f87d900f2221c4a8876110ea19bc72b8c7e80f3003c04f800d00f216e45cf87ea80f31f6410d8a9312360ddc03c87610d3a254c4a88889173e0ba42a781af0dd50a3e16787b882bb003c04f800d206a1bbc289868503221dd443a800302ba357c4d285a71c5d09ee00686ef001e027c26f41e1821246ea0d8c2c5238505be1bb82cd1112227c6f588e318fe0bac85b83630a06041c0ca8799105e329205bc1b50ff21e6443e882f1a76060c65240a185221eaa006c76f02de1dd40068af9001e4a8c4278a71153e2acc1bb809f016e254c44482eb017a130c63f81b5045609ec10b8aef138214942cb8d49053500363ba816f013e003c283800d090e0fac1e4866b09720eec3b985b90f6225dc445894b097a4c0c3b580a0801b1dd40b7800f013e1f643b982c3001a2aa4545800303c225dc3ff87610ce206c20f0d30313bd0036007809f02de1dd43b982c3001a1f6428381e112ee25d44be888b0ffe227c4028b910ec20c8c16683bb06ee31fc85b837905d60d8c0ca810b051e3b9441488690d42398c78d4323952a37f43388a4100da2a5a0f0c00f013e05bc3ba877305860c8c4ef8e7d0ee207821d4c443060900363ec8a6714b6003400189770ffe1d8433889e286471f645728a93104225dc3ff87610ce20c866a48ae685871f642da85b9165a086c5538ae51526299405c8ae70ce2182c3b08953113e238c2aa90b6836301b4555417b80f637ea0b7c09f02de43ac261416f8eea003c04f87730642121c20b83eb079219ac25c816f064e1dac19a84bd1ffa2c8c0748d3507d2110c26e85b1120e19cc305817b12ee3344191416f801e0fac33582cd090e0ddc04f84b90a0e028459180e91a6a13742d8816f236e02f41758887173e241a050c5b9090e19ac1dd83eb06ee277c23380a112ee25d44be921919921f9c40280a305863b0c0d84321813e1234283800f013e1dd43b984090fb20ea4190842914be2a34809890712ee3ff43ff852b247e1d82214c00f013e1dd43b987d9075214fc19044098fb20ea41908ceb093a277c4bb897512fa222c66487ff113e2014246876110ea14fc1d68a5f157629dc10b822b06ee42dc1bc82eb1dca368420482be87531f642dc89a904362a9c5728a9314ca02e417c83770ec2254c4a8895d113e2e7c402836506f20fdc08585550fee1fbc6f84321954e2a4c4f282f995ca19f455c40b981722a9a091caa7185e29f2050c48709b2119c88b8886813f027c0398e470b4228ac7d18bdd064101ce2d085211c8e1dd4591807301a6103423084cf010242b204fc76f0b42003c04f87e50eea048c27b8609031a062c26790ad0a420ea46a8827d050a10a472384d30e92032c60281ac813f16843b8809f08ce130c23b85250a42034c26790ad04b2028204fc00f0eea33ac3b585a10a4a02f406984cf215a0dd404f8a71158a2d5c337867d24022be204fc5a10a4a034c26790ad0eea003c1d4827d05ea0dd405e849d0ee233ac3b5809f08da2ffc65a80cb0cde06b45ab81e3089a296204fc00f0eea168429280d3099e42b46bc85210ed610ec04f840d14ce296452f8a5b0a6619f406d87611676388a04fc775001e33ac3f2876b017a034c26790ad06ea35445ab82eb0cde221c3a28b9f0dfe360a007c7a3013e13bc00740b995de0eec549409f8ee21dbc26a809f05f21e1406a8edb1c8e231c7d78ca1035e3da42cb85a70396149c20a84290aa2431c5c68ff3074a15cc57c80b91ed62cec05b45739fe635345dc9009214515463ba849c8a9f07848428ae889eb1d4c2af44d58ede3da44cd85a70b2e168404f82f901aa3b6c26a83ad0eea13d43b0849d12a22e7c5dc8e6c89eb2bbc5538ae514fa292c549889108f90e965778aa71dd6255453e41e18b72452208fc0d503c1027e04f8f690b4e0e9476d409f8ee2027c49a84b91ed2165c233848712ca25dc48c85a7074a047c3b3801b07922c6c20a8631035e3eba277c5a91ed1139e5ef802085f3035419382fb05f20a142d3852489ab0e9417f44d1866243ba246c4871ca62a9a197c32f1632121a1f0c9f7165e2c3218ec5b91a650b0e1b380c4840316ec34b404d8d5e006c24f86c3009a1b120e8c4670aa219aa0e6c0f50fca123484d85b518a107061dd87b507c225d4124881d241503d6357801b0ad616442d083f909f603d41f487750cd607040e683c90ece0744348868f097a269c20b8757083e) (ReplayFast.packedGroup 6 0x31fa07ac7cf227a2a5c53488150f5e0a541bc400f80d61f94006800f15aa0744377853d01ea096456241d1801e003456a8ab300d62be40e88b010eea2a7c0908a7105ea295c3b6850b00310746007800d15aa01ac07ac53d14562b12007c06b0fca003400786ef01ea0744551853d1542096627b869b04f107463f2800f0dde1dcc03580f50eea00343e7825903a213ec29e844d04da19bc14d8313077634244ba897d100a0c8c19a84f704f3316c3a692df055209e4853433594be21dc3098df0864729a455e837909ee0adc3a64313952e220c69a823d138e090c520426d8f9e09fc3e7895912a2249c5cf8d0904d90a6e3e7828792a22e7c242914884db1f3c54c8a97137632641d981e3210509663e7806b001e03d43ba86ef0fca00345478acd23d20eec5ce897712fa1ffc402823d148e1d6453089d506f21d8415b8677187e2ad211ec33b095503d6377823d1969003e035800d001e353407a877504b22a8c5568aa915562a2c27d8671024229746f889231cbd09663ba80f5001e01ac00687cf03a20964136827b9fe62c94932426d89f61f3c6a6826d04fe254c13d8a6b1be22a6213fc9d50ec109ee4ac89271cbd09b653488ff152e49743b0425995962b348f4867113aa345c5ce41d1824201aa0e6c3db1fe504860718341050d03d60ec806a804719c474e400f80d600343ba8773145603d48c78a2b06021f3c00784fb1ffa0eb4090895312a2227c5cf802315e62a5453391071a120ddc1668df10d7e0d8a011c88909f64984011860d0ac63b42007c7cf13422b3c5658a8f14c22ad430683bb13aa19f43b0800f12a61c1c3848889113e37c463f90b7036a1b9a07ac06b0eea09b435d40b1852a04a2035c7710162119c356800d07f2130c243849f003611dc0e686ef0eea09ec33580ab0ee613ec07a83e90f6e184c13f81d106e222fc25e85c3110e24bc612806b1d760faa07ac00d07f21f9437780f50ee613ec3d283750eea19ac243849f196a09640d783eb1a8a221c44e88b90ac607846c283630c36186408582490d8224b42e087f4839b02c423b8467001a0fe4261829b07d21dd433580ab0ee613ec3bc897503990a6e058800d0eea02ac14d877286171c1c3dd429b8ece11dc1fc84fb117a24541e4801b0626105c6ba841f0cde0a6c25e40b18ee202c2155c7cf173e2ce40848d8317b64b0c4c5913b061619a40f7864f0c9a192c5c0830682131f3c5cf8b3925860aaa058c00d0eea127419a877302122acc56a8a89160e2a7c580833109f60b4c13f8613117a1d5452b8f2f0162221c45181ef05ea187c3ac8a7106ee31fc0f0823f06c6068c124866d10650bd60068ad50fca14f456284f70d52010c0238451038e120c21f8c6105e9042619a87730eea1274006832304f6042453a8a7915062a043e784fb0c2626ec4bb87ff117e1d8467586790eb228fa084c015064609ec37783350ee61dd424e87e50bc200343e7843319d610a43b0866f021213ec29e844d199a360c4bb888b117e192431e8e13152d113637f8c5b19f904264d08acf151e2b3453091e921ba0ddc7538ccd12ee328c0838109021607bc1d0884488671f3c191827b0dde0cd43b987750eb210a43b0866f0df644a2214c7cf093a254c4a88b9f16724b0c6c1803b23190c8e19a8775093a00341918a7514fe29e45418a810f9e19c474e89bb088625dc3ff8761065e14f40218a7686470c8c198801486470cd46a68775093a00343b980150f9e10a44f4853d0ec213ec7348323151910a624e895312a22e7c86e8d8309f644e48c643358eea12743f2800d0ee60cd45598ad515122c1c54f84fb08520dac57c4429866218340588f2f01b6078c29e8ac50d1e11646e185cf22d50cd63f2800d066a0dae37786851a0a311c60e82af0ba6317a120cb9f1672360c120830a866f2b2c23e867d148e2ad404acb2d012a027a19ac773001a0c4c00a82c30f9e0cc419a87610cde0eb414dcc4705350cd619887cf0c8a254c4a88b9f1672360c4ef8bdb25860cd43a88f5f102a18348084335866a13ec47182d311050cd644f8acf151e1c24169866911c62e042aa836a85eb35e437a42c59f72299a161ca770a7a29e214dca0b055d09ee3b58759065d09663ac8bea84370c9c3b58e03065d08361988a770cfa29fa0ffc98109761be421988c083b3171c69a41b9808e28420c4cfe507ae2f820a5c1a50fba12f2078c3fb0fda0fda04fc459244e271c596408b87ae1ccc392845f18822e12040c3311ad101e652287dd14ed01ce2f089b6801f2e7453c89770ffe1d8419d8337148e0f6c530400d8ee201cc3b7800d0f8a003c352877509ee168429085250c12034c07884e7099e354429984730e9901ce3b7800d0d4a168403986ef215a01e423b825908ce07640c44079801a1a942d086ef215a01e400a81d9011501e6007800d0d4a1dd437790ad1af20dd42d087cf14e2213c95180791c8e02f40a582eb134a221c59c808b1ed501e600686a50eea1bbc8568cb505ea391a039c00d0d4a1684040807300f2022c106407980f2133a045c1ff1a6901ce045800d00e61a92045c00d1276020449b800f0d4a1dd42d087cf14e2213c5838a9f25460ddc04590ad1af2391c05e852105d610ec20688870a662c8c59c80db19222a22045caf90b421b3c72380bd0a420bac20a917d1119))))) (q (q (q (ReplayFast.packedGroup 6 0x11497f81b31e1622b454f84750fe6238c16582d11512233c0c48f2b0c5d07ce4ea82730f8e2de44a9895912a21ffc48b8bc525fe249c5cf8b39184e3c2c45683a504b2182c5b08cf9182e1394412887310b64c540f98cb30886010c5214259949e2c9454089cb155503760068b0d15fe1674006860b0ce226f44ea876112a625644a8891725fe249c5cf8b39182e096447184fb09fe13f42e38d35150e4c5406e4259801a182c60b82cb04b22a1c0748ab12586064a12cc2cb04b2085c1d4804284b3003430589bd14aa43ec12c42c5801a299c5388273058a29a453787c7131a10a43b58a5916f20f444a98951178a2d845cf84330efa3d6c7e2827514ba365c3f88474886700345e2891714de1f1c162919314ce077c32f85150c5510a60068a69058a464c5388a67131a29bc07481930fba297449083618aee1f1c5bc86b712a625644a886dd178a249c5cf8c172586365c4394273801a0d8424f842507920fac1fc8429013a1ddc3bd804f0aee13ec00d84770ece19ac20b875707061e444b4896b123223b4318862b0a3a06d40de846b08d2030405f83f1095209ca214c00d06c20fe41f583c9084a35242148467059610cc3488da306f600fc00d87670326167421c44338792352421484bd084f003423384c3084a127c2134429801a105c212849f1ffa03a425e81930d0215dc2ce8979090d109e35688f3090d0d86006836101361dec38d842715a62a3c0228893201a17346578a790a620ecc288442786c2013c04d871b0ef60a0c29e8883201a1734657804514ee14c41d988930a210a0e0068c0e809f1f8438d87770d1e13dc027874b0e861744141859b0bfd0d8600685e106c226845308acb15aa2b4c4ea87c71a922ad433e836b96f2254c1708045159e1dfc5474361801a0dac1b089d50a7a35241bd8ac315762b144ce8a45074b1f1c33f81bb0cce254c48b8bc511124bfc78588ad1eea4c0423a88cf17e90dee3898691243e345419c436b801a0d8429e8d4915862aec43b8ac503be18343e38a27148a1a447fe8da314ee00fc165843903250d8629e8d4914bd0d7e33e8ab4867f171c5964335801a2aa457b81df165d050633a868102820fa2191c7cd0b7a1c1c69943139a9227120e0c31314e101d628085030eba1b9c1f881c100e90c4e52d87cd0005083e4f7820f01310bd654a8a8f18f62a32108c06d1575080633b8ab481bb20cc34b80dd125107fe0da82e8838737ac5ca88e2838316dc100400d8ede00320d0c33f11ed025e59a809682df00e4198826c815f1a9416c853b024501de3898c7c801b1dc4006404d83060dec1fb400f87a626da006c00f0d4a0034026861f02de127c24384b909860fe4108847705de14e41f487b7082e184c3b985b90ada13ec74481c3038238844bb897512f64c0c1af88ed11ba207448581ff015e15642ba8b110d8a0fac24581a1051e21bc3ae883d0a3a207c03b869e82df013400786a5001a1dcc0b789c520be43dc1a180e913fe07fc3ec82f50a762a9c5258eeb15ce08f433c89591a66249c2da92eb14250bd65648a4723d22b3433c831c82df1dcc02686ef001e00344e2905f21ee27fc18989a115462b348438a7905b20bd44a68b49078225d4523816f19722982189c6a50a7613ec5538a7d1dd62b9c1e089550f5e184c33c8977149622fc65c82cb09bd0bd682f89c513fe43dc35289a115922a8c8f48acd210e29e416c85b9129a255433c83c112ee25d44be8a471116332440e88051972137c4c182cb1ae6277474f81ef0a062e041f8886d20f90b665648aa312ca29e214dc679148d06a679a8958809b003c006804d09720fe410884770ece0f243b98539082e003c25c84c30b721a940e19303097a39f41f4867506c23a241f581a912ed070e00784b9001a0fe427d84c30b721a942338ded08c903ee7fe8002809b003c006804d20bd01ae16c89ef0d950136007800d04da003c00690a10386003c006804d01f614ec0e1800f0d4a003423e806b14960a6c1a18a7c853742fc03682f881f71a9423e8ac901f6291c14d834314f1070e007800d04da003c026800d21ee003c3528951173e364c17a853b15ce003c3528951173e30bc00681c314f90bd64a88b9f001e1a946c98c2f001a2b340e18a7881f71a945658acd23d219c46998955067603ec53c429b985e25dc3ff853f08fa2ad40368a46809b003c352800d0ee616e4026806b12a22e7c3ba854e80d72b945738671154e1a9423e806a809b1dcc2dc800f15ca00345748aa70b6a1a94026829b14fa0bd44a88b9f1a121dd454942f588fa0bd214dc3c106621ebc4bb87ff053501362dc8ae5154e170c2e086a50e12195c33488cd0386013453e42f59ffa292a026c645159226a417a847d009a292a17ac4fb0c1a254c4ad88e3000a106c24588270a7a109a16cc09901d2078c411853685531b546ab862c85371d8433787bc805700ac01380291eba263213cc6ad0f5d09b67578aa281f70d0c523406b874a0d0c525404d80da2712007c771001a003c1fc84c3090e01ac07d83e90f6e1dcc3ba866b090a013207dc00f08ee00341fc806b0fca1dcc27d87750cd604847fe83eb097a03ec1b583c8809b13ec23b86130776006c24f81c11a621ed42bc82d905b625d440e804c81f7183407d400f8ee2003a12ccb330ca5074616683771e3e) (q (ReplayFast.packedGroup 6 0x1d844a98bc518761394440885b12a22ce45cf8959100222245218001065a00ba053c00d000a01bc28389bd1062295487d8ab10ec20c5c4a9895112b60d5448b888911ba2e7c48592c3033e029c0ce800b030604e42dc81c0833f014c25284a7094218bc7ae874f0c22183c7aa855f107a029436f40a7801a1b54974400b801a1d844a88b9f25862574402895311ba222448b89bd001606741c589af19620ba431780a7025604c43a982cf09ea0fdc2ad8401078617044f0419d801a4b0c4de886708ea203c982897e801700344de8139001500be36e876112a62f1461d86db09ca220416084c910b612bc368895116722e7c4ac8801111206ec0008225005e4c540f287890d2e1fe42e087fc800306ec14982c1044a00040fb413b8efe290209cc13902760bc2005c4890b1500160cf8a67000a002c33e806d14bd027e27b8691008e071424184310501002e0068a6f0ec2254c5e2827321aa0a82002c00d033e085c0058a5914e2299c4c68a6f14ba067433e8a5f03ea09644bb897519922f1440e8e3b001243544388eab0f160034537857d131a15ec264880714ca29ac77980050dfe027a002c6c50d863ca424580051eb1096652e8a5914e24b3c61741f5801a299c33e8a5f14de3aac0ef419d801a456c52e8a5914e2263453786450ec2254c4a88bc5173e2ce471d8c2f0f5e00242da885b0a62036c7e0830d053e06740fa419f801a067c51e827704b216b4150c40714b509660068a6f14ce37f44a98bc50f1a19fc7398917131a01bc28385e104b21df47794277801a29bc139c77d03bd067e0068a67147a37f44a88b9f12a62f1448b867f001629c44c68a6f0c8a29748ad8e3b033e4b0c01a8bdb168235241578a5f051a205432c860d17a611d20e0c2a10a7e09da0cbc77f14b5002e533800b0cfa39f452f400b801a29745388a67131a29bc3b0895312a2245c5e2881d1c76070410b870f14d63bcc0ef865f1f52323c5cb813b08ea22a4468800b032e065445e84710a9a1b220e0ca5d14e2299c322827314ca0704203819f801a1d844a88b9f14ca12044ad890b12a62f1453783730b720c745dc879517920a840bd83ef033d09ce006876112a62f144a88a7114ce29bc1398e730f1a36e4203800d027629bc6dc8a5d1c762e7c4c6857b08ea00d442590a7051a25fc3bf8a6a84e700345378a670ec225440ef86d104e61df21b0c4f70d1e2e4a139cb9f14ba29c432292c3006a212c853828d0efe20541dd8a5a84b304ec3168b9704e21f6a0c9c4fb038501be006806f032610941f583f90c3a121c049801b0ece096404e85e7087109660068193090e01bc25c842507d60fe430e857f1a3625a44b18b9f1232024c00d83c9098609641f487b70a7213a413c8417260612f212cc19300de159c1fc419380de271403787d9001a01bc0c98ac914c22b2c56987d304b22b5404e87771a9215c40ef8661159909660068ad315921f4c4d08d49159a19c43b0895312b225445e28927173e3c2c6da844f10e61204551419380de4274006806f1de2187429d826d15da0e340c98aef013a35242bb8ae70ce22f220c9c00d0a7626a4576826d0c3a0e94525806d06862b9c01c860b05960ca400b406f80de0fac0c9814b0ed5064e139806f0792064c00683eb0eee179c00d842507f2027427d83e90c161a9c79e80108327003403783c904e60fa430583f907d6109424f8259082e19cc2ce848706c20b2c23387dd01d2064c25e857712f10966139806f07920fa430583f904b20d8600683eb084a167424386a706520bac8ef88870a1222f2194c5170a1a3cf468d425980de09cc1f483c904b219d425e83eb0596119c16682e5831219aa12cc3eb05a20b3c23183f9093e178412c841b0d4223c42a14259801a0fac166866b0ea60fa430583f9084a0964172862b123a200c28e82e78aee101a172c3eb059a0b8e33582c58efe006a12cc00d084a145c17282e3192625a42ce878e81830e542c380c123bd08fe38682e680df0034139806f14c22b2c5698acd0ce2096411f8ad513aa1dec441804512a61d843ea8aa2847f2b3453089d5047d0966006806f159609cc566867115a6298427b89d5047e2b543f0877b255a2a3c2b58215154508fe006867115a626842f087c706d501be006827300de027404d877709f6353411f8af70aee077c16288bf12d21e441c18258858b026c16682598ef62a5211fc27300de1ddc6a6809d09f6026c12c92650506077c806877b0ed633ac4418f0f0706146411f4259801a01bc3bb809d09ee1f842e6877b18a2181c1cd859b201a062c87380dd825e40cc853406f80de0e64006806f15ee2be43e3827315e226b416280dd1fe62aa412c8893164a29fc430827f8a1a005a12cc00d15ee2f14022833503e71dfc54a40dd801a2bdc3e389ad13aa2de44a987ff178a037453f89cb155103760068af701d22aa4936819280df0374141806f0f8e2c3a037c273058a0374932828303e609fc4a9895912a201144938b9f167214f44418ac5178a22b47859265122e309c3058c1710e64c5453b80e90312064c0378361154107ce29e8abc81bb0b1413984f701ba07cc3378ff30ce219fc0238b25160226c412c84831502222c20a8aab143e0ca431386230a1a483a0f9c00d04e60b1406e89d503e62c04305859d13821d844a98917178a) (ReplayFast.packedGroup 6 0x305c67c8a3d12a6245c507895d100a263401586af06aa29746dc8b5107760ee45a082528057003400580010bc201bc283802b0b3a029a075c7f910f9029e0ef8d4d1fe6496c513895313120b84528402b83be00047f98a7114d229ac51e8f9b0f8e2de48308d3302d2254c4a881eb03ce245c5e2881d173e3fb44a1878d16ce1ebc1ac83d4801700342ce800d00022bfc30590fb14aa29bc7f985e100de141c92d89e712a625644a889171112249c5cf800b001a1abc57f8a5521f638642528a6f0e5e00344de80a71d46219a005c00d15fe245c70c84a50c162c3460b823f20f62c1469987af199e43a40b38bb71156002c40d4001801a00040158af70faa2aa2015c00d005600043bb859c80570034000861d0056000407587d5021e049400a410f800203ac3ea802b01361dec5568a8b1486255c5d18fa481d700ac1d7802b013600040068a550ef62a74558894b110e2ce45d880db01d2327c4e7402b801a1674000c02b04d200ac000809b001a2bdc3bd8a95008a254c3b0866f0cc9027e1668bac81130034087402b80560004505801c805700040158bed075900ae015808900021d844a98bc5013a1ddc0ef8d990ef6446a015c00100561f0c1d6402b8bc20224000809b00de141c3b08953122e2224022802b05c21ddc3bd8a9881130034000809b0e361ddc926809f24f21a44044816d01d5043e4a88563003d03ae006810f0eee2c143b0895312a2257448b8889100a18ac3168ba5036a007c00682170e3626f404e85630ff221f40758ac3156210741bb84c902ba34ea087c00d15da1c6c087816d8cfa03ac561410f801a007c006876112ba20144a9888912a22ac43bb8b050daa49e410b89bd013a0b342b183771cc60d2454382030f7d022638d8caf006a2ec4044920c813f0034000809b14aa027c00f80a78702217204fc77b001a26f43bb8b05249a279c36986d50c5220bc04d8a551bfa25440378507153a0b342b18ca5167900160068ab1153a3a540e84001813e029c5778e6d013e029c577846306ae003404f80a715de270457c8b0d00020014037850714ae205c0dd8dfd12a6245c5e28f0b1b6a3dd426488c504e63622053c00d013e2be45868001000a029c562867d0ec2254c0228407153d029e000833e813f0004053809f042209a204fc00d014e0004087809f087a35243488da30f7a117c365871f036104763488203023a09944f981b1214d04a65538a7d078209ba04fc4070bc201bc0028db9013e0dec0ef878d12d2258c4b787ff173e20143b0867d151a2a848a68abf208a342481d8bdb0e1204a208ec11d01de17641ec816d02f9043e0028001014e085c2038055801a2ac44de8a9d1d2a0b341bb88371a1220845ed810f06f20ee41fb8295120221e415f805100aa3a7c58e8262814f00340008005014e2bdc5268aa904ee2cbc4b4896f11161ffc4028761080e0882149c3c1061108865548a95220e0de41108c7e84ef00341398af6814f01bc000800504ee029c000800d04ee2bb46a48281801a392213bc06f000a141c2f0833f075a101c140827304ed0a060068317156109de3b08e7312a6245c5e2863316ba3c2c3c68a431eea1f02134cae51a9239da12cc7bd14161b2a108c691033f171c3de418f801a2bdc3b08953178a1e341c98951173e207473985830b0226b4191873d08de1b1c8bf40a784e6067c28387611ce6254c48b8bc50c663c2c3c68d49014e0e5440687db099206ec29f88c51b11029e2108f75149500060028001014e2be40c78ae50a7e08420c7caa906f60cd45e286251ffa29fa053c001014e063c1ab8aee831f003400286e5160e2704586806f0a0e178404f8ac50cfa1d841708952814f000400280a7031e1d84337867d04b224fc55c8aa10ae23ff46b691c114ed09662f0818f0ec219f40538001000a01bc283809f06f62a840ef8abf044b2cbc4b18b9f038207120c7c0a700020014037850712a62f14112818f0e1e35243bf8408844b17845e2806f0a0e027c1bd81df16ba26645508aad0cfa0b820facaa1139629da053c001001a2ac4053867d1a922b0a053c691014e06de2da87bc814f00343b08951173e34cc61786ff1a062a1a000c00d000a000457b8af9014e2aa45ae89690ffe1d840cfcd490759067602881b7057a285c17883fd05a2061c62c80c4814f003457b81df033a003457b81df149a09a40f94001800a000440b800d161a295c6fe8953122e1e845838269005f1dfc54f4001800a01bc283802f014e000433f867d075a067c2f08a4316ba25a44b187ff173e07d40e241f784c206f41c48fd71e4202f4646863083eb290c0e08eab0d190716478854083834b0c4bf880f07862da20cfca4b19ea1bfc77740018c8a141c3b08e7312a615c448b80450c660b840008a410efe2942000ce730afa1d844a989170c6615ec5e28f0b09ca220442d8475095e2cbc4a88b39173e256440088dd111206ec513800105261d3c4089315182a1a5c05285c11ef234ca053c00d005e00144f3924d15621dfc18b402f800a01bc28380a703be00bc0ceceab075900be36d86dd0c8a1d844a9895112ba1ffc48b8bc5111223740228b9f100a30ec01584e5095e11d44408843107200bc1c6826f1a364b0c1e185710d2e170469984c7033a061c69d419d837632c4174869f0ea61582017c6dd0db6))) (q (q (ReplayFast.packedGroup 6 0x25a44b18f1b117e227487e812b1949002e1c182cd0dba001c6da858312c6477c603889d02561bf2003c6dd188500060068001000e2bc45338af700161ddc0ef8aa90faa2cbc4b48cc90ffe1d8491f801317621dec80680db152a327c53f4013801a02743bb8a6715ee077c55487d5165e25a43ff832b1992222c5788ae50ae24c0c3bd811a801700340038af7211e2aa400585e115f21f1c0008af114ce26b4009919b1a9a2bcc0ef833512d6258c4b78931173e2014361898b1b260ee426286691036122c2a9828f1179004e006806f000e2bdc554800b0bc22be43e3800115e2141c009895312ea2de44c589370efa1fc40e24013801a001c57b8a67008a07ca005c00d000e2bdc57c87c700022bc45338ae51552423c005857112262f245e28ff3002648fa005c00d000e2bdc847800114ce00345728af715f21f1c578800b1fe648fc0098bc50efa0cd2009c00d15522b9457b87c712ea4c0c53f916f07822f32005c77d001a2bdc57c87c723362bcc0ef8d330b7e063a003c00d000201bc283800b000e027404d801316de2bfc57389b10ae21ddc6a6865f03be25a44b78e73144e1adc445880524ca215c1218a8105963394281850115560e34115802d143e1ecc09881b50431004e006800b0c3a003400387770c1619c404d809d0016000403785070ec2254c4ac895d122e22244938805184e004c5768b0501122e943a98ab1003e0e2c0c1870305d20ff40dd81b501d60afa00fc00d013a19c43b0860b0eee02244a98917160a2e944ae880512b2249c40e88dd1112007c338837718fe1c0c0da80750ff22c4436984c880272f140ef8d9905c22ba2003c00d001611e4000800715fe2b9c5348b0115560e340098ff324ca01444ba9303150245645e68c2e80a3003457f8bc5008a35b454b802f8ae2101a009c00d15fe2aac1c68ae71792148c3e88a4f0a562a02003c00d001611e4000806f0ce21d844a98917178a309c003802f1619001e00684790ce21d844a88b9f12b2249c4a98bc5122e182c0038a6f14ca29740b384810bf630a2003c00d08f204e45768ab1000e19c43b08951173e2564493823f0c16305c240865910f21a5c472866912ba20144a98889122e0144029838b030634ec0dd84e91c320ba4370828f07fe284a003c6710ec225445cf8959124e08fc3058c1709021a5c41589531112245c283800716e616cc1c440078ce21d844a88b9f12b2249c11f860b182e120434b882b12a6222428380ad000e031400940ad8ce21d844a88b9f12b2249c11f860b182e1a5c41586691672256c4a9850702ba1d4c6528b3d02d60f043d780ad1b6d05ae006816b150d057600684af122e238c16582d1051e2a1c4868419164612842218826800b003474a89bb000904e60ae86710ec2254c4448bc51b6a0e545538bc9032e06ec09c415d8ce21d844a98bc50c16245c0b38951173e256449387ff1852057455383c511290576338876112a62f14305891702ce25445cf8959124e30a402285bf0902364c0ae8aac836336bc0f8865a82db1b6c2c08e72812f160c2dc85010aba17bc247853f012d05ae72d83048057003457f8c170cd2216432b88d7160a41ec744847b1931006600682cd003d002e03780010016026c01586710eee00640ef877b1b72029c4a9876102d31f548068014814f2f14022878d0faa2a2a00cc00d00161f843bb806f0002026c0158671160a2ac400c85cd17621dec29780db153a110c1668377014e224c4918c9f17f62a1c0f187d6814f245c44482eb017a149429390190b3e105420682c713b610ec3678c3e803300345588777160a26f430586710136027452a80190ea614042e6877b0a5e2a742218e7f12960ddc50d8923110e1b4c36a8bfd113a206440986b506d100660068a551562026c00c801e8057003457f85e10a0e1ddc3f081df1556242459780a712d21ffc3b0866f24ca13dc98885d119fe181c16384ed214e05ac5d8400b801a00ac005800100de16740b486710ec2254c48b8bc5184e05b4017ca711566011401783e082db19c43b08953042e05b40cb8a5d008a101c54541978ce21d844a88b9f12b2249c11f895316c2182c48b8bc502ce25744028197073e0f145a084eb01e1065e338860b182e08fc614807b072222044cb8bc882db19c43b08951173e2564493860b047e254c5b08917178a059c2f085070276049452e8a8b05c21dfc5564169801a1674015800100de29a45808aab02d222cc4a9876124ca13dc0b6858d0b8e18040bf903b080e44f20b6c00d000216740158b0102d2254c3b0867d155622cc534838d12ea0ee4037816d0d5e1dfc07a416d8bc2141c0ef822515f505a60008a6915560e345e2804519162a5c3bf8afa82cf1b743c682710c5904ee3388b7912a22e7c4ac892712a61f1c08783871dd1043e5e287c7088219c43058c1716c221cc3ef89c8805700342ce800d00022bfc3388b0d005619c43b08951173e256449389530efa003455886af0c1619c460b823f113e222453792c300f621c43bf800480570034586876112b2249c83d91810679002e006859d0016043c015800124b6254c7f9804500de04ec5e280451112245c0dd81fb02bb1dfc545410f8056043c0cb412596f225445cf87c70fe211d41c88ee8821f002c53887c70002464c7f98a6916f225644938951173e) (ReplayFast.packedGroup 6 0x2d0c4a38eb8815327fc4e2402f8d4a00bc0a08003029e05ac26184b90cd6121c04980a8829f00bc82f86a50282000c01780010c3e053c0c08ae714ca03ac5498aa714960e3433c82e717910606000861f0d4a00bc0a0853b029d05c61788224829f298409589a115922b345518a47071a08f433c895312a225745e48bc5173e20142c185810bc617b44e68d93193624e20a0c02f0d4a05040b584c309720fe42bf84870126006c3db8c3907663f943564141805e417c017814115ce299455389a901d62b241a18a7d04fe234a0a0c02f0d4a14ec136834314c204ac4d08acd071a29e41e089050fa214b43258bc8825304ac0228a8e806f14ec095402f805e0fac25c84c30d4a121c01b866b0972130c0b5877f0153006c3db83b6806f05ac022897502e100be352803701522c040628aef14e22acc52b81fb071a19e40178bc881531a9401b8003015204a45738a6501d626a45538a4b047a25443ff8b9f1316101c4cf8f5282531a9401b8003015200040948761014219bc7e641298efe34a4352840712a22e7c2dc87c90f5902a652d801f1b722a2c4ca8a971526290433c823d1792254c4ac89510b0615c40538927173e262c4df877d153102863b0853f101a19e455e4037831e00040548b130002063c0548037010b0a0407540378002063c05490eb0002063c054814101421a9443a8037010a26a4094891b1ff502163bf814f0d9e101c2dc901d12ea02120a7c0a9086e10bc34e8d5f235a0b1c03481150bb90506000818f01521a7408ecb2304be103400940a98d3a10d428292910f26128c2f5806909e608e46f440a18d4a01144a98761123614fc5628abd00df0cac53b40378d3a004e4c391f080171af428280bd0ad6477a000c00100261ca4000816b090e004c1f5800b008a224c01b84671f0a324201bc013201a002a009c1e7006e028433780010986002c1f583c902d6127c24386a7002619ac25f816b0986121c233814100364704597403783ce002c037800107920fa426183eb02d602a424386a7023a006c23b87b7029e2cbc5b2896912c625bc48c888b173e20140fb83b90f5a26ec2628037059e07fa08ec3eb09860a8c054c16b093e0e0c00984868143079c000816b0d4e121c261800b0bc20fac1e4849f00de141c0548645023a119c35684270596241400b826f097a237c48c8cc90d2206d41b38141003611dc3b3862b05c2218c45984030141050624f816b0b12241208ec0010016127c0b583c907d6130c24386a703ce004c33584bf015102de39c8600815300041f4849f02d60f241f584c3090e1a9c0f380130cd6002c03780a9016e12f41628f98816f127c0b583c900260b92054c1e7090e130c0b5849f08ce1ab421382cb07a2241400b88d311be07bc05481bd016e14043fc86a110fa0afc7c688b3178a1e3461d86db08e902de2c6897280270b3402283bb116625d43d88f8d0f5e237c1dc8901052a06ec0de8f8a8017008400084b902d6002c04e857107d60f2424f806f0a0e1ddc00d87670bce197c672896f0a06140440284870d4e3e0460381bb037a02da005c00102d61a9c35283eb001625d45e2804505c61e32005c06f00020f2426186a50016060424384c3097212040c7816b0d4e1a941f581710cd60b145978969111633240a085b50b7216f459684170d0212f408e84670d5a136413c82cb0025050619a8140830305ac35384b907d6127c283818112ee25d44458bc51e1610846da878d0c52189c4178a028303121c25c848107d2113c339860b02d61a9c1f5850702e20604597896912320c2423b87b71d1226ec5b28b630786108c34b863110d606f40da824e86130fac25c848702e20a8a0c0c17105c5002e000816b0d4e1a941f5818112ea002a0c0c16b178a0114184866b0efe11da005c00109721a940c7800b090e130c1f583c902d605c4335877f003611dc3b38f99165e171425e896f100a0cd42da85b9165a105c08e840b0d5a060219acc2f0f5a119c37f8d0282e312040b5849f059a011468483bb1042224c26682b90ade004e1b387ba801700040b586a7090e130c1f583c900de141c1f4800b06aa1dfc00d84770f6e05c45978f950b8a2d945b1896912c606d46628b9f047e0f546c9400b87d605ac335800b0da21c040094141828212f2195c04511260e8c3258a32801b00341cd4315801a0c520a1c00d02850c8e00685de863b00342a24317801a1252049c00d01250c36006834682e300340b8414f801a053a176c00d05d90c260068564860b003491442f1801a4852168c00d1fb90b06006876481e7003407942bd801a4ae2150c00d0bd109de0068ee084e300349264269801a422a131c00d1211094e006923084870034922422b801a46aa112c00d0e210886006907a8433003485c4203801a1a620fdc00d13a507ce006911083e3003474a41eb801a20c20f3c00d0b39074600689bc838b0034582418f801a10f20c1c00d150d05ae006842482bb00345584139801a29ba095c00d15a5046e0068afe81d7003457640c5801a2c32056c00d158501ee00683aa80a3003457b402d801a295200fc00d1539004e30582cd008a0e0c1d18941124625d47ca8c17193208fc7b281b5169d002e006860b07d6109424f866b059a01141c1892312ea305c11f8f650cd201ec34b882d10e2002c3c6875b1f2a)) (q (ReplayFast.packedGroup 6 0x4b0c5f9405f8052017c2b5807914d2296c52f8677042a297203cc02900be15ac03c8b01153e2b1433b81b9842a2aca03cc7c70052017c2b58003000236e45e4866f035a351c0d782bb00f106b654b8677151901be33b806e8053000c0008a3100be15ac0178029160203145388a9f25462b541c181e71a8e115c0d78613035a2c1a014c003000228c434d805f005e00a40e881390236007c09582cd09f6079c0ae81f106ee053c1fb83f502fe0adc0dd8679005a010c023845508a213c48538317029a06e40fc81c924a906ee27d82cd0ec22d5c4a98951017e37c46f58b9f0c2e1d743fb402980060004518805f0ad600bc3e3802914d2296c53084fb1b7229742d78bc9225625a433c8647117e28f45928cea81f71f1c5bc8e73179225644a88387124e2e7c71c89be80531f1c0008a3108c6178407d82cd008a0e0c66f8d4723be25d44b4896312da06bc014889d035a45242e185c101662b3457d8aab227a115c89586bf013d02ce02289750f8e38e433488e7106a0e0c16681a30a8202cc22b8617074106b634d84c081f71f1c094405f81f600bc000861f03ce017c4c68a71027229a452d8a5f14ba19dc1dd8b79042a254c4a8895d168215ec0c2cbc5173e20140798fb680bf079c07d805f1602031454f8ac5008a19dc0c2405f83ce03ec017805f03a2046c0ae801f03e202b416686770ec2254c4a8889f173e090c0f0837f1c7220842aa810b038619a202fc1e701f6000c02f888300f31d8c022895316f219dc33c832b00f1017e6dc81e7005e000c0008525017a08c4675849d05d6477c4438bab173e22744ef854b0a8e306c3aa8a97132a2a2c02f8a72828314f409540fb8006000451884f7005e079c0a08a710272296c5308a5d1b7215dc1dd8d0f01f62dda0a0c0010006079c518802f02822c040628a9f25462b545598db9008a15dc22b82151126192433c8b5314ae2c9454441418002000c0f3802f025205041668a310d3613dc08d815d03e204ac1bb84fb029e0de41fb82b702fe18042da8e21038a1b8c38b85f6829f22d445887ff117e2e7c3b086471a110506001802f0002079c09482cd146236e4022895312ea2de40a085b510421eb45558aa30c8e115a0a0c69b09ee18040c687930baa49045124129800228c400f8a97132a2a3c5458db90aee13ec5e488d30cf229cc5928a4081f716d497e402f800600bc00080b98d0a067a01ec9b51506005c165805f065100be203802f0006000401e8b0115aa03142618a71153e011444989530a7a2b1427b869b03ce2acc11e8a570b8e34d40238783151213c40348d6903a60b1c0f19254807b00bc00185e1007a0fac1f483f90cd601560b5804512ea22cc1c182cd03ce121c06083bb1a120ee41fb8bdb0e1a2efa01ec02f0006015401e80b91da503ce7d589bb127102e6001802f00aa00f46dc81e70b8e17843be8883008a254c4ba8761229234d40a0405583ce171c09c8055042e34d40b8403d800613dc0f385c71b7200f45348a5d14b60eec3be8f9b14d644ac65180a78ad64bf201ecdb903ce000c2e3802f0bc21df407980a70ec20514022814f116625d457d8a4f155644f401e80fa814f254c4ac895101722f144448129008a029c4938b9f115a2e4454b8a411532262c33c89be81e7000c0798000828301144ba8893059a079c24e814115022f6c7af9315103503ce2e380f2829f0cac33c85e4828b2a2c54b823d14810506022897511660cac71c8a7501f70ee44db40f389ee476c3c189a48173254c4ac8951008a249c5cf8a971482315c54c40b5850604aa017c003005e130c203816b090e0fac24f858d0cd60b341dd8e29057100be203802e815319e433b8a448083012405490d8805f079c001858d000214942e380bd1a6a33ac24e802f008202a405a8a69147a175c52c40b5840636e46758b570cde490425640a98d3a357a020c793028a3f1a017c58d08da171c29280b50a61000e020800300020bbc0174003808212e426180030b7205ac2b883eb093e000401786850c8a1a9430f8513206a121c353818f1a3603cc4b4896f0dfe222c4028293037a119a001c0410972130c1f5849f02d600bc32286a50002187c00183f90afe121c68d896912de222c402829308ce03ec1194041800200bc32286a50c3e02a453280eb13522bbc55381bb00822b24936896912de271444588051cfa0a4c53e4041837602a40758a65154e0e3457789a9005e1a9400090351572010452581410d06383c5748bc912a6254401e857d178a2e7c4bf82ad0d250106000802f037602a45538aef14ca063c35280b9206a1a1428989a501d60e34623877f096a12448538a21019a07f46af81c9035a1b3c1b7878d00822f143128a7c817302a45538aef135203ac532802f0c8a1a94000861f152602e4022826f116625d444587b1052616d478840a9805e0004054802f000240d47368001005e40d40a78280837b412c6e28b291c29053e000802f206a144c0dd818f0d0a311c25a84f9029e4b4437f8cf50d9e104c8fc414f8ae216e434286a5037a1a1428989a5188e1dfc5058491214e28840668d5f029e34520decdb9186e33c437f8bf8837700bc1898003800200bc81a86a50376000c2038874837700bc000868504b106d61969315101e0d6c32c4181855a11d42bd878a829f1bfc3678cf48283) (ReplayFast.packedGroup 6 0x4981807a813f377c12f407b8d3a04741a14079825614ec075406f8b2a2daa02fc3830ae21f4c29d829b179100be0b5879112c622744b589310cd6119c24f83e90c262c441b887810a0614041e3875d049a30341b4400597160c3a001c001000a000c00b802f0b9e021c3428d490316039c19c853520aa012c4d381a701f231f47b6814d016e180a017c0010d0a311c13290a70606136c90b8f15141648444d38353005d010634287470ba63412017c685212200fc07e8531018e1e4c2fb40178d0a311c00b8087055d005e3428c47214e484413280490bee1ef2002c02f000a005c0b583eb0986079c24386a70efe0fa424f816b08ee006c3db8613165e25ac4b18931173e482c58886c32586364c4dd829909161524334828f125500a6309895312a22f1440e8b9f0f161b0c2a48d92802f000c99f8016804f03bc1ec831e802f079c002802f0006000400b8b01018a29c4559838d004e2b1433b87611792254c2b5857711122b541188525017a0a82013c0c514e22acc1c681e7005e000c0008a3115aa15dc9368bc912d219e44458a570efe2c945838a890542184c1658328802f001400b802714d2297c33b813916f225644938a6903ce1dfc8cf918314d5009e00b81e7005e000c0008029004e26c408d8aab157a293c1c68e0f0d062f243ff856b0aee09bc566823122b1009e014801703ce001401780030002009c056817100be0502013c1e70bc201040138577111e0e345e4853d13f101060f384ad04c2017c3bf806f071a010433b8b791792254c4a8857b11122e7c379898b024901be5508a4314ea2ab433b81a91c1d017e2568049164634d407482310efe0ad44e385f10be63b5a014c017000600a4000803d0ec500a600b81e7000a00bc00180010052057405686770ec2254c4a8895d11122e7c402898b25861fc4420887902ba085c0f385e1031200f41788183025603c41658e0d030d01064ce8a7707820e340fa87ff12e624145bc856b0c962c82014c001031200f401484fb0a7a267455088d314ed00a655a80290cee3b6201ec0410b3e168c4d2401783ce00141aa802f000600045188017131a04e45348a5d14c215dc27d803d147a19e411e8bc91ce6254c4a8838f072223ac46e8b9f13160dfc9618055824a1a5c25284a110763d5428e403d802e29a4002877f233e29ac309802f000600045188a6109f604e42bb8a5d131a13dc0f38b250086040452c915b0886105461891a5164204d461c897705ae0b541c7889b0dbe0fc4424401780060004518869b03ce00140178017007a26c408d8acd1556293c2bb84fb24da23544b18a81117203a462590a707ae14cc1928d3508a20acc10282a50b6a17dc2ad87930206177201ec001000600bc00b81e7000a00f401681710cf203a462590a707ae0c9469a81e30b6a1dfc134403d8002000c01780171462079c00285e1004e13ec01e8b790cf2290c4c4926d11a6258c51f8b9f1a6a16d43bf87a8807b15dc1aa895312b225445e28927173e31e45218c570efe2d62013caa31342291c1c68679047a2f244a9895112ba15ec4448b9f100a262c961819d0249005e518869b09ee118c0f385e1042e2c94021844308aa429c1468055004e2bec4d8811b159a2aac8ac8a810aee0e3413782cb002e2ddc5908cc9017e055c185402783ce009c09582f10306071427d89bb059607a2013c05f0aee00f401389911bce266201ec4fb00de49b401e88d312d2258c3098cc5117e2e7c5f282cf06fe4b0c5a7406f89f62ab453a86130596030445f8755087225dc44c81b50559017e55189a114f21504469890511e2140c28081ef0d410156371885480532a8c4d089cb14f100160178003000a00a40b5849f07d6130c1f4866b059a01141c18893116625d40f384871a120eec46f870d07ea355c3f88879057e212c3914029800a00bc001800103ce00a458080c514e22a7c9518ab31b7201144a98761047a19dc52b8ac514622b542bb818b01ce011c10991de8053079c0028153005e00a402a81d10272046c0ae81f1059a017c05686770ec2254c4a88889113e37ac5cf8c7f013e094c71c837f032a042c4f0405f80aa04e4014815d06ee0b340f8811b03a2079c002802f00060004518812b09f6053c2e783f507ee062c07381bb0cf200b469a804707c603e46cd817c80ab00a40f3802f0006000430f8db900aa26345348a5d0776017c52f867716f208544a9895112ba2d042bd8bc5173e201407990d480bf0eec00084f70d3628c453085771eb644ac4b786ff1f36201437189a307e9015601481e7000a054c01780030002187c02a884b008a22cc0f3849d00be26c45558a8104de222c149405f808a254c0378b7880ab36e42f0800108c628c402a804512ea22cc1668db9159a2aac89e80f50aee115c68486bf08fd01560228975059a38e41bf863f11ea15042bb8f5b23be25a44b68027016500a60f38005005e000c00f8a5b132a2a2c01481ad16f21ffc425849d04dd00a60948a5a800b00bc00185e1000200140b5849f07d6130c1f4866b059a01141c188b312ea079c03d848700aa0eec41092c31a120fe415c88df20760fd46ab87b7017a06bc09882b7120211d43719019051615ec123847e800b00bc014805f018a04e40f3811b015a19dc00f876112a62544444889f173e38e41bf815d000a)))) (q (q (q (ReplayFast.packedGroup 6 0x223a04bc1e70c1619c43b08959124e25445cf8cf912a6245c5e28167184e2d840248a8b024a0762035c60b0ce21d844a98917036639cc2bb806a80f704ec139806b8ce21d844a989170c162f140b389511ce61e347f683870f82106c23a80ed077d012601580790d4a00ac04d8ff324b6254c48b8bc5184e012403d809700022564493913f027601aa04dc02b0685025e54f8305037101ee83690cc80932b9c8b990d6805701ec015811b003e0314016805f030607cc16981e70bad00ae0f3807b1fe61d844a88b3901363dac04d807b1fe61d844a98917184e254459c8b9f113e2f1401589df013e025c01d80491502435c1be854b1b09027e01e8000813701ec02f40979fe6254c48b8c2712a22e7c4ac8927152e290454a8a8b16c233e4507812480f70004048802a80932664555813b155100ee001813b14fe33541e5803a807b16347b4402b80321a94015809700f6496c7f9895312b225444ad87ff122e2f1446e8927173e242c613809b007a2a5c5398a9f14822a4c54a837f16c234e45078dad1c3625942b885b910e604cc096804881373fcc352925b12a6245c6138951167225644938bc50136027c5808a8915de1aac52b89b90c160b4c0b68d91141e333c5a584af09960f1a04fcff30d4a496c4a98917184e254459c8b9f12b2249c04f8af1149a32ac53f409f978a1a94220809f15ce2a04038816d1b223d941698f5f0b7a0f7a04fcbc5088200145258cab14f9026e7f986a524b6254c48b8c2712a22e7c4ac8927152e29cc54f8a4115262a545078dad089e21cc2c18bc907222a2a04bc6a50236007c062805101d6060c0f986710ec2254c4a88b9f16721ebc7b2803a80f7085c352807b005e025c000849b24c9025e00080899782085203dc02b011201ea01ec6a50ec225445cf803d15f22b9453f83cb177100f6352876112a6245c613895116722e7c4ac8927178a00f41c28387012e2c045448aef0c160b4c0b687950362238c26484e50ff224f41a640978d4a04ec57385b900e10226000802b0d4a2aac5548ab3133229d43388f6905a615ac0448387179102263b08953178a11044a88b39173e2564493800518520f4c53e407b80321a9454b899514e62a7c5498a950c1619c43b0816d12a625644a8895b0ffe245c5e288dd124e2e7c4858167182e36b443985831792197c69e8133025a1df42dc8049812e22da015c6a50092046c062805101d6182c338876112b225444938b9f047e017c062801f0ec225445cf8f6512b2249c4a9881d0602085c015877d120e0572024c04900bf000410790d080931a9410b804524ca1d844a98bc5009200bc7db837d03be00f43be40498002011493286a50ec22564493804910ea00f41ba8eda80930004555806b1551011624d8000807b1a943b08bc912a625644a885710afa249c5cf8ae713522bbc0878ae4805f2a5c4ca8a9f032e2a5200cc2df0001000e1e789c8800300043b580030032052c1f5401993aa0002001c00307d600043b58d35164613740d287fb097900165e28d911eca30a2001c7d90003000400c868500061c6c70a803f1762000400c80031292078c002816b0d4e121c3bb801b08ee026c2f3849f013a00845978f8112d23324114846700be0e9c18783f902c6028c0d184391d8e0fb44194019800600140b58487013600643bd900d0cd6119c02283b511263e14643401980061ddc002847707d2184c0b586a70036026c2f3809d0002008425c84571f0215c41fc80bd1a52149c217825f0ef600ba002c003000a000403d8003013601240ae80050fc21dec00f837700321ddc0e285cd013a000408d8613007a04ac27d85630a7a221c05682e90d3631445d981af001a0634050403d8092046c00180050ef6007c3bb81c50b9a00045188bb1201a14bc05680db0306110c33b8971007a00b2024c003000a0004024807b8e361a144a48c47195e3bd403e4049800600143f0877b1b72173404d8777013a00048068ceb0092377403d8883008a254c3b088770ec6184c22b820080f71a6c6288bb30ad600340c68c07035e0282024c0030b9a1f843bd900d21ce36e40008a31009214bc01e8461183227f400a846d0a4e19bc3ea856b017a0c6c98b4005800a000c5f68229138a017e00080030e363854342803f21222fb400e8087046a31b475080cb01ed002e2b88ac8800b000c010809b0eee01ec005805f02ba060c0e2811b005a0b2c33c81ed047a25644a889271672001458a405f8016017a01cc61308ae2b2452385710cf22f22005c001001603ac01b8d290501002e03d80210006026c000803915022b9c55582cb071a14fc29d8abd00162b3201cc07b0006026c3bb808921ee184c04f803881431e4c6de8068813f1dec001403980720b2c010809d1b720a2489f8457112622cc8918aa315923b0c2b883b123bd0226000869d042e01ec001809b0eee141c6948013086e269409380d30a4a15ac4618613110a1dec0108db9051218d45e491df180e224c45981ad0cee32945508a77105e37641de887f04d60afa03dc0030042026c3bb809d00021dec074807b014205740e2811b003e00b41bb8613059a19e411e808916ae13ec05e812b0d7a027a050c07b00bf000c3bd802101360274000828912a605143b0866f00be2b9c8a58fcd0141017e33780a90cf2292c7e6805e80f7) (ReplayFast.packedGroup 6 0x3f340564029805a08f44a88b9f13761df40e2400f8002003c0f3800500522c0454f8ab306fa00ec544849d05a6175c52b8c21160e184c22b8ced15a900ee559802f15aa15dc10a866f0cf202a452b4029801e079c0028071093a00a454b8aab1502028c1be82d300762b342bb8f5b08ae44ac4b1889d02121afc4e8403b800228c455e8ced149e2244707402980e2127400781e7000a00a4035807306fa012401d8b790102258c4588f5b1f6e21944d08a79159e43747d5857d05a625d422491a480930004035837d0c3e1abc6108049047a28fc52382d31eb60aac4b14073800200140f3800f00e21274014806b14e601cc10b8c21231a255405981ac80d700045458a7515460b4c27d85d7234a290c6108aac80530004038849d001e079c0028089005201ac01d8b790cde02044b18fb710ca1b3c2b5819124fa0662035c0010c3e1b8c6108d1300f62de40358959132226744c48801185900a60448071000a29cc050918d0052255434e8fcd03590286000807114e62654044849d001e079c00286e31842344c0a28a4100f62a344a885d7146e27645cf87510ea60b5416b83070e1a4b0c2234089800201c424e81e7000a2a2c53a82d30bae290c610869d216225dc3ff8b791f9a4a0a038c001001e00140388a971556028c0448acd0aee085433780a9088902260008aab141a28c403d82150ad608c2038c00f03ce001403880a10112029c01d8b79047a19bc0549165148e15dc89540a9930a0002053c001000a003c03880a101122834039408980022a2c4cc8aad057a03ec33b8679016e2a8201dc3bb12a625444ae803b178a2e7c4028fb710ca0dfc4dd80031c723eac25391e08053003c0f38995231a2a640a28a4112b200a433c89270db21b5c82e812480e3000400781e7000a187c35786e318420284038807300922de4337820f0c7901261dd837d12a6257401d8bc5100a3d6c7db886513420122039c00f03ce26545478145148215dc27d895312a21ffc33c8bc91ce623ac5cf838f07220dfc961898b024a18fc13384a5107e0a5c0864071951626645518a43057a13ec33c8bc91ce62de41c2838712a625443ff8939173e099c1bf80031c72042c1ae81930cd100be4c78000801f00040f38005011201cc0078b01153e2b540ec8a89093a0b4c2eb8a570a7a32e4562400f801e2aac54b837d01122b34054849d00e617840f385c700e2258c45890d707ee14f42b5817f1ef62af2007c0a9093a01cc2f0808903ce171c3be80a70cee19e40408963116200bc4ba800f110621dc67e8a7715422ad489582d322e1003e0f3849d000a13dc05980bd06fa003c43240bd800202de65c8a428167000465c8a40805f360c4dd90b10e1a35bc0174081973e2ce46c189bb2162192c8c68081150502a60ec8072814f079c002861f16f225644a88927173e45240538613193226ec60b829c814f440c54c8aad136a01aa039c08920be022405180a7093a01cc33c80a901663932039c089138a02240538b7912a22ce405991a90a7601ca059c00119720012053c0a3000a029c3378677016e02cc8a680a8816f111400040b383ba0002053c77d03ce0a1c5bc4089800200f400081e7000a029c5808a9f01122a2424e82d30bae33b452b408980022a7c5598a0d14ae19e404440a7800a028424e80a70cde3f34054c001014619dc5508a8d1572253c1be8cfd0a59029e05180a1093a079c002861f16f225445cf89bb0f5e1df48c689eb00d62ab2051ca97155644f4573837d11c22f3468740a18002263c00240978cf22a0203dc0a9157a1a0c5274073959a38748a7406b96f208544a9895112ba00ec5e28b9f100a3edc4dd80499f56129c49c403b87762d02017c3b900e500ae38c8000800b079c024802b00d612740028af115f22aa454a89ad159601ec3378ff324ca14ec572803b00010016024806b093a00ac0028b0115aa2a7c5598a890c1619c41be82d308ae1d844a9895112ba2d0448b8bc5113e018459c880502ce322c1b1836503363782002c001009201ac24e802b005e00144d88aab159a025c3378ff324ca452c01dc1c70085003e05383f6800b0124035802f093a00ac3388b7912a625644a88917178a249c5cf8b39184e110467c803b000a003c050809714e900be24e8a97132a2a2c5398671005e2de47da8a3712a625644a88b41124e2e7c7bb8c2881430f2c1698b9f167202844eb4071952e2a041e582d3173e2ce403880a19ebe2f6c050400f94f23874169800e81430f4c40d404983ce0124035c051023619c4305802b0256031400f81d10ec2254c4ac8951122e249c5cf8e39182e05740f88d09044201ac7f6841b0efa13ec0018e4102ca238a035c01900a2046c338876112a22e7c68482211376182c4ac8927182e38e44ae880512a623ac48b812b03a23eac3be84fb00061fc472088e30d2e20a449982db0eba1b8420d8053172e22ba024c001009200ac0f3806b15e22be45548a95135a441c56581cd00f71d8410a895312a225745a08585030901ae0f380490bc200ac03d8b0115aa270454f8ab30ce201ac10a81df0aee1df203dc1e7009200ac03d89b1152e2aac89e8acd04f6025e1be8761042a254c4a8895d168216145e28b9f100a11044108d0907722cfc1fa407b83ce01242f086710ec2254c48b8b61184e01ec04b409b842a)) (q (ReplayFast.packedGroup 6 0xe00080050052000c00686850e36252470a8033138a454402581d502424124657408d80320004367808d0c4205643f08bb48053000c00280090646000c01980050d0a067c014409b80021a148a88d05040e1a1405181051d6a341410585c9013615a4034842d062901e60c78c6f143900ce00080330006001434280a30a2601a406b9019028501de0c78a1c807b3da400040338002001400186850146144c03480d7046d00be08b80bb092617d42b440098d0a028c5a188f900ed000e006803d075a000c03c87d5231d000e0048003013a003401e83ad005e05a400683ad0006077c3b08e7312a615ac48b8bc50f1a35bc0548fb700662aa2054c00303be00341d6876112a62f143c68d6f122e39cc2b58033152900f6004800d000a1a4401e8665138901e6001800d0ec202a44a9403d8002001400492790d221c6c0068015a1220d3a004c00303be003400281e7007a02a4459895312ea1d841d68009016601e443b89c5066e3edc7fe80150bc214f44b1849d158a29dc44e83f507ee2fc43d780b11b0902a60ef8917178a1e346b780a906fa2a845548aa30c1a31ea054ca950c1a0bd201ec003064600f203cc00906fa02ca01ec00103ce000c0ef800d007a0eb403c403d8002079c00181df001a0014054800901663edc4b18b9f007a1a440f382f90a7e1ef47fe8ac50b6a277a059caa10cfa2aa2054c00103ce000c0ef8079978239ca00ac691033e0c4a004ca8d0cfa2a52001c7770efa00340048015075a220c0018ab307ba2b52001c77d0eee079c0068015075a1d844a98bc50012220c03c895d100a25445cf86af000a19140018865231d000e0018577057a1e245ce83bb10420fd4266829502f50056004800506f600a2004c0050eee079c3be86af001a1914054849d01660eb43b0895312a225745e2889f173e2ce44028015016e270454f8af914ae2a247db837d0dba00241698de110e20d8c14881e504a102de6c189df17b64b0c2da817b0a620a7c14a80db062209dc1fa40b380021ddc389869106f6311c3cd8d152122063c8e180cf045e08b417d40a980021ddc002870f0d7501760008713006a2d3442585f9028e11741a7825706660172005c5770015029e00080e30132082403e80c902e5028e8ec800080e713dc347871306a231741b092111a4500ae27b868f206a079c05087470dfe09940c580a7005615ac039402b8002079c0158601039616d40518fae814f00040c581e71fae047c30080690b6a05d40a880a386ea1e34903896915f21ffc34440a18002035439d9018813704142e4811280e739cc61c8816808f008412a8d99154d00a61898004801b3524002c00d0236011c0168679005205740028777038a184c00f809d201a060c1159147112e13ec493812b00e60202023c001001a011c65c8ced0169011e014800d000a00ec0568081028100ee000834b0fc213dc3548043008e4c44241840d048a174467f9324805300a4010800d000a080c02f803905da02b201cc5db000100a600680eb05020004007c0eb093600da006c001001e19bc0068029247601ea014c001000a003400780390cde32e40144039801e003400287770002001404e81430076452c01c8cb9138900e601086791482290c5288a3f06fa0b4c01c400f81460284007800d000a173404080a70ec6001404e8883015215dc04d40a99546291c53c91230faa0b4c2eb40a78002075434e804b0a5d028e002900d01430004007800d000a0274044c143138901ae82c8000807700041a0809d0286016a007c001001a001434d8cb9001e00a651884f70fc202742e692ad176612cc0a48316801f00040068cb90d360004002809d00421d844a98bc5061a254459c8143088a46a429d915f227d003600080050eee077c01d87e1001a19bc7f9926509ee35642e8800f0ce2098c54b8aab1f6e0df44b788050c0e05fc1fb87271fcd003e00084f70fc21ddc0ef8a9515521f547db837d12de2014303817f07ee1c9c879400d800a1ddc0ef800d04c62a5c55589c30ec1003603580050eee00ec00789530ec21f54551853d201a0034550400f80d600143bb803b1a9a077c04e900d001e00a4006c7e10b9a439c0064029978a245c014888300f20b4c3ea92e311c500362e687e10eee027427b8c51176600342cd818b01b901e67398fb7057901ae03580050eee00ec03880791bba496a03cc0050eee00ec03c8081800201c43f085cd163614bc8738c1880f3256449380050eee00ec6a68073800213dc06a87e11ed2215c80c8bc700b240ca038c00101aa434476d8285203101ae002877700760126048800080770004002809d005e3fcc932803b0ce22b9c29d849b159900ee0008ae50a76126c565402f8042077c3b08e7312a615c45e28aa7027a2a4a014ca7918f629da007ca9514fe35945654005800200a400780c503e2007c08d81e7000a00bc09584fb0076060c10182d3184208840e281e91b0500ee0f380c50256057408d8049005a08f403c8951173e26ec68481c50dfe1b8c14180010d3613dc10e86e90c7a1d1c21581cf05920a9407082a6805f000400780c502ba046c0f38005005e00ea014c001001e03140f8815d0236079c00280290306080c610822112aa19dc65c80ac80530574062811b03ce00a4024c69d015100ee0c1820318421a7411089550cee) (ReplayFast.packedGroup 6 0x2c640f38761179239cc4a9895104ea23ac5e28b9f05b213ec29d849704da048c96185c111761dfc87b400d8002476c2074009803e00a40958283003e00a409581e700a20024006802d1bfa25445cf8953018a07ac0ae802300ba0bc40c18bdb00564b0c6a4811b1316182c51b863f00c226ca015c00d005a37f402e8959124e35243be8218805300040f3801f00a20024006802d1bfa254c48b81eb0006035401485251636167c20a90c3035e1dfc138862e8053007c04281e7003e0144004800d005a37f44ac8927018a07ac001802300b63524012c77f0431008e0008003080e079c00f8051001200340168dfd12a22e7c06280eb17720ecc07182f0803f009401491750052079c0048025075a007c58c876112ba20144a88b9f12a62f1401185e1000600fc26b85770afa0af42bd89a1159629e471d92c30c5211d41e08c2f108e1ebc0c38bd48053079c0048025075a007c58c876112a62f14001803d03ce00a200fc02500460024021807122ea079c4d3801f009a00041a080e5013203a44f7802a809b000403883410006390c10783b305ee0dd4590877f0ec61c0443b401f8002079c03883410006007c04c80e913de009c015c20912c2138a012c0230012079c001835508c600fc0318b19005600944e08af9102e1a245598ad512a6256427d8577178a23744938f371ce6365c02686db000e2c044dc86291192182c41f844b11c610140b0402588c635240008b191fe6496c00f895312b225443ff86b7122e20044938b9f1672077c61386af004a2aa45268af114fe402c96184e106fe0f047ac8b871f81009658c8bc904ea237447586db00664b0c1c88007185220248ac8a4f102a00945ec87ae8067006413a800306aa2a8c5558a75109a13ec270837f116e04dc09685c30a3a157c02b869680570004004806301aa00cc00080d50012018c58c802309ee000c34780a108a600f47eb859f00b2430c03987470e9a072c0ef82650bfa17cc015811901be0ecc0be40339632079c001925b12a62f1401940638046017600180010682026472180e9004e403a00fcff30aee0af42bd89a1148e2b2c00f8acd1f6a259c092405b8002434476d8285073a057a026c6cf00e6077a021c1d90047008c4e2803f0012008c00080d50006149458d84b7063a430c21d806303b5008e00481e70006008c57c868912a62f1401d905e804700240f3803f0046010c6a4800b1632079c7f9925b0d6e2f244a9895912a209d448b8927173e309c16c80af213a14ec2e1826d15ce0e4461440438046352458c800324b6254c5e2803b80020354019c525005315ac26b40238002000c01980290d1e008a014c00b00020d040018e430efe0ecc0ef90f718721adc3808028806700041a091fb0005008e047800f87b2408a004c0010012003c048812b0506000c007800900a2008c3bf81c4801f002407582810002003c004c001007e079c0048091007645d40008091008619bc05992650066016c2bb853d06f629dc0ef81b71c65010e00087dd0122085c026918f16f2254c4a88917178a2e7c8088e3b00860dec0ef865f10ee18cc2be81c10301010e8088b7912a6245c3b18c27032d00ee000803b0011008e00080c503ce1c9c04a804305e2046c221802280b70d7c565403f880e000a01dc091009500260048005138900ce000834b0cde4a5493240098002126c82f80010012126c10b81e7006609b429d831302de26a4572819715cd00ce000849b042e2a8c4d08acb14f20cc40cb806d15990026000849b0685000e001803b00ba0c9c00480331632016c000403b8066000c193806a8067000c0198b190012403401d89c5000600cc0048039163100ee000800300662c6419382228067000c043803b00121ddc019804d0002021c01d8003007e077c01988cb00de035480c85250a4e0bfc2b5841506ea1e444b489192216276c93540338066000a01dc0010006021c004803b093605ba043c00107b600141a14035806a000200fc01f154501be10680b280bb0004001832705a1005600a8000806b390c4f78fc91aee03a45e580a680130024001803516320124026cb190096463c19882c28097000402186a9038d00fe0ae8331030500d6001816f0002000c58c849b006713442464029949e0cec555401f8676291a00ec00113de2f82006c15d067600b2004c3e70001001606c800080070004004801d000a000c38d8bed015a00841138caf001a252434280331c2a0ac4848811100dd003629e800c803b079c004c0050006002400e801f005202b2019c0010e361a148488e150c42075493c82350f26012c066902680531c6c70a86850a7e00fc5d880ea803f00145f68008803b000c00f8005001208a40c182d300a202743bb827117da02b433e876112a6238c27d800d8256000438d853f163603ac7b4801d195e00d42cf80871fc50026002800d00120c8c001800d005202b40a080050d0a028c28980690b3200f2017c00100121a14051851300d2035c2cc8529085e00bc1048fbd18da09749474029800a00a475583228053001419f8005001a40d4189400d8006003405681410006007c0ae80c500a20034056867d0ec225445cf895d100a254c48b81f1000a00a404f8e83030601741914029818a2f6c410805103a203ac2dc8481009a1df40e282710552126423a87df0e09))) (q (q (ReplayFast.packedGroup 6 0x1ddc23b86130036027400783f9002213ec4b1900d06e1003e003800b0fc2173403f84b10ef6005c99f8081145a1754011807d025d003601b809c8017000c0038777003612e4010809d08ee121c0068003000e12e400583f90a7200e420b400d8ef6000c013805308ce0fa42b8878b12d624c4588896311722274309866b01560dc41be83b520860d8c0838249049a092c03a400b8006121c003877b0cd612e4002805a800f000c01381e7001e001c1fc85770986003400d87b718720ecc01686ac800f001c0078043001500363bf800b8006009c00780070cd6002c1fc8577090e079c02c88650066024c4b484bd19920074391400b800619ac261800b090e079c6848977199201640018487001e001c01984bd0e4600dc006884b0e2d002e00184c30f6e001c01986e30dfe003c01b84ad00ce002c5b8800d004a09f43668e370031003600386e3095a002c5b886ed00ce003c118851f001a09f419986cd0033020c297400f880e000c02e40078006015c0f3848707d20f242618007097a000403440078006015402b81e7090e0fa41e484c3042e01243ee8467080e00642e185c10096000c01383f90792182c20b87570ce60f44334869710a2001c8698fc4800f014c01386dd000e365c1c8896908ae246416a800f16e90066013800307f215dc27d87dd08ce085c3058c2f1c6625dc4ba86dd0db6246445f8bc500c20b546cb804b0032233c20b86730c5d0156013800300ae079c1e484c30972018c2b885b90efe0152034c77f08ce1edc4924063880e015a02fc02721a63eda02bc00300be015c2f0866b03ce0f24261801d004e000c24383e9097a259c1dd837d08ce0cbc391892511263324385889f116a28246c2405f8006009c02f83f900ae121c335805906fa079c1f483c90c161f7405584570ef9017e024805680bb121c335877d00b1015e00184870cd6015c02c405b8006009c25e805f007a1c8c2b582dc80b3000c01384c300361edc85740578006009c3358487098612e44f6877c80ab000c01384c308ee1edc67940538006127a013c00302d5004e34280a3009a0c0c51583d901de009c2e7802b064a319c18a83190026096a028c04d0d0a1c4c208821d0ba6198a021c043006d00060908000809b068400040418d76000201fc40f000100de0a1800080673084000402d81c60002015d151000100a631080008033006445440258d0e0002011d1190001007e58d8000802f0354000401385e60002007c019037d003617e80008017075c000400986820002001c0090ef6000a004c00100060024011801300161a1400780171a92269c014400b8016000c0048013008602d400180090046002c016811b0cf203140ae81e7001a08f44ac89270049004e0058085001600240758d29006d002e00180090016004c562802b0a7a010c56a40138002002c00180090046269c00f866f00f600cc00080090006008c005801f0cde028c03c87930de2034486186390026271200fc0010016000c0048023134e007c342802b0067003c00b8029a2a200043428023188e319419c823b02f2032438f92110ebe1e4c020400f80021a141a0840f1d0e1bc4007820a803f00fc00580030012008c30f81e7005600cc0218b190ec2254459c8b9f12b2249c00f8aa31342291c55a8a79159a00a496184e103da3fd45a5875105ae195200fc53d003d010e00080d5163612b421b911480670004001800900460d041078e4306da0bda015c03f001600240448000805303fc551402380020d2c035400b800200240f3800306aa32e4694800d1632002c27b803f0052008c4e08a5715662b545448b0103da13ec2bb8679047a2f24739895312b20e4446e89270efe2c1c4a29089055a1acc43d40298002003434d8cb90146143c8ed8eb700d203447de811503563fbc0148fbf07e602ea014c0011d6e35f47df40238002008c01f800b0bc2002465c8003001a2c6469481e706aa3524677802909f615dc0158033008625dc4ba897d11da33245e288dd100a125c7e28d971f561dfc02686791fea2bec71882ad0c5220e4423805107f6087c5118f5880a3061c0ad81550f39013646e800306aa293c52889450d2a0ab416b88fa808700040048cb9000600340118033005600fc69480290aee33bc00584f70bc22c6434d81e706aa4b0c5ed87af0dfe1dfc8b289eb0cf22bec0e0870910821a5c41d804312de20145ad8051009a258a028c1271ec61e4c4d1404d91722ce40c387e307f6058410f8f5880874b0c7e286d9117500ce04b8a3e805733bc1e091590cf228fa014ca470cf22b32011c00103ce002465c8003001a2c643b0895116722e7c01f8d2908c6187c6a4801f1546291c53c8acd25860f042708b4b06fe2e1c51b401f80321d844a88b9f12a623745e288eb0ffe000c1aa84fb0aee125c7e28f5b04ea007c9618d9700462f6c45d893904ce1294250851d1eaa029406140238ec2254c5e28d9712a22e7c9618fc51eb609d427d857711d6125c46e800306aa0f0c8ac837f00a9007e00c8953178a3f147ad827509f615dc475849712a22e7c46e87ff00060d5453a8aab006622dc270837f00a6170c34b88a7072d002e0048d2920be00040058009197234a400f8a470cf23524566401f8002002c0048cb90a76292c33c8320801700040048d290006101c0058cb9001a) (ReplayFast.packedGroup 4 0x19ac05582c110ca05ec4b48cc91b5d0056001802707f215dc68782a28013009c00180050792003c00c801d082e005c1fc8577000e089c0f380150f1612f44b48919083e002423b40178006005c1fc401d9cfa001a00cc003090e001400381770452024c004c003001200b40458034802f14e425c40159ffa001a007c003001a02740f38487079200140038d490422105c3ab84bd0d021df400d876700be08ca006c003000a0fe425c800b0799001600280070d0a028c2568005001a000c01380210972121c00280070d0a028c81a84c3001e119c00a896512ea4074367802900f100560018027001e1ab423384c30042121c00380050d0a086c00a801b080e19ac055824112c63eda00ac00700620012007c005000e1a140518513206a013403b86e3001e00fc191400f800e0014203802e801735240034005800a1dec00280070016013c2e6803d003e14bc2cf929a8017009c00180050eee006c23b809d0792001c02389691232002c25e8d49003e105c20a851a80170014003871b0d2249e40228014800b009c001800b000a12f40f383c9000e352400f803b0efe105c20a896908ee006c34092088017000c00281e70986121c335800b08ce02ac1978027077600f48008ee6801700140208007804e000c243800700161dec335837d07d2)) (q (ReplayFast.packedGroup 3 0xc0c07785cf0646319c04d8065027e1e4a004c02700060034243800907920014003800f0e361ddc3bd87e1009e11dc00d866b0eae0df400889690b9a32bc48c90e707ca276c337920c801f009c00180090d5a079c2618005000e0034243846707f2003c2bb83c91a92105c3ab80171c661e2c61c85c10b8625a437f89191992006423b841f13b612f43378d15068900660018005001a001c6a48757082e002423383c90c8a1abc1bd817b097a0cbc6d786810ea218aa00bc003004e00242618005000e0034243800f079205dc368837b065e00542e085c30efe000c013800903ce121c233800507f2003c2bb80070c8a) (ReplayFast.packedGroup 2 0x270006001c00280090d0a121c005808d12921dec0f1866b06fa00444b48cc90002119c10d8d688017009c001800507f2003c009857708ce001c0048685001600ac261800d090e0d1471980150035004e006800701720022007c005000e0024342800b0056003402680510026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458784 : (runProg 6 (evenMask 217) (s2458784,get4 s2458784 0) p2458784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h76 h96 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458784 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3335,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,Z3981,Z931,Z931⟩,(R u1 Z1647 1),(R Z2483 u108 108)⟩,⟨⟨(R u71 Z303 71),Z3550,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1097 70),Z4071,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1850 u108 108),Z2663⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3742,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨Z1322,Z4157,Z1322,Z1322⟩,(R u57 Z2081 57),Z2817⟩,⟨⟨Z749,Z3897,Z749,Z749⟩,Z1487,Z2343,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z964,Z3999,Z964,Z964⟩,Z1710,Z2542⟩,⟨⟨Z368,Z3593,Z368,Z368⟩,⟨(R u7 Z1130 7),(R Z4090 u96 96),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1915 6),Z2688⟩,⟨⟨(R Z627 u69 69),Z3784,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1372 u89 89) u123 123),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z809 1),Z3917,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1516,Z2367,Z3198⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3469,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z4034,Z1001,Z1001⟩,Z1745,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z440,Z3632,Z440,Z440⟩,⟨(R Z1187 u56 56),Z4110,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u7 Z1968 7),Z2719⟩,⟨⟨(R u70 Z667 70),Z3830,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u76 Z1404 76),(R u44 (R (R Z2245 u12 12) u43 43) 44),(R u120 Z2902 120)⟩,⟨⟨Z868,Z3937,Z868,Z868⟩,Z1541,Z2396,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3509,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z4052,Z1057,Z1057⟩,Z1795,Z2639⟩,⟨⟨(R u76 Z503 76),Z3690,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1274,Z4138,Z1274,Z1274⟩,(R u71 Z2004 71),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z701 7),Z3868,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1439,(R Z2302 u61 61),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z897,Z3957,Z897,Z897⟩,(R Z1581 u96 96),Z2435,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z939,Z3985,Z939,Z939⟩,(R u1 Z1659 1),(R Z2487 u108 108)⟩,⟨⟨(R u71 Z312 71),Z3564,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1103 70),Z4076,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1866,Z2676⟩,⟨⟨Z596,Z3757,Z596,Z596⟩,⟨Z1343,Z4165,Z1343,Z1343⟩,(R u44 Z2118 44),Z2821⟩,⟨⟨Z769,Z3905,Z769,Z769⟩,Z1492,Z2351,Z3178⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3412,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z976,Z4003,Z976,Z976⟩,Z1721,Z2560⟩,⟨⟨(R u1 Z377 1),Z3602,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1146 71),(R Z4095 u96 96),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1926,(R u120 Z2692 120)⟩,⟨⟨(R u6 Z635 6),Z3792,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1376,(R (R Z2168 u105 105) u122 122),Z2849⟩,⟨⟨(R u65 Z824 65),Z3923,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1528 u96 96),Z2372,Z3220⟩⟩,⟨⟨⟨Z190,Z3477,Z190,Z190⟩,⟨Z1013,Z4039,Z1013,Z1013⟩,Z1758,Z2598⟩,⟨⟨(R u76 Z450 76),Z3644,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R Z1210 u96 96),Z4115,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1976 7),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3839,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u76 Z1411 76),Z2278,(R u120 Z2909 120)⟩,⟨⟨Z875,Z3942,Z875,Z875⟩,Z1546,Z2412,Z3267⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3517,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1067 6),Z4057,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u44 Z1807 44),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u107 (R u76 Z510 76) 107),Z3707,(R u107 (R u76 Z510 76) 107),(R u107 (R u76 Z510 76) 107)⟩,⟨(R Z1291 u58 58),Z4142,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z2034 u56 56),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z714 71),Z3876,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u61 61),(R Z2324 u105 105),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z903,Z3963,Z903,Z903⟩,(R Z1585 u96 96),(R u44 Z2442 44),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,(R Z3989 u96 96),Z948,Z948⟩,(R u65 Z1679 65),(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3572,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1116 7),Z4081,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1900 u69 69),(R u120 Z2680 120)⟩,⟨⟨Z607,Z3773,Z607,Z607⟩,(R Z1347 u59 59),Z2124,(R Z2830 u56 56)⟩,⟨⟨Z792,Z3909,Z792,Z792⟩,Z1497,Z2358,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3418,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z983,Z4009,Z983,Z983⟩,Z1730,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z386 1),Z3614,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1153 71),(R Z4100 u96 96),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1944 70),Z2701⟩,⟨⟨(R u6 Z644 6),Z3806,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1382,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u120 Z2888 120)⟩,⟨⟨Z847,Z3927,Z847,Z847⟩,(R Z1533 u96 96),Z2380,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3491,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),Z4043,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u107 Z1774 107),(R Z2615 u59 59)⟩,⟨⟨(R u76 Z459 76),Z3661,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1226 57),Z4120,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1991 71),Z2758⟩,⟨⟨Z682,Z3858,Z682,Z682⟩,(R u76 Z1421 76),Z2285,(R u57 Z2927 57)⟩,⟨⟨Z882,Z3948,Z882,Z882⟩,Z1552,Z2416,Z3274⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3524,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1074 6),Z4062,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1826,Z2649⟩,⟨⟨(R u76 Z554 76),Z3725,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R Z1295 u58 58),Z4147,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2048,(R u120 Z2791 120)⟩,⟨⟨(R u71 Z723 71),Z3880,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u125 Z1470 125),Z2332,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z916,Z3969,Z916,Z916⟩,Z1601,Z2463,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z952,Z3993,Z952,Z952⟩,Z1699,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3579,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1124 7),Z4085,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1905,(R u120 Z2684 120)⟩,⟨⟨Z618,Z3778,Z618,Z618⟩,Z1356,(R u44 Z2132 44),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z802 1),(R Z3913 u96 96),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1505,Z2362,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3441,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,Z4013,Z989,Z989⟩,Z1741,Z2586⟩,⟨⟨(R u65 Z405 65),Z3620,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1164,Z4105,Z1164,Z1164⟩,(R u70 Z1950 70),Z2707⟩,⟨⟨(R u6 Z651 6),Z3817,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1390,(R u44 Z2234 44),(R u120 Z2893 120)⟩,⟨⟨Z858,Z3933,Z858,Z858⟩,Z1537,Z2385,Z3245⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3501,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1051 u69 69),Z4048,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u107 Z1780 107),(R Z2620 u59 59)⟩,⟨⟨Z472,Z3675,Z472,Z472⟩,⟨(R u57 Z1234 57),Z4133,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1999 71),Z2762⟩,⟨⟨(R u7 Z694 7),Z3862,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1430,(R Z2297 u61 61),(R u44 Z3069 44)⟩,⟨⟨Z892,(R Z3953 u96 96),Z892,Z892⟩,Z1572,(R u107 Z2421 107),Z3283⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3545,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1086 70),Z4066,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1837,Z2656⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3733,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4152,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2059,Z2796⟩,⟨⟨(R u71 Z730 71),Z3884,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1483,Z2336,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z925,Z3975,Z925,Z925⟩,Z1611,Z2470,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3337,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z933,Z3982,Z933,Z933⟩,(R u1 Z1649 1),(R Z2484 u108 108)⟩,⟨⟨(R u71 Z308 71),Z3555,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1099 70),Z4072,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1851 u108 108),Z2667⟩,⟨⟨Z580,Z3746,Z580,Z580⟩,⟨Z1323,Z4159,Z1323,Z1323⟩,(R u57 Z2083 57),Z2818⟩,⟨⟨Z755,Z3900,Z755,Z755⟩,Z1488,Z2345,(R u125 Z3155 125)⟩⟩,⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨Z972,Z4000,Z972,Z972⟩,Z1715,Z2545⟩,⟨⟨(R u1 Z370 1),Z3596,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),(R Z4091 u96 96),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1923 6),Z2689⟩,⟨⟨(R Z628 u69 69),Z3786,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1373 u123 123),(R (R Z2165 u105 105) u108 108),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z811 1),Z3918,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,Z2368,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3470,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,(R Z4035 u96 96),Z1002,Z1002⟩,Z1746,(R Z2593 u122 122)⟩,⟨⟨(R Z442 u12 12),Z3633,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u120 Z1193 120),Z4111,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u7 Z1971 7),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3833,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1405,(R u44 (R (R Z2248 u12 12) u43 43) 44),(R u120 Z2906 120)⟩,⟨⟨Z870,Z3938,Z870,Z870⟩,Z1543,Z2398,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3510,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),Z4054,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1799,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u107 (R u76 Z504 76) 107),Z3697,(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,⟨Z1275,Z4139,Z1275,Z1275⟩,Z2005,(R u120 Z2780 120)⟩,⟨⟨(R u7 Z703 7),Z3873,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1450 u61 61),(R u125 Z2305 125),Z3096⟩,⟨⟨Z898,Z3958,Z898,Z898⟩,(R Z1582 u96 96),(R u44 Z2436 44),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z3986,Z942,Z942⟩,Z1661,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z313 71),Z3566,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1105,(R Z4077 u96 96),Z1105,Z1105⟩,Z1869,Z2677⟩,⟨⟨Z599,Z3762,Z599,Z599⟩,⟨(R Z1344 u59 59),Z4166,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u44 Z2119 44),Z2823⟩,⟨⟨(R u76 Z772 76),Z3906,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1493,Z2355,(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3413,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z977,Z4004,Z977,Z977⟩,Z1722,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3610,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),(R Z4096 u96 96),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1935 70),Z2693⟩,⟨⟨(R u6 Z638 6),Z3801,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1377,(R (R Z2169 u108 108) u122 122),Z2850⟩,⟨⟨(R u65 Z830 65),Z3924,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1529 u96 96),Z2374,Z3231⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3483,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1019,Z4040,Z1019,Z1019⟩,(R Z1768 u43 43),Z2601⟩,⟨⟨(R u76 Z451 76),Z3645,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1220 57),Z4116,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1977 7),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3840,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u76 Z1415 76),Z2280,(R u120 Z2910 120)⟩,⟨⟨Z876,Z3945,Z876,Z876⟩,Z1547,(R u107 Z2413 107),Z3268⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3519,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1069 6),Z4058,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u44 Z1816 44),(R Z2645 u123 123)⟩,⟨⟨(R u107 Z513 107),Z3708,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R Z1292 u58 58),Z4144,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2038,Z2784⟩,⟨⟨(R u71 Z717 71),Z3877,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1454 u61 61),Z2329,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z905,Z3965,Z905,Z905⟩,Z1586,(R u44 Z2446 44),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z949,(R Z3990 u96 96),Z949,Z949⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3574,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1118 7),Z4082,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1901 u69 69),Z2681⟩,⟨⟨Z610,Z3774,Z610,Z610⟩,(R Z1348 u59 59),Z2126,(R u120 Z2833 120)⟩,⟨⟨(R u1 Z795 1),Z3910,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,Z2359,(R Z3184 u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3424,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z984,Z4010,Z984,Z984⟩,Z1731,(R Z2567 u58 58)⟩,⟨⟨Z391,Z3615,Z391,Z391⟩,⟨(R u71 Z1155 71),(R Z4101 u96 96),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1946 70),Z2703⟩,⟨⟨(R u6 Z647 6),Z3810,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1384,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u120 Z2890 120)⟩,⟨⟨Z849,Z3928,Z849,Z849⟩,Z1534,Z2381,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3495,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1031,Z4045,Z1031,Z1031⟩,Z1775,(R Z2616 u59 59)⟩,⟨⟨(R u76 Z460 76),Z3663,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u57 Z1229 57),Z4121,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1993 71),Z2759⟩,⟨⟨Z686,Z3859,Z686,Z686⟩,(R Z1423 u96 96),Z2287,(R u57 Z2928 57)⟩,⟨⟨Z884,Z3949,Z884,Z884⟩,Z1553,Z2418,Z3276⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3525,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1076 6),Z4063,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1828,Z2650⟩,⟨⟨(R u76 Z555 76),Z3727,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1307,Z4148,Z1307,Z1307⟩,(R u120 Z2049 120),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z726 71),Z3881,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1475 u89 89),Z2333,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z919,Z3970,Z919,Z919⟩,Z1608,Z2464,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z953,Z3994,Z953,Z953⟩,Z1701,(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3582,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1126 7),Z4087,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1909 6),(R u120 Z2685 120)⟩,⟨⟨Z619,Z3780,Z619,Z619⟩,Z1365,Z2135,(R u120 Z2837 120)⟩,⟨⟨(R u1 Z804 1),(R Z3914 u96 96),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,Z2363,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3443,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z995,Z4014,Z995,Z995⟩,Z1742,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3625,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1168,Z4106,Z1168,Z1168⟩,(R u70 Z1951 70),Z2710⟩,⟨⟨(R u6 Z653 6),Z3823,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1393,(R u44 Z2235 44),(R u120 Z2896 120)⟩,⟨⟨Z860,Z3934,Z860,Z860⟩,Z1538,Z2386,Z3247⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3505,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1053 u69 69),Z4049,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u107 Z1783 107),Z2626⟩,⟨⟨Z474,Z3680,Z474,Z474⟩,⟨(R u57 Z1235 57),Z4134,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z2000 71),Z2770⟩,⟨⟨(R u7 Z695 7),Z3863,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1431,(R Z2299 u61 61),Z3070⟩,⟨⟨Z894,(R Z3954 u96 96),Z894,Z894⟩,Z1573,(R u107 Z2425 107),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3546,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1089 70),Z4068,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1846 u108 108),Z2657⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3735,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4153,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u57 Z2070 57),Z2797⟩,⟨⟨(R u71 Z732 71),Z3885,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1484,Z2337,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z926,Z3976,Z926,Z926⟩,Z1612,Z2471,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3339,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,Z3983,Z935,Z935⟩,(R u1 Z1653 1),Z2485⟩,⟨⟨(R u71 Z309 71),Z3559,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1100 70),Z4074,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1858,(R u120 Z2674 120)⟩,⟨⟨Z587,Z3749,Z587,Z587⟩,⟨Z1333,Z4160,Z1333,Z1333⟩,(R Z2086 u43 43),Z2819⟩,⟨⟨(R Z760 u12 12),Z3901,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1490,Z2346,Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3390,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z973,Z4001,Z973,Z973⟩,Z1716,Z2548⟩,⟨⟨(R u1 Z373 1),Z3598,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),(R Z4093 u96 96),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1924 6),(R u120 Z2690 120)⟩,⟨⟨(R Z630 u69 69),Z3787,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2844⟩,⟨⟨Z814,Z3921,Z814,Z814⟩,Z1525,Z2369,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3471,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1003,Z4036,Z1003,Z1003⟩,Z1749,Z2594⟩,⟨⟨(R Z443 u12 12),Z3635,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u120 Z1196 120),Z4112,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u7 Z1973 7),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3835,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u76 Z1409 76),Z2276,(R u120 Z2907 120)⟩,⟨⟨Z872,Z3939,Z872,Z872⟩,Z1544,(R Z2404 u43 43),Z3264⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3512,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z4055,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u44 Z1801 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u76 Z506 76),Z3701,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1277,Z4140,Z1277,Z1277⟩,Z2011,(R u120 Z2781 120)⟩,⟨⟨(R u7 Z704 7),Z3874,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1451 u61 61),(R u125 Z2312 125),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z900,Z3961,Z900,Z900⟩,(R Z1583 u96 96),Z2439,(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3357,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z945,Z3987,Z945,Z945⟩,(R u65 Z1670 65),(R u57 Z2493 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3568,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1110,Z4078,Z1110,Z1110⟩,(R Z1874 u5 5),(R u120 Z2678 120)⟩,⟨⟨(R Z601 u5 5),Z3763,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1345 u59 59),Z4167,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u44 Z2121 44),Z2824⟩,⟨⟨(R u76 Z778 76),Z3907,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1494,Z2356,(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3415,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z978,Z4005,Z978,Z978⟩,Z1725,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z383 1),Z3611,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1150 71),(R Z4097 u96 96),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1938 70),Z2697⟩,⟨⟨(R u6 Z641 6),Z3803,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1379,(R u107 Z2214 107),Z2858⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3925,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1530 u96 96),Z2377,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3488,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1022,Z4041,Z1022,Z1022⟩,(R Z1770 u43 43),Z2607⟩,⟨⟨Z454,Z3651,Z454,Z454⟩,⟨(R u57 Z1223 57),Z4117,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1978 7),(R Z2749 u113 113)⟩,⟨⟨(R u70 Z677 70),Z3841,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,Z2281,(R u120 Z2911 120)⟩,⟨⟨Z878,Z3946,Z878,Z878⟩,Z1549,(R u107 Z2414 107),Z3270⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3521,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1071 6),Z4060,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u44 Z1819 44),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u107 Z516 107),Z3710,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R Z1293 u58 58),Z4145,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u120 Z2043 120),Z2786⟩,⟨⟨(R u71 Z720 71),Z3878,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u125 Z1458 125),Z2330,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z907,Z3967,Z907,Z907⟩,Z1589,(R u44 Z2448 44),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z3991,Z950,Z950⟩,Z1693,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3575,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1120 7),Z4083,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1902 u69 69),Z2682⟩,⟨⟨Z612,Z3775,Z612,Z612⟩,Z1353,(R u44 Z2128 44),(R u120 Z2834 120)⟩,⟨⟨(R u1 Z798 1),Z3911,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,Z2360,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3425,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z4011,Z986,Z986⟩,Z1733,Z2579⟩,⟨⟨(R u65 Z396 65),Z3616,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1156 71),Z4102,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1947 70),Z2704⟩,⟨⟨(R u6 Z648 6),Z3811,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1386,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u120 Z2891 120)⟩,⟨⟨Z854,Z3929,Z854,Z854⟩,Z1535,Z2382,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3498,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1035,Z4046,Z1035,Z1035⟩,(R u107 Z1777 107),(R Z2618 u59 59)⟩,⟨⟨(R u76 Z463 76),Z3668,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1231 57),Z4122,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z1994 71),Z2760⟩,⟨⟨(R u7 Z688 7),Z3860,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,Z2289,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z886,Z3951,Z886,Z886⟩,Z1555,(R u107 Z2419 107),Z3277⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3531,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1077 6),(R Z4064 u96 96),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1832,Z2651⟩,⟨⟨(R u76 Z556 76),Z3729,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1312,Z4150,Z1312,Z1312⟩,(R u120 Z2051 120),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z727 71),Z3882,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,Z2334,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z921,Z3973,Z921,Z921⟩,Z1609,Z2465,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z955,Z3997,Z955,Z955⟩,Z1705,Z2511⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3589,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1127 7),Z4088,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1912 6),(R u120 Z2686 120)⟩,⟨⟨Z622,Z3782,Z622,Z622⟩,(R (R Z1370 u89 89) u123 123),(R Z2142 u58 58),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z806 1),Z3915,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1513,Z2365,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3445,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z4032,Z999,Z999⟩,Z1743,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z421,Z3627,Z421,Z421⟩,⟨Z1174,Z4107,Z1174,Z1174⟩,(R u7 Z1962 7),Z2712⟩,⟨⟨(R u70 Z661 70),Z3824,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1400 u12 12),(R u44 Z2237 44),(R u120 Z2897 120)⟩,⟨⟨Z863,Z3935,Z863,Z863⟩,Z1539,Z2390,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3506,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1054 u69 69),(R Z4050 u96 96),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u107 Z1786 107),Z2627⟩,⟨⟨(R (R Z496 u12 12) u43 43),Z3686,(R (R Z496 u12 12) u43 43),(R (R Z496 u12 12) u43 43)⟩,⟨Z1237,Z4135,Z1237,Z1237⟩,(R u71 Z2002 71),Z2771⟩,⟨⟨(R u7 Z697 7),Z3864,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1434,(R Z2300 u61 61),(R u44 Z3071 44)⟩,⟨⟨Z895,Z3955,Z895,Z895⟩,Z1578,(R u107 Z2427 107),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3547,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1091 70),Z4069,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1847 u108 108),Z2661⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3737,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4155,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u57 Z2072 57),Z2804⟩,⟨⟨Z735,Z3886,Z735,Z735⟩,Z1485,Z2339,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z928,Z3977,Z928,Z928⟩,Z1613,Z2477,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3341,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z937,Z3984,Z937,Z937⟩,(R u1 Z1655 1),(R Z2486 u108 108)⟩,⟨⟨(R u71 Z311 71),Z3563,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1102 70),Z4075,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1860,Z2675⟩,⟨⟨Z590,Z3756,Z590,Z590⟩,⟨Z1336,Z4161,Z1336,Z1336⟩,Z2117,Z2820⟩,⟨⟨(R Z761 u12 12),Z3902,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1491,Z2348,Z3173⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3408,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z975,Z4002,Z975,Z975⟩,Z1717,Z2554⟩,⟨⟨(R u1 Z376 1),Z3599,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1144 71),(R Z4094 u96 96),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1925 6),(R u120 Z2691 120)⟩,⟨⟨Z633,Z3789,Z633,Z633⟩,Z1375,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2845⟩,⟨⟨(R u65 Z821 65),Z3922,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2371,Z3211⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3472,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1004,Z4037,Z1004,Z1004⟩,Z1752,Z2595⟩,⟨⟨(R u76 Z448 76),Z3641,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u120 Z1202 120),Z4114,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1974 7),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3837,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,Z2277,(R u120 Z2908 120)⟩,⟨⟨Z873,Z3940,Z873,Z873⟩,Z1545,(R u107 Z2409 107),Z3265⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3515,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1065 6),Z4056,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1803,(R Z2643 u113 113)⟩,⟨⟨(R u107 (R u76 Z507 76) 107),Z3703,(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,⟨Z1280,Z4141,Z1280,Z1280⟩,Z2013,(R u120 Z2782 120)⟩,⟨⟨(R u7 Z706 7),Z3875,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1452 u61 61),(R u125 Z2318 125),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z902,Z3962,Z902,Z902⟩,(R Z1584 u96 96),(R u44 Z2440 44),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z947,Z3988,Z947,Z947⟩,(R u65 Z1673 65),(R u57 Z2496 57)⟩,⟨⟨Z315,Z3570,Z315,Z315⟩,⟨(R u7 Z1113 7),Z4079,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1875 u5 5),(R u120 Z2679 120)⟩,⟨⟨(R Z602 u5 5),Z3771,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1346 u59 59),Z2122,(R Z2829 u56 56)⟩,⟨⟨(R Z789 u96 96),Z3908,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1496,Z2357,(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3417,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z982,Z4006,Z982,Z982⟩,Z1727,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z385 1),Z3613,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1152 71),(R Z4099 u96 96),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1940 70),Z2700⟩,⟨⟨(R u6 Z642 6),Z3805,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1380,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u120 Z2887 120)⟩,⟨⟨Z845,Z3926,Z845,Z845⟩,(R Z1531 u96 96),Z2379,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3489,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1025 u5 5),Z4042,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1771 u43 43),Z2613⟩,⟨⟨Z457,Z3656,Z457,Z457⟩,⟨(R u57 Z1225 57),Z4118,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1979,Z2753⟩,⟨⟨(R u70 Z679 70),Z3854,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u76 Z1417 76),Z2283,(R u57 Z2926 57)⟩,⟨⟨Z880,Z3947,Z880,Z880⟩,Z1550,(R u107 Z2415 107),Z3271⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3522,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1073 6),Z4061,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1822,Z2647⟩,⟨⟨(R u107 Z519 107),Z3713,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R Z1294 u58 58),Z4146,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u120 Z2045 120),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z721 71),Z3879,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u125 Z1469 125),Z2331,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z913,Z3968,Z913,Z913⟩,Z1590,Z2459,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z951,Z3992,Z951,Z951⟩,Z1696,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3577,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1122 7),Z4084,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1903 u69 69),Z2683⟩,⟨⟨Z613,Z3776,Z613,Z613⟩,Z1354,(R u44 Z2130 44),(R u120 Z2835 120)⟩,⟨⟨(R u1 Z800 1),Z3912,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1502,Z2361,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3427,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z987,Z4012,Z987,Z987⟩,Z1736,Z2583⟩,⟨⟨(R u65 Z399 65),Z3619,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,Z4104,Z1163,Z1163⟩,(R u70 Z1949 70),Z2706⟩,⟨⟨(R u6 Z650 6),Z3816,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1388,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u120 Z2892 120)⟩,⟨⟨Z856,Z3930,Z856,Z856⟩,Z1536,Z2384,(R u125 Z3240 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3500,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z4047,Z1043,Z1043⟩,Z1778,(R Z2619 u59 59)⟩,⟨⟨Z466,Z3670,Z466,Z466⟩,⟨(R u57 Z1232 57),Z4132,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1997 71),Z2761⟩,⟨⟨(R u7 Z691 7),Z3861,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1429,Z2294,Z3052⟩,⟨⟨Z889,Z3952,Z889,Z889⟩,Z1571,(R u107 Z2420 107),Z3280⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3534,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1079,Z4065,Z1079,Z1079⟩,Z1835,Z2655⟩,⟨⟨(R u76 Z574 76),Z3732,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4151,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u120 Z2054 120),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z729 71),Z3883,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1482,Z2335,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z924,Z3974,Z924,Z924⟩,Z1610,Z2469,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z3998,Z958,Z958⟩,Z1707,Z2541⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3591,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1129 7),Z4089,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1914 6),Z2687⟩,⟨⟨Z625,Z3783,Z625,Z625⟩,(R (R Z1371 u89 89) u123 123),Z2161,(R u120 Z2839 120)⟩,⟨⟨(R u1 Z808 1),Z3916,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1514,Z2366,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3446,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,Z4033,Z1000,Z1000⟩,Z1744,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z431,Z3629,Z431,Z431⟩,⟨(R Z1186 u56 56),Z4108,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u7 Z1967 7),Z2713⟩,⟨⟨(R u70 Z664 70),Z3825,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1403,(R u44 Z2240 44),(R u120 Z2899 120)⟩,⟨⟨Z866,Z3936,Z866,Z866⟩,Z1540,Z2392,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3508,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1056 u69 69),Z4051,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u107 Z1789 107),Z2630⟩,⟨⟨(R u76 Z501 76),Z3689,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1269,Z4137,Z1269,Z1269⟩,(R u71 Z2003 71),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z700 7),Z3866,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1436,(R Z2301 u61 61),(R u44 Z3072 44)⟩,⟨⟨Z896,Z3956,Z896,Z896⟩,Z1579,Z2432,Z3296⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3548,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1095 70),Z4070,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1849 u108 108),Z2662⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3739,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨(R Z1321 u122 122),Z4156,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2074 57),Z2806⟩,⟨⟨Z739,Z3895,Z739,Z739⟩,Z1486,Z2341,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z929,Z3978,Z929,Z929⟩,(R u1 Z1644 1),(R Z2482 u108 108),Z3333⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458784 ok2458784)
