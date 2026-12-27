import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2436922 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 8523849851) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 15704563818) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691389105) (lf 1826911)) (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 16912449553) (lf 11879702699) (lf 11879702699)) (lf 15638143185) (lf 59930162520101)) (node (node (lf 88520954912905) (lf 3178809) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772813337) (lf 126456320278586) (lf 31339772813337) (lf 31339772813337)) (lf 16040714443) (lf 1941613)) (node (node (lf 14966579355) (lf 3228009) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 5973401685) (lf 9372026984762097385646))) (node (node (node (lf 172037) (lf 17249050861) (lf 172037) (lf 172037)) (node (lf 10994520702001000833058) (lf 12885426183) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 123710025195727)) (node (node (lf 5570224147) (lf 3195157) (lf 5570224147) (lf 5570224147)) (node (lf 91882494582086001678942224) (lf 131951596797976) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410416455883) (lf 1892455)) (node (node (lf 102815008792731) (lf 3227973) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 119860995244116) (lf 3825541145) (lf 3825541145)) (lf 16174948557) (lf 132507057873069)) (node (node (lf 123708011454621) (lf 3391859) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244527) (lf 52233044189211) (lf 141303419363505))) (node (node (node (lf 237585) (lf 141304358756543) (lf 237585) (lf 237585)) (node (lf 1417261) (lf 16107044871) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 12986944728738600517712)) (node (node (lf 99516339658901) (lf 3277089) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 17046683688) (lf 1482805) (lf 1482805)) (lf 5436448837) (lf 57731273498665)) (node (node (lf 4093911069) (lf 3490133) (lf 4093911069) (lf 4093911069)) (node (lf 94905178115550791936065562) (lf 123159932829786) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 51132995624981) (lf 1957999)) (node (node (lf 11476967587) (lf 3359103) (lf 11476967587) (lf 11476967587)) (lf 140200686117051) (lf 53332555817045) (lf 974947))) (node (node (node (lf 918828892453732484) (lf 141303419248833) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906250925) (lf 14227767313) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 9445746397716005126304)) (node (node (lf 100615582834835) (lf 3309867) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307680279) (lf 116560447045686) (lf 34638307680279) (lf 34638307680279)) (lf 1695823) (lf 59930565173323)) (node (node (lf 2214846491) (lf 3375457) (lf 2214846491) (lf 2214846491)) (node (lf 68723570860085) (lf 138553766936676) (lf 68723570860085) (lf 68723570860085)) (lf 14295802005) (lf 140203907735783)) (node (node (lf 1026915284114751620) (lf 12214255621) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 9371810785588751483038) (lf 123709890977997) (lf 138553767657652)))) (node (node (node (node (lf 9518817198302440767492) (lf 8523833451) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31339370061863) (lf 16912523388) (lf 31339370061863) (lf 31339370061863)) (lf 141300197744817) (lf 69825498701911)) (node (node (lf 401425) (lf 3195149) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 10200875032) (lf 11745452199) (lf 11745452199)) (lf 1044949476048404616) (lf 13134568226422340206660)) (node (node (lf 7969714099905612644488) (lf 3522875) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362543159) (lf 139650460008506) (lf 4362543159) (lf 4362543159)) (lf 8781650092566125297862) (lf 68726792478797)) (node (node (lf 1318945) (lf 3178861) (lf 1318945) (lf 1318945)) (lf 106115557138589) (lf 5973401625) (lf 62129722695761))) (node (node (node (lf 1220741) (lf 16980353213) (lf 1220741) (lf 1220741)) (node (lf 129204361732267) (lf 704519) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 140202833862815)) (node (node (lf 10403111059) (lf 3211543) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 12214255656) (lf 132504104607917) (lf 132504104607917)) (lf 129207314784459) (lf 108203214755541699262988326)) (node (node (lf 120409073885339) (lf 3227975) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288719513) (lf 128657088397396) (lf 106115288719513) (lf 106115288719513)) (lf 5839167571) (lf 139104127639757)) (node (node (lf 8265006124671624773776) (lf 3539315) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823350956087) (lf 104576584816600607743361050) (lf 141303419347121))) (node (node (node (lf 630813) (lf 140754602934462) (lf 630813) (lf 630813)) (node (lf 3288703013) (lf 17046683655) (lf 3288703013) (lf 3288703013)) (lf 14295802051) (lf 123710025212121)) (node (node (lf 6641530511650192507012) (lf 3227941) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538930286629) (lf 116560312827956) (lf 33538930286629) (lf 33538930286629)) (lf 7315497029) (lf 7584161893)) (node (node (lf 6241624093) (lf 3424599) (lf 6241624093) (lf 6241624093)) (node (lf 103916399583387) (lf 131956025983066) (lf 103916399583387) (lf 103916399583387)) (lf 12544200349672429731908) (lf 69826572574799)) (node (node (lf 29139809902627) (lf 3473791) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117039) (lf 68725718605909) (lf 1007699))) (node (node (node (lf 385031) (lf 1157563658807279808) (lf 385031) (lf 385031)) (node (lf 8707709976289488486564) (lf 14630469649) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503777987) (lf 7181475939)) (node (node (lf 819742003801809030) (lf 3375413) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 93696104730989123407757334) (lf 125356540198966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7449747535) (lf 109412288176133265261609034)) (node (node (lf 2080595991) (lf 3514795) (lf 2080595991) (lf 2080595991)) (node (lf 35738221977629) (lf 138553901154406) (lf 35738221977629) (lf 35738221977629)) (lf 52232775721031) (lf 140203907735727)) (node (node (lf 56627600613411) (lf 12885991488) (lf 56627600613411) (lf 56627600613411)) (lf 35738356260921) (lf 139103053766869) (lf 974903)))) (node (node (node (node (lf 1204359) (lf 8255266875) (lf 1204359) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 10201653272) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728441) (lf 52232909938767)) (node (node (lf 1450129) (lf 3326221) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 105563317338136) (lf 16040452263) (lf 16040452263)) (lf 1663051) (lf 13134568226422339960868)) (node (node (lf 7969822190145161560200) (lf 3375425) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953542185) (lf 123158187999296) (lf 35737953542185) (lf 35737953542185)) (lf 12396644407632502292496) (lf 68727060930637)) (node (node (lf 53330676293657) (lf 3285391) (lf 53330676293657) (lf 53330676293657)) (lf 7084401006900703232156) (lf 6510288921) (lf 13577312605488242360368))) (node (node (node (lf 319495) (lf 14093884496544902529118) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 15033171975) (lf 102816082649251) (lf 102816082649251)) (lf 5570617411) (lf 1008928926708908190)) (node (node (lf 46732801155093) (lf 3375385) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 704552) (lf 3691421747) (lf 3691421747)) (lf 129207314768067) (lf 130857454854342)) (node (node (lf 120409073868947) (lf 3293515) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565532881048) (lf 14630469718) (lf 105565532881048) (lf 105565532881048)) (lf 6107619411) (lf 132507057823917)) (node (node (lf 2885984291) (lf 3219847) (lf 2885984291) (lf 2885984291)) (lf 69823216705583) (lf 121510733373595) (lf 132506789224625))) (node (node (node (lf 1417361) (lf 141304359002337) (lf 1417361) (lf 1417361)) (node (lf 7315234853) (lf 1187880) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 141302345490649)) (node (node (lf 47830433718291) (lf 3408169) (lf 47830433718291) (lf 47830433718291)) (node (lf 11363464594523139899412) (lf 125356405981236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738507) (lf 13282160193960349040680)) (node (node (lf 14832345243) (lf 3342681) (lf 14832345243) (lf 14832345243)) (node (lf 855787295844155546) (lf 126458870415456) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544200349672429617172) (lf 69826438324303)) (node (node (lf 55528357437477) (lf 1106053) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866551) (lf 68725987057749) (lf 679987))) (node (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 15301640209) (lf 4228259887) (lf 4228259887)) (lf 14027382981) (lf 6913024067)) (node (node (lf 48930482233365) (lf 3506485) (lf 48930482233365) (lf 48930482233365)) (node (lf 104465954168998) (lf 138550679928886) (lf 104465954168998) (lf 104465954168998)) (lf 7449731143) (lf 131407546245291)) (node (node (lf 6375596055) (lf 3457381) (lf 6375596055) (lf 6375596055)) (node (lf 68723570810909) (lf 139653681234026) (lf 68723570810909) (lf 68723570810909)) (lf 47834326425623) (lf 140203773485263)) (node (node (lf 56628540137507) (lf 1089622) (lf 56628540137507) (lf 56628540137507)) (lf 96716463925156082222497824) (lf 123709890928845) (lf 7986798679)))) (node (node (node (node (lf 1597587) (lf 1711436586065690684) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 12080701492) (lf 1400875) (lf 1400875)) (lf 106115288670369) (lf 69825364451359)) (node (node (lf 1812111379) (lf 3260687) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688745) (lf 123155503644696) (lf 62125695688745) (lf 62125695688745)) (lf 58829979607107) (lf 15638241445)) (node (node (lf 50031738707987) (lf 3522881) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825639465) (lf 131954281152576) (lf 3825639465) (lf 3825639465)) (lf 15101206735) (lf 110016382146554406048989228)) (node (node (lf 123705863954585) (lf 3441009) (lf 123705863954585) (lf 123705863954585)) (lf 9298010295745849426076) (lf 14564368537) (lf 132507192107185))) (node (node (node (lf 1368199) (lf 14093884494345342271550) (lf 1368199) (lf 1368199)) (node (lf 837765199746654370) (lf 15435874311) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 1843297)) (node (node (lf 86321931657363) (lf 3244315) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959873587) (lf 15435874344) (lf 3959873587) (lf 3959873587)) (lf 5436448843) (lf 130857387475110)) (node (node (lf 2214830107) (lf 3342673) (lf 2214830107) (lf 2214830107)) (node (lf 34638576115755) (lf 15704342614) (lf 34638576115755) (lf 34638576115755)) (lf 6107586579) (lf 9298240007368016167084)) (node (node (lf 6644097059) (lf 3441021) (lf 6644097059) (lf 6644097059)) (lf 96111964126363120197550110) (lf 999920078253801626) (lf 9445818464107209818288))) (node (node (node (lf 1679493) (lf 141304358772929) (lf 1679493) (lf 1679493)) (node (lf 12684992683) (lf 12482723857) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 141302345441441)) (node (node (lf 47832447049751) (lf 3162411) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148056213) (lf 138550545711156) (lf 12148056213) (lf 12148056213)) (lf 14832738501) (lf 16175145189)) (node (node (lf 14832345237) (lf 3490139) (lf 14832345237) (lf 14832345237)) (node (lf 35738222026805) (lf 139653010145376) (lf 35738222026805) (lf 35738222026805)) (lf 14564368533) (lf 132507192090855)) (node (node (lf 88255274378863047984037892) (lf 327685) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551833759) (lf 68725718556749) (lf 2072757))) (node (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 15704342545) (lf 7449468971) (lf 7449468971)) (lf 15638077637) (lf 1876069)) (node (node (lf 84122774184073) (lf 3424567) (lf 84122774184073) (lf 84122774184073)) (node (lf 104465886920854) (lf 12482953274) (lf 104465886920854) (lf 104465886920854)) (lf 14966989007) (lf 130857723322538)) (node (node (lf 12819112095) (lf 3424615) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 103367511432038939215052822) (lf 9372026984762366017742)) (node (node (lf 127005338427555) (lf 15301910628) (lf 127005338427555) (lf 127005338427555)) (lf 11806208974138999439392) (lf 139103322218653) (lf 7919697976))))) (node (node (node (node (node (lf 286727) (lf 8389615723) (lf 286727) (lf 286727)) (node (lf 26940786663461) (lf 16107044869) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389089) (lf 53332690034775)) (node (node (lf 927837191354318982) (lf 3547567) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 16912621692) (lf 11879702695) (lf 11879702695)) (lf 15638077577) (lf 59930430971973)) (node (node (lf 101715094446217) (lf 3359035) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655861) (lf 128655343566906) (lf 3825655861) (lf 3825655861)) (lf 14966972615) (lf 62129722712165)) (node (node (lf 12819095703) (lf 3359083) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 48934106603545) (lf 9372022478413690945710))) (node (node (node (lf 303109) (lf 17249050845) (lf 303109) (lf 303109)) (node (lf 10994736874783114616866) (lf 12886007872) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 140202833862875)) (node (node (lf 5570256915) (lf 3227925) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783085) (lf 138548666662936) (lf 106114751783085) (lf 106114751783085)) (lf 129206509478091) (lf 57731273252903)) (node (node (lf 120407194837147) (lf 3342661) (lf 120407194837147) (lf 120407194837147)) (node (lf 94298575369917379513745432) (lf 123159530176596) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 132506252353741) (lf 139104127639781)) (node (node (lf 123708011454617) (lf 3424627) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244511) (lf 51133398278171) (lf 132507191877809))) (node (node (node (lf 368657) (lf 140203773386943) (lf 368657) (lf 368657)) (node (lf 3288703019) (lf 16107233392) (lf 3288703019) (lf 3288703019)) (lf 11953868503918561476612) (lf 12986944728738600517664)) (node (node (lf 117108525703317) (lf 3293473) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638579221) (lf 100067638165556) (lf 31339638579221) (lf 31339638579221)) (lf 6241787981) (lf 7584161895)) (node (node (lf 6241394717) (lf 3539285) (lf 6241394717) (lf 6241394717)) (node (lf 94905178124557991190806554) (lf 125358956118106) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 51133264076869) (lf 62129856929895)) (node (node (lf 11476983971) (lf 3383707) (lf 11476983971) (lf 11476983971)) (lf 106115691372719) (lf 68725987057755) (lf 974931))) (node (node (node (lf 253969) (lf 1157564759124345056) (lf 253969) (lf 253969)) (node (lf 12684992677) (lf 14228267092) (lf 12684992677) (lf 12684992677)) (lf 12027664488512300269574) (lf 9445746397715736690848)) (node (node (lf 100615985504407) (lf 3178801) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 12214517814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5436465227) (lf 59930565173291)) (node (node (lf 2214846487) (lf 3408225) (lf 2214846487) (lf 2214846487)) (node (lf 68723570860077) (lf 139653278580836) (lf 68723570860077) (lf 68723570860077)) (lf 990910679573102740) (lf 132507192058063)) (node (node (lf 1026919682161262724) (lf 12214902838) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 9371810785588483047582) (lf 139103322218715) (lf 1040503)))) (node (node (node (node (lf 1204357) (lf 8523833435) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 17046683653) (lf 31339370061861) (lf 31339370061861)) (lf 141300197744801) (lf 53332690001951)) (node (node (lf 663569) (lf 3244301) (lf 663569) (lf 663569)) (node (lf 12819226795) (lf 98966247473176) (lf 12819226795) (lf 12819226795)) (lf 1044953874094915720) (lf 13134568226422340206628)) (node (node (lf 7969822190145161576596) (lf 3178813) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772715033) (lf 116561118134336) (lf 31339772715033) (lf 31339772715033)) (lf 1712209) (lf 68726792478765)) (node (node (lf 35736342749209) (lf 3309933) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472885) (lf 6510288981) (lf 13577312605488510992464))) (node (node (node (lf 1351813) (lf 1153060608667254972) (lf 1351813) (lf 1351813)) (node (lf 102815948431523) (lf 1106006) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 140202699612367)) (node (node (lf 84672462880915) (lf 3227927) (lf 84672462880915) (lf 84672462880915)) (node (lf 864788446912544912) (lf 12482723880) (lf 864788446912544912) (lf 864788446912544912)) (lf 120410416439491) (lf 108203214782563297027211302)) (node (node (lf 102815008776339) (lf 3342663) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288703129) (lf 131955623329876) (lf 106115288703129) (lf 106115288703129)) (lf 6107603027) (lf 139104127639725)) (node (node (lf 8265006124671624741008) (lf 3252619) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823350956079) (lf 104576584825607806998102042) (lf 132507057660081))) (node (node (node (lf 630829) (lf 1153061708313116862) (lf 630829) (lf 630829)) (node (lf 4094042157) (lf 17046757502) (lf 4094042157) (lf 4094042157)) (lf 15369543875) (lf 123710025212113)) (node (node (lf 7822122132367603810436) (lf 3309861) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11363464596172608782372) (lf 12080300084) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315628109) (lf 62129454227497)) (node (node (lf 10805813403) (lf 3473751) (lf 10805813403) (lf 10805813403)) (node (lf 105015911211163) (lf 138553095848026) (lf 105015911211163) (lf 105015911211163)) (lf 12544200349672429731860) (lf 69826572574767)) (node (node (lf 55528088969251) (lf 3506559) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117023) (lf 51133398294557) (lf 1007667))) (node (node (node (lf 385055) (lf 3162371) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 14630920282) (lf 1433647) (lf 1433647)) (lf 15503843527) (lf 6778806339)) (node (node (lf 819742003734659206) (lf 3391797) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091751) (lf 126456051843126) (lf 105015777091751) (lf 105015777091751)) (lf 5302214727) (lf 109412288176133265261609002)) (node (node (lf 4228112411) (lf 3375461) (lf 4228112411) (lf 4228112411)) (node (lf 68723839311925) (lf 139653412798566) (lf 68723839311925) (lf 68723839311925)) (lf 52232775720983) (lf 140203773485287)) (node (node (lf 30239724216359) (lf 14227767301) (lf 30239724216359) (lf 30239724216359)) (lf 35738356260913) (lf 121510733455517) (lf 8523800679)))) (node (node (node (node (lf 1335431) (lf 8255135803) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 327687) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557105825) (lf 69825364451415)) (node (node (lf 1712273) (lf 3162383) (lf 1712273) (lf 1712273)) (node (lf 16040583343) (lf 116558433779736) (lf 16040583343) (lf 16040583343)) (lf 50033081294923) (lf 15906709733)) (node (node (lf 1269787) (lf 3408193) (lf 1269787) (lf 1269787)) (node (lf 35737953542169) (lf 125357211287616) (lf 35737953542169) (lf 35737953542169)) (lf 12396716465226540220432) (lf 68727060930605)) (node (node (lf 87045020344130017658339344) (lf 3309935) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9298023808194401697964) (lf 12691792317210438565912) (lf 13577312604388730732592))) (node (node (node (lf 581639) (lf 14093884496544902529086) (lf 581639) (lf 581639)) (node (lf 129204361715875) (lf 15033491552) (lf 129204361715875) (lf 129204361715875)) (lf 6644359235) (lf 1144037465621479582)) (node (node (lf 46732801187861) (lf 3490073) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 14630469672) (lf 3959857203) (lf 3959857203)) (lf 981897982156300482) (lf 130857454854310)) (node (node (lf 837756402579759250) (lf 3342667) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 15033172054) (lf 1531963) (lf 1531963)) (lf 5839151171) (lf 139104396091597)) (node (node (lf 6644080675) (lf 3375485) (lf 6644080675) (lf 6644080675)) (lf 69823216705567) (lf 122610245001371) (lf 9445818464107210014928))) (node (node (node (lf 1679505) (lf 141304359002305) (lf 1679505) (lf 1679505)) (node (lf 7315365933) (lf 12080021521) (lf 7315365933) (lf 7315365933)) (lf 14295867589) (lf 123710025113761)) (node (node (lf 47830836387863) (lf 3424553) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464596172608667668) (lf 126455917625396) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480331) (lf 132506789404901)) (node (node (lf 12684894365) (lf 3359067) (lf 12684894365) (lf 12684894365)) (node (lf 103366643761306) (lf 128657893703776) (lf 103366643761306) (lf 103366643761306)) (lf 121510599237829) (lf 69826438324271)) (node (node (lf 55528894308389) (lf 1089553) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866543) (lf 53332555767837) (lf 13651140118577370775602))) (node (node (node (lf 1433745) (lf 3227907) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 15302008932) (lf 7449485359) (lf 7449485359)) (lf 15637995717) (lf 6913024035)) (node (node (lf 48930482233353) (lf 3522869) (lf 48930482233353) (lf 48930482233353)) (node (lf 104465954168982) (lf 139650191573046) (lf 104465954168982) (lf 104465954168982)) (lf 7449862223) (lf 130307900137643)) (node (node (lf 6375858207) (lf 3539301) (lf 6375858207) (lf 6375858207)) (node (lf 95509714830349899919622172) (lf 138554572243056) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 103367511432038939215151174) (lf 140203773485231)) (node (node (lf 88858040197222780681601030) (lf 14630821978) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806208975238779568176) (lf 139103322218709) (lf 7986798647)))) (node (node (node (node (lf 1597603) (lf 1711436586065559612) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 12214255623) (lf 58827831877675) (lf 58827831877675)) (lf 141300197695649) (lf 69825364418639)) (node (node (lf 3422724115) (lf 3293455) (lf 3422724115) (lf 3422724115)) (node (lf 35737416605737) (lf 125354526933016) (lf 35737416605737) (lf 35737416605737)) (lf 12175256455500821782594) (lf 128108474179749)) (node (node (lf 10404224882845128286226) (lf 3547567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825639449) (lf 138551351017536) (lf 3825639449) (lf 3825639449)) (lf 16174948559) (lf 132507057873125)) (node (node (lf 123708011454623) (lf 3457393) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808193998979228) (lf 15101272217) (lf 141303419363561))) (node (node (node (lf 1630343) (lf 115457101795695841518534718) (lf 1630343) (lf 1630343)) (node (lf 1053937981860438178) (lf 15436144742) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 111063963566275) (lf 53332690051161)) (node (node (lf 99516071190675) (lf 3277083) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691405347) (lf 15704342568) (lf 3691405347) (lf 3691405347)) (lf 5167996997) (lf 1908841)) (node (node (lf 1946378261) (lf 3375445) (lf 1946378261) (lf 1946378261)) (node (lf 34638576115739) (lf 16107044950) (lf 34638576115739) (lf 34638576115739)) (lf 1744981) (lf 9298240007368015970476)) (node (node (lf 6644129827) (lf 3473789) (lf 6644129827) (lf 6644129827)) (lf 106115691405495) (lf 120960977551514) (lf 9445818464106941382832))) (node (node (node (lf 1417373) (lf 141304224686305) (lf 1417373) (lf 1417373)) (node (lf 15906218155) (lf 12483436602) (lf 15906218155) (lf 15906218155)) (lf 8412670172895966150788) (lf 9445746397716005191888)) (node (node (lf 84022336846697872777953286) (lf 3195179) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846777897163456660) (lf 139650057355316) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480325) (lf 131957033582820)) (node (node (lf 14832607389) (lf 3277149) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311931) (lf 126459138850916) (lf 68723839311931) (lf 68723839311931)) (lf 14832804037) (lf 140203907735787)) (node (node (lf 99517413499043) (lf 1089576) (lf 99517413499043) (lf 99517413499043)) (lf 7084410014100092207262) (lf 68725718556701) (lf 1876181))) (node (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 15704662122) (lf 4228243495) (lf 4228243495)) (lf 14027366537) (lf 59930430972003)) (node (node (lf 101715094462613) (lf 3473719) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 119859250413626) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 1071986469458493610)) (node (node (lf 14966595743) (lf 3457383) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 103367511432038389123694614) (lf 9372026984762366017710)) (node (node (lf 127005875298467) (lf 15435874309) (lf 127005875298467) (lf 127005875298467)) (lf 106115691421873) (lf 9298167940976811278492) (lf 7919566904))))) (node (node (node (node (node (lf 286739) (lf 8389615707) (lf 286739) (lf 286739)) (node (lf 31338833174565) (lf 16107217008) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744825) (lf 69825498701915)) (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (node (lf 12819243183) (lf 17046683665) (lf 12819243183) (lf 12819243183)) (lf 1044953874766020804) (lf 59930430971941)) (node (node (lf 119307280490633) (lf 3391803) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558569) (lf 131953878499386) (lf 35737953558569) (lf 35737953558569)) (lf 16040714439) (lf 68727060930667)) (node (node (lf 14966579351) (lf 3391851) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 6510288983) (lf 1974385))) (node (node (node (lf 565253) (lf 16980484317) (lf 565253) (lf 565253)) (node (lf 96218878664867) (lf 14227767303) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933327044768) (lf 123710025195679)) (node (node (lf 10134659219) (lf 3277077) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 139648178307096) (lf 132503030849709) (lf 132503030849709)) (lf 120410282221763) (lf 108203214782563847118798918)) (node (node (lf 102814874558611) (lf 3162439) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719541) (lf 125358553464916) (lf 106115288719541) (lf 106115288719541)) (lf 16175079633) (lf 130307900350669)) (node (node (lf 7084274890716363292816) (lf 3473779) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823350956091) (lf 104576584825608357357961290) (lf 141303419347177))) (node (node (node (lf 630801) (lf 140754603065566) (lf 630801) (lf 630801)) (node (lf 3020251173) (lf 16912449543) (lf 3020251173) (lf 3020251173)) (lf 11953940561512599404548) (lf 12986944728738332016672)) (node (node (lf 117110136316053) (lf 3522851) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661834789) (lf 102266661453876) (lf 33538661834789) (lf 33538661834789)) (lf 7315529805) (lf 62129454243881)) (node (node (lf 4093878293) (lf 3359063) (lf 4093878293) (lf 4093878293)) (node (lf 105016045559979) (lf 126458467762266) (lf 105016045559979) (lf 105016045559979)) (lf 51133264076821) (lf 69826572574827)) (node (node (lf 93469629776035) (lf 3408255) (lf 93469629776035) (lf 93469629776035)) (lf 106115691372703) (lf 53332555816989) (lf 974899))) (node (node (node (lf 385041) (lf 1157564759124345024) (lf 385041) (lf 385041)) (node (lf 15906218149) (lf 704529) (lf 15906218149) (lf 15906218149)) (lf 12027736546106338197510) (lf 9445746396616225063072)) (node (node (lf 100615985488019) (lf 3211569) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 119858981978166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5436465223) (lf 61030076801099)) (node (node (lf 4228128799) (lf 3440993) (lf 4228128799) (lf 4228128799)) (node (lf 68723570860061) (lf 128658296356966) (lf 68723570860061) (lf 68723570860061)) (lf 52232775721043) (lf 132507192058031)) (node (node (lf 1026919682631049348) (lf 12483338298) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 9371806279240076607646) (lf 123709890977949) (lf 974951)))) (node (node (node (node (lf 1335429) (lf 8523833403) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 17046741118) (lf 57727649128485) (lf 57727649128485)) (lf 106115557171377) (lf 69825498701903)) (node (node (lf 1187977) (lf 3260685) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 100065759117336) (lf 16040452267) (lf 16040452267)) (lf 1044953874766020744) (lf 13134550210374361710628)) (node (node (lf 7969822186296669536392) (lf 3309887) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825655849) (lf 12885606464) (lf 3825655849) (lf 3825655849)) (lf 62128917192783) (lf 68727060930661)) (node (node (lf 35736342732825) (lf 3342701) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472877) (lf 53332287332377) (lf 13577312605488510992432))) (node (node (node (lf 1613957) (lf 2089087) (lf 1613957) (lf 1613957)) (node (lf 129204227498147) (lf 14630469639) (lf 129204227498147) (lf 129204227498147)) (lf 6644342851) (lf 140202699612319)) (node (node (lf 1220629) (lf 3277079) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 12885426216) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 129206509461699) (lf 131407277777063)) (node (node (lf 120407194820755) (lf 3162443) (lf 120407194820755) (lf 120407194820755)) (node (lf 105565532897460) (lf 138552693194836) (lf 105565532897460) (lf 105565532897460)) (lf 5704933443) (lf 139104396091621)) (node (node (lf 1335331) (lf 3449251) (lf 1335331) (lf 1335331)) (lf 69823350956063) (lf 122610379350219) (lf 141303419314385))) (node (node (node (lf 9887797121271134814212) (lf 140203706269886) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315267629) (lf 10201735192) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 141302345490653)) (node (node (lf 7822230220957683957892) (lf 3162407) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363464596172608782356) (lf 119858847760436) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027432139) (lf 7047258153)) (node (node (lf 10537361557) (lf 3490135) (lf 10537361557) (lf 10537361557)) (node (lf 104466222637226) (lf 139652607492186) (lf 104466222637226) (lf 104466222637226)) (lf 12544182333624451366932) (lf 69826438324327)) (node (node (lf 55528894275619) (lf 3539327) (lf 55528894275619) (lf 55528894275619)) (lf 105015911309487) (lf 68725718605901) (lf 811091))) (node (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 15033171985) (lf 3288719403) (lf 3288719403)) (lf 127007486173379) (lf 6778806307)) (node (node (lf 1253401) (lf 3424565) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 128655075131446) (lf 105015777091735) (lf 105015777091735)) (lf 7449731147) (lf 109412288176132714901618730)) (node (node (lf 6375596059) (lf 3391845) (lf 6375596059) (lf 6375596059)) (node (lf 68723839311901) (lf 131957099724906) (lf 68723839311901) (lf 68723839311901)) (lf 48934106488855) (lf 131407411994831)) (node (node (lf 56628003282983) (lf 14228168788) (lf 56628003282983) (lf 56628003282983)) (lf 35738356228129) (lf 139103053766861) (lf 8523800663)))) (node (node (node (node (lf 1597575) (lf 2072701) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582280) (lf 1105960) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728433) (lf 52232909938719)) (node (node (lf 1204243) (lf 3211535) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 10201251864) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979623499) (lf 130307766132901)) (node (node (lf 50031738724379) (lf 3440961) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362543157) (lf 126456722931776) (lf 4362543157) (lf 4362543157)) (lf 14027448525) (lf 68726792429645)) (node (node (lf 87046200935750735069642768) (lf 3375473) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9298023808194401697948) (lf 15101272277) (lf 141303419363565))) (node (node (node (lf 1122439) (lf 14093884496544902398014) (lf 1122439) (lf 1122439)) (node (lf 129205167055019) (lf 15301640199) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 1144037465621381278)) (node (node (lf 83417800140907063963435012) (lf 3162395) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187619) (lf 15033172008) (lf 3557187619) (lf 3557187619)) (lf 1053955576194228418) (lf 1071984270166769830)) (node (node (lf 981871590655615122) (lf 3178833) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33539064487979) (lf 15301640278) (lf 33539064487979) (lf 33539064487979)) (lf 5839151123) (lf 139104396091565)) (node (node (lf 2886000675) (lf 3391869) (lf 2886000675) (lf 2886000675)) (lf 69823216672815) (lf 122060556427466) (lf 9445818464107210014896))) (node (node (node (lf 1286277) (lf 141304358904033) (lf 1286277) (lf 1286277)) (node (lf 11879686315) (lf 12080783412) (lf 11879686315) (lf 11879686315)) (lf 15369609413) (lf 141302345490593)) (node (node (lf 47832447000599) (lf 3457321) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 128654940913716) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 15638257893)) (node (node (lf 14832378013) (lf 3391835) (lf 14832378013) (lf 14832378013)) (node (lf 104466155389082) (lf 131956428636256) (lf 104466155389082) (lf 104466155389082)) (lf 14832836821) (lf 69826438291503)) (node (node (lf 55528894341157) (lf 1187973) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866527) (lf 68725987057741) (lf 2072805))) (node (node (node (lf 1695889) (lf 3260675) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 15435874321) (lf 3154468903) (lf 3154468903)) (lf 13356277897) (lf 7181459523)) (node (node (lf 84628054252200188107210772) (lf 3359031) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101167352037526) (lf 105565599039546) (lf 101167352037526) (lf 101167352037526)) (lf 14027448523) (lf 131407411765419)) (node (node (lf 10805829787) (lf 3359079) (lf 10805829787) (lf 10805829787)) (node (lf 106115557187765) (lf 139654083887216) (lf 106115557187765) (lf 106115557187765)) (lf 103367511432038939215151126) (lf 140203773452495)) (node (node (lf 88859811084653856798556166) (lf 15033475168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208975238779568160) (lf 123709890928797) (lf 7986667575)))) (node (node (node (node (lf 873787397950718084) (lf 14020088513050138345532) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831894059) (lf 12214919222) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 69825364418591)) (node (node (lf 1812127763) (lf 3326223) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446953) (lf 126454038577176) (lf 62126769446953) (lf 62126769446953)) (lf 12175328513094859710530) (lf 15906676933)) (node (node (lf 10404368998033204142098) (lf 3178821) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543145) (lf 139650862661696) (lf 4362543145) (lf 4362543145)) (lf 132506252353743) (lf 139104396091627)) (node (node (lf 106113677893785) (lf 3482023) (lf 106113677893785) (lf 106113677893785)) (lf 1564735) (lf 123159866671256) (lf 132507192074417))) (node (node (node (lf 1122313) (lf 141304358887647) (lf 1122313) (lf 1122313)) (node (lf 1053944579064430763) (lf 15704342535) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 53332690051153)) (node (node (lf 117108257235091) (lf 3178785) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959840803) (lf 16107044904) (lf 3959840803) (lf 3959840803)) (lf 6241755211) (lf 62129454243941)) (node (node (lf 6241361947) (lf 3391829) (lf 6241361947) (lf 6241361947)) (node (lf 94905178124558541550665770) (lf 16912449622) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 48933972369429) (lf 9298226494919463764140)) (node (node (lf 87650737709102135901454371) (lf 3506557) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691405487) (lf 122060489179290) (lf 9445818463007429755056))) (node (node (node (lf 1679517) (lf 141304224686273) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 12885426193) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 84023517438318590189256710) (lf 3244331) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (lf 15906611405) (lf 1925227)) (node (node (lf 8117414157133615939732) (lf 3318163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064504365) (lf 128658162139236) (lf 33539064504365) (lf 33539064504365)) (lf 121510330671253) (lf 132507192090831)) (node (node (lf 125905692565667) (lf 12080021509) (lf 125905692565667) (lf 125905692565667)) (lf 9371810785588751548590) (lf 105180088500219139439820828) (lf 1876149))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 16107044881) (lf 7449468967) (lf 7449468967)) (lf 15638143173) (lf 57731139264549)) (node (node (lf 101715631349911) (lf 3506487) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737953558581) (lf 123157785346106) (lf 35737953558581) (lf 35737953558581)) (lf 13893198023) (lf 129758144315562)) (node (node (lf 10671579287) (lf 3506535) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 1777753) (lf 8855513644349823500462)) (node (node (lf 127005875364007) (lf 15436128358) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421857) (lf 9298154428528259072156) (lf 64878166081592))))) (node (node (node (node (node (lf 548883) (lf 8389615675) (lf 548883) (lf 548883)) (node (lf 57727112241189) (lf 16912449541) (lf 57727112241189) (lf 57727112241189)) (lf 106115691323553) (lf 53332690001999)) (node (node (lf 270353) (lf 3178765) (lf 270353) (lf 270353)) (node (lf 16040468655) (lf 17046839422) (lf 16040468655) (lf 16040468655)) (lf 972891882010476680) (lf 57731139018789)) (node (node (lf 6789122479188201341064) (lf 3440955) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953558553) (lf 138550948364346) (lf 35737953558553) (lf 35737953558553)) (lf 16040845519) (lf 68726792478821)) (node (node (lf 14966841503) (lf 3457387) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 53332287348761) (lf 62129856913489))) (node (node (node (lf 1122437) (lf 16980484285) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 14228185172) (lf 102816082665643) (lf 102816082665643)) (lf 9445602263833815416992) (lf 140202833862863)) (node (node (lf 10403094675) (lf 3162391) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 12080021544) (lf 132504104607919) (lf 132504104607919)) (lf 129206375243971) (lf 108203214782563847118798886)) (node (node (lf 120407060603027) (lf 3211591) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107974297) (lf 126458065109076) (lf 101717107974297) (lf 101717107974297)) (lf 8855446076609906966672) (lf 130307900350637)) (node (node (lf 8264866511433774596240) (lf 3506547) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356211743) (lf 104576584825608357357961242) (lf 132507057856721))) (node (node (node (lf 368669) (lf 140754603065534) (lf 368669) (lf 368669)) (node (lf 7315234859) (lf 16912539772) (lf 7315234859) (lf 7315234859)) (lf 13758931139) (lf 12986944727638820388896)) (node (node (lf 117110136348821) (lf 3178789) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538661834773) (lf 105565196386356) (lf 33538661834773) (lf 33538661834773)) (lf 6241755205) (lf 7047274537)) (node (node (lf 6241361941) (lf 3408215) (lf 6241361941) (lf 6241361941)) (node (lf 105016045559963) (lf 128657491050586) (lf 105016045559963) (lf 105016045559963)) (lf 48933972254741) (lf 69826572574823)) (node (node (lf 1351717) (lf 3441023) (lf 1351717) (lf 1351717)) (lf 140200686117047) (lf 51133398294605) (lf 1007715))) (node (node (node (lf 647185) (lf 1157564759124213952) (lf 647185) (lf 647185)) (node (lf 15906349229) (lf 1187926) (lf 15906349229) (lf 15906349229)) (lf 13893165251) (lf 6913040483)) (node (node (lf 711652314142883974) (lf 3309873) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104703966975552176150) (lf 123157516910646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6376005711) (lf 58830516477995)) (node (node (lf 6375612447) (lf 3490145) (lf 6375612447) (lf 6375612447)) (node (lf 35738221977645) (lf 131956831289446) (lf 35738221977645) (lf 35738221977645)) (lf 48934106587207) (lf 140203907735759)) (node (node (lf 1368103) (lf 12885426181) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 121510733455565) (lf 974935)))) (node (node (node (node (lf 1597573) (lf 8255266907) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 1187975) (lf 57727112224777) (lf 57727112224777)) (lf 106115557171361) (lf 69825498701855)) (node (node (lf 1319057) (lf 3293453) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 102264782405656) (lf 12819226791) (lf 12819226791)) (lf 1044953874766004360) (lf 13134568224772871192612)) (node (node (lf 7969822190145161576584) (lf 3350935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3825655833) (lf 119859653066816) (lf 3825655833) (lf 3825655833)) (lf 62128917192781) (lf 62129722662957)) (node (node (lf 53330676293661) (lf 3162479) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472861) (lf 5973385241) (lf 13577312605488510795824))) (node (node (node (lf 188423) (lf 69826438225983) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 14630838362) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 1144037465621479630)) (node (node (lf 46732801122323) (lf 3293463) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080969475564880016) (lf 14227767336) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 129207314800843) (lf 131407143297191)) (node (node (lf 120409073901723) (lf 3195211) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717040857240) (lf 139652204838996) (lf 101717040857240) (lf 101717040857240)) (lf 5704933395) (lf 132507057823949)) (node (node (lf 2617548835) (lf 3187075) (lf 2617548835) (lf 2617548835)) (lf 69823216705591) (lf 122610379350171) (lf 141303419314353))) (node (node (node (lf 1286289) (lf 141304359002353) (lf 1286289) (lf 1286289)) (node (lf 4094009381) (lf 327697) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 123710025212065)) (node (node (lf 1237015) (lf 3211559) (lf 1237015) (lf 1237015)) (node (lf 11363446580124630417428) (lf 123157382692916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13758980293) (lf 7584161833)) (node (node (lf 12684861595) (lf 3178841) (lf 12684861595) (lf 12684861595)) (node (lf 104466222637210) (lf 125359358771296) (lf 104466222637210) (lf 104466222637210)) (lf 12544200348022960848916) (lf 61030076833839)) (node (node (lf 29140078370853) (lf 1089543) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309471) (lf 68725718605853) (lf 811059))) (node (node (node (lf 9961593105864873607174) (lf 3195139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719399) (lf 15033573472) (lf 3288719399) (lf 3288719399)) (lf 1035941177349128326) (lf 7181492323)) (node (node (lf 48929945346069) (lf 3473717) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 131953610063926) (lf 105015642742935) (lf 105015642742935)) (lf 6375989319) (lf 131407546245323)) (node (node (lf 4228112407) (lf 3424613) (lf 4228112407) (lf 4228112407)) (node (lf 68723570810925) (lf 138554169589866) (lf 68723570810925) (lf 68723570810925)) (lf 52232641470535) (lf 131407411994799)) (node (node (lf 56628540153895) (lf 704517) (lf 56628540153895) (lf 56628540153895)) (lf 35738222010401) (lf 139103053766813) (lf 8523800631)))) (node (node (node (node (lf 1335443) (lf 1711436586065690716) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678565896) (lf 12080021511) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197728417) (lf 69825364451407)) (node (node (lf 1543675923) (lf 3244303) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 119856968712216) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 15638241477)) (node (node (lf 50031738740763) (lf 3473729) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638497305) (lf 128655746220096) (lf 31339638497305) (lf 31339638497305)) (lf 123709085573325) (lf 68726792429613)) (node (node (lf 106113677910169) (lf 3408241) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401632412) (lf 123709622493337) (lf 132507192107217))) (node (node (node (lf 1237127) (lf 14093884496544365527102) (lf 1237127) (lf 1237127)) (node (lf 129205167022243) (lf 15301927012) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 1144036915530023070)) (node (node (lf 83418980732527781374738436) (lf 3195163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557187603) (lf 15301640232) (lf 3557187603) (lf 3557187603)) (lf 1679437) (lf 127558852591782)) (node (node (lf 1286173) (lf 3211601) (lf 1286173) (lf 1286173)) (node (lf 33539064487963) (lf 15435874390) (lf 33539064487963) (lf 33539064487963)) (lf 6107586627) (lf 9298240007368016167116)) (node (node (lf 3422871587) (lf 3416479) (lf 3422871587) (lf 3422871587)) (lf 69823216672799) (lf 122060556427418) (lf 8892402629997261095088))) (node (node (node (lf 1417349) (lf 141304358904001) (lf 1417349) (lf 1417349)) (node (lf 11611234469) (lf 12215001142) (lf 11611234469) (lf 11611234469)) (lf 15369674949) (lf 123709890896033)) (node (node (lf 47832446984211) (lf 3522857) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685058213) (lf 131953475846196) (lf 12685058213) (lf 12685058213)) (lf 15906513101) (lf 16175145191)) (node (node (lf 12684861589) (lf 3440987) (lf 12684861589) (lf 12684861589)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (lf 14564368581) (lf 110620845065368920025317422)) (node (node (lf 88253503491431971867082756) (lf 10201636888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551833775) (lf 68725987057693) (lf 2072789))) (node (node (node (lf 1302663) (lf 3326211) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 15436226662) (lf 4228243499) (lf 4228243499)) (lf 15638143175) (lf 7181459491)) (node (node (lf 84628054252196339615170568) (lf 3408183) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 855785096552431766) (lf 116560715481146) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448519) (lf 130857723322570)) (node (node (lf 10805829783) (lf 3408231) (lf 10805829783) (lf 10805829783)) (node (lf 106115557187757) (lf 139654889193596) (lf 106115557187757) (lf 106115557187757)) (lf 103367511405016791359471638) (lf 140203773452463)) (node (node (lf 100617059360931) (lf 15301640197) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238511067168) (lf 139103322218701) (lf 7919698008)))) (node (node (node (node (lf 1089541) (lf 1711436585126035516) (lf 1089541) (lf 1089541)) (node (lf 58827831861283) (lf 12483354682) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 105784551419033653416149022)) (node (node (lf 3422740499) (lf 3178773) (lf 3422740499) (lf 3422740499)) (node (lf 91880723694654925561987088) (lf 128653061865496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 113813212455107) (lf 1062977070777794724)) (node (node (lf 87421711769747) (lf 3195205) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543129) (lf 14227783764) (lf 4362543129) (lf 4362543129)) (lf 15101206733) (lf 132507057873101)) (node (node (lf 123705863938201) (lf 3359091) (lf 123705863938201) (lf 123705863938201)) (lf 35738356244535) (lf 1794139) (lf 141303419363537))) (node (node (node (lf 684626317392527492) (lf 141304358887615) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053944579064422562) (lf 15704580202) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734412128323) (lf 53332690018337)) (node (node (lf 117108525670547) (lf 3211553) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 16912449576) (lf 3959840787) (lf 3959840787)) (lf 7315497035) (lf 7047274597)) (node (node (lf 2214830101) (lf 3424597) (lf 2214830101) (lf 2214830101)) (node (lf 94905178124558541550665754) (lf 17046683734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 51132995625029) (lf 9298240007367613317292)) (node (node (lf 11208532131) (lf 3539325) (lf 11208532131) (lf 11208532131)) (lf 106115691405471) (lf 1810525) (lf 1007735))) (node (node (node (lf 1679533) (lf 141304224555201) (lf 1679533) (lf 1679533)) (node (lf 12685025453) (lf 12886089792) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 9445746397716005191840)) (node (node (lf 87421443301523) (lf 3260715) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638441930775) (lf 105565330604086) (lf 34638441930775) (lf 34638441930775)) (lf 8707854109071898132676) (lf 61030211084331)) (node (node (lf 1302559) (lf 3342687) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 131956697071716) (lf 33539064504349) (lf 33539064504349)) (lf 14832803989) (lf 132507192090799)) (node (node (lf 810742502000967812) (lf 12080685108) (lf 810742502000967812) (lf 810742502000967812)) (lf 9371810785588751548574) (lf 123709890978005) (lf 1745077))) (node (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 16107315312) (lf 7449600047) (lf 7449600047)) (lf 15637979273) (lf 59930162520133)) (node (node (lf 119309428007063) (lf 3522871) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772813353) (lf 125356808634426) (lf 31339772813353) (lf 31339772813353)) (lf 14966972619) (lf 130857655943338)) (node (node (lf 12819095707) (lf 3539303) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 53332287348821) (lf 9372026984762365821102)) (node (node (lf 819750800901554310) (lf 15704342533) (lf 819750800901554310) (lf 819750800901554310)) (lf 141300197744829) (lf 9298167940976408625308) (lf 6980042808))))))
set_option maxRecDepth 524288 in
private def p2436922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2206440894098332504478c96911e124f64db893c982f270c4e04c158e1a27da609c5c310353046333868c981f1f9c3fd4c0d867a240e442890298171f9c3fe4c098db2301e22b848e980b25244d689c6925326ac49446118fe214c430884610ae5300e36a86b691bf264446f4c0185660d841654bff938625d25fcc6670d152e5e2828b9697e31ddc282808297bf08dc37f4bdd8cd21c0c3754bbd8eb21bfa5d1c7e310652e8633487070dd12e6e4d989839386260a5cbc293010517b633486ec870b0e145a9880316ae20245ac8b970bda2e844224b97870a2d4c4078b4110122d645198a6f17e20f4c2f6880316ae2e8c423472b89a616ea2f6c38516a6200c5ab880916b217b44218a3314de203c5a08bf1051a0d341bd8b110ed22d543bb8bdd16a117b62f6838516a620245ac880f168229bc519872b172e14042da472b8bda0e145a9880916b2203c5a087bf17361cac3ba876716a22ef45aa4bdd870a2d4c4018b5707022f7c5674b9b870a2d4c4048b5910062d5c424885316222e6c4278b550bda203c5a085b7070a2d4c4018b5707022b3c18a880916b2203c5a08a6f146604bc0418777173e2d425cdc38516a6203c5a08a6f14660d341a7828d025e020a5cbc3d507a6020a2f6c38516a6200c5ab880f168217b453789f50bde01841c18a33172e0d341a78227025e2e6a5cbc38516a620245ac83c1172e2c425ecc7671793213c4224b9790062d5c3df87d9159e0c545cb4bb185c61a9c47dc8fb12f726744bd4b9b9762020a1c2c38516b22e6c599438597f22d5c1c28bd9046a08dc1178a6f146627d44058bdd168212c425784a9003a020c03081310bde2fea5cdcbf916ae2f641c286f5046a29bc5198bc907820f54588808309fe2e6c4224bc997b20e145fc8b570dea2f244234bf9870a2f6411a8237045e29bc51989f5100220145ac8b41096212bc254801d010601845fc813107aa2ff60ad834e97f70d3c0c385b697f30e145ec8235046e29bc51989f5100220145ac8b4109622fc400e8bf7826216da5f7c3bf069d25c643f897097d303541724be583de0b8a5edc5750a962ece5f48944870b2f6411a822f14de28cc4fa8be5070a2d64400880b16ae2d04097812901061ca403086f70bda141c2da438597ca2f6411a822f14de28cc4fa838516ae20145a0812f02522fc45ed80610b6a208626e86f6870b2f645f2834b070a2084423438597662f641c286f1174620aa5d9cbd917ca0d2c5378a3317de2f6c0c08bb297df29bc4fa81510e521bda5f2c38514de28cc5f285bd1682202c4028b5917de2d5a5fac309173d2fce1ea834e97df0d3c1ea8bdb108a208641086f697cb0e145ec8235045e1efc5f28b41101620145ac8b5717de1bdc391871d169e2d545fa83d107822b9c58887d917e62b3a5fac385069d2fce17e8b9c97df210c1a74be594de28cc4fa85bb17e22d644008b5717ca17bc030438597b208d45378a3306920e145ac8bef16ae20145a085bd17e318b4315808297df0e145ac8bd9068a1efc1bd838116222b3c5f68b550faa2f545a74bed909e1d6c4234be9910a24ea1c2cbd9069208bc53789f51002202c5ab8b41070a01845f2c5ed0b752f8e2f6806097b32f641a98a3314de2f8c5ac8be917b61bfc37c8bd913ea2f945ab8805168212bc0418beb87a60d525f4cbe316b22f641ea835497cb0e143944be397b229bc4fa880116ae2f8c1a98bdd90022d5c1c28bdc97c71bf4394838506a52f665378a3313ea2f8c0a78bd9025e2f845ed8b5910022f745ab87290df92f8637c86ff04ce134c0304bd997c6053c53789f516822f844028bd89737213c5cd4be394de28cc4fa8be9025e04a41a68be30df21bfc39484af16ae020c4008be497d31efc5a0880b100a2d645ab834d17c60f441e086f915ce2c4438e872306122d545ce8b4e97cf0a3c0e24be587a62d625f1c17f14de28cc4fa829301061dc42808b590dfa20044058b57168204a43944be1968220145ab880b16b20dec1c08b11159e1be43ad876b16aa2d445efc7bf062a1b0c3fc4bdd94de27d4400880b16ae2d041c184a900c12f6e3b987710105222644a8871809a21c44444bd98e522d5a5ebc7430d4d2f5618a8b9c90d721ac0044bd389621bf25e8c009009a21ac4d78886979f270c47a4bcd8d921a2a5e5c30917392f26429884f16222e6e5cd8b54978f1b243fb4bc58afa1fda395cbc5095e2d4c401872a978b16d43158b5910021cae3eb8b568e531cac3948060978712bc5e0c62b0b692efe1ba834e977b2dec5c94bbb8fde0ebc4194bb986d620625dbc467176b12ac21d4bb19012203c5ac8b410c562ec428085bd0b6a0d2c5d9c82310912ec6422884d10460d2c2db4baf801201bc43789b111292eb644a806e97570c243fc4ba990fa26e25d3c4370ded2e963f487f70ff61b0c1848b18974721445d0c84f16aa214c5888b9b16652e7e36187e50ff12e7636487f897371f9c5cd87f90d9e2ad25cdc31d15692e663f387f8972f1f5c5cacb7b0ff52e4e36187f697232b4c3618ad6971f0c5456f4b8d970a2e2e56f8b89863a2aa25c3cb270d862caa5c2c30d06122ab25c1cb8115be0c545614b8186060c245634b7f96fe2d6c3618b5e96ff1afc3648b6696fb2cd42c28b4e96f72dec58f858516452dee2c5858116652de6099800b00c1) (ReplayFast.packedGroup 6 0x34cc53387e700a229fc4118053009e17ec3248a0f14f72e743fc8a730d7629ea507c309063e283c52b8a4d01c203146864a6b8612308a442c80718650146698805110ae19345378a5f14ce161467140519a6634c453388230b7e014452f809114d61d6c4428cad14f7024c0468457091e15f42cc8c0f063e2932535c093012222143dd4a5b87a2211a442c6bb0fce346a028c0930122023c69d8a5700a2221421288430f761aec3fa87f9061a2942442c2fb065634e2028cd3b14ae2a0c0498091011e01440278a5514d6210c1e087b914b60e64380880706c2109c442881c94d734ec52b8a830122023c212842306ae221404980911036207c401870114f61d6c3dc488585f618044d988851a6a29ac60786230b0a29ba69dc091011e0f1c21282fb065234e65268d378b12303a69ac8050a621f9c69a8953133e169c3e9811305620ae452a8c2d14b534d669a87610eb629dc3378a7a9a6b024c04887bb0dae1b6453b866714e534ce411807500e217a42f986309a63208c03a80710c6a177c31b4d2f8d76301a696cbff136527064e0899593862652695c093011a1aec366848f08ae29ca694c0c50221349e63f881a9a4b31fc4184d23936a258a690c7430cde1a9268fc457173a29ca68ec2b10595346e64e8a50998716446614d198b161fda680c8091a01345e101878c9a2b162c5c94d1381620b3a688c1ef0d4d21ee0f787d30d4e21ec4d048f9935a23e2687c9c712f326b44bc45478fa6267c44288e912d60b3c2a3868c997f163c3fe49458b1e330a411c07500e2208c4a286349047014c02788230bfe188c2fe4823928a298c5338a6f0afe1f54411882514e61f9c65f87f69a1725344b488fc99e7251c4db89a099c7338c60749458c922512507c08f011a0bec18f810f149925165318a67141e18042df894517b7293453385810fce33ca4a2c5810fce14a4049808f011a043c08482fb015a33f449d8885128a15cc3fe845d0d761232507c0cf14c6299c30085bf011e02345078a550fce16045ed80ad016229344368110941f342c0678a670a52024c047808d00e2283c3f385810aea2514442893b0a9210f468880e91a1e0442688c43d14ce160468680e1149a299c3f38093011a123c35d8cc50ff9343e17d87fd0d76123a686c08f011a01c450780e701d60c9c0884d0b819e299c056858117b714a43f38bda9a131f9c06a85749a0f0a743c64d058e821eda681c5290a9134063a2883099ff15343e187f699fb14a42a54cfb8d921ffa67cc30f184933de0fd86b899eb07ec35b4cf3998a1fea678c4b50b7924661fa888391062462677c74d0d4933b6304883099d7317c40e4ce985720b925d4cba912dd339e3f286bf0fed33963668a5099c70c745284ce18e9a1a9a66fc6cd05f61ff266ec53310d532864018707103123d61868ca0916323d44e188b099b719a438186c90d1121be4d8886e911322240374cd985f61ffa66bc2b105c9335637686eb097e126a669c2fb183530963f28c2499a30c5415983590595221e443804c997f024c04886bb0d9232fa667c6010cc133361818c229997303c5334cc98a52331e058854a998b0c845284cc3863e1fea436c2fb0ff521ae436886a9983319c5334cbf8f7a29fa65ec36b103532ee05882cc90fb1a244b7887d1372205a4c9c06f0eae226c4ae89929973086c10f85a70b4a045408c8499092a2f42496c9af12590e5621b84cf08b50e4e1ca805b07253196400881b136622144e08bba983b148c632438f871e307265bc765196b07e43594cb389ba01842fc873c9963136422d4caf8eca1eea656c05100a6024c39e87bc97c717bc5f14cab8ece146c3dd4ca9878e2122653c1a3021d32962cd8662994711ac3584ca18fd21ff264fc3190ffd327618e87f899371b5c3594c99862a303a64bc5850ff5325635d87f6992715f43ff4c918d761fe2647c7e90ff132364ff870713ed322e3f286bf0ff132262be87fa990f1b343fc4c8583ce1aca641c6cf0ff1320640b8c7f982e26ca63ec7ef075220d24a4c9ad129131ee4e1894498f32ffc4b54c7786361fea63ac7e30fed242e45389af1179139e273890a8aa30094010855092bf0c3c611489d92be21e60378879113931ce1b0833e8aa317442a84c7182620d52397c72f00c131be36387f891af220c46b4c6d8fc61fe2469c9ad11a531ae60b896a98d3318440d4c11804a008c6084c678fce1fda632c72f0f79310e3998c4298c70f1c6154c61975223b262fcba9127d31763a38c5b8cce1a9262cc6670d51315e1dd82f298ab0f441a74c538c121fb441a4c5192da2342627c775108931363f187fa92c3305c4b04c4b851e020a624c6170ea220ea623c8eb122531163068645121713a4418437392160dca475c9b711d525b64db896c98871cd403048b392d222ca46ac747106521fe46a887f07ed310647a89c3122122d647189af116930fe41a84f310652256037811d112a22de4d888b6987b0dec1a74c3b85e610441a74c398ae613c44184c378e9220c243fc87f122d30d601280210a521532619c35b103530c643f88d4985f1d844234c278fca309a4dac9b7136930b61e08bbe90f721ec4bb4c2b864a0bca614c5250cc5309e36387fc984b1afc3fe4c238fd21fea610c4b10b79307e2ef85b691e7220c4794c1d871a018260dc7e50ff9)) (q (ReplayFast.packedGroup 6 0x26864eb89a0933f27f44cf499193f226424c0c9db130125764f2895c921f27cc48749c3877630f2041c9d5010500d60138034807f009c01f408393a2020a00ac0150105004e009808280230044041401d948600724dbca2b003926c6513801c935f288c00e49ad943a00724d5ca47003926a6519801c934f292c00e49a5947e00724d1ca1900392686508801c933f28ec00e4991946e00724c0ca150039257650f801c921f28bc00e407980f2007203bc077003900ee01d801c807300e400e4035806a007203dc07b003900de01b801c809b243c0264009921e0022037c95d00dd24c64ae89309187257446148af92ba22ba446c991111921de4c8887690eb264443a4873935621ca4b4c9ab130123264d588c8915726ac45548a39356228a497c9b1125d236e4d888da914326c445048d9935e2362466c9af1199229e4d788a6913726b444d4955936e26824a9c9b712a924164db89049133270c44c491b9386254a0dec91b0379242648d890892b325a44ac494d92d225323e9c9a90fa523164d387d29137268c3e94899933e1f4a448c9a50fa506f646281bc80df226c037488d913201ba026c8910099222e445804c90ef2234026400990ee002243ac875001121ce43980089bdb1b1c55e4cb9902232e262ec6bd18b9342e3fa8d0a98f3199c63c4c458fc6311265fc31b197d33b63f68cec98770f4461d4d898d7a36226b7c3291add302e2c08c0a9933161464c4bf180762fc206ec02f01b90a8604482a08327021c0c94195810e065205bc021016d2eee4068bba853f022414f41d78046075a0ecc02303b1036e01780da83eb00c40fa41f3806207ca231c03308c511960198464888b00942224443804a110a288c08b0a21144e0458512816b008405a4deb90022ee2658c80117452e864018ba08a4f00b4658446f807611ba156c0930a4d032601480c8819700a406540cd80520332048c09105590aae04882aa855f024415741a5811e06920d5c08f035500fe01a803e834f023c0d34b9780762e5a073c03701cd03a601b80e883ff00e40ff40eb806e03aa0f2c02b03c906a604781a8840300e4100445b805a116a0f0c02b03c1078e01581e283bf00ac0ef4d97811e365a6b0c4cf1ac10e5601683948627064418983f49bd3056c2ff8de780be0e6a6f2cb2b173e2c9a6f1c4af0b69378625786f69bbf1ed427d87bc9bbb0bec5cf4ddb8b221ffa4cec4af0eda1bda4c3c99d130d376658f85890ff523b64d688ec9baf164463b4985936e26126eac3030ff5374e11382949ba306041a74dcf8a622c7a6e6c5230cc1372e38f872100c13726117834c9127224c0374dc784b608ea6e2c5d71b870dc440d4dc184fe09f41714dbf828e0b32447c04d12ba223a6dec6131b7714c42b94db9900636de38288189b6b170c5904db38f6a135c3dd4db1936a251a6c6cd8d0f1536be6808c7f1a3536b60d084229b57200440c4da98cce2c92437c86f001124864d589209b4f08d41a64da58fa2342248fc9b1123d368e0c4841c9b43070c1a64d9f93821e326cec8050b86205a647c303191d366e11b834c9b330c0c5ce4d9782ea052c0d3499596f61fda4bac99512e936562988b209b2721846c8c5250f75363e3c68d8d903226d44cb473986aa0d340a78be08e5f1cc439747378e6e017c39c4925935e24926c5c68b0d2219ac2214d898cce1fac3a386a69a0f1b2c6834d8785720ebc19f4d85874a2b7a6c1cd830fde1fd459f4d8395c61fb45794d818fce1fa45714d7f96d61fb459b43df83f60be21eec3df00fa0f726bec9b912ca175c40d81410c8535ee30e88349af30a3411d4d778bee17e403046078c0e191427285729aeb10441ff82f08723017402f83909ae7061c1f04d718afe340a6b7c3c51adb038c1794d6b96060d6c58b49a193421f4a5d8c1ef1761312e01c8c4a9ad31da41e988469acf0f644244d6585660ac456e4d638cce19a45b24893935e224a6b0c437096931e63528c790d1133ce3e98cf30ae5357e2c087f69abb213442283c110d1263e4d7898e9ab71f9c68c48ad80de036c44c89911159356615982ca9aaf0f4417c494b8fe2252a6aac2b117d1354e4018707102d33b64008cec9aa3200440b4d4f853a1e4a49fc9ad127d34b63b5884492df26b44b74c5d90021c3462e8d2d102d35364dc88f905c923fe48d88fe9a9700640548cf09a9320244194d158fca34526a3c84f0ec221124a5c5730d4a25ec4a54d459a1e20c2507c861141e297a6a1c2fb0ff1283e18a8a0e9a6734cc3fb4d418fce299a603c093011a301a4cdc99d133534fe0888a4c941f283c52a4d3d90a2198a69dcd0d0fed250642d866291e3250447882cc9a730e944194d358e0634d2685c0d5060e34241d48d0b05c934d6334868a912f225c0374d338d9e2942698c9610c8534be4298ca892cf25a44b34d1b90061c1440b4d0d8b0a299a671c019026233c2619cb9b0dd5208e5c687f88c93162c3fd405186062e7a027c05114fe299c411804f149a3314324404f9866013c52f8823011e0234062832b0b320442619cc3314a932b64038361103530ce533805114fe208c3248a7b86322942324c7e7012602346078b9d0ff215f46978a72809f299c3f3805114fe208c0278a55062a29ea027ca670fce34c4411804f0c4629bc2c28cc3181e29342cc8a0e809f) (q (ReplayFast.packedGroup 6 0x3b3c2ea85d7156215e67688c4509e2064c2bc8573117a14d445380da9da30e941d883b3111a21e44608939032619143c385128c0f2abc7608a1313b2293c1598361195a371440c85d51da220c44e389cb11da25244b38ab10c0e228443882511dcd181e45488bf175a064c3034ed19b8a3b0450989d9149e2ac476888710e2e3bae3ed8ab69da322a47688bad129213c4050c5790ae6028406d4ee99c721fea773c2d1016e025c29a85749cbb21c472e8bac8c0f191430384e50a6a036c2bc4c979d8e0c6464b4ee585521ef272ec60d1d7a139c2ea8e5d0c893b8e37182229dbb298464387db14e1325e64b8edc9d1735647458ee183922f4276fc535013a15d276ecb1f190e3b6e3ed8b349da70acc74582cd10ee026445d811c9da3271c4b288bf175a139c0c986449d8f3b447638b589da3393c1998dfd1da63b6c7684c0d9d16091c60688e89da33b4455a4edb8ba232b44d98c171dae20d276cc0b305a13b5e74d8ec09dab02bc08e452f8a5e02bc2a54ed38666393c6fe8ed29873186c61c4ed3874a0ec41d9839d102a0ccc7688ab5149e284c55685d10b1632b44d989bd182e259c3fd8c7705f63b047674ed18a763a02767c643106219040c484e908421094449825f117a0e6409b81929d7b183475e4e4f9cd22b6472787d71591393e56c8acf154e393c3ea8ad09d9b19b4335886e9d970ca417980cf159639c63048eb29cd339a45ab8e7115693afe36c87b49ce31f5474b8b4e9cd339c475f8e689d93070c11c4e618766398275fce711d7e20347634ebf9d7e3b1e74d8ac09d8b14a459f4ec3963a0e7c57948f191e233f275fc2b30c923a6c2c58e470faa2adc75f8ec1106a271c4e289491a32339c35d86c915722af455885290ae6255422e86690d621d6455d4ec18c122ac275fc7d5156e0c6c544858b05f60acc1ce82f305e2033c0708ab10c1214a42ba8947129a25544e586671a3220c455c86bb0e8207ec35884691301085e0428089042d22ae08985b68a5b09cc13e8212887f14b421f85488c7f0fd431f87fa81bb0b946e088ab01b93af627386409d771d1c58a4eb996be1d145ae4eb78cd22ce2286c78d0f160a642864eb58a5a19d444d422d845a1be2759c5290ae93ac6159835f1d4b02cc1664e719d4a39c2757c17b08453ab600a801100713aae166813b067d3aa637584bf0dd93a9e2c28b3c9d4b1f5c55783190faa321c5924ea383a61a4244ac27911293a8627f8d609d3f1d643584e9d86323a2e1598e8a9d370c643244cc78a5a14bc435458d8b1a331a64ec6cd193914e629c88729d33391c3fc4e978d9a3a3253aca751472222274acadb158238b47464e938cea14dc4aa4e918326191a0f4c1ed03d22eba747c29d07e53a3618c87f89d170d74744c1cf05953a1e0f78ce09d0b24b44434e838042008c1674e69967a39a455f4e8186322e5265cc90712ae32e419e4e7f980a20c273ec883139939ee14e831107e539e63a087b29ce32cf47388abe9cef39243fd4e7596b22b047388b3e9ce716146074e718b0a3912737c3b307622222736c11917a139ae04580870c8939a62bf8e449ccf11140048922924b10cc272854b0a9202bc26089249ccb0acc4aa4e639236260c65c86ea924b111448e892510d619cc2324e61876222b2455c8ab112d397e4aa89c49217058c08a81190326242c06d4e5d8326396e43b88c09cb300cc2758465001224aa72bcb231642180c58f4e5596721dac59b4e4d8cd63932729cb3f1c5a356c5974e518a9624fc4ab4e4f8d9a3462726c66d175d392e29885749c93392418e8315154d39265568319158d391e723830d06322b0a723caa706062aa2722c3190ff528761ac8a1c9c870ae41714e4184521bea71fc39f06b60fca71ec2370e7138ee55a8e398b0a2ac2286c50f0a1a222271bc9af14d626b271ace3515520c845464e35861e0c345444e3395da1c1c5744e319b061fda717cb590b862d32716cb631c571b345604e29851a0a440e24e2783f21ae2712c2371b961be2711cdcb0ded388604084ff0dfe284411c4e1f8dae1ac270ec80710062c0a70dc6cd0ffd38666c087f69c2f140c27f843a9c2b06140744e138a0611ba702c80510062d1a670c66f0fd633826c2ce051b0a18cc3f58aea9c230e941d78ade9b0b20d43198d849c133824707cb710e0e2d8a706c7430dd1382e0c081329c132dc47018b629c0f358c38386889c0b2bd463e8adc9c0719a43444df39be62db43838b5e8c671fbc1d788348c5f18cc03f862e9c0301ec03b86349bff1e6c3d286f69bfb201c4008b089bf706140734df988a6121a6fbc449090d37d60c280ea9be71c143868b5c9be32d3c2e18b4297332e6459985891531287e02785e7143d37be402880715f530f612a86f8973316142c88a94949726a42c289b6948f201c65688170e1a2b42521c6b308ee1ae251fc029005a158a51dcacf0b0a2b2a51bc5bb145628ce02e8132945f00ec01c86b88ae315c41734a2b8dee284439f4a0983822822513c6cf1731288e0e98c00943f16b42f58a1100c128761598a198622074c1654a15896210ea508c6f704b61bfa504c25703bd27ce62083f293a307445fc401d940a00724dbc9f1136d26c64f689b0935f27a44d749ad93c626b24d5ca09135526a64fa89a8934f28344d349a5940226924d1c9df1345) (ReplayFast.packedGroup 6 0x68c32f4f0d8a522aba69acf0d175922763658d348c3f227430f4f0d9d9a226269ac1d31a69397672e8abf157a3c345584f1b99b631ac6804f0d8fae2abc2c08bc71e193c664b888908f23022c04487909e2f20341d8874b10653c560d183290841013e78a808f0126013c3324f15811e024c3314f13806600bc2bb4f038cde255272ecf031cb93b6602689389d3716ac2d28119022a171c5e8435f85660d7c76c4e758e061a2272ecb7306321fe436687d516bd393e59585811675368e18c8c830632321c5af8e45167616043ed8b2a9a2f0d8c3d0c713103118366c4870d1a2e2fe2262ce4f102a39d456d8acf0c1a219c4318e9b0f42203441a89c5139626d44b38ecb07ce294c4ee8acf154e1b1c5698da30eca1d8c72e8e911592057c2e8858b0c92206c40b832106c60d942624da3954e1b1c56986bb14761fec723832115161acc70f81fd08d635bc74847a1959e3a6c3d0486d84a220623d0cecb073a20345678aa710da1d043d088311cba27144e58ac9136a259c2e8858b0c92206c32182fb06ae368a436c3af15862a9c3638ad30d760e744ef86b31c3e28ec0fd81fd08d211ac5178e9101ca21b41794f1181b615d2622c3c518893c3e48f887103a2362a784ca3b0ff539d62bc8e749da33b446564eef8fb62cba1d0c3a107462eba774c67510e53b8e0c781470c85223644681949db706ec7714ed791da0b32760c361101a23a44798c17137e20c465688190e9217642ed87131cdd3a066308cac99770c5c65d4e7b98c20b32734c5330ae5348e6568d230c8128de2948572886710cc232460f86b239ea303c3a51069175e51b85d59e1216d22bcc579156a0c6477745798c1a39a440a88630f0a219c1f38e8106320c6c5278a130af22abc2e8858b195a26cc4de8c1712ce3b5c2eb45799d021834734881510c6219c1f3853b06322764527830306360d8440682b30af2271c4e288ed136a24146568dc5103217543038ef1067e183c19e46078a7620341d983b11c72181a2bcc3191d820c6c5098a4f06061e142bc8cad137a259c71c85d7901a20d41d883b31d7a19043218893117a24d40c980490a2515e6406883507620ecc418853b1426293c2ea85d71562161430389b9137a25244b385790fed3a067748e81190e3b6a786c7d5156d17162e28f0c86270d641894f0d822a169a25ec5a7097a16aa785c6c91dd53c260c085ba9e0f064c446c88d11813c160fe86b89e070c646414f0183ee0bc277fc6b1166d3bf60a680a701913bee48289129df31f6c5b04dbf856636fa77bc58f1c8936fe1af8dbe9deb132c4384ef384321be2778c3631032091c19e4e5b87660ec45d644c58c8619040c984c51cb53b9e38b89d0988b0f0c748460d8c1a393c1998dfd188a2b6a05fc0bf02b93b3e72387fa988b31145648aa71cba3b2e51d87f69cbb1b343ed8ad09c9b1b1c6364e2f937226cc48d85a70b4a046419d84ed1c9a226a622ce2f05f62b3c2e88a5313ba2a9c7248e47063a162c1908c451d96271c4e289cb127e25244da89671036205c1b18365159618242948e5c9d972b3c6298aca988b162c2e88a53142e2054199839d07660ec462289b3137a305c4b38ecf1d3718245654c4587620ecc1ce8a8b0b1617445298a1713ba206c40b836306ca3a6c4b289c718893a6e2c589491d953a4652a8011002a004c4d14e5d9ae215d432184c910ee23040b181929c5f19245674c459d7a224c72e88bd098a3a42306ce4f0c1a3b9c5608319158238bc6568e9b165e26e44768a2318893bb62c28b3e9d373a6c5ac4ee78c1a0ccc7278dfd102a3bb47788ab51566170c7738cad073a0ecc1d883a5136626f460b8967155a2ad455986051426293c17d831b1c723b3a778c3191dd936d62e88db49ddb3bb4774cee915693bb67768eef990e2d3c3ed8b949ddb18347278b951dda170c65689b911da288c76dc7fb0b0a3b6a776c7fb0b0a2cc2773c5c30c0a32b4763cc7f106918363068ac106323b1a04ec169013a0472763cec70c1a2b045978c87188b1f6c5b1460d9d8e183455a831918893b762ee887712b531165918c87181b1f6c5a7460d9d8e167c1598e4f06c20ccc6fe8c45181a293c4ec860d1d8220d44e389c511da26d44828cad1b8a206419f833d0baa091c307c88b1146232418d860f1c721fda64bc0131301183e1238895016e0b440d8860e912b001404c82d10c1f1a140ec460d93b2293c1598361192e183441a89c7138a23b44da89051ab20b34656833f067a09140d880990baa222c44788771192238445d81d9023a328403582228c1b325c5098a4f05660d84307860d1dce26e44d988ed1206305c166833f067a20cc04c8894981b0ccc6fe831918193b4e04c80b6981b303464bc2b306c2325a606c59f05660d8460689b9136623b44818c17059a0cfc41a80990c1e047445c88a31bae02da606c59f05660d8465688190baa303476e8ee7106a271c4e289cb11da24144b38e831ab20b3419f833d10e2221c43b81c901323b4c49b88d9114a01ac0368161016e088c38285910a261912773ccad1d5718ec3fd4c979b8a26e44d988ed12063aaa606c2b31819311676383331c9e37f464b8c449da326f44b38642988b3ba417d831b1c720ebc76083a5155a284c52783b107660e7440a83330c0e26e44d989bd1292305c4b387f71062)))) (q (q (ReplayFast.packedGroup 6 0x239c14f820b191518363a387eb1002075c41886bd0cce1c34277860d1332265c4b789b50d12205c214863d124e118c2b487f68c7b131c48f84430a861fda306c8010e8e1fac0eb883109de00cc419878f02e61af4333870d0f221e2c4498879126a24ac306868912e226ec40b84c30c7a1442306c4ef0852130423186090a21075e3a386bd0cce200438689c7138a27244b78979136a266c5fc868918223624306881710321e443c6824f035e131c137814910e2223c47288cb053e37ac0eb478f8e8e1af4386827b04e236244ba878c8e630d842e4869d859a30642a544558cde2f5a121cf2d048510b60098015006d0c5e2cd85951525090e74b8317013a13141998243102a11541c98861075e0e74574842d11b624e2216c3170666090c40a8455072602742628c77120e2c9218bc317048611542168319013a131419988150726218440685250db230744d98c170ff6160454a81a30cca198c0ad8601073220c43988e78885b0c5c1218455075e0e7421645d783460442216c09d098a0ccc40a839310c214943ed8ae115260ca40d184250cca097c0ad8398862f31dc1998243102a11541c9809d098a218402780ed007e0c5c2168dd888ab3cb434e83a5075e0e7404e84c508aa31dc74b8b1310c21e3a22ac69d18120c641d284550bae1fea22ac31904860ebc1ce809d098a21843fd858108aa3c54571445590c2013c22a4c1d898a0274430804f0a4a32b42df8665034611564eb8454981331dc34ecf2d0d3924e674b8a9a92131d64359469d874a1a7418c8b0b190e1f6c589469d848620541d283af073a027426288610d3a1f84484890790c2013c076803f01da21840278361101a149448389b9138e32b440c85bf0e02196c3328a3f0c0206840cd88310e821ee415382a900c2114c6fc85630a060044064469d90c2013c1d7839d0fb627b45708f1508ab00fc430804f101a149436c848f0d3a11543d987bd0e820aa403081a10cca198c2df86011a4a32b2484ce970f1d241e18b88ed14461fec2c48b34905f103460e42439e5a090a1afc6171061090e04e84c504860e941d7839d06660d7c63b882f15e22c6c551886111b7068c194842504be0e640ad85250cc920be18c8c77190e0e941d787d510b6013c58989f915360e3441781a31aee22562918664905f0e3c013802913c6275c0d1832902211e3e5898ae91e2a2a6a2ebc58116190d7e1d283af073a0d7c77b85d686bf0ebc1d28e97073a216c02787d5162627e4574835f104a35dc154841f08460ca432b8a9b0f7a1aec65f435f90b6013c4158c4303420d7a389c52b0b4d090e18c8c8704862cb43ea8b2484870c6464382428baf2bc458d8aa310c23c522d0c2a90f7110b62928c0886bf108c3d5866484871f5c77c41bb8bc61c74415409d898a39746d18abd048606ec5098a4f06c22034159809d085a26e44d988ed1206305c19e833f1e2e20cc61f816d0e8a2eb445b88db048a0b441af80af023a184c558442d942627645278361101a0acc65688191a2e16842ec85db10ee223c43888bb119610b44768ab10c3a160430d87f7175a3c5c4e28905067e225408e442d901a241c4e3833f1e2e30fc0b68bac813b06ec4ec8a4f06c220341598835138e27144a489b5120a32b468b833f0b9217642ed88771176027455883b18b023aca122c1b1048a088a0ddcaaf13b2293c1b0880d056618e40dd88350c023cc44d98903067e044c5588613183e2aca0ddc3610566271c4e288ed136a241465688191a2e0cf419f87110e1a04f443b888f1dba229446585a3113606ec0ec82cb05a20c6c79042438bae38bc4178601074a2ab41d783b107662af450989d9149e0d8440682b30c723ccc18d8a891562186c3098879156624ac4848aaf0b0214a479589b9127e252444d87f70d86090c2978d031cc210b4232857684873cac4d989031376266c4dc88ed07620ecc43c89391cb622dc1b0880d056617642ed8f290a221c4c3c7824904860b4476a83409213068c55e85df0cba142c48488191376266c785878a9d831b2455b490992122af263bc58f18ed38be2be87fb0636166c54445d7957a2034799831b0bae38bc4dc89b31292305c41887410e8e2ae47608ab70d921fdc788c58115613b0636a86b1156211742c08a369c5f284c52789d91d820ebc1d98361101a0acc65688191a2e3cac2ec85db0e1a1d24438888f106222a446589c7156225242948f1111360b444a8c1b303b1175e55e8f3306362a2417d83a5155a0ebc55483b107660e7450989d9149e2054406863906662abc79a89b9136625bc60b88310e9221e44a887db156e1b243fb85931e4e175c55985311c5d175e2ef85d69e4f2af455b870d1426293c40688310e92396c48f83a5155a0ebc554839d13b2205419985bf0bae2acc79385cd03aa362a2ebcabd10621d1c55c8d0115761d044ed8a511ade0bcc17880e103f607f42eb84af1d593cd655e8361101a20643868ab70fb62aba799cf33155e2ac42c087fa9e672e747754f3186c2203440c89098e1a3baa2d0c6190c2e0d8440682b3195a345c2d085cd0b9e0cfc4388909175a273478b4f2f8e1a1e2a796c57d1c893c4629480af0a8a3c42795c80d195a345c794c5db0bb239ba793c5cd0b9e39ba792c9b312361692791c909137d3c8608c8115016d3c7e44088c49e3b) (ReplayFast.packedGroup 6 0x31b2016c1ff0d71009e4f18057141a1fbc0168027001e0034005802b0606260439d89f90f421f6c1db86bb0d9e1b1c34f8a0513fa273c3cb8c89091d273e015802d0d3e1c6c00f805700aa003c006805900161ac4359846b03fe0a0c25a807d077a0a246c9863506aa17fc2da8134876f278c02b83b714191d463a888928f43003c006800b13021cec3ea89f88e771b341dbc30318d905c63f783b705ca05c441a46a38132046a343c36f0f4118ce46287d3110223cc2a682cf0d0e1ff200fc9e3003e003c006800b13561f644d183030a8a26dc2ebc581181d1516005800f001a1f5c4d8401f93ca1a8c4f18057003e277c506854505f60c3c4eb859b0bad15163f780ef8ff21f7478c401f941a20341d782b90fde274c4e7801f06c20c0c61180ef059a23a44768c17179e240c4dc8cb10c6630fc1728dc1067e3bc4656881902e2224c265813d110d03be1b0880d075e0ae43f789d3139e15146568c65137226cc47c8c1712060b943198c3f067e025c07781690ad603722a2c57d005a00a4007800d001616fc2a285631361175e01480270bad1a8e02b8a0d13ca278c007800d001627d435189a30016003c00689f50fde1cec65685bf0ba226c451f857d1ba91cee4fa880d075e003c006800b1366305c62989b68d471f7c4f6858b0fba27e402b8f151c61015e4f1873b16f21a8c5d1884107820f241e580830c4e13e40068e2113e21fd44fa800b001a003c02b8059149628045028cb913da3cd44ef87dd0e7a32543d94ba38016003400786a313562de4300873b13c6211c42c885713ea00744f88df5149628043f4800f001a002c5d189b10fbe1f6c4d18d9913f12ece215849a974700a4013800f001a002c2e88ba3082e10441ba81071766268a5d1c7e9001e00340058ba313463cd6181864894031fa45008f349973003c006800b0fbe32e279ac7e9001e00340058ba3197337544d14ba3805200ac16d87dd05f62e8a500c05700aa0e643ef87dd13da27e43648d188d47278c351800f001a002c3ec830313451a8e4f1873b16f227c43fa88530c02274c4e7800f001a007c00587d90faa1f5c42389a313f227b41ce83c107920f2c1588f410b02279404184e10c56189c710890f13ea280440985c10cd2226c4aa88c519e6255c65c88f7110217142d2835d05c61ff468184990976222c351892908c92de639d8b7913c51cc62958730978b100c32f4b79801a002c0078b791346211442c885713ea00743f483030c9226c43ed8ba3973a27e25bcc0290056213442283ff080a0b6a39dc9e30e760f2c5bc8ba3178a21643148848978b277c007800d00161fa41e589f513e2292c5e288490c5a06044878bbf13ca0ae440987d90fbe1f744d589ed1b6a27e479a8899127626cc3fb8d030d06205a5e2c9df001e00340058857003a1f745e389f89747278c39d800f001a002c18187e907962f14424862917452f1618187e9001e003400588591747292c3fd473181621cc25bcc00f001a002c39d83cb16f2278c42488590f8601fc014802700b227c45258531121e2f143b584b50b7a05d40be87fb05f60c3c5d14bc5801e0034005873b07962de44f1884910ae2f125bcc00f001a002c3168b788e771cec3b487771e7e278a7a0c00f001a002c29489b69e7f003c006800b178b00744cf89db13ab1fcc1868c828e77278c04187670a0a13ec3ba877113aa003c006800b133e015c02c8bc50faa1cea79dc37b06992f16016802b0d3e1aec3f9802d004e2f142434b79921e14c44f849d581061dc4500800f001a002c3b3801d13f21dd44cf805713c61fcc11d85010a0e27545bc8849001e003400588531356200c79d82b9056225744ef8f3d86ea0d325bcc055001e003400589f10a62243c2de8133173a0d34181837513bd275604187710ece016402b8775001e00344fc8a010016267c00e85010a0e278c4ea8055078227945bc82b910223cec007800d001616f44878531136d3cee35e87f313b61d0c337887a9e730a1c048414187ee05041f944c390a22112260c4c10986340a79bcf3707ea050c09f8cfc9e6f05240a28cfc9e6b003c006800b0cd2199c4d2876b13f92e8e08389d6876b0ed46e08ba29e6708d437c4f318fce26da796c6bb0ffd3cae1d482e29e533b544f64d39901a34e233fc9b50cfe205a29ec6cd0a7919fe49e89550cfe1522793c80119793c861e38c2e8a7b0c640e986690d1625ac4b9889911e60b3c29e87fc9e3327e478ac6cd13b53c3e18c89da9e17061c0c083509df3189c5ec4ef7981e27c276ac581136d39e6335866d10d539863fa8be89cbb1c7437b4d09913226ca5d9c9a10afe14a46848bb30b1938be27f85ba9bb305ec0d44d4d8642303a63cc7270e4a01825d7c05d00b61cf2230c45f08c22eba62ec1290b753076292848c981310d42374275869e09641aa422182ea19720dac275036a08825ebc36b0622074c48349a987520ac46a68dea93331b2c33487450d1224e6683896d132d24d62888f0f126d241e4b788ed0d161f3e3e782ca91cb0f441a644438976110a46dc38510262bf23c8cf190d111e3e5378013002226a231ec5b70b7a056c26880608c1b19b415a895483af200438686670d7a1fac3a381d710661e3c30686a518f231744bb8979004a131c4b689b513322fe440c87910f1a0524127888f07d6)) (q (ReplayFast.packedGroup 6 0x297e3b08c9a94ab013c5378ce51a752936693883292ff17446a8497b8fda182429485d10ae636c46a848ff8cce1a9a182c1fb012707940e2408f8afe32e2046c3050fde0ea433386c103de1a9c4bf897b11fe272479587cb1065014e43387b8809f2f6c531859500a635040498bdb14c61654027808d10b2297c0478a4d1922123a526c04f10b2297c047885514fe2f6c5318d411a3d023e5ed8a63011e023417d831f062a293452a85971a51013e5ed8a630b2a013a699c83502de15d25edcbdb0b3634cc02942e986120ba2699ca671eae3d5442a8a7f0fce34ca7abc58114cd3d565ed859b009d3d4e0e18354987331ec60b8c389ea3201c1ad881897d30ea45f44f4f896216d27a6c24d07e53c6e0988352950f1c1c3454053950e014c5334e5f8fc63c6a69fcd4d1499331676c851290fb1c3443e4c67826216ea603c96d128d29ee2988e5f1ba9014e029858114c63d3c6958a5094ef044408780a501d5283e38087b680a71f9c02986bb1e99014e50787e701260234029848d091e10d422d87fb011e0234039807100ea0bec6628a7a941f283c53b87e70126023c04686d5180e12342478a6308ba10f42948c67128e24f42a687fb015a0bec6628d3e98cf14a43f3808f011a15dc06787fb05f6043c6628a4c941f319c2c08a63141e1f6c5394c6798ce1a84049808d00ea1aec7a54f4f8fc63d36047808d00e601c403a87f90fee0bec2c0858914c629ee5268111018a29ec7484f4b891a30242474a8388de10e437b4a0f8d7e1f8c047808d00e601c403a87f90fee0bec2c28a6f009e283c53f81d70b122a0c526885f0222297c06283151d21113e392844f0dee141421d4f498e061ba22b8c7f50fa215c27a3cadd16123a1c5814f4591060fca6a4c7eb1a913d0e11b86fc99ff24fc67f4f4186fa0dfc0304e318d9238c25f3c6ef04ca2f9c39c4711902e206c3888365110d33262c18cc88a7313740ad80608a6f14dc29c4f3f829604d2798c5250b2a196a794c3cb10913c3e4298ee18eee3aae1e488469cc7203c7314a5794ae004c0088015135918fe31f8eab103518fe4df88830c7d3b564198c3f02ce09cc5d64ead8a4a21843324e69804a008c3484e3d8dae1d6474f86b308d207ec01d4e2f809a263438c4e258d021f3a711ce2f0b6d38065268013002a00444d04ddb85620bf4171418f831e174c3214dcb9026255231ec4291cd1002e005863c885b002c2164c79801631e26bbc00b1d5932ce0058e24992b002c71e4079801601e2621c00b1c012f8e0058e22943f002c50f4077801601da01bc00b006d01ee005807a8073002c01c403b801600ea517c00b145d1cbe005872e97c3002c6bb473980161ce251fc00b1b9528360058cb2940b002c621438f80160e3a4fcc00b17c50186005806093db002c5f0472980161ca24f2c80b0c2620c24efc5990211276e26784b293a3053c09948f58d76292c47a8980921f095c11c452d8d9e376a0e5ca4b0fed03d629286d70911003e5fc89d1001d03be0f6852d0d4d007e2ba80ef01e9003e0e58bd0801b002c01c803705620acc4d68d5712b9002e00f89df192a003c006800b0fbe3ca200fcf0f192a003c006800b1daa007a079c0f307f1007e005800d001e32544d889e5135615f451f8a050bbe243c40285bf13da27e400f8817137225bc50689da9d0300747988b9c941b074c366868b0f821fe200fc9ed13f2007c0e989da803f002c007800d136232542be8a3f1e8226944f289ab003e28343f18ee113b52816007800d0016292a4f2c57d147e003c006800b1e7d007e2df89ed13f220543868a05003e279402ace811801007e3ad801f07a2211c426885500a93d062be8a3f13da27e4007800d00161c1c4d58f3f8be6292a790c76f1e653c663b588469e2b213c4234ef782fa039a778c7970cc10d9e1b381d505a5034e06986151d653b864f68c8713f1273e1008291139d3a96210841d0f5e218a744c5310c2615d2738c51d0f6537564058613106937064278848999f14c4301857499731fb47384c9593da27e4007800d001626043668f310fed3226294857693db003c006800b0fba268c787800f001a002c3ed89ed1daa3bda632c5b517d7141c37b49e98ee218ac426416782ca059c41a49e3909a1e6c42449d790ae3c822fdc29d06d6363a13dc9b5122509be4038818836f215c1e38846835f0c544eb405984f60162041c1b7035e0b2a02cc26f07e5015602a80590bf616bc316862b0f42020a077c189199d007e4f187e9003d00ae4018f02803f00ac00f89e90612278a015c02b01de277a5d1c5c9100a206a5bcc52b0b92152a4fac3671d1127c61b382cb04920fca015c02b13ea27c400f8c9913d128063ad886893fb08d41aa49d7973e00724e9c8c903b1273e14486f891630a4c1f1402b8016003c006802b136d1e8611a8bea8e77080c2a2c36b07e50da60e78ee081ef0da475240578e8a3522015c02b13da16044f1801f13d20bf4607402b93c61fd401589d70562007c4f482fd001e0034005853b0b2e15144d5836b147e16fc2ef890f100a14c43ed89f9197a26e4476889b059619f43fc402b8056002c007800d0b1226da015c01f13d229ac4f1402981ee22c417340279cf6206200fc01f00ae2834014800f001a002c015802713be0dd416d87dd05f627e44c083b78d9a) (q (ReplayFast.packedGroup 6 0x3d4456489b91f16226a466c6a310522b0c3f483fd1702210c5cf87f915a61aec7c148c7919a231a67cc7e9175520a61ec83d71d211a8e67c83d9078e0f5c74888290eea2fe43518f099c921fe2414ccf9078e20a456b8ad31c922e7a67ccac31e1221143f4882915ae3e845698cf9108a21641e583c91d2228ec5fc87f69f431fa43618b9f0fee2e0442c8a3a9e131fa44148ad7052620fc78483cb1d2213ec3ba8ad317221fdc51d87e9173e1fdc187857d15163e7e0d186629e131fa44148ad719f32e045ce8ad119bf1f6c611cac90bae2b2a414c82905261d9c41f8e91079605e41ec8ac715862e046118acf14d630a62be8c28984718e451d8c229053211442a8857147620a41ec8ac319a72e046114829908a215442b8cd310523a42669c3d715861fa45c08f0890531a8c4148bf915a6328e3638aa697f31aec65146a38fce2b2a2d4c5a90b4a05b43514829908a215476548258ece2112206c6bb0d7e3e0c56943fd87960f2474840d399be2b4c01882fb0faa30945684031809e0ff406987d515a2337c56986bf0fc600c4300840d10561c0438e8a0515aa06843a6842708421eac1ce8aa70cca20ec2be89c712de25e45fc88ff040a1ff2206c04f17c2193c0ddc2a9084d034e404880b15aa06ec566403187fa034c41580310bc6202c56640d3809e281441281a10cc21eac2134031809e0ff43ea8ad119be2b4c35f86670fae2b243f18a5313ba20ac2df85e317c22b34154852b084e3e8420f81a30cae0e745458f9f0b1e1d041498e9115961384309883b1296271c22f893f129225e444d8aa70a96034c47f809b00610ff602787d515a2337c56986bf0fae2b244148827071e148c20681a303360ff4209840f15161ef43dc858f19a6196c67c8ac305e23a6c2808fa499f31f5c564858f0faa33e45684cd38a0e3a6c1788ac3061e306a206c04f071e148c41388290faa2b4466f8ad30d7e1984332857d081a1ee42838cd3084a3e841498e90881b013c1c78523105219942be8661104e1f545688ad30d7e0a9c2068fa31f223a4428384ff1f3a3e9623e84de9f47391c60d4cdf809e1f5456887e319be1d943b18e9103363e8c15487990f462f84553882b0cc21994366840d1f2215f472387fc9f47337c3b287631d22066c36b85250f7a209c4128423030e19827d0c04f0336109c2128829071e061c6e64cdf8fc61b5c66f4f9f809e20942d08be099bf013c3ea8ad10fae2b247ce8827140a20940d08acb0b0214943308f83154e337c2104f9d809e1ed43d982a90a462f841c7882a9f3724fc6814f99830602aa01fc04f007d3e5e4e28bba81bf037c03b4f958ede1dcc3af8ad315b63e4e0eb8ad69f2306140c382f29f1f09541554f8d809e194c0d08a3f0f713e2e2948aca9f1308643754f8783fa1aca692c8031a4a354a7c2c5010b6e05fc7484f83830e1acc358850300e93e06131834c97cf013c25884a9025204c40308be700f13dfe3108e909efb3d4463f86069ef71d340464993982e246c41a88310b4a09fc27689929ef307e40e24f779aa2354c3868ad50eb22b5a7bac2b91edd3dce56282b915853dc626884b49edf342440b4f6d95fe074c5554f6b83060f6a7b4c5bd0b6a05440994f67890a10e42374f6580b617fa7b1c0a902653d860278011085936d66da8b230b922d027afc4f5099a0ab27aec3950b7a16d40a884d90bfd3d6e02782350e713d660ab839a9eaf0f5c4594e618ee22112459c773108d160e149877c803f0ac429480d50162160c1808e6111ee23f449e88b3129a152c2df801e9357013c0098015002226aa783c183172d3a6e1488073809e01ca5f4c8131d3524963e6892484870b0412149998e06266204ec82d013915e6160857883d30c740f44307860e2fa24d4c7ef1351381e36e8e068b2316447ab4d5586023552677c7eb19dd1dee027814d00c11de63bc80810ef524d604589349d3714ac74d44618066118204ec2c1013915e6416857883d3164470d4031806207a2227c49f089d30e63f68c3897d31fb45f4473185661cc24d4c2fd135129d60438f0693f727ec53a4f57863e1ffa7a4c7e310613cd63348f488c0f20343034f2b8fde3caa6aac7f51aa93bde3f48f3481a7160c06949f5862227d268bc8071a2d35362c48d4c8b8b204c2e24e59885e3962749c80f1d2538862838e2099df19bc6774cc1900e3302773c6c11dcd35263a68d489db7160467e4dd58fda3752744c7ed1d110ec63f383b09b0f20346c34ec98ed61ae2221c42b0885091e1238eda9aef0a24764490f8382243a665c43d0909312e0278013002200544cf4a6f809e004c0088015135d299e6518a5494c702a477b4a55809e004400a8013145d294605e80aa80eb013c6254073802635da038c7d716f5013e528804f14de299c531858b00ea01cc0388a551d220c646654a738b161ffa52aca550fba29ca7aac3af1c8535c62e88d709b63079c7214d1d85fa34726a0cc991d2134fe1e882f09a7700640994d2b8fc61922694c0b106020b32660c3611031299e5288cc11a5615f42cc8d3f14cd347e2c28cce9a1b07040f04ce98fd23662660cce9198133ee11b86f894ab350452a4ce9809e34345374bd797ae26e45dc87bf0ff133961cf8ce884e30fd41fc8271054132e63ad885719370f044234bdb85620b9a53fc59119f5) (ReplayFast.packedGroup 6 0xfbc6988c5287db17444008609136626f460b89670bae314c1f686429deb1f8c76acd5f1669231e040807f00c204d42578389055e1cdc13443898f5e1e94134420387120e1c03041f58b6e16d409484a900c101661b5805907e60b2c4f8820303ea231c0ec424d86d6200448a89b9138e15141fa8deb197a093476a81431de937265088d76988f0fcc62382ca87070e0c6e447e98fca1fa45754fd59faa2a441848a8c9fab0c7c1878ade95f720444078afa9fa7096411e4fd187ae25826a2c74d1a8a33827e7c09d15953f365cf8b369f971b3c5584fc999f22b8a7e3c23300253f166368b3e9f871eb432f4fc186f20ddc0304fbf8daa299a619c66919421c1c6194fbd95621b3459a4fbb8d8e2ac27dcc3bb05e13ede18e8ab09f6b2ac418e8b0c9e9b094c7a64bf986962fe27d9c75d0ebe00427d8c6f70dfa0a343ae8c969827167c6f78c129f5f3ebc55b86c716b53ebe35f86cd157114e65b086cd157d013e02785388017013c005442d809e10b263cc04f18f132ce0278cb2992b013c64a4be3809e2f8a009c04f002500460278010802b013c00a472f809e1cba5f0c04f17c11ce60278738947f013c51f4a0d809e2832502c04f14090e3e027838e93f3013c4fc4bf1809e2fc25cbc04f172d0186027806093db013c4f64729809e1ca2637c7e518dd3eb616582cf0d1a0514264888a9f571b5c3b18fa988d61ad27d3c04f00e6004400a801300761ad27d2c76114be1ac423580749f47199c35f86889f43013c2f585e700c13e2e18a8b9e9f0b0bc407e82f8950f19a45434a198f8a28627a0c04f1e813b8e133826505b509ee13d8f509143228445f4cc58c823b8c6624f7f8ba2354a7bbc04f0e521be2778c7951de1325e0278015192d3c1e02782f50d6e3c1c3594dd1962a2e4e59b8c0f063a2ae246bc15111b10fae3f28b9286e72bac5738d1515dd0bfe1e9834d051a2132125c1871ba103be17f81ef0fe61b0433381d30d1a25ac4b98bff179e235c47988ff0d520b8c17380ef04260b2c16784f102de092c1f5814511260dca7b1c29103fd3b6602785f10bea0182685c7cb0f9218246854ecf9d9e2ddc4028b4c9d9f20044058b4a9cef2dcc4008b7498eb2dfc3fb4c5d8dfa1bdc1468238988b3454580495d809e004c008801512b92fe6145823894f713f421c84b29397006c256823a92d3013c25480610bca048c2db49618eee21324a0c6bf0b1631d246cc17d1ec5233636986b28f1317246a846d18daa1aca355c12906a50cde14287b681a7103456d87e301a60cdc565858115921f6c5688c87154d0cde19b8e488853397c56a43379c8e0eec56284290d562a2c17d857d081a2b6c1ce8acb147616040d1851915921f6c3eb8ad115b21e24281833705de1b423c4c6630cba21842df85df15ae2fe45234337881a2b6c40687e3073a18043108507106a2b3435c89c50a622b4c4da89530cce075c53d8ad71d5a16fc40d83370b4d1b463ed85190346042c17a80bd0ac2157c242865d1d5a1b6c70b81fb00f51aae2c48aca885310a43558e491ade391a355ce911c8e0f0c72444f78e9a2b52069c0d3159510a6545831f061e2b1c6228ac2836b0c3c56140d3881a2b6c3f187f70ff613dc0da86a3081a2b6c1ce874115a610a456780d315b232c44e289b5138e24fc400829314a6277456b87630eb23a4456a818702f21aac56887db119a2b2440b8cfd1a06206c3858709028a222c451892112d211143688007064202d2355cad90cf23ddc3f085bf0b2a149432e40d38526103456d87d515a21b2456b876310b6149474880d3030e05e45638941063e166c545442988522b643ea8ad10d9a2a9a214c40d15b61f8c1ce87410c1220e44e58967138a26d44e38949127e0a4c52989dd100210a456487db15a21b247bb8ad70b7e170c3b18acd1d22144e0c384e582fe16da214c5290ba215cc40b854b0a92190440d84c90f1213942898253028a3b620dac4f70e82103456d87e30fee0e7452989dd19ce1b0c56887db0faa2b2456c8529100232c44e389c5136a26140da85d1119a2b3a0dac979127e205c2a58549103613241298145110e222c02688d91242263422287190cea3ad4214842b0dda1aac19a81b4919b1f5456c87db15920a4c2df85c9159a23347c285b4919b061c7bf44f7809e103456d87e30ff61fdc1ce88cd09ee1c044b08ad319ce2b443ed87d50e361cbc5648ad915aa14a44008d490e9a19bc4e389c5113626d44c28d5110321ba437585bf0b92124419a8acd18ba2b124b0ce4912c2391a5fccacd1366305c6ea49618d761acc1e28bf900e913de2068adb0fc61fdc3fd88cd0d760e7473b850b0a4a2b3c30484f715a6339c56887db0faa2b2456c85d1100219044b08c5289ef1acc358828f09ee3a4472383c51c9139de2068adb0fc61fec3fb86bb0f661edc2048e48919b2b5c351c6cf154d10364668ac3078e1a8c2068acb0fce189c51d8e76919b1a8c2068acb0fce189c51d82dd1d9d10363518843030e20a41fe8e9115862e0414587e9119a2b5437c87f90d7610347c18ad10e362e42466c82915861a8c3f483fd1702210c4668ad90faa2b4420687f8919b20a456187e907fa2e043fc88cd15ae1a8c0c38e9107a62b14408882915860ae43f4828507fa2b1c42088430d7610347c187b515a22b4c38087db0cde))))) (q (q (q (ReplayFast.packedGroup 6 0xc645148a650f8a1efc31c85c50c1e189c10a826b03fa0f5c423885110b22cf4586836b053a1f945dc85fb004e26ec4df899b11061ffc6a783f307f213a409f80f102ca22323f2c70d0da22cd2307c7c50f7e21144268fd7098621641ce8af9167a2c343078361122626d44828bb91b6e0cf43808ef3167117161ec8629109914363f38ab116761b3c01e8acb1df61a543f287bf0e821dd43bb8e55042a0f6428688490b8a214442c8b3d161a1c142fd45c58fce2cec34a8efb0eee1dd410a8ab10d9e00f456583190b8a1ffc6b78b988b8b1a543f38efb0eee1dd410a83d91676143442487e51caa1d04558803d15962c344348fef113a1c0c49c450d8d2a1f9c77d87770eea08541ec815f0ed61f9472a8741156200f45658a2914ca27bc3e186010c5a18a40c2818116622ccc1ef85c5167a398c57c850d1fdf1f5459a4e6383020d541258259047517165148a6513de1f0c3e087bf0e0a170c6ce89bb1366261c73186eb15f208641aa450d8d9e2274381896b12e625b448d88f3132e171474e850c9fdb0d846608f23067d3c563b48f149fd70f5c1ec80149f531dd47d44fe986d60fd27f1cfd11fc53f9e74d86b69fcb0eec1a747e3850a1ee201ec7e30fce00f459f4fe3830e141c1498fe1802200544d34fd18a0e061c14980129e8b0f1403a8325078630ae7b082f491a71dbc3b68f60870f1eec3d98261055505de464888a820b1cbc3db40f39f5e1ffa01ec0f307b200f43f287e7152a2cdc5588177167a04143148b33070e2cec296c7611e290e1e190852c820b2a541908d4710922cec42886cf020905de07983d90fce1f9459b803d11a62c346158325030a03940bb82f11e8a0e1c7e88fdf8ec2215c4254fd18fce2a545588321167634c4367842510b204127a2c421083a215c698805b04ba0b6c3ef80ca91a71f9c07983d9156200f454a87bf1e8a234c30081810c5218b45cc8b33166206442e1864312c626d4442881b15f23e261ab834e9e8b1f9c3f28b370f821efc3a087611caa2cec3678705053a363c3c6835706b6265c57c89851f120d32469c0f307b221320f4cf45137d03ce01e87e50fce07a463180f307ae2a5459b8b0d042a0c7c235877511a61aec35848d38ffe163c7ef4591853a363a10ac0150022004c4db40f383d20bcc17d82f903ce318c01e87e70b223bec0fe80730eea189c7eb884b1fa22be4428885516722a545868ab1167a2cec382835b0d9e0a747a889b9137e234c441821501e61ffa2c8c1e905f2318c01e87e50fce2cdc0fe80730eea2a545998b0d0b223f7635d8a669fb71b3c55c4fd990d22122455c885067e16fc4554fd18ee221320f4c7e50fce2cdc1c081e90d76194635981fd14cd07a67e8803d0fce2a547ed8b0d03d20f5c7ee41e9807a1f9c54a8fdb161a0c7c7e880e7014a1f9459b83810f821efc55881e9167a16445998fe1108e1f7432888550c9a2cd459d887d087a158c7ec4fe18c462cc42e48fdf8fbe2c7a0f4ca95108e1f744288b3503d22cca7eecf610c4e16445994fdb9fa200f43f387e5166e2a541928ab119fe0c847b0862702093f467e887e70fca2cdc1c086b905de21327e8c7e70fca2cdc2358fd11ec13f6658f86598b1e1ffa082cb990ffd00f619386950cb23bec01e80e3070233fc216810500f607ec23586b8820b00f40718659064e1a5477d8cff085a11b40824cff83fa0f5c17841059df61a5401e80e3020a0e063ba87771ec1041677d803d0d2a1ae4177884d0d2a3bec01e80e30d621ae417781fd0cb210b408287e70fbe18ac598862716661f6459e86bb0f821efc58f85c113ae1f7470b8b3b166a10f443e41058d761f9c5588b0d0fbe213418e8380807b3bec32c8695064e1f9c63182f505e6079c0fd839d07b200e403a846d0eea1ac435d8b0d15620c7408287df007a0e063138380807b00f470f87d910ff21a4422403d95622c3418e86b10d76387c2cd8b3b021a042c14e803d031221fc10a438196f61ffa082c7e7018a1a5477d832705ea19640fd803905e60f6403a846d163e02b43ba86b10d760e0408286270c56385c7108b3316f61f74598843d16722cd43ec85c119fe2cf44dc8d52820b1f9c34a8efb064e0bd432c81fb00720bcc1ec807508da318c58687750d6204142be87e715620c7479641058d2a3bec19382f503ce07f417983d90cb207ec01c807508da1f9c1c08af918c62c34062810501821dd408781a91a7b3efc28c8509072a121a082c7e715620c743ba846d0d621aec01e8105020211fc2418e1f1f7e10ec59d8b35095a0a7459c82150e0623444da8f510ffe2cf469e8b7a9df71f943f38b368cb31f943f38b3701c21a5463183810fce2c34558831d064e038417a82f307b201d423580bb01c202ac0898c63064e0bd417983d900ea2c3457c8775073a2ac43e287bf0fb2387c59e8b3b06b60a7419f8efb07e5041e0868107029606a432c88448d2b1f8c3f38b3e87031f943f187e7167e0c9c1e88d3f05e6038c0708b3703fa07ec039803708da1dd47eb88470d6218ac31384ff0d2a0df41ba837f070204d443483551bfe08ea34ac32711ca315409a805b018208ec16d86f70d2a07827ebc3d1109925a6312896899e714a43f68cf29a630a0c04847518ea61d421f7c32918ad0fb61e5884687d3161440085d107da206c2eb860907d2) (ReplayFast.packedGroup 6 0x4074310901aa03b197480dc401201240662bc8aab1d2e2bfa80bc8611e61405634a84c515f2161457e5003829a04ca3ffcd7f03b6020403f80170c562f0c2da8e2309fa140427a813300b605340a5847d08fe115c32e87df108a400c36d823d0d76215c0f287ff07b5404e1598c72a007005c35d8cf701d6400a6bfc6971afd404632d840b0cb9303e55e8b191676160418e8c0ea0032afc57889d516d13fbe1e3887e9b6f3fbc5924d7f83b601fc1ca80170036116c02e8bc1826616ea0edc69703b5231e3468e0715aa074c55d44019b6e35fc59f41dba002388c0ed86bb08022f0431084f90a0e04a41a588c70776360c806c7df1d31402e400880916dd231e3eb80810d76014c23f87df0ac2402a0edc4012002388c1a387d7178204a41a580170d7616d4250850109ea018423e847f0dae403432d8861118e076c807c0271d2a3924636500d80c21f5c8048d7f0fbe158480583bb1d31402e040807f07c6219c0d487b904ba1ffe0e282ef13be2e643ff50099dda1a52802cb5d0e9a2d6a5e0ce23025201fc35d862b178213d423e847f200a401e42a865aa00b005c1e880eb078206a42b0900393be38665cc8e18a003100436c90008fff39243ff50018d763fe47ffc3950b693ff664c8b1a9ff716d47fcc6211d1d014e1558052948b2b045b18fe115b503be5b08a4515022da455f8af115b20ac40774ff796ee2cf43048b569df72dd45b38d4516d935fe3f58d7e9ac7358c5ae866f16b53956400880316e1100634b84009b6f1fc46bf44019caa388c77d85b309ea11f4200865b0cba102c6db44019c460d2c1a38efb09fa1284094806108fa11fc28084010db53fd65b08ad9157e3f860138e9688033fd45cc8fe1010201fc13481c5055e100420381fb14ed3fd635d8ff49df73bec711834702520d2c04085b50a061884283847d08fe114c03086db0d763fd45cc8fe11fed3bb67768b589fef005c0e2826903f60abc20084071bea043a7facfe1038a07ec70c4ff396ea2db45af8e7716761fb43348ff1906a31ae63586889df739541ca84730b6a16ec310850706963bec36d4fef8ba22d3a77dcefb1fc306fc35c4efb8d7607140fd8efa9fbb2dcc5bb8b6f1cbe2d827d6cb25165e2ca472f8b2a9df7360c4ca4cdb966a2cec66d8b389cab006c3158e550b6a12846c04e558d2e3952769c57d0d293a3e5bd86949cdb009c7844e558c56395462786da9cab18ac1e083d100fe005c43485b509ea0e5471185950fbe158423f81290cba03ac0d2832d02192f560138b7316362f545b04e3d804e2b0c56b8ad117022e726dbc4a1003621946c0c7d71a9f1a5c22d4cc585f60c0c17a8a56994b01842548be294ff1be438f8a3f1e821aaa50cc18302fa0d5249cc17d015203aa477c8611f3d228e2c08b3e913b0bec44ac0270ff11f9e3828803004e1d0c33786c30d4a1bac4c289768c93009c32447e580263f823e1c86111291c3e26a84d90cc91a5601387f68bdf0f0c21241a793f20e342f785e313860eec097841f08460ca40d3460f9c4635842dd45fb8eba1d7c7b045ab8b022b8a286c525194913a62928660897314c430185850ae5084e15f889882cb1dac4264071822a39b201ec31d1d1d009e6c087e70f8a1f0c3df803d0d2a3bec56589ef14ca2ac418c80270f0a1d840388601036e2c340b28847109e215459e8b3306d6084c59a86d30d661ac40fe8503042a18b459885c3197a26e44d989bd11da246c4b389f5059a169413586410972138c662426b8fb62dea109c7e7007a2b2c34a80271df61d840db8b0d156201c40b28847109e2cf41b5885506321f043df86cd03a628645eb88ef11da1c1c4b889b916721a343ff881b087a15f45cc8b7b0b7e38f405e856282cb1d841eb83d9042a03c62818e1e80e31f9c34a8efb004e1d8442683d707b2085442288551666215c5868fd715f2351c59e8ab1007a2b2c18c8fdd00e22cd40e98bd70e0e01543808b390b86267459840719df61a540138761109a0f5c1ec8fbe804f1f9c34a8efb156200f456583190f8a2cec2868027109a3f5c1ce83d7078e0f6457c8b0d06b20a7462381d31f7e2cd2013c0270a1a1f9c59d8efb0d2a00f4038870101e22cd43868703167a2ce437c86f709fe05943188215096207f41eb8f0f046601e417c82f101c20cc20b2c7e700e22cec0788b350a1a1c3459e803d15962ac40e986cf06321a541ec862d030a211c5988853161a0a740b2821303ce0be20b2c7e700e22cec0788b350e062ce428687010dee1244387803d15962ac40e98601004e2ccc367831914ca27bc3e287c30f821efc468896d11d6254c34682cf05963eb42d285ab0ffe29fc2a1814511463b4a078c0710e0218043f380271666143459d86951df600f456587c30f7e1f5459e870516721bdc24884ff0fca07f403983d90c5a06140c08847166221a42e18c3b0b4a2be44ac89bd195901c63f38ab116761b3c01e8acb063203c459e80710ffd03c613589b90fce009c5998695007a2b2c078816480e3009c038426b804e1f9c5588b3b0d9e00f456583190f8225bc3ff8b7b0fb62cd40e9868a82cb1efc66088191b3a2be41ab8b31049618ac10a40f1902a009c28687e715622cec36786951df600f4565831907ae211c43487ff17320ca467f40278a1a1f9c5588b3b0d9e1a5477d803d1596)) (q (ReplayFast.packedGroup 6 0x1f9417a8bc50af1310e83c8093001a41d4289907b07c21aec23e847f08f2112403d89a7006e310c10a904d0fda1fdc2c48ca7134141ee83c8093001a41d428986bb178601d400a80111ec200ec764821518961fc43ef855701a6331483d8623039541ee35d85b7026611e40a5865d1496306a83cd02b001941de4b7868d0ff22ba41878a9aa0eb0e546bf907320ae38842da5057872a415a839c2930ded003634b800ca0e326c46af89b685932fdc16485b4a0df004427f8c66a0c326c47fd89b6a0ab188c747503d802a404610a8d5f1361020e04180589fdb0acc7f64ff38d76410a7a3cb011e8e2aaa7f8c7f716f6188400a8011042a3f3e2c089b08eff1dfc52a4bc5880a2f126c1cfcf15f1227635d889c97ab0acc1ac833e971f2cb4214c5d716790bb618a85d6822304241768110880302041ed400d81260e7435d8b8f0a26003430781310fae0b242da9055077a0eec1e08d832052180421e84010c421f9400a8ff1135510062248c428593358421b807a801b2e3c3eb8b8f0a26024c1ce800d20aa100480883e517aa360c3009033087a1aec7f987df1b32414c7ee8835138a26d44e3896f0ff240f482582c908522b42808c513087a0f0c808860120de18848304f6d9eda2b12808d06f08fa16d46b084f5202141be21e86bb2012009c80b87df0989405e5818aff15f22bf458286091cbd13de27b8ad28803144c006901707ca0a4c200828520aa218423c87b8a0db2bcc1818adaa02f100482a800d20a6144c049839d087a1aec1e190170c0218843f28015002226ac0138ff19322269433487071fe1405e5c79055202e10060068401171d41ae74890699c02419e18d87fb804e1fea200c6d708021aec832d0090fee1f7c80c8a3aa0c7020431a5055971e3ffe35d8c738fbe39b25eac0811ac216d2083caab1d2e2b12006d053171e024c1ce843d0d76183c089817f020e18ac421884108f22f5400a801112ba26ac4d289910e0e19a4344896b12061f7c069800d18e52f561ce828507ae0f243dc8113004e1f7c8298e3d1aca2e047ff8bd51be63fb27ffcaff173a2c12083cb8f0c1e05fc80180930d7616d46b084cf0a0210dc27a808109fa01ec11f847d08fe02a409380610fbe21143d7810707b62164202840b02223862083c17f20060f1c7f7865d034a041c17590548f5f1ebc42b81e3072609a269dc1e304d12e3e5c78fff1a7540be008801c9fff0e546bf902f0d763ffc7fc801114ae009c3fc830d192d40be1ca8d7f077640ba830c7e5002a00444d289911cbe0072817c6bb1ffe3fe40088a6f004e1fe418e8c96a04326c410a8ffb804e357a5c7cd3b072a11cc049839d05260a3c1de83d305160a141e685bb0b6a04c41a3812900f23fec3ec80d30d722e048078c9097032e045c74ffb887a1aec223806104d2071c81086011ff5408681486d720413fee6c19029205d34ee69d8ffaa0bf416c1ce86bb20bd40be8178fac9ff70e546bf86bb20c23fec5195061872a16ea82bc5bb146700540088a3308b5413e42e87b89a7701f41ca85bb209e16d469d905b0c020a14149808108f20e7421e86bb20ae417e7d68027205f40bc82ecd5f167d416e82d880d10122c0a82dcb0910222dc282bc7b910b618d269dc07d079221041c8c82b0fb20e440a78d3b08b5413e1ca85bb0b6a413c82b505988e61ae26cccd9915b54136202904ca007029c8015057851e0a4c23990558d721b6a829ce1d160e20445b750518d763a3a827c07d08fe11f4142828f0526020423c87b91082413c8128634a09f1aec420802707ba219c32a87f905f60bd405480e720060442826c4030cc939d65b08b6f1cea2dca825cdf3103141260138b2d1a322d5a820c6bb1cd940ee5968d5f167938267048b76943b2c1c56c8b1b143a2afa77acef51649076e02e805f072d024e0ed851300264104049869b2075409e589836b15a1403e8138af30fe62daa049d0410126076c289801307a60ef43ef86bb201d41060ed851300260a2c03a90410d360712823c57d208b1aec34a5043804e3a62820d02b012601f4147828b038a005c307813300b61f7c0f24d99804e2d8c5ba8d9915e540fe0d08060a06737cc8198b60a07b37cc348881915fe0d845684bc195e6323c56d409383b62f04049869b206e40ec009812f030e16e46b082370df21b5436c8780a0770a3c81cc231038940de1e983d50025024e5e081db003610f422d839500be11cc2da81871fa2004c7138092a0672dbc3818b728127061c00983d3077a08c403a90330fb2024a81acfd50ff12f2e0138b63163a2dd45e58af2a0670e747a190292042071c0e25031804e407c5b1502f906a271c4b78d5f19b5343e55b8b5b16ba2ba46a48d0f1d0d40a672a9028a03b358c200901d0d1a1fdc4b58c1717fe407c41a902d1abe15a45948cef164d40b65588c9d16192f0634b8bc0a0570a4c14586f89783006c22d839500ba2f02814d00b16ed409e3f587ef15d5409643087b8a047009c300868d0fee25ac60b88351147228c59750219ac6180435d8401203a1a344b58c17106a407e5608c9d16394076200901b9daa2c925e0cbc11aff061c0bf85b89783005c5e047ff87b20f5c00941db83b635fc3ff847d08f2115c80d84af0dee3f442da501b80fe02041f280170d76388c099805b029608f43ef80d3060a) (q (ReplayFast.packedGroup 6 0x3ab20edc05f00ba382c46c90031796005c0f081db10c20a9c3dc8e9b1a860bda0edc1db1c1b1fe417d82db1c910e260fe82f880a7078c21a800d0d7611f423f84790dae009c029900d2032009c293845b072a01742dd8e0b11b21fe405382fb0219014e706852708b60e542dd805d00be382c46c8181002e18d404085070402014c17b832507113a9e7538e07061a2aea80cc0271d71386658383af15e1078e21a81e31c32218446a8eca948b2d8c5b88b771c122ea46a943898712291270cce191eb90e2601383889d9711f423c865a9d4f2ba45768e331c050e2680c8eca83c73a9c46a85b50b6e358426784f5072a11f403f80811e6219743ef814b07260184099801703c608fc1c44f6d95fe2c0c7b686690d19407657f83a516253c0609680109d4f3d7421a8e198d76383601390649bc72c1c1d28b1a8f5f17a4293443588fa11e45d5843508fe003435d87af10ae278c65387691a7b0a9c3dc4ca78c5618b47634bcb802204ca5d5c62310aa196c46ac5df0a4d1ebe35d89e30c5a3a3c2ad860f200624e43ef832d021a3862348cabf15e20c348114435801a278c316862b0c46009c35d84351e2a3a9a21ac00d13c618ac311862d0d763b1c00686bb086a1f842ad860f08a61da4423869100f202a409382f900c20a243d74691804e350c78044358fbe149c205c39520aa16d2201d0051036354c6b543e187c21d1c3a28b6487c32d9c3a68b6c868f188428442d99ac626e44dd896f130e1a245ae8b5f16b6200c706400da10a112c1f0908505b2112400642d9886e1bf48158ba7069616f40c38baa801b003435d82d90bc63a3a16cc3e1210a139400684d908fe11f423c901d086a10dc2df839d087a1aec8198de31eba1794030908f20520b640138d63194e102c5b48b7316ee271446a42d98d76423c2de83470696006469e802701d61a4420187e117960b640868eb99c6a1fe25e5c2db04d2032c203810e8d23009c1ce8bcb07c60a1413481c72066424c75c869112e21fdc4dd902d1aa216045964d3da0660e741e683bb002a0abc0138d3d04d21d040e39093a05240c441989c712de1a4477a508f87a6005428487750db5378e6f183d30c56005280ed08508924072846cae906062b4283bc22f0df9407680e800d20c7178c828501d801a136436b83e1210a10dc21a8479211a11f41ce843d0d76423c7ae85bd0bca04bc1a5834700c22f4c8149093038e40741dd88ef1ac6009c83b87f7138e417c8315093871209a43f1879d2123142400a508f87c2421421b843508f24234006843d030e378c8158ba70eba00526f1c1870d7640a47fc8de3002942361e983d5002a18ac3b38508a117294401a44e5830e1392842c00d0ab6421275bceb7166942263ef9042a10f1aec7845085801a420e34b8526a10340ac11786f90dfa12bc3c0507f9d32009c1dd8f08a0fb2bb43828aee9e47201c81a8f231959267e4cf8981135a41ee1868c6e91eb006425888f499772b0456d8cbb154941e62f28060a0eb41846af87f71b06228a839cb2d0a522cf2831cb2920c62cba68dccad15ae346c56a50639a922c9a7eec07f1fb9101668d8b0287c31a5c1f0440388061014331506195ee2cbc04e8ac8a0bf163c2c08a949f3f21647cf4823804e208a826cf8b15b12eae283801487c30f840068bab0b5a41cc0c3855b0a4e006c7108014975700342ad8baaa07b060c0bf80ab00ed3c8e791833ca06b0d841ad8ac6a0472da46378abea00b2bfc4428b128fc70a4c3f14ecb804e3b2a7eec08107c93b1e00a80271d4f004c00881ca87c30f842ad800c978b3a9c5ab440ba066102a3f4c02717321fda272c07f02fe35842de43e1801a10f41ca847308f2149c00c809309ca16f435d87e9030e18044fc8bc5002a0f84283905f1ceb0aa48274bc5830e178c83147e9830e178c421862b002a3fac03a83c90d721fa43ec80d316f62e043fe44e5801a136423f847d0a4e11e42398395087a1aec2728bc5030e39d47fc80149ceb414c6f1c601073a1aec6f18b6116de2ddc7ee8669004e1b5c5b48abf1a8a1fe410290229bc70a141498081030e18042df839d0d7618d4013864d0f7240cc7d688171d8e4172653cd63102e26e44d9896f182e3824344900510652f160068bab8a4e0e5400c88f5812616f2272c01901261aec2de8187108618ac3118075002a3fac2ff86b907921fa4075815902aa042481a440b92da26d440b8e74812705440bf8132801b102c22b800d081640ac5e280930d7613940c3906f08964182205c8f5194e144c5e2840b20f241bc04986bb08fa11fc224807b136e18d44d0c9a70fda00dc03d87f718da162417d89a10fbe043c74881a3062a29ba47ac513178a102c83c906f001a024c1e888430c56188c52b8ba711e9102e6538bc5001a024c7a78bf703ea08bc3eb847d08f22eac37c89b7134e1fb435d81cb0cba196c205879b10c92eae049800d178a2fdc7a7807900f6144c01d80390d760f441e08ec914ae1fa45d589ae994f2f140068093072a35fc63385b5194e1bdc28380150d764182653c293174e01e25e2cbc508ae003481580930d76139471081870022009c81e44e5801a40ac04986bb1e9e13948308c439bc600425e2d0790126003483a851320f61f7c2ab80d3178a310c7108010978b0f941f085b5095e009c03a895d1ec2) (ReplayFast.packedGroup 6 0x1aec4ce8f431e4240825d4ce071752328268cc01303ee40e2346c0271a311066828869708b6017c02987d908f200348528c67087a1aec8599007216a10648148d63004e071c0f081c1069a0d5c1ba90ab20621a344b58971182e26ec2da8601106241c43a68ca116d141c658b8c9d1575106635d8053001a4294633869708b642cc23c9007216a01748388ead10c20dd40d18ecb069a032c31082db083240941468782a0e3401c858802718ce1aec85590310b6a18848388013207207dc0138f7ba16e357c59b8ab1161a2ce47bd8ae2a16f2c9c5578b0b16523dec57050b5804e3d0c83850b38d2e1b6a858c12f0c4a16e2857c7f7215b2c9c2c08b36a157009c80d5039a072004a803c623200d32963ad8ca4a1533d0c03d90a78dee08a43c050a58d2e0e52851c1fd05e142860f1860f1ac201fc801509f96e617445aa40538d2e014a84ecdfd1035426e6fe881b206a2c245628f2715e9426657b8d5f15f1425e3fc831d211d1dfe81a877f158942560718f609ad7206c40b8d6b0e0a2c144428b18a1270bec087508f9562357c5575087804e3dca842cb1b20cb0c7455f505f85e203ec17c505780e63d8417b504f8e0a1e3281fcac113aa2bca80ccb0d1abe2c2a80bcb05013a2b5a80ac0a9006d3b0e7618b08a01b2c1c57e85d115ed3b167628b2e98cb12bc6324f95854609a27b6cfc703892fae2578bea9d772b6c18a8b1c9cd73aec58c4e27895e360631085b49acb0cf40b5811c9467417c58f85891525088e1a0833f04ee088a4d0c8071ac91ebe00881271f091dfe1b58af48ae31d6c425441b94de33e452b4305862a1fea084c19d0211076e7358a6c811b29547138a2e80a702343d7805300fe17546b084a91b01014e04687d703b6014c18286da8443029401b41db811a1ebc029800d03b608843108d610b761f5c36d86bb08b628cc02e88d90fb20e2482142218ae202363bf88d5011a18942db847d08f20882046c053011a1b6a114c6f7051a1bf2046c08d0efe3e54114862108e61aec182847d08fe106c00880131341106e3b786f905121ae2114c053011a1dfc7ca88d5001a1aec76585b50b6e11f423c8865095e12a41ca865d0296068c20d87df00c223645e582f3004e08a437c87f91eda3ece181831b15192eee57f8bbb15d13e5646a8623178616d42db847d08f212a432e817502962f2c7c2c83d00c13dce5c187f89edb2b647ca8ad098372eac03c4bcf960a32b456b483d8ee608a437c477f811a014c36d8473060a00345e7883d0fbe1dfa41ec99d1e3218b441e8ec90df20a2452a4bcf811a014c36d8305001a1f7c0b2877f804e13145558ac515f22c14293c319144d0c164ce852708b60e5402f86fd0baa3f1c62e408d979e014c239847f08fa1b6c006843d0d76306c7b687df0c1e3dcc0c08027011a1884806877f03fa0e2435c88d901520a3402d8305006d3dce23c847308fa1b6c21e86bb0b6a02346b08e091d96197403f80810d7221940d0841b11b204cc179801703fd3db622d839500ba16d42dd81e30baa23640138e8f0c422f2c1c487f905f6043471a4c1b88161f7c7a38623194e1ddc60d86b89e8f213470485b49c7b2e0471e4ef599822b3a753c6bb132938262808d609b0f009c83a4c1b804e07f474c408da012009c262901680a702343d780530fae116c1ca805d0b6a16ec2ea86f71f66382a216caf507522b72046cbcf011a10b435d8c1b0baa0e5423e8dff0fbe361a6ffc19b1d59361e0139014983710b402986bb18361d7c7d9875d00262574013803520ae155c3ef84c51343268410a4c1b811a10b402986bb0dee12a41ca85570fbe11e40138d87183613126c3caab158a2c246c2c31918d935961b083409837218475685a1207d2eae7e386f8811b2f3c2168053001a11e436b8027011a17541ca87df210d17ee091812d17560182046cc1b0e821d7c7d9875d1d3617ec3f28013192e312c537899105f2023452b4c1b804e1bdc37c84af09520e547e387df0ac20e4c42d8079050208a43dc806110ce049c2db865502b9078e2da81e30b7510b62168bcf8ab6149a42dc011192e216c748442d885a014c013875b0d761bdc8068394975708b403b442d801a014c36b847d08f22eac5e1875b036e278c423862d1bfe1be41ca85b30fbe15841c98bcf194a08b411489cf002210b417c4bcf80b605746bb8f850355216e74b8990907735947b9479196c6322c5b5443585e60bc401b81f71ec10e46195810e80a710d4006843d0d76014c3d781db0c0211f423c86d7004e1f5c22d839500ba16ec46c811303022f3c42d866510560e440d184130fb20d5c207904f05e61d043c8803120b6391c60d8977138a3d1c3fe883b20be31ce1d78ae0983725b447589051eda35646c38ae903a62aa25e7c0530ae31aec2b8479196d62b0457988a3061a306a2b8c7d71d1d078e0c0900283b716d43eb839480a710d4006843d0d76078c30080530c4a11f423f84790dae076c2b8802720b640343fc901905f629dc0d18d850d22271c4b78ea71de915c66b1802720b62d8c5848b3f16ee38247078b6b15822bcc15c896b03de0c343c88bff179e15c435441db91aa1894310802703b6114c63988611d5a068403085a11d361fe417d82f711b2183a82ac7f90fbe39220edc8d50c4a18840138d6108b6076c2dd4d438346)))) (q (q (ReplayFast.packedGroup 6 0x424c5194269801a03bc26c81cb0382116c3268f5d08e609a41ca85bd025e1b6c3d68855002a1da4425426981de13640e581c108b619347ae85e5072a16f400c847d08f209a409981750cc61b6c35d802710c21a6a134c1c10db603bc26c81cb038219347ae85e500c211f423c800d0d7609a47e088ef055221845198cd9083d09a60e580ef09b207041ca845b0c9a3d742f2806120ee16f40978027003611f423c8473001a1aec8188f091e820d3412b8269068e1e6c33181a508320c9c17844199ef61062134c26904011de67088ec28383070422580528d37425c80c41c18d36072c32680ef09b2003435d847d08f2112c0e08e6d1d1e3f042f2806110b232a47cf834d065e095420f469b81de1364006869b00c204a45fe469b8db21934077800d08e611e485c87790d363eb4284469b801a03bc22590b90382016c0e580270d36193426c86bb19c639b47ca9011025e42d403b5011802640426e9c65708450d1e2de812f21220d1c6e98014868f14741a350918f620a9484847ad8ece212c3d68508a17341dc7d6c5b104e93ae63838b12839711240e580270d76070478441cb8892009c07785df1f42136400686bb00a63f041a7834d026208ac0e54e5f84b21bf26a7cfc106a109a614482688c9b03bc32685e321724142326d0b920a242e485d860101de16fc21e86bb0c46009c32690bf1f5a29146af8b391676397c59a464d81de13642f280610c9e192c3268d4f20de42e485d85bf001a10f435d82a50f721d0485f90c10c4640a401386250c0240ec5228831138a26d4201909d06ae3ae2860c0ef09b2179403085af001a09d285fc44b1a9d42f66928ad4a177353c07785ad0d7608a48378e8f217311246a7c0ef001a014c26c8d4f216f16bc13a8fa0a16b08ac1aa506f8c42189400a4ff195ce174457042d785ae2d4a751cea31c062b52751ce031d462aea7e1c34d0502107a7cacfc11f2a0182752c2a7084504261cd834c81df03bc08484370b69383601387fc93a33f0c32e489d86620bca084c0ef086e00647f881090b7617544e8882b0fae1f6482886bb10be39b2084c1090c4641bc077410981de10dc2dd8ff10032382c0a581e30baa1aec225889d0212219423e84790892199474741098032382c02d89d100361aec0f0847d08fe11240138d8702120c9416d489d801a03bc7f88437089616ec00c8e0b0296016c2ea89d103c6006c35d889d004e0784706489d9d7222747524eb990c2188421182a70029042649c81091d7142ce56481d3155d42c606a8bdaa0df1aec0138449132909a614182689f2b089c7ca4ff181de10dc2ea85bb02523fc483784471e8141be35d8e6d088e3f027f8c00d069a111c013801b0d76018411384491fe140e65948d5f16713ec627c85070f71329e59f8d5f165d149e2ea8c6504520052164cadb15a6351456a40ef81de014c0e0800d0d760b242938f47099e2ea2293c5271f62003402980ef059242c435d8c652072319c65390a6a0730034029903905913ec67d8800d00a603bc16481c10d7641ba858cf430b662662837cf47099e3d1c2d9802706aa08bc03083791e113ec60778053001a366c16480ef00a6070400686bb004e40e47d84ba99e8e16cc4cc8355045e08d4030815721622ea483750aba14e40e62d9834e9f63319c2ea8fb11d1a268a7a3c5bb06921bf25d4c18501551a5e31681310f4241ba164c1c101de014c0fa822f001a1aec0138f4681df03bc02990b3004e070435d82c91056217478442c9804e0dec78440ef8d2e070402990ab1d4216ec09485d52166149c01382c9001a1aec23e80ef069a3684504822b207201843108453132903be0138f091d4216ec01381290baa0ccc21e837700c2114c00b80ef1329103e74c87f905f610d2077c3570c421f0c207843501de3fe45d4901aa157009c02982c90382003435d909f21550f861f088309a7b1da442b8d3ca1671a5c29386daa163268c01389a50ff142ae2da85b7099e04a403050a595da0ea458b509f84563d1e1a683771e110b2602982c91d42319c013800d0382268c64889a5806e00e417d830305ee26b2293c053001a26944ce8f210dae149c11b8013136f04bc1aa4527934a1a5c0298f2103821aec2938f470262319c8378395030a1584055452797ee268c00e89810a4e26da4d2c6d713493fe656a8c8f15d93d1e4d189811d97009c74649a58d2e014c0e0800d1d96183c09781311e8e3fe44d250839a021d146cf50478a06141c35c4ff98c1e04a435d845300c208ac1a68263200e07ec82149a5887a0b2430089a49e8f1aec7a3862b08e6329c00987770119329e3118079194d3b2e34b8053038210f435d845b072a11cc02f8c670baa16d40f286011d9626947fc9021a07207e400949a5932200744d28e5f134d3b2e3158ecb20721ab40464ecb934600e401b8079132200740138ecaa00f08ac0e24ecb998a2e726c0d09f1655343e2c083ea933308dc1aa41c18fbe070220ccae916260ea4687440b96261c1c58b41c1a106411c0e042d78ba22ca20e0d0510d2e106422d805f00a61f6400690a518ce1aec858900708160b5c1ba834d038201e411d41c186ea0d348588da10382360481c42d78dae10f443290311d96188416b8981134a264400e8999135d0b5e00981f9046240e416b834ca00f014c85290b118ce) (ReplayFast.packedGroup 6 0x1aec29285950bbe069471385630c4a1f7c07c875f20de11f207cca8317561bdc24384b10b6600fc07c908a88c71c7c254852108a6179c26f4431810e02241fb41a58b2a177c60f8f3113a2389c7a787a50f3621840a58175001a3e040d28bab0ac602f401d440f8022325a12bc1dd004e095c59286bb1da9095e01382570d76423a12bc25720a10c5e0138c9c83b7076c530858b14d9095e0a480270d76149412b8c9105f60c74186831906420c5c20786250c4210c218bcb0b15922a4c18b88610406068c756842705520e52218c42f10c21fdc6af8a3315c62b2c10a81a30786080c210440f8a4a095c35d87f7085e15f420742c5869e0d3409482c484af1c7c0068256885f2c2c6af902c881f1494430840f11de198c3ae875f033638020f6c1ed0eaa23fa207c52510c2103c39085a0881f01840d08480858b08bc03042578e3e12a42f084de8293009c35d82c502921f7c81c420584ae34320a4c2c5004e052435d87df215d052640482c503ba009c35d859f0e9a24b410289d9149e103c41889c712f233bc0a4824f8fb22afa0a4c809106227144c289b5138e25bc6928a871c0e32845d084c7049e05242758e851765103e3ec86010e9a2afc3fb840f12ee33bc2b48ab0840b1fe43ec874d040a18042178a81081e25dc67787f70ad22992102c74d101220c46a289c7040a25bc5438462885f0c3418e874d1012358c2cf843112ee271467787f71a9215bc4b58971130610ba218c59f12da26d460887f70862118e3ef903a8863381c7738d531942131c31d854302923b72217c4ef0ad210c413b85ed1d5210bc231849b125e249a218c4ef006605cc0378897121a24a41dc843108c6224421783390dd915be6708cef040a15a45438b3c881f26d44c28d53174216fc207443189de15bc2188462925b077416280270d761f7c80d48c790c21bae0d1850c88870dec41542c5858a009c35d87d7088612ae5648d5f1595110e746908e858b009c35d84ab2082077435d82c508861baa29fc5df1e61110e013853f0a7640a46b180270b3e1d346c2844312ee271467787f7106215a45588e971595110e4b689b5130a231c5438c111aa632845d084c7049e0524221891d124624b402680671765361655b8d8515a10b1601382c516ba2b5474b8aba8dd72aec6c28ad4858b009c162853f95722b4c74b8b5a858b1d3482190291ac6009c80d82c5138a1fdc418857d16f628cc300852511dd0b16383896d136a26144638a871aa6328485983570dd614fc10c8955058a0cd4562906387760d327d6c1d3150d3e0660f85250b2a177c79889d10f4a05d40a5800d034a121c08085629ef73d141794f65863a0c7c5444c91804e324234dc6bb0d35384617d8e111c693d7618e8b169e67176c2ec88868b230d6c2c84efb81c200da30fca651452187a0eec7dd03b9384606082da8d4b19c43524e03a0fa0c3455e87051575361e0a885bc83bb077436c86bb0fb6361a6d3c36105660cf266dc31906422a2a66ccaab061a2b720eec69303b92ff67e08fe4976f3f042dd86f306a52ea61bb825b069929167d085b6934704a41cd48258c56209234cc7670f7107763ea81dc88f30f3c1e6801285930d5414a812f002507763ee82c90db2009c35d81dd17d6429c25884792056061c23e447997d6429c25885ad09522ea485541dd8db2009c35d87f70ff20b240068bb708f229144d181dd0d3207d24d1c9a306322602522d0a9095e29144d1807700f200dc01c8cc488f304c41f08bf70b7a420481584a9095e018423c8010976f12c421d86f70a0a429a522cf43046e071425786f905221e02164c2c9004e1aec3fb87db1145235618c8ac08f5b320441942c98fba0b2234ccfa1072a2dea326c5b70b6a04a42528060881f12442da43e182622fdc13a834f0b7a3e841ca815b09a217fa164c6bb0db2103c3008027205219341f089c712f21fe474c82fb05e2079c77d82c906322ae422a8aba881f1aec326840f025e002e13a800a8c9b009c83f440f8d32103a255cabf1d1a2b62240c3950901103e36c87db004e003435d907f0c9a002c098812900c212ac00d87ad081d105e32d84170cb91eb601385150942137c1ca8994895741fc00587ad0955002e005834e8f5b04c4094807900c212942da83951d1d12ae255823b18e1193635d8027001a017c02d864d1f2a3c22240c6610902197a326c02720fe09d4098909f0957080423f8c4b002a3d8464b801d05f2275452b447f976e01ea23ec01300223a44746898088f3060c0ac80aa88b71d7c7994419a056369a1cac5e120f1077e7c081de872312bc3ae86f684d30ef475241cb957e0c8455141c189560052077c05f1ec9014e18e8c6e801b00340e0864d04d205944268e090eea21244b080ef03960e4402984490d76009c74788590d350e4635d834711aa16f40978ec6868f005409785bc84d303bc13485e920c509a60e0864d01de072c1348053086e16f40a888d9003204cc0ba8449004e1aec23c8f5d08fa11fc36b86630fee219483a8391146509a6077855b039603bc26c81c10c9a16fc21e86bb072a1b5c7ae8027207617940309077207229148198d51137225bc66d8e031abe2c920e5c6d50383072c07790630396070407784d908b6006423f847d072a193435d8f5d0b7a1794013826911b204cc0ba87f70ff2)) (q (ReplayFast.packedGroup 6 0x3312018c85f0061289e18e8a268fd7061c5f341ed8fd607b24c9c80b1325003e734800e926b39a449a4711900e1c42319c0270c6511f6098847c85b337cc16c401f8fea007a5ebc6cd17ad249601989249b1739a46c549f385fa27ca5dbc035176d164640385909e470acc7914e1d804e425a6b5ce1d1ad5100e70e8402998b01cc66240318fb200c229ec0270a79090e4168242886b0c9421a4fc3877a3f0a816c027211d398e013902c8af3009c2bc4be780fa398a47fc6f317cd195632a88fe9f3318947cc4d878c56361a688c7f31a2107b636081ec9c2338447234fd98aba4282619c80318653e764308f9c9f4b1b5c7d24d0b8b0e342a5e3c027178d320e0138c82997f009c65f4cc3804e330a448c05b1121329e3b98ca69ceb18a47ec46978d2e2fda39ac7351ce9268615989a091eb23d47a75013900e404a25cc027097131de0138c76990f009c6434dd7804e375a722c0271c8925160138944973b009c5ce477986661de274bc8571d2d130e31184c297030b045c049cb8102272a7f1c7df01a52ece25d8bb29e7f210c7f149db82ea3cfa323c43713b5013e133804e8c170acc2e888071a1232b22c6c5290b1a1904323860b0325174e05985d31db53556043808907f120a65ec88291b810e4638d839099bb02641114313862631046aa45358a6a3372665c45d1995317e6568c5f199141461ec8214a09b004400a8f692022017426881330b6d075e0eb8b24a083226c1264ed79dae0932065c0a7029a032a81dc019202216f278fcf1f0a91023e0478ab093e727cc6ed5017a02e2dd281cc4dd0e7d2ede01d807b176d2eee5dd8b62a06b004c817499180222642786cf0d156110d67a2843498e731cc57b44f789ee2b6a80fc3d914dd235e2da88d70b790c2e06a830b05cd406e4108a2aa0332b546688b16a023140425a500d8986178c42885b50a02160c4244fff804e2bfc5e38b049fdf2c5c1848aec9ee72cdc3a18b3a9d572c2c4cac5d71619100603f84008ff30f5c426469b90a62112241caf70bae2be20d7ceab132a10bc3ed81af01f23dcc784869b081a009c35d87f70ff215f451982fb1f3e068c2418a769fdb0c9c0734f7381f226547b9885910893dce755869b8fb6009c34d4f0980fe01f43be440d90b232a20d7c9951d5603e435d87db081a1f740d78773004e3dcc7848fd990b23ca27cccc790dde17947cc4f73804e00540089010881b1dc42578f8b072a16d20d7c0f91d561a4c6f087dd132a213437b902b081a12c407c884510b2009c21786bb035e17147b941af98962eac5378011035d37863b88de09f33048c2dc4f8d833e19724caceab004e1aec3ed89949a9702a46a585bd09a216da68dc3d91ade3f623d7cbab0f5e01e2202cd1b080a2f3a7c5c4af14213e067f7884c9a4b21241498d249eff12bc515439793da09641cb48e7804e426214fc8e7053d208625488209dab1df44264eaf87920f2c4d54eab885e1b6a754c02720753a9e4038fec9d3313742da4e978ed20f24425442f8db210ba74ac3d507c201da746c127002212840304e4189a216f26d3c8071b4d361e2578e411b0e2f0a5d0c4af17413a164278e658eb62112720ca3f0721357e1ad8807136a24147a8833d0e023bca493c811124d10be07c842f1c82188c6af80270d7614943fb857d1f3e28ca720c0271abe3a9a703c39d1095357e07c842f10ae357c07c842f0d761f7c42b80271d3232a40db88250c5a1da47634a238632288a6dbcb2d1b0b160459e4d5f8c4614fa4c8c013002a26426a4c0272071343603f80810ece0f6c4254cf197960054678442f8d7634340139097085e2c4a686c0f91a92188c686853e9a93009c35d8fff132935161eb88469a4b0f644d54d0d81f23ffc42a905085af414c201900d1b6e0b5c3838f5116163dfc5884cef83421982653c3d3192a01e2137d03504dd22d642b8eaa90b7009c42d42a1823a22d415045278962149a5fcc3cb0c5a212a420c84117f216f25e9c22f194e2f4c4d34ce1965e009c82e493182c60652473c93111cd329e1178f1a993b04c403d4c97901a3992255c4ab1f164062608cb15062a2b4a5dbc2ad090d2e865088148958f2dd45b180271dda2f1a541ca8316a107765b48ad915e20c0c64540f981f2077436d4a87846e0712541c585166d29b68268b1a83af2cac0eb8b2c93a32cec0eb8b3c8427331c109886a81f303e40ee802713a23a524fcc71f093527463ef80f9004e1aec6534983804e407a4b8c4f909bd24b60c38eae8d571aac094892985160d3a493c2b3113123fe153875f1f19089e113834c8f1f00543c74891947e1d7c72047a79f820ef4211479b86b20c541f9475595f20acc565408b8116021c32346ed958a181c563463b877615be7e082c48ad31c5c1b18daa8a8701ec25a44ef86062b3a263c4b11421126e2548f42890312a40ac806088fb0f847cc801084af2e0c64541a793f20aa40d341a59e86366c083c4a91f8103e60ee80f9156e009c35d81071d1a2b420a4cfa103e9041e3ef825681f3052412b84630d7603e439087a50f4e28fc7d081a5004e1f7c2628fa10d76041c7848129176d069601385950cca068482a40f98d76009c0a4825708c603e482a81a50fbe13145558fc11d320eec16241a58d76009c0a4825701f21f7c3fb87f9063228ea07cc00d004e) (q (ReplayFast.packedGroup 6 0x16ec2528079223e43f201cc6ab0c5616642b181e31ebe44941eb905f03fa07dc01c86db08721212892cf5f0b32449425a8439224f3fcc24251259ebe16642528079224607e47f986b2a247384c890c6db0909447e0fc911ba08a1aca88cc69521663ecc3fd50b395ae1b2456850218db6346601f84888d5718b431586ab0e87363400886b98026264400e8a4b178d1aae3ef902107a61ae47e082278d56089a35cc3d30d722dfc22987430b7612941aa823100f21fa43f3c0bd0b32158a3a1c3d300be079422986b916fe1f5c88d862d0c5616cc0988743087601e468c90428e87114c26f850b16fe40cc22e90fd16fa28ec5418fe10fce0d341ab90d31fea1d0c55d47e78432434c7fa87e7157540863eb83d310d2211a35cc7d707a618b4315884710d21ae481084b51f824462810c86900be07948108079026231c449482891aea42ca88ec57d0ff542ce7238c9121511ae622484690d7210ec14490b2a2371f5c39b511998ce43e403c511787921dcc425511590fe0f2442650a7a14e05222fdcf4f0b6a16dc2548123147e17ea889cb6922230fac5b9487f8fae21fa887c6fb04aa1eda6a0c78f042a3504537510d864e0bca78ec5971e39442e42c910987822122883c3eb16d903ee7eb83d10a02382474d82f105f20cc407d85970ac544061e89100a20b2c545358aeaa2070f4486b4f1b8262338c81d85bd09ea1edc12a825f1e35440616e8fd704ea1da43b3812f1a0d43fe42b88489c6f004c71b50fd96fe1a5287dcc4b19ce264287cc013046240dc1a650f796d2339c5b050f594d62c52879ce470ff543c617d87fa9fcf1dd44f98bf11fcd438687090ef8ed621140b28fa10bd23e2c871886921db0f2c52a50e182ca1dac5e185b721c205fc52a4fd59faa1fea875ce490ff534ee03f8d3aa1d32dcc3648b60a1cf005c1c9823ea1cb2dcc5e38b60a1c71ddc4b08845079221a2870c77712c221141e487d710d1437e42b8ee0943b23ac4da8403143a2d8286ec00d0c1e2ebc0994ef59dea2bf286dc62b0c5a29524f9c9f3002943661e990b6a1af2e0c3fd50d5978e2c4a869cb5f15ae3f8455e50d1959e3f8455a50cf88d2121246bc8d7096a3c4c02e88d89a7721340bf8f130b7a10e4358423f847e34ea866cf69038239042a14c09981213526c6c62b0c5a0052362d0270d892e863158771174131060088015006921f6008801500391d0e40187431b190b96365887c832320ec57c8add151e2b1406a819105c91af68198d630d7a2da2189cb0716362d5c5788aa315b20c4c59e46bd96e61af45b042e585ca31047f450cb8c56313a7bfc76d1efd43262588f68a18f1dbc37f50c587aa42ea861c7611f4d43063bb807908d21ac285fc3d312c142ee03e87f0a17332dc0094d279002349c41850b584aa08ea859c5b3094a353a857cb1b07522bc2855c5030a0e1ac23f8c7f106a90a0e14382830d6542a6144828d0d65427e84f8b2aa14f08bc39086f899c704c46718bf69bcf01746f350a5895e1db45ef4e418a0213f467b4ce39c82338a5dad09700ea2e5c359447d925211f24f9c46d17690a7614e89f2a143020403f81c10b693f9e7f3808ca13f1d1459450998d6607e40e189b71f4d425e35b8e9b0d61424e234844b1429424628084fd0d61423e09781830015268e27e848485930b241a6835504be268a845c47f089601ea840c51d0c421eec1548407072a198283fc801106a31fc6d54eb99c6642941d48eb8949b2004526507d8556095412f834c844f089c0305041872a19323d3c25b08320d4a22dc71b08b50a8e15187a69f2708bc63c86fc9a5320043d6463d8c7a2cda5e7c2b11a5107d61ca81f48f9b1f3409783e1133201da3e6c07d00fe1f32362d0330d8a2d7a523ca47179d30ae0398c2a94f32b4c56d8ad91f262b4251ec05d00b61cfa444c9ff147a29e44444f7193ee28d45388888925324a41a94ad58e0e2b5226ac48d091613541564f138b7a3dc42db4cd785fa335a74ac3cd079e01cc17a441984ce0e6a131c263083139ee01b803905e9363e73d881a94ff12bc2dd46bd96362dbc5788abf0e861af2362cb5b16262adc5b08b5d0d8a0a7440187431b1d27e611b8e9514fe1d74009812f06a627e47a04e958ebe08d453f489f8f82004c81b889e83af075c593472b8e7e40e439549a798ce269a6b8c7c113d2227c6254d57904a26aa683c0731ec2355c52b484190821bfa3f8c27504751a963f8845f0d49329e31689d187aa21224bac3d5113d1f063e081310f41227e097899900fa18b43e68e94910b0f4c1ea8a6e8f9b12c41a347c18ee608d465384b10dfd03be07790388ce7200415883a905fa410231ec9d11669075e0eb8b2e8983201c4068b76812f15fc33986710cce1f343e087c706b6174440d89b9137a24fc4a489671ae230d467e8f131d66190404b84c11ccd063e2bf85d10a52201c44289b9137a24fc4a4889b12ce30d46b88cfd1e2618f415f82bd031e190c4358191113e02d235ec6bd1a0e25d4688507990c20a9c38d875f0f693afe3b98857054e1c6c75f4f4b807e3d2a459c3c9116541d60088015002626c282ec4d705592326443888b10d6232405782cd05a20c440ec50558e3621543ad85250f653c8e059854a801f1b0400747119a2e1c425ebc31117ad18fe013863e998b0b047914be79ec2) (ReplayFast.packedGroup 6 0x78c604803500263f1c3b986f90e7e09947b681f72085078e22b86da81f718b431580fb002506d6316862b0ed6023486d8a2f08e632d2052c7df014904065b08c5b16d1029601c80a5036a43bc2f38fa103c615541578019035e12843b882ad0201128601c887f109a3e2c1e58010855f06d42aa8039014a43bc2f385e903c60abc0d782ff055a12143ed8b7f08de23d4864884910d243f45cc84879ade410a23fcba112ea00421c4cb3d15462b64578831b21610bfe03f84af1ed10abe01c8ba1113e25d417f41e3815200e20dac7df036904ce03e87c1026506d605285b7036a3bf42b1857d00721f6c87090fc836b16d47af80391e9e2f0c2cc90e1035e0406237848481531dcc88a40a58fb61f7c31580a50bce0ab401c80a90b32287c3b587731b1a448a054c0a500722e6405480fb8ee6287a054c62d0c5641aa052c7df014a03ec316862b00721f6c0808b9901523a445f387fa815300e407d80a50fb604043eb862d0c561dcc05480170032384c7f983d720421aac82e89ce8153064470585bb0db600fc7af80a90911064602e805b14561cfc2588c1a829b064457a41018b32158c0f184b11ebe448a064cfb3036a2a2a052c7df00721dac86d814d01f61f5c316862b0fb6040415785b305b2158c06480a51fe60f5c1c440c9819228bc02d872b17550b662ac912b0156385478281fd22510abe0f186ff0ac60a24521414d89624492080c5990fce158c89680c3096212a451780611f8e2eac1328f7881f71f5c316862b00721f0444f8d8d00e60044525803b003a3b24049c3eb189500e601c85df0c46165460f87db0fae16d439b809308a638246b0800d00fe020428c865b0cba21640a580610fbe0abc84880fb21ce04ca07dd0d31fae38f435e8b9d0d89024e01c86230bbe16d460f85950ac61f7c0a68efd0126400c46c807d033239d4374817f0cba213428f9011003611a407d905f05e61ab4081848a81f72e0c44a86bb03fe1ada049c0390bbe188c2da8c1f0fbe1f6c097809322162dfc07d90868127188c60f812f0b2a177c2b187df1dfa16d485f89f3012612d428c846b0cba040424340938c4642fc250851f0e86295201cc7df0126156c01c422788ae38e201cc2270fae414c04984572066009c21e80390b6a12447048f81100611fc5bf82d90fee412c77a8a3b0b0a0d8457c447f807216d40498d6109fa1f5c70484570e6e003435840938fb6024a11ec4fd08723c4a049cc75047a17a42f3803901261dec11e8039012616f42f490e3044e179c23f801b096a01fc8668e3888ff08f42aa8039012616f47af85e921c6089c2f385eb08fe150c67884691bee38e468d803e8ef740ec3bd4093807208f42f490e3012604b400887750ef73e0471c4093847a16c489285550bd6089c46c85e701262edc1ef8e38847b00e42db8227047a2dfc37490031da6158a374cf0902fe213211ec0390b6e1f5c2da822721c608f402f805b0dd227cc5e58133202213f400b8f8100591ba601c85b7044e08f402d88d900be1f5c2da8f5f00fe05fc25a8849109a11a443486e905f235bc01f86ad09111ba62da8f5f17e21564893423d807216dc3eb90e30b6a08f40968e8c847b00e42db87d721c616d411386e9003608f43bd84b50ac639045cd423d844e00e42da85b70fae438c374823d1ebe017409988d902fe21341ef884317e3158c5cdc57d0b324462421c55903ca071435686af09091ba623f858300c2150c09180148b07017425280770265089e3ef87db044d0bfe00a8bb6844f00e417f8fa10bce17a42aa855b1aba210c5cd858307a20f8442488691f82089c472877d045611fa2c1c03905fe179c2aa855b0bd235747d0884317361ba42c1877c97371dd4156874290870f54097827490072dcc5b08ad919d22bc2374c50509f644821a3c5b1025e0d1c0098a4a8b070bfc2df85eb0bce17a45bf86951ac640cc39b86e90b0626e440b83851006161459c458392de22548468b830b061a2a374cb7315b22bc40288b688b07071c7ca42ff807216d42db8bf7025e1f5c6ae8e0905fe3bf42b1857d21fa42fc8228fe685ff00e42db812f0fae35742da85011d3638243a090331ebe12442cc85630e86358c5bf877d0b060bfc82f835710863fe440186e91736412a421cad9191e2bc23a1d0bf17e2004c620848680731f6c01c46b997323f5201cc62d0c561d0c3ef80390eee18b43158e9b10862dfc71c889505f60bc201cc7df007218ac2d7862d0d720044898912f21f944c65cc80bd1c720384055512f9c7243461eb81fd21e20bc235cc62d0c5643446c686b8a1a300e42f48e3907ae211c43490d118e9447e2c28ab4a1a30e2485183291bf531d65bf8c750d2938e68798b7d1c8e2e7486940398c5a18ac3a187df007111de71a87fa815310e47094039807211dc30780a91c713fce5cc91189c73434c71c87fb173a2df271cc2fb1c92391c1e482f288ef00e400c80170fce2e6423b90fc8d570be453190211ebe16ea23bd11907ae0e240fe8f0504421acc23b856280731f5c35580270c5a00e422490dd00f232d45bf87f718eb2df451d8fe11c72434201cc039173237ec63a83d7071243f263ac03917321aac013911f18ea18b4315912d096a10e47f986b0a25b078c2b19125225701e404681f9225311dc359512588d210ea88fc05d1c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe405380a51f4216b444840a78c5a18ac6a040a58072029c22b8225011a1d6c0528f57108e034c7c18b810529029601c87d7014a0e4c05384490c5a18ac04684630eb6158408880a9035602fc0ae80790b663f1c37f40a98072023423181110eb602a4053856108ae03ec09380ab01c22e0c11390ea81f7112422b80390c5a18ac3ad81b500f23f1c0f181f6814f18b43158039011a1d6c0538fa101f61f6c2d684c71122216a053c62d0c56029c6a0414d829a2bf2053c039011a118c0538111947e3e12053c62d011a03ac0d580390fae02941c987db017e029c0e040bf824e02fa075c0390b32158c0618a3f107a3292054c7a905021be2052c62d0c5602343eb87c1113e11fc6c68d071496334a046c7df015200e411287d7014a115c229808d01d6156c2da40eb90ae38246b0851b19561ecc154873c811b029422b8039055e0b2405281910aa617ac0758fd908a6112422b80a90072089442684e5035208f41eb811119e211d423d8509011a16c47d490cd05de294211ec40111ae096a0c8c0a9014a16d46b08039010201fc22b822514ce0232075c0a5089202a401c80eb1c121da43b385b50b7a338c7d0812f22020d1c71b40eb814a114c01c80a9044a3f5c0c885eb1f42157419680eb04b62e6424340eb9fae00e43eb893901d61e9c78d419181523f5c0528457007208942da8d6121222e0c11040a5815200e40c8823d014a215c2ab87670ab217ac2f38f2919e1156601c87670b6e43fc0bf904c8aaf00e4250c85710890b6628d87b683832e640e087fa814b0294164cb9921d5070660882d919ce2b42052c7db0b3202942f385eb047a06440548039044a07041648cf107b20abc42642c98a361214235808c838300e40e082af8ec202320e0c23d032202a401c8225038234ec04641c187b62132052c23d0072064405482250b6a16dc1578a63014a07043b3904d02fe22720e0c0a5015216dc01c8225047a16d415787db0fae064442683d903820b245e5851b09fa346216ccce720ce2a6a164c05d00b62ebc25a851b05561eda052c0a90b6e00e4112823d0b6a0abc77e80a50ac50abe2cc8563055e400c0bf8849109a1e7c3b08f66847b02a401c87db047a215c884423d807202a41648fa1220208f435c42c9832202a401c82250fae16d42db8bf7059204bc2be81c109424044280805f1bce004c16c854384762392250c039044a02a40c882c90afa08f4243cfd71fa908f60548039044a16642508487025e0f5419685bd109208f43cf84848943338c09882af0b79121e0548039044a06442cc82c91f42440486b83470a36121451d846b170208821a3c015068e3c4a196c3d510990b6600a8e36859316d42db8bf7025e07041578013096a00ec62085211bf10abe28d89a284b706a42cc812c832302a401c8e970ed201f43ed884d1f4a0232054c7df007218ac31680a900221da445a819108ae096a156c2fb052b22543fd8b7d0d7e2a0a12dce490ff6089e5be8c87223e398a112c6d7085d08867d7889483231f6c3ef80390c5618b405480110ed222d401c862b0c5a02a40088191003216bc2aa855f0156088470a8225085e384c01f848a844b07f452f4221815206442d7855f0156033c315862d0022436401c87d70b7e0384013808d14be43cc0f38a1d14762df447b8b8117b63f845544191807218ac31680a900221da445a862b015218b400887e700721da400c80170322089453182210b76158c25a82d90a4210bc7098d18844b0f5c44e419181521f9c35c40a98fbe02a2099d0f105e502a6316862b007202a422b81331d8e264435d86bf2186312a099c0a90892115c01c876900f204cc2f58fa10aba0a9411281e30322437c0fbcfaf208506466ec81910d71078e1eb81f7052904ce01c8769116a02a42248079026637ec5cc8fd507ae07dc17c41338152183c224807900721da422b87d70c5a04cc86e8cb5011906462cc8df5025904ce2cc80390ed218b431587d707a643e4094823108320e6c6ec82c9001a0a940fb87b7065a11ec53b40a98c5a18ac01c80a91b1a004c7488a4b007631040c889910db204ca0c8c01303223a42099c48b0b3241a2054c7db015104b6196810a815300e43b488b500720234053ca5f0dae07e486040a58afa3f52046cfaf1cd900e601c808d0c46177c3ed8c1f1786165405281270d2e029c096856317961f7c3b9884d0792034c1eb81e317022dfc44a40a58fbe00e40468623183e1f6c3eb85df17863d3c05285950152089c289817502fa059432e865f16fe11ec42c856113be0cc409942279d22264400981919fc22602054c039011a188c60f87db0fae177c5e18f4f014a16542b18efd015239d40bf817d02ca2dfc0d7846f0916040c099c2f3210d02a6748899100262f9c74040a580fa1dcc0c88132811b1f7c0528039011a089c2ad80a917863c042db4227811a02942298457007218ac31682ad00221dcc3eb85570ac228ac2d980ab04b6089c07086db1e95096e0f182af0e7e098412d829503fa38e2239c6cd15790abe00690a90df1078e03a905917690236052844908ae00e40f1808d16fe0abc3eb855b015211cc289884910d2121c3f444738026292c87e42af97420bfa046c449007243bc0b2876b1786144c5da84730119078e01c80a508ae11240da87d70aae2dfc316862b08a6) (ReplayFast.packedGroup 6 0x1b34556433589ca1fea0f9c03916f614fc05481ab03e6214c3ea821d21fa211442483cb17b2413210ec853221107ce2fd853f015207cc19a821d167637045ec9050866b2c646e08bd9203d08760d585fb03e60cd401c80a916f608745ec8486843b02a429f847f043a1e7c76a447f96aa1e3c1ec8dc087430f6483a433581522d445b38b15043b1f6464c8828807b204444c82bf057a0e8401e41f380722dec0d5847e807b204415f82bd10de0024467893319aa087419a803d03e517ee01c85ad00722dec2fd85d703831f645c141ab8a7e02a40d588531a5e212462783cb042a070452b41ab8152351c39b8b190faa1b6a039c01100e606aa3cfc3d90ffe3fac817473780722dec39b87d521a91cde3ea8737063a00e4355902c8ef70bec426877520ae0bcc0718a888067038c886402f806600bc6448a288e872e3439b473f96562cec58c873d844e2bba39bc039014d1cae1848b9c8dd33fec51446db96be0c5c55e46c587aa40dc43e46bd8d2a11ce355847316bd1aae3678ec08d2f1afc67c462b95ee162c57e45fb807206d22d9c9b5120a0d6c45545ad961a2dec14a455787d62cea29fc53f00722dec05485570ed23a5c3fc91050d2a1fec36384e5155916661f584868abb3f6c3fb455b857219fa2acc695220a1afc5898a6b15d1155e29f808c8aa72d443618b548a7f00e45bd80a912c20f241eb8b8d0ff513961848b88890f37b434a447f87d611ee7ed869488eb30442eb44638356352c17c41ab85e23fb417c408d835602321a3cb13178e2c62156caef178e2ba20c7c03916f606d2054c62d0c5602a43c78215055a0d1a04bc027012e32640c74347989600e483a857f06271a54363840e855b02a401c862b0c5a41d410a878f0afe004c6c68011045a00743b08fa70d763b1a116c011002600ec0398bc718062642113c3090bad070601c90750fb23a4407dc3030bad02fe01788ac815302a43b980bf045a089c15681b701f6070459b40fb817e02a43b982ad036e089c3e08039045a009c5bd86010a520d1c07d85d10d2a2dfc33c87dd17220cb4656860b1a4626e449f8949186a249451b40fb815200e45bd80bf01f608b411382ad068e1dcc0db8312868f1dcc0db82d796a20fac5aa42ad844e02a401c822d017e03ec1e48b7b0ee60d1c42b82a7085e3afc6d987b5055a0b5a1a3c6950ff60dcc5bf83030fba2e42196cc4516090c4e5b98d1516d1089e01c822d16f62c9c11383eb1655089e01c80a9017e08b45938b7b1d7e089a116c0a900722dec3b9822d03fa446a116c0a9017e437c01c80fb16f61dcc316862b0d2a1fec35d82fb212e42a43598e471c6a1be437f81f9096216cc01d87dd01763b8c39540fb90a622ca05fc03916f602fc189803916f602fc07d8b371f761a5207dc03916f602fc01380fb0c0202a43e0832d068e118c34a87fb0d8e0c5455a8abf012e08b2231c6950d8e2aaa1a3cb7b1ba10cb601c8b270d2a1b1c5574313962a1a543638aac836b2c2c5358ae08353058c45640bf80722dec05487730d2a1fec35d8b850d6607f45c540a9817e00e45bd80a907920c4c01c81a9163e2ccc05f81b5166d06a605f803916f602a41e481a906273c543b48857054e10bc6d987b521e20b5e20f84251f82080c1338153073106a605f803916f60b5c0d48b6705df37b47fd41a983523fea16bc0390323064459540bf80722dec05490df017e2cec7e58694817f0b5c01c80a90eee437c5bd85d71ff602fc17786d103fa391a177d0b31c8a3b0486942d7807202a486f82c996f62cac55786cf0d2908b655a82c9157d089618e8aae81f700e407d8b7b0ed2213c3ec8d4521ad02a601c822516f602a459b8b0d060a2b2c3ee8ce7166902a601c822516f602a43ee822d04b73ebc7fd422d964e089e6738b24844b00e45bd82250fba43aa112c03901f6180405487d9044a32dc860822716f608b43b490d104b6117470f42c9831e2aaa12dc25b055f2c3414aca6b15c5096e0138a37128e26d416b823d8bae2c6c1848af0845b2c2c3fd82fb061233fc57042278ed20f4c0988c71069e0a047a085210f6e013c2698c6683ef3f8455841e39fc22aba0e0cb33036b345459d41ab835237b45b341a98d863f6a0c8c3eb164d053601c811196f643f207dc0a9011a02fe05f84730fba2d7a05fc6cf0d921f7455b40a980722dec87540a796f61fea052cb2307622cca046ce8f007300e4046862310aa14fa046c039011a1d6c11280a90bd63e8451f80a510ae02fa052c7df01523e8401c808d0eb617ac51f822d098e029c05280fb022201dc426817907b23dac35c8599017a04b2088c08d0072089405380a90eb63e842f58a3f1a82146c257910e81f700e43ad90a681d7295c83d840e81531f7c0468bc3014e029401c875b0bf6004c1128fa718863d3c05481b7133d02a60468bc3014e029401c875b0bf63502053c039011a118c05385eb0221029e3ef80a708ae00e405285b7011a3d3c3ad807d0102118c088884d00b6049c147807903ca3db2053c08d0f8201f405285b702263d3c01c875b0ff23a5c04084630fae03ac3d7884d004e1c041ce80d306263a9c5c0814c814b0234315862d014a029c6c680110026292c05440bf85521ed2054c039014e1d6c05487df1d2102a601c81b7199a295a053c03910ae22ca052c7df011a)) (q (ReplayFast.packedGroup 6 0xc7c7fd86bb09ca1dec41f83d91f4d130e01c87fb0b02320c557447b87d62c5223ac31d15790bbe1f58ab8847b0fac575421d9652160459c421b851e0bbc10e8039047a086c16b8d5708e9086e59e821b165908f601c8b3d165a00bc31190cb108a21246928eaf0479087623d828f005e188c01c821d201a3be43ea8c4b20ea08544c8858119cd087623d802f09860a3c31190cb043a413223dc02f0c4621242f18512843b00bc3118d47219621241478ca7043a1f5444286c51a0e1cac4c842ef805e214442a885916e62c6c55f831d19050b8e64282e2851f00bc311828f05de0f5c42442ef807200bc311828f08f606bc2a885770aae156474b82ef167515662ac84048aef2cac2acc76910960a146c84557964e2cdc5b38aeb0b023a5c87a4551851e00bc311847b00721e1420283c9109114fe4ea8aae83e72bac2c081f2895717ec59e447588ea2da223dc777108911d65b9803908c736dc1f542af855e2b82176cb9f16d10a3e017885910aa0a3c013847b08c600e423a803916562cec58c82ed15ad11d623a86c3095511d65938475166d118e01786230ff20a441eb807d0102118a23dc28f007200bc42c8855080b101459d8b0d15c62fd459b4405865a160488283e107ff0fac57743e18b022e921a3cfc916190cb65708b0b055f2e1c67c428f807200bc428885910aa188c85f877712c21fe414786d1055e0bfc2c08b3b161a2cd43958ae285ff2b845858b2b0e562c92157c027036a0abc29482ff15de2ba43648ffa85ff414c87282ff05723ffa17fc2ff20961fec4dc8fef0612226c3348b1285ff3ffc1ad834685af18b46b342c98ed235120d5c2ad095e267474c8f7e829b00447898f690022160c25a4111929a15da075c12f1e2502a636986b0812f4064581402f87c200bc054814d012e1dc44f4884501d60f1c43484af0ee20bfc2de812717c503ae01c8b7b059200e45bd802f07c2025c05480eb02221dc4422885721f90446054802f07c2025c07584af0ee200e45bd853f02ca26748658f8b0dfe3a641ff890f00c238443fd40eb880227a204bc039029a0f840178b7b0a7e02a408880eb055a025c1e384d50356155c59b41ab96f6064423d911105ae0cb420287dd0ba22dec34a83eb1722317c0d58aa0880b415c17d864883570ca46b64097815214fc01780eb055a00e40a683e1080a0e7447a87ff07b208544d5895d20ea00443c78c4b14de201c1ad80970c7e0bec73d40eb807202a429f8b7b005e06ac2a885590b1a0f2c075458d80722dec01781ab015214fc2a8855909aa16622b8cd171e661c422accaeb03e707cc3fd455182ca1dac876450f94d62bc20d5c03916f604443ee90d6822300bc01c853f015206ac156850f078e1354088450f815214fc01781ab055a00e40a68b7b080a0f6487d4405909a280442441ab80722dec29f81ab080a143c1e590fa8a1f00e401781ab080a2dec05490fd09ab215c2b8440596f615620d5c039029a009c1f0802f16f614fc05481650ed62954422839d079621a40da85ad0a521b5c35981e7066a2c4458d8adf16262bd42e88807057219fc47b8b8505c50536017814d03561c8c6f041ab815200bc7428039035604420a6c7d50299063e3b586d0829b053401c802f01523a1459d8b7b178e2cd20a6c7d5005e063c054853f029a0ab60b2876b07b229520c7c7d5005e063c3b580a9029b3a140a6418f8faa00bc0c780a91d0a00e45bd82ad01521a6c7428227068d063e054869b031d0f86017853f015210141f082dd07a227a43e68d0687c3101401780a907c21dc46c38d5c87c30f841ea83c1007214fc5bd8a5714d62212243c8210bfd0f8620280a907c200bc3e680390a7e02346b889e9109a41d400a80130f1e1d6c68a801c880b1f54054802f00722dec742853f21fa02360b2876b07aa211452a84af214a3e2c420402f8e6e101401780a91952215c046447b88f62d9a202c02f00722dec11682c98ff61f74723422d9f5e1a5210dcaf10f52175a0f9c30d157101ce3ee90fc805f1cdc0f9853f0152128416487af078e3e043ba802f16762d5410d8ad700e600cc55e8d4d1541086e324808b86322af2017c1f30a7e1cdc3d780a9195212847c08775090e414c26a82c900722dec3f3822d011600bc5658e451561022e01c8b7b0fba1aac34a402f8a52057c2e884a1004e0f9c2cf8405137226cc4de893f1292240c4b385511db600bc3fd86950d9e2aac55382c30c16174c55d893f0a5e022c75a8677043621ac28788bd0b191f9e3f387dd178e2d3a3f3cacf0ff60c6455a448785ba121c68347af81521cdc250803916f61ebc57787fb061a2af23d7c03916f643cc3ee8bc715d21fec1868ab6845b005411644d581521cdc250803903e62dec29f87af078e3e043ba89ab0fce2b64192803305e2167401f86ad0d5e13523f3c7fb06322afa243c3c7025e121c3f881fb1ae91ebe01c8b7b03e62bc43fd87a9861a2afa1aecccd15b1086e4358873110e22e410d835d023a0d02164c0a90e6e128401c82c889431d8425047378e6e00e45bd869521d61f747d747a787b200ca3a1cb15189625141ec803315391cde0f9874300722dec29f80a90e6e1d84054884d07b23e9239bc869189e21247f583d9045a1e7a1d0cc4f0742212236dcb85132917ee11e8b2c890f04bc5f9447f9626) (q (ReplayFast.packedGroup 6 0xd32147c52b169909261b583a91e4e09344df88ed11f2220c165873b1e55070647c824c807b00f40e0803d0fb61f546db80730d2906ae0178ac080e71b3c55f403d807a0f9c300802f004e167c0d58b7716de2dcc5b090e900e506ae3ec87d704922bbc59581ab1675092601e87d70fb218040138249051e2c9459a908d0bad0a3e3eb83e70b3e1b240398d48849300bc6cc407390121d1468080730cd21c0c44a89c7138a2724841896f130a266c3458f3517ba1e2c105824909c62ecc136829e84b71f7c51d423d966e175c59341c18faa2dca01ec03d03822bc458d8309044f2cf42eb87db165907063ea803c81272c342c08b0a811b228c3fd403d807a1cfc01c803d01261b2404641b595e606be58e88a314d5024e5898ae9164a089c59a408d83822252039c6690e0631ac680403d8fae00e65788b1b21d233e2017c03d005e188c0398e61007a01cc046802f0c4634b401c8093222e06bc3ad842f17f241d410a905504b506be0178623222e39d40f941ab81f62b5a049c03d00e60234049802f0c463d5c16b88450eb607ca049c02f0c4634b401c8e65012506463908c3d0f69024e5958b3b16ce0f84577408d807a01cc01c802f0c461e14696808d03560644459840f1cea06d42c0809283573d5c289408d87ce00bc3118d2d0f0a00e40c88f5705ae0a3c6254073805e00e442a885900e6303c5954073807a0234017803910a2216442a8073161a2c2c2c081ab08f501ce03986c300723872039c03d011a00bc42a885910a206ac59b8039164e1604017885910aa175c0398c10835702040d7807f005e188c3b889e907b63efc0d541af895e1dc4017862317be07d42de84c71939023601c802f10b2215401e8623011a086c0d78b3b16562c643cf81f30bae0c5418f8ad700662a820f9c015206906be01e808d005e188c0f9803910b206bc017803d011a216411e828f851e00bc311821b173e0c5418f8d0f042a2b2c3d38a94851f00bc311821b007241d41ec8b9f062a0c7c5648033152508f60178623043607cc01c8b27166e175c3a18c1084371dcc3fc41f382ca0f5c156408d807200bc42c8855011a1cfc017885510b200e40c8c19115c62bac6878ae0832306440d7cb0d0ab22c2a0c8c2af061215420c7c46316d102360178859007202345718adf066a2b82046c039005e00f442c885110aa0234255818f0db62c2a0c7c0390612063c15c8482831f0c24017862302ca0e743b58027031e089c57c8d5f19f223dc35d8c851c85063e184802f0c4605941ce876b004e00e457b82ff1abe063c47b8db0811b00bc31187c1011a227c4ba80150022312c00e86c3083505360b08139111900f601e8b3900722ca42c082ef029a432c5b28825220d00f6017862305de053486581af032207cc01e802f0c4606442068ae305de05348658b3716762754558419185de0534865803d166e08f457c821b161a209459d8f730e0a1b0c2c88ab0807b00bc31182ef029a432c0d7803d032207ce3b39081109506460178623007a1034177814d219606440f9858107fe086c177823d029a00f440a9053219606440f985290cde00bc311840d004e175c14785bf19b2380c7ba428f805e188c202884483e700bc311840d00722b8429f8b2a832300bc311840d007207cc593403d847a00bc31182ef029a432c270821b102a414c01c80270b3e0a3c16e8845104a1d041d0866f080a16fc6b589b9137626cc4df893f12f2261c4418557007a14a42c0854b113643f41f582c30fba2b5a01ec66f004e27ac5308a2515ee2c2c5958b87007a06422abc5d71bc91016280802f0c4616d21d0cb27162a16045c9428f9a1a10120a6c28f05de0534289802f0742103a289c02f0c46103416b8a6e881f085473a8b0c874300e4017828f036a16041d08e7514ae1fec186840e8743160456f8b850ff506d683a8e751615053610d823d05de0a3c0178623074206d416b8015002605320dac039005e188c40a851320a606d458f8af915c60d6c15c839f0aae0c2448983f5128a06242868a948aaf00bc31185b2836b00e4017862307ce144c19a9075036a28cc0cc850c8a271df442243a185de0a3c0178623108a1d841d0821516760b5c5718fcb19f10e8614782ef047a0e84017862310920cd416b8feb0ffe053219ac58106690e860178623108a1d8401c83a116562b8467c83138d9e2aba11ec557051e0bbc11e802f0c460c4c412910916310c4e147803905de144c6538c4b042a41d42c083128aaf0a3c01c82ef047a00bc3118557194e159c4128b2b0e7a2cea2b3c039042a41d41138d06865b1c24385888a847b144c01786230aae00e411e91090f0a0cb458685599a1e2c5211ec039005e188c289823d0aaf0f44424423d87ce1e14196855106122b8c2c0823c8aa3175c7e64513994e00bc31180392196212410a90751a0e005400880130782160453589ae85df0bbc0178859161a3edc017885509872cec6418ab085df00e4177802f10b22c2c42a8b191ff61b3c5564475955a0c8454842ef805e21541778475005e215401c85d716550bbe14784c3063a15442c082ef0a2601fc3ba8ffb0d923efc55b455180722aba01ec4551a421a942b3803c8a2700bc311803909860bec18a831f06121544289907515922a4c3d38ae08aa3216442a877d080a17146154513863a) (ReplayFast.packedGroup 6 0x68c1c681bb157e16fc2f78027155e174c01d851d07f6033c558839900be016c15485fd084e10940178357009e0e74560876f0b410e662c081bb157e0e54559858d08420d5c0ad8ba3073226e44a48e8907622b0430087671fad16361ce83c70b1a2b020ddc1bb17c10fee54481a3071a16fc5538abf07f61084213839d078e0eec1548ac115560e546568ab31366305c6ea8ab087f72afc54481a30bde174c01d851d071a16fc0138357009e1d941ce83c707f62b04812876f8e8229323b2c15b1512068c3b284248ba72a241c681a3078a038c2e98421084a056c3b2c25f07de0e621c6c59b1a8506ee1c681ba8ba7068c1e285d30bee148c7c886608bdf0a9c2f7473f995239d439f41b7836e1d9c1eb82f28ebf068c2cd8664886f10dc358474390be20aa39fc6270075044647e80d502211cf60c382ee8a2b189c28a46c18a0e0bba2acc421084e0a1404845158c5200ea1eec503030a00ea12bc75d0ebe00ea10acf25102d077603f8558818f1c6c38f8a3f0e3a1d043af86f10eba1d64377875b007605fc0ee8257018e2d8410a8b6884df15f424242158cce2bc45bb8353160e2afc36082151a21031e3ad87590e3a28fc38d86ef0ebe1d7401d871f03ba095c807817902fe1e643ca86f10e820e740638b6316d62bcc333826f05f60f7458482b915821b045d843dd8e3a1c6c3af86f10eb21d6c3ae803b02fe28fc38f86ef03ba0d4a137c42704dd057656d8fe11581031e3ad87590e3a28fc38d86ef0ebe1d7401d871f03ba095c807817f0de2145413781790f321e543a0839d077e109c063815d07ba1c042d98cc115a116ce17d8c8a82bb0bec6458afe818f20043a08701073a1eb40bc818702fe16fc0ae8d7f1de2031c20d451582f205fc3cc879516b609bc21382fb076e2ae21eec9b3182e32c2137c35307b9095e01383c504ae145413785b316c514561e78dfd078a1d04380839d15ea2c2428a8833158a27144da8dea8b670f1412b898304df0f3c6fe83c50e821c041ce8515106631fc1374515879e37f40bc818702fe1d04380839d0f5a16fc0ae8d7f1de2031c6da425796c22c6c18b8abe83bb05e40c387410e020e741ab804f1afe3bc476781dd078a0f3c1c9802704ae20645bb8b570a2a1f7c2d94257804e26cc60b883316c62dac35f900883bb3b3c1ab839d04ae080c7e0873d103207745b0473da01e26cc60b88330e7a2eea12bd00f1d9e0d5c1ce83dd06fe095c40c89b3182e20cc5b1873d96d61afc5e0425796c2095c5b4473b8df2140437e47378df21bfc26984b28e5721144238d69030e00ea388c3cd13f91c161a9834d02fe0f8a381c3d507a600ea36dc34f1752054403046c59e9e2fdc03b46b7846e0d4a352c86119dd1a6e1e583c9007511262348449090919fe3ed8a328c7f1c343c441ff807607fc823463d91a61bdc79084a30075188e2698a7b0c4518c673489f68c5b2de42e48cea80f71dbc01d4079877e00ea03bc07700f601e401d46238dde1ac2306c1230b75182e7e083bf084518163b28763007517ee2c490668ba7217c1c784208b8b1d8c42b8d2d197213fc8238dc9177917062358e1e8b67106c6938b5716d22d844a08b2c8b5b2164770459984aa02422c8c52b1edd16366ea8c051d11160e743821591f6085213fc83104fe20d22bbc03b0c4e39822b9c3d90075159e20088470a0e21222acc08107c5122e41c87bf106d10d63668fac87c31c2c1b78daa842b009c18681ef1ea907ce2ca8c1c821f203c781410d839a14dc4aa40c5804e0c541264011802210d43fd403b8022159a01ac7ed1d12184c73f401d87520bf415883e08023004400e8894802315f40098015002200d47b082fb007629bc18a831f1d2238040868215018a3f3a01dc013002a00444c082fb0afa004c00a8011006a3d841908e01021e068c525401d8afa004c00a8011007600d435d801d18961afc36181f2803b00440098015007615f435d8215006a15642c0848b003a26c43648457132107ce0f989910916123422b85251362162c3c74567802a004c00887fb086a29bc18e8980886b005400980111302005400980111c8a0c347488435135915660098015002200ec01a8a4b0a4a1b5c246453380b608bc7bb44c98a6619d44aa43078c722cf45518587060d111659785d116ed09ee13d8e3e886f3d8c35b42c7809e056c26c84371cbe0182129c4f92141051629389a6813729a40178a84800f26d449e88050a562e8c40b854904a60514264888710ee01344528923131a001c05a82c70ab2103c4aa4007800e026c33f84448ab324f42a484c90a5e10144354551900a15422abc6090c061546579802f15c914fe0fd86b28a2b2ddc3028b4a860f2a8c58d830715e1144e27f83d688cb3fc4578430796ee3fdc6858c7d138e23e44a48da5060d0b5e762802f08ca0b5c58f442d9d861de421644e395fe2c1c6508b02891338cc578447b9c1e2dda232c2d71b29118e58d85c916150a0e1418cae885f09d47ac834e883736d45a58b570b822cb2207ce790cea1c62202c60d056a1c641ffc67712a90f861b58ed687af061417743a190f224ac2948eb30ae622b40038464866b41b43fd42ff88d2112c24442ef8c6200bc31a40f9805e03e216bc52b0a522cc2161c46b0a2a1222157c63d167d0ab627d85070cc50a7e1558281050a)))) (q (q (ReplayFast.packedGroup 6 0x2c7a0cecfc1033a0244211457582523e22189c02f165e2b24013907f06d62c2c31d8313208515ce4cc8fd117bd159e38086f306aa0d4c1ce835720fd12ae19a8c7902521c9c255447d8fba1c8c19a8c7902521c9c3928b5708fa2cb4255cfa10b76388c379873d06a911f656c81291dee2bc45fe842996360c5421443e182521c4401d824b079e056c1aa86f30c190cd63ee8c79025200bc39387250e461c04522847d13321adc1ce83571f82056c2dc84af08f20f8419a84aa87c331e4094847d0d6e056c01787230e361c947e0886502a61f7432f857d21d50cd65bd8335004e41fc66983e088fb31e40948c210e4e1c8c362856700ee013c0ac847c8acf1b1425785bd02a204c4030844f00ed155e2948581187114d622590ce8a2f068c31e44f986422af226fc3bb1e760dec7e18599083d055626e8421083e05541308060894b2dcc4028e77005e2d220e0c1c11bb5119e2d385a5027610ac5e844598ad641fa036c06b00da1d5a22acc69059511360c38bb4882b306466443ef8c0a1ad2183c30716ad0f86573855715c50ee670283b916dd092615883110fde09221dcc80f16950e663b8877300750d6e78c876b1a5a061c17785671c42140c67b42f78bee0e3a164cc73165d0a3e03f807d0f0507a677c81e9059215ca129caab05662a9a055c0ab00ed07a678a85151b8106b64238187108906a60a8834e81cb2c241598ada806f039401b41a795f62c0c4098b4683130a3c59740f196262bfc80e900506b607a2070c849079600ea04ec1a310c2109a037c2c90e7d00d615383c90849003604e8aa706360c0c18a8e491c8e0bec01380e1001a2acc01a8aab098a2ac41e38ab5004e16140378abf036e34ba037c5310c06204c2e18ed1195a26e44d989491236333c48585a6806b0034559809d156a392472382fb004e0eec55885850c0614c401a8f3b157e170c0378947073101be40289b512a6206c2d3835702260d4201ac09d156a391c72483bb05f62a9c18d8a891562161407085d3006a428c6b782f1007618140fd89a508da4114358403585f6391c553831b151239241dd85d3013a2ad45588585001a2acc55c80f100de08dc0e1803480df392472383bb001a038404e8aa706362a2417d806f134903c61448235006b0bdc69f8abb019e2b04407874d006901be55c8ab515662ac42c2820105ee34fc06780e3158218bc01d880b0a36119c01a87410e9a14242568aba801b0274553831b1512392472382fb004e00bc2628aab0776174c04e8ab5005e391c7248027154e131455583bb05f62ac42c280e1031201bc7f2834d025204bc50481a707de06a485180f1055208ac01d8605134a27cc00682530f6d06a634a80f91f5e1a7c22582f11b4201da0d3c3bb175228fc3978ab701e2058e6738ab881e3428c17881fb047501be0c4809d156a00bc5608e49004e2a9c2628aab06362ac4304858501c20c0c1ab83791f820dec55f81a700de058c6d589b3137a305c4b3869519da191435d87410a16064c269872f0b6a17547d780f105dd064e3db84150f65058e0b184a915761c1c77541638e0200bc2da85bb0baa18d427c85070692137c37d845901432aec3838ab680df009c553831b0606027455a802f1582391c72484c515560eec558858506ae0dec55f81a710023f0425b83770312182418a89d9149e284c03789c7138a25244da8dab1b8a1c04050888710ee23040c9815f02c615d429a81ad134a1294326844d12e218d2050c357005e2b046d5870107c22aec2548f4680df20043048ced18a609fc0b383b9121a22bc461806f032613c46be89490141069e4008ab10c12293c5098aaf1e1a174440d89b9136606a44de4189813a2ad40178ac11c8e39240138aa7098a2aac18d8ab10c1216140708303149e284c2df81a7157e20040c483571f82206c2f389b9136626f45578f0d035324fc4a48c171872259c2978eb304fe06a432141899c920274013802f098a2aac72383bb07f603840d38ab1156a0d34504818909b2179c5578d5b0d761a7c3f041899c92391c04e8027005e131455583bb1fca04a407081a7157e16fc55a8ac105f62ac430485850bfe01842b782a9157610740c4864312c626d46a98eea87f7137402786da834f21740d343ef9b36149c4d240e1813a2ad417d8e471c922a9c18d8a8908aa00bc01383fb098a2aac5588585157a0fac55c90a31ade0fbc178803b01c207ec5e3908b156d115655a8ab31562180c2c28027154e0fec22a8517157e1dbc2628aab06f61d923b7c8531a5e35bc36088468ecb270c2c689db0ba703841794517937225942e188050c86206c656818906ae163455544558b0a009c4a48399999e033c179409d804e2a9c72482fb1c8e0c6c1cc885f157e218455e88591582027455583fb1512068c2c6835706ee3f041bc8d6f07de0bc407081e70ba604d428b8abb1b7226e44d98979182e3404300904100ee07ec55c86c308a9145e28b82f100763a6c7ad4517872a145c310863d8b3619722e9c35503860a2410087f1134a00ec469846d0946145c31e850909b6385a2c6c41d0b1a09541a6458d81220a041a643999512068c553802707320fec212842104be34c401382f107f70f1c1dd8ac1013a2aaa1ccca89034617bc1c683990b2e3b641548427084a013c1e2803b0a3a3ec433143999512) (ReplayFast.packedGroup 6 0xbd41e186af00ea0fac3db844d03320f3c23d82970cba16fc64380f08b0f1c8c40a81cb0b0d1d96322874d8e46205439fc1cb1a6d07ce3918815039637cc36b81f308d611a439f8d370c891cfe07190b91df5161e739863a83e720540e5873f01c600fc32287231be61b5c2c381f30e8f175c36d45878c76161c3fd473f9be6181470f469990ae1a6239ec1cb04411b463808df307fe066c43086d10f7a1994379c2a91db11b462928df287ff21843028e7107fd1a4e1e58fde87ff181401d82a70f690aee15d83fe8c771cfc5a742d985b22d7438b888885b31c2c3838f7083971b44050830d0912072c16c90330d261cf46b782fb214600ec30285c085b340cc39e81cb0da2028418684890d261bcc6b786050e023d1431d86930da2028418684890de61cf47a29033039635bc302870108121b5c16c473f8e0e2d4a39ec6d10e4608b436886f30e4f16043ef86da8e4b1874699472396721c1c59a46f38da2028418c864c8db72ca43838b248da32afc368831915b10f0e1e183c500751b4629c87df1d511a4e84280a10d260c74589469381421c1c7ae464d95aa2b420e5c1cb01420c84322ca9f0e0e2a6a321c8610406108420f81a10c830aa4030463d8a2a212a31dc6d70a361eca31ac8570ec2326a317c62f02fa005a317d01502fa04d2315c8ef1a7a145230dcf0705e105c618182b102e118563ac8909032235da1dac027076903161d480c48c0718641d688348bff33e457a457790ae437c3b083ed14cd0f6e2bb8af70fb62bfc3ef83da8aef15dc57c43a789fe1cf20c5c3a703160fda2fac18301cd174e30d8c368b731f5457f87d907b70f6c562459783460ca4212455d8b3614647cf41a78aba069a279cb0702ce00bc6f743db9fc22aaa0d6c1e90eb61c745f6902b035a0f6a139c4f304e6224a2c1c6cd0d2900464968423052600422bfc58115f115de2c085d70d2a15fc3ee857715fd15fe5628319155515de3668aaa8aeb0eb46bd4007927a001c5bc456795561b3464f455d805e416a2a9c3191905119e42c875e881f00dc08f80aa85fb008423341c185fa0702000c001081d00763f7801c828b00bc0a24389804e0e22285c02f17a513be363858289831fcc5f244ab825642ea23ec57f12f511963ac8be288af1fb44f24445805e228a098c76b0ded04960c2908e80ef049403b411f823e01da095c12b00ed02e605c8076817b02f403b40bb817601da066c13100ed025604a8076803300640664135803204d200bc0170269039e00b80e687d70f6403a43e188c62c3a1d0cc8315710dce2c787fa866b2e7c6f6889486272c6c832889485d3009c17440c38e46030c38d8b7316d22cf4551858907d5030e061871b0e462f14889421b810201f4177821a81871c8c38d80c318f1063e42c8f570e7d030e0c780c30bea165c22b8562831f063c5b942c98c2a03641d84299965a2014590415396962d5c3018b3c8297054c0a586b6846742bc5bb41db9eae0f642bb416f82de1a52009c7dd0fb600bc00980a5004e076c2628ac483b7004c05281db03f318ac7228aaa83b700bc00980270989004e3ed802f004e1c6c05280130fba405a09bcf170532367a009c013004e1c8c0528c790e4e04dc5938b370b02157209bc02f072a059c2cf86c3026e06760178ce0826f1b0c31c8701033a04dc754419d8e8e1b0c4dd89b31336305c1f5878b106215f4519850b0c023e3209bc6c311ce1c0440b8d17198204dc2ec87dd159104de3618137033a07e40ed8ffb14c107e67fd89ea83b73fec76e419d8fba2b2a093c12700ed059e2608dfd160d004e0b3819d095e1bbc0ed801303f21b420edc19d0e4e25a20cec1670e4e02940ce81db0dfe35dc36841db82ce1db47cc8012833b08cc86341678fb6059c849807682cf1c8c0178727072a029463c8701024e16dc71385bb0c021894377803b0fba1a4c7c3816715b22cf457880fb1659059e01381db02ce2bdc5648b2f059206720edcacb167e2b8c57c83af033b0d8483f41679c8e175a052c3350fba31e4094802f0e360294312862100761c440b38b7515b62bcc0b78c8e82cf0cd405286250c4231e40948727072a00ec2dd872512523f0438880270fba1c8c300856715b22e0411340a5895611f401787230e36218c3ee83350c021c9c63c8725033a02940b3416f8d9e2b020b3c027005e180438080a702ce41b44008835138a26d46a8897f09de11920b3c0270c0204a4017870117fa0f8475d8a7f100220d42df8c80814b31e4094839d1f121c6c3928c790e4e1f7419a86010e4600bc431847d09560674013870102ce26cc4de8c1712ce029456b8adb159e20042e8858b0d1a05bc4184167903236ac40f84450709029638d872518f21c9c3ee83350c021c8c017886308fa12ac0ce81370e0202940b38b7516b234545b54167804e20046d589b3182e20c40b38c6d1a56154a0b3c315060639ac31d8372814b18040b38dab137226cc4de8949182e259c0524167805e228c7228ac0814b31dc0138801106209fc0528a4116aa36042c583050c863af40b38a74814b076c3a480a50ba2162c346816f8f0e1902052c6a118ee009c5188b7b172a2ccc052830302de0e820cec027025200bc3808b2b15922cbc400856706260e742ba8dab1366305c7a487410dfe08d4591839d1bae2a4c0ce8b0b1932)) (q (ReplayFast.packedGroup 6 0xc546688e83059a36fc12885411dba222c51286da8e4f14ec1e98639136a201c1b0881b1982132c04d890511d60acc18a8cd11d0636fc1288edd111614c451486da8287050c423470791d61c9c3838b5d14462aea383c3d310aa1d6c0a187070c79050e1e481428e7f1a146ac473d8eb61be2393c67907a621543c2802f0136254c47589b5100e0d843ed868100de15145a389ff15da2ca440e83030a563ac45e78c01153e09440d18e2f097e1694300850c8e471b643d947078a4a34f21e9c3d3005e26d44038361102a206c20d87db1be11b7e4828e930dc61c1a36dc5a30a6e06c44d0468585820c6400643d3805e23ac4da880706c2205436d86df1682330440d872310ae1a141e94723805e1b6c33c89b5198201a43ad8701120a211c1ce8ef31b4d1c1e03883408dbf23ac4da83610666304c5118ab4821b009c475880706c20acc18a8cd11c4a043236dc9b506c20ccc660870d16aa304c5a4417784a205dc1234685862a334434288948d0339d412b88b30285026e475804500820194033804300c6026c7b88a23149d026e04d87db14c1026e4da8cad0136293a123c68112a1026e4da85c901363304013806500c6010448288eb100e0d84159831904860b346d39013015e150408e89551176237c12346d1854e21840d1809d084a013c3f146b580be016c2fe469995821b1c60541e185b61f740f0466b805e2dac59f802f0c922d8c35f866b0bbe1a4e7fd8b2e8cd700bc5638649805e19ac3498b590c923bba349c66b005e177c046466b8fba00bc326c8d515b5191636980f88c7704bc5f746298722116c01d83bf04961f32306c3bd0452182e254856e8b0f0c74560416f96ea3bb40b7454f8cda12ee15e8898885721dc44588bb10e610ac2d4449d82b6055c30684b10155124e851909505e511ee2ef812f0c4a16da172c01b08f50466335811900e23b342498bac82d71c346a889b3182e26e449f8831106a09fc3a4816b175a24bc17284bb08821272172c2e50a9e02647664545968e1724594450188d210da271c14520ee3e820bfc17f002d12264f686b688f71be437e8501096511367148780879b0d341e783cd007510c6040807d05de42fa205ca37128e24f468143f7817602aa1f7c93b18f63a221e9cb0f0b862c6a1b6c7590df10d7e1af89290b6e16ec27f803a86bf04bc5fd433786de21b43e74091878e0ca40d185970842097c0488f391a890bae30188930ea20d7a002c0b7000a337203dc999192a4294097807a85d342a47c787b685c714544e8803a85b3173c445429f908e21141e9851484fb3e1c31e406980d2205439e40078b92001a11fced91e6107ce2e78dc28283147434c40a18b123092034c815014212246f982eb08160cdc31d806908f61d840c5823f073e0bac2058df3066e18ec40a806908f61d840c5823f0142122415c8309004e050448a88f919f21aec1714141881618ec1848c910281062e42a8d690287145442241419be6215438087b50f660a5c28e8e3f0e5608fa034c3370c760bac20588150142122418480271be61c044008eb900d229ac67c86bb0a4a1c8c2c086db02861d043db82970282245448888f9182e31f42b58cd704f9050e1b68027196229344e68143123101a66f982d902be181464682eb0816028475c881509120c2403489cd110610c40f98f4d10e222fc4e38cf90d7623e419b863b0e0214943db829703160fdc71f83f3126208fc1ab82e903ce3eac01d82a5053d0b6664682eb0816028475c881509120c2403489cd110610c40f98f4d10e222fc53583370e4616042c486db032a3fa413ec7df0c9901a617580a11d72200401381f3187e01a4031806505b101a617580a1081620542448a6b05d6028475c840b1002009c61f81f300d20b642ba872280d30bac0508eb91962102c40a8489004e3234034827d038219343938722866f0bac20588150142122419b8a6a85d7161c40a82eb03961fec2be86d10e46160436d43eb833621843d185230c150e4e3148692866f161439142eb902a072c648423f96061c1c57f41f38e2a1c245ae411f8fda36f2050cdf3014203c63b185c08143028440a872303961d343228e730c7620546f986d70e46072c292859b08921d1a050c3eb102a0284322873f0e4502866f986d719ea07cc05080bb064e0bcc81e83ee814337cc0f982eb0dae33d4391881503960284380864d066e0bcc17c832903fa0e4c01d844d0a4a166c0cc8485091a040c2eb8c870db6114c0558181023e198c32e806110aa16fc11f847b052e03c2226c40b193218ea19bc1a70e4637cc36b8815073a0f0c19b877f0c760fbc1ec847b0fda314c26289c5136a138a1f7c60500ea1ad2175c2eb1d2a0bca175c6d719ea0bac17c81fd095600ea175c2eb079e0fba1f5c1f30e4620540e580a11be61b5c38087650b0e14941f583270652193419b83df05f202540fe86af00761ecc3db8855052e0aac23d8e5504aa097c226812b06a111360138fe108160dac5ae8a3513ee29c457f901d01e21c2412682b30a8a23b462389131b7e13241b443379be6166c29286d70e020cdc1e7844c866f181419b803a889b0e74205864d06d6009c40a81cb014206640c383d90cba11ec2df909b112a29344d986cd12062d7457f86df1b4d0fae40a8df30b0e166c29281f30396028436b870105e6) (q (ReplayFast.packedGroup 6 0xefc3f284af00d6284437f834506960d7c7d0802b888a00aa035c4af077e000c0638f3f02de16f40fa813d019900160018237000a2f7c03587e504ae429428384fb16ea05bc5b58107077640fa083c00300262d8c1fd834d082e15f45e3406b877e26da002c6ef095e01e464a4003800606947a1860d077e12bc3f24003800a2cbc0018b5900d605ba001c10d01460e540668003020e0d7a09ec4b1098e2ea41de8f3f0fca16d43b6866a821b0ddc28540a38962149c83b839480d701ac5b18e2b0d1901ae324839108b6000c3f284a9077e15ba015ce2b0d2900163068005095212bc7e0863b007500167a184e280073d0c0a2400191d600ac0018ac111aa288c5b180011d623bba000c06b11d60d84159802b00062b045118b63021a072474e82c1004e13140028b751492008c04d8953136a201c00080a3111614dc4aa813d103a1724777413d8dbe38ba051c59f10c20b042e6881d097e1f6c59781891976169430086ea800301ac4758361056600ac0018ac114462d8c1608027098a00145ba89b5100e2d343228001014620742ec8eee814721843848b7120f20e443ed803b165e18943758cba800300ac00188eb1582288c5b1800506c20acc46a82cd021a3a740138a49013626d440380a3103a3bbc011888f1316221c0e48cc7015e255400083688147043401188eb0056000c5608e9d013621dc45d888f11c2221c5118b63000a2dd45a6864500d60b0401384c50c720d8415988d5059a07245248905100e3b7466380af12aa0da40ec867116e2088c5b58013023a057c1ff406b858200ac0018027098a18e4475836105662354166810d1582072474e8a231492008c002809b136a201c58e8cc11036132c0a388771c5e256c0d9806b0bba19d4464408b887a158a035c10d004626d4660880706c2206c26582510136221c01582b3058206cc4aa84c5198e04f2001c5790c7223ac4da880706c2206c045806b1b7e000a035c2c10019000e01388070566026c0868023136a0d8440d8cc1099605dc4aa8251111e238431c890511d60b342a08edd00d6168c0018a2504fa088a045c10d136a3304128880706c2206c26580270046001404d890511d60acc51182430632404c1668dbf1c5e022c2a080a280d704344da8cc104a2201c1b0881b0996008c04d806b05b1076601085d90a820e7c44541b18b36042a051c5a31db9022e4da8cc1120a201c159895504861b8c6d340058136241447589b5100e0d841598cc1103636e434384cb011614ec05185cf03623564168802110ee223c45288e1000906c601380a3120a26d41b087851b72201c343881b1982132c04d85cf0046223c47082770b46232c15989551b46091a09ec6391db9022e04580a3936a1e14660870d100e1a1c1b08db910362414013810d1b46028c09e89a104ee06c44e988dc8147008c4da8cc10e1a201c1b0881b09961a1c6dc809b120a0acc43b888f02ee22ec46588e112aa076413b80a303623592086c36111d61cfa045c9b5100e0d843c2881b1982132c3438db90136241447582b31746173c4f58a2510ee223c4458027114a23846d1806b1ab20b44002c31b000901ae4da880706c2206c2e78cc10996026c48282b30db60cb2015c09b120a23ac4da880706c22054159802f0056022c660881b0996009c19b8e8318020b346df825110ee223c45d88cb11c204341f083411b7209dc04c806b067e0472035c06b074609146d3434196922e8c595410d91d60acc4da83d30056022c19b8e83100e0d8440d8dbf013633042658c0104a201344c6888b004e18e429d8edd0682290458c81b3021a1c621a0c9b5100e0d84045881b11d60f4c19b8dbf01360acc7418cc10996300412886390a763b7444788e11196009c4828db904ee0cfe2d189551906091a13bc80706c20acc19f89a104ee091219bc2c11c910cb60bb895481170f4c196808b10b2050c73a87710075022e1b08807136a00ac045802f2096206c3ed8544865b23ac1b082b3100e26d4015808b0d0a0b34741802f013624141968b6d168e330440d86871746132c6df8877111e229447080051a6e2ce2196c3d310b222ca045c02b136a0d846dc808b005e00ac1b089b51b722d245208a03004e23ac60081b3813626d440383611982206c2e781b3065900ae017809b11d626d4403836105661e14660881b0e02132c01587070e16009c3428e8318020b346df832d009a263419b8341080a28b45d18a24880b201c15981b316421504057839f9dd225521a0c70b0996201c0018405036615045904337936a3304380802b0e0e09f64da8cc10dba1f6c03441b38996026c482880706c20acc36f86db12a900d601a851480571d1c39389b5100e0d8440d8cc109960f4c42a87850136241447582b3004e0c5466889551d060b346df83371c4a06cc4458e2f0dba00ac33a86e300d20cf41a0839d073e02644398a3914361d84369827c8e8f1c9c4da880706c2206c66084cb0e020f4c42a802f0136241415989e714422c3c01389550e8e1b7c58b86f904321d34703833c8e9b0acc403890507a621544da8cc10e4e009c3a389550a2a1d3442346df900e19dc38586de8e9b1c041ce8da720561b8c58b47478eb61d8458b802b16291c9e0178727161e14c45864727936a201c1b0881b1982132c1e986390136241447582b30e4e) (ReplayFast.packedGroup 6 0x11a435781c50175085e3ec82110a3e1d7c2f88007042d088e195816b0fb2084428f81a30b36198c3af84dd0be2001c1ba8421077e00ec28387b3042f1aec7e28c0b18da2cba108c59b04061f7c0f281a3000e0cac0c485251d5a058c2fe87dd018208420fac63f166907960fa88c703c9084616d810b040a24e41a941f586561884312803b02d607963ef80070313130c2eb8895155e1b3c595416b8b36068c29286d11d59026e4008550800f1f7c04d830d000e2b9c570858b0b061f74574400781360c34003886115de1b3c3ef818882bf00ac0ae85c90a5620043868215102e26cc60b891b1a0205ac2d340078056057404d830d0b361f64578815f15e6200419581a313c203b401381e50c021f7c57081f515de1494756810d0422109c21082a9073a0e5441a8ae5000e2712108c5bf004e0d5c0278d270e8241140c941f581361b3c186818883cb026c18686eb15de1f7c3ee8ae9021a2f1a0afc09b061a166c3ec81a3065600bc42c803515de1b3c0f28f9f0cbe147c10187df02bd079642c832b034614541e48ae30842080c28f84670be23fec570403590b2068c01a86ea8313043434a41638b36068c4308ead11de1b4421085151fba061c31b415f8d6a156204dc7df155e3c4412781f50fba2adc0af8aa90fbe058c0c48947138a1a5435d86c9157a07945598805013507965578ab70d922af40f2802f04222004560409b9562026c0df8a5f15823a2416f8dd481371f7c557832b05b602b42bb8b791582026c49d4211956e1b2455e802f158208446a889b30137057455789d9004e2ac478687250136180430488c71569084655b86c9157a2abc01380690d0619ec4fc8f0d15560ae478f4189956e2abc55480ed004e26d4108802f158220040c48bc7102e2af403489f91e1a156c555418981da2adc108802f155e16fc2e88ab50346166c756818882c7058c55b42118056057455789d9004e2acc5e3800683eb1f7455b81630fbe057c3ee832b03ea1f6455f82db03c20974108802f15822adc34a8aaf004e1aec3648437157a11740638ab1156a18242e8847d0d06102a108c02b02ba2adc55789d901da009c5598bc7157a001c0638947156a1a5435d8faf086e117425c8ab083eb1f7405d86950d7614047d741899c622af20afcaa90fbe0dd455582b90fba0e2c55f83751556201c101835702be2aec0c4869483cb16fc2e8838d1569062655b86bb0d923ebc55e87590a421c7c0c9415f956e009c650866913723c3444d415d82ba1f7c0af415d82ba06220ecc92d0cc506260af87db1426321c51a415f9426057c3668a35031228942eb8a28839335bc0d2c6050ca1062618c87dd142d057e3748a2482bb285c18c8a12828f21640378090827b27b411b8396824f1b5c6578285185d04362d58ae0813700ac63d83b101ae305c3fa8557106a09fc1708d348113049c05540779bde204c5a5406b846e08bc0958121094e0182033c07d00fe0f343824065939e0be2031c52f01ae0fba022d11d0cc9010e42a818b1ad21d9c171404180ee0182015ca4f00820c640158a528083018c032804300ce0104022806b18de27ea042c6cf1cd901ae0218067008a0194020806300d622240158a53010a2a040448a710fb6298418c815c81130c640e986cd086a314410b40878506299a042c02b14a60c640218067008a019402080630faa1f5c7b88a61027a386a015c043008a018c032806700821f747b8802b0b0501ae042808700d500ae3ef802a810f021436687dd14e10216042815f14f902160c48147021a1d640d28087010a29c438d869f119a3a7c85486f70386133c2388a7b0f6e0ba431482a90471021652981471502043448481e7010a026c52e836b0111026e0a38a81021a24240f3808511a2026c52c863503662a12044cc31122e0c446aa4087834a0624529810d00ce019403180450082010c04480871ee102263ac871b0d3e3a7c238819305d1021e12c8357021a0224043890903ce35dc0428c31122e06cc5428cb914ba0c441fc41b386320eda0d2c75914a6051c540810d00ce019403180450082010c0bb8f71034a06cc04281e7121106ce1ab8089010e2344618809b122e296439c89ed073a0de452e831107e10696021804500c601940338041021a05dc7b8875914a6051c54081a503ce0214468809b14b20d4c5de86f9147e04a4311408583a6022404283190421069608689088313294c504818903ca09942a9836d14f90626504815f14fa05de38d836c82bf154c5294147828e1f54538415d8bae29920a3c14714fa1b2c44a83190fb2294a0a3c10d0d9a051442e8a5d063a22520a2c7590e3a1be437b87b50f66064414084f5099a0aac01d838f00c220ac0a88bef0c29043635d810d14a601ae3ef806a827b1604532410d80860114031806500ce010436a8fe11ee101ae5308ffb14c900ae532858114c1000e560800316ea1b3c765806b15b5000e560802b00062c24013810d0eb21be409e8adb098a3b2c43086bb0c2904f63ef819d0fba38b2086cac116d61b1c7658adb0fbe0672083c19b0cae095c81240c786560272015c01316c605743ef801300562d8a035cb3f0fbe1a4a002ce2b1129000e001801316c6001411a83bd069a0dd40ae40058006001403583fb0ade1b14254871f0b7605bc83780cc80d70014001801316c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d2c14f816d09862b3436681d3120e26e440c42a183462a5a142c33d169205b4430813b0f661ee435d82a70c7a0a120c9c33d1692064c5a1872d0db23e720c9c13b067a2d24035886103260b7c15086530f56108a16fc193067a2d24430813b04a220ac50281a10842199417d857d1c362aca0c9c33d169221842618acd071e17dc291873303261ee435d84131566199418c8c9280d72184035838f0bee148c399866108261ee2035c86100d60a8450287ab1b590a8629188611f3a0db43d88dd280d72184128882b0d4a2812020c235045e01ac01d84a313960102142cc6d169904ee2618acd05be0a841de828502750ef6430813a850b0a1464887ba80f30ef403c4285850a0a86292813b82762d22142c409050a14545988b4d1566130c56682a103662d0a204cab3080e10242618acd0cc615f472244c382da2acc2618c6f1689130e26181431699130e0b68c6d15661b3426144ed96861afc5a244e58d9a1f6c5a144e38e2a091a24ec67f0ff5050e42c85ad1cea050c3ba803a867b05b409dc13b112905b619e816d067a122c24e84c38fba2d0a196cf17049e0cb224ec583156512361508b30867b2b3416fc31915650b3612d869485432acc150831905bd0a1e5988ab3063a0a820bdcb310db21ef43d9828702f614543b0825b168a1a543638ab282f71b643de87b3050e141c01d817b030e18043a08027169a349c1ab82cd161e0dac16fc7dd15990b3621082fb0543175c3ed8b2084f3035c16f426d8a2a21a20b6c7df164105861db834c82771b3c559411d86b20acc48a891311da2414166833d17aa09e40b680990276047209fc35905660c544e389c5139a23b4482888319a20b3444a833d17aa0fd44f883f3041a04fc136816101320a8214fc29f1bdd122e2c08b3088fb2d0c0178b6288f728cc3fd4475860a2c2a238c6051f7d11be30288cc88cf2f143fd445584b643aa15ac7590f6d046e11a803a80ab202c65e8c6106d6115402a82d30fa21f1415a85a70b4a349c09d84ed02351186578895f1545116e38e875b073e211221bcf6508e906ae0d58ab2853f20547678e0510aa1d6c14f443582ee1d64174442b83460c9c1ba83bb084221842c6440584b61fea11fc855054e1e6431e41418a4a165469e8515047e198c154819b028200ea1f7c4950b8e16921d6c3250a4614741e1864285c7149475682518e6a2f8208dcf271366246c4008835075a09fc1b583ef04a222dc17185a7080a363c15b811a87c30f8437d42e5846e366c6f382e484fb0ea40e040b5822a02d413e88a4882f246c3894405813204ec08d411d823a22dc12c43fb86ca0a3a1f8c12b069d0fbe301827f04b10f86257803a87a70f4464a43b7829e18ba1d8c6ab1129096e5bd8e3b076228ec12d85851fc23032173c2e70ada31621d8c7df16f50e9e7318b3484d711ac28d848c84b72dec12d826b03ef07dc59a43878dae1d840938386853f0a7c76741378e9604da1d1c74904b107063f781c083bf28240ef439f908e0e9c37b4397973e12921c5c08100fa0bba1b6c38f0e8507ae0f58340824b1bb456d403d807a00ea075ca9d0b122cda033c69716d100f61e787f0801700f400d812f00fa049403383bf001603ac3f8430780d2205a033c03d00361f7c3eb8125025a0f3c033412d825e01f413a834f0fe212741cd406788f604943ef812f030e05e42db855f0aaa04b435c403d8fb611ec097802f007a0db42db8a450b7e17a413a822f073a05e40c183cf077e019c1ab837d009e3f8c2af85550df2009c5c08741025a0c1c526816a86db00f40c3818501d742dc1b685d4807b01fc0758187216e175425a84cd025e0d5425581c30432183c1258357030a1f6c23d802f0fbe1f5c17c838b0afa3bb45be8e47007a121423790990e8222545e286cd18662aea01ec6bb01f21b5c7fc803d21a61d14619438b8fbe43ca1b6c12f069e09d42548999093a01821b4c0cd0b750d2e385870904890d0613b8250867f36a4593425d84ba091200ec9ef167a0074565402b805638ba0aec15d005610aa08cc15d00560462062c15d00560312175c15d00560baa139c02b02ba09ca17ec15d00560bf20e0c15d0056070219bc02b02ba0da200ec15d005600720a6c15d00560532196c02b0ae102fe01580be86370574733431180560574339421382ba084a038c15d005601c2126c02b02ba0932186c15d00561d4217ac15d0056264a171c15d0a6d003e015815d001d0b860ae802b17d10b7e015846085b300ac0ae8e8a85ab05740158e5a851f00ac0ae8e6e81bb057401580dc80130574004427d82ba21d213bc15d10e509760ae886a84b305740158bac84a305740158896849f00ac0ae8892809b00ac02642498056222a123c02b10e1091601588868487095c5f142398e82122a111c02b02ba27bc5658ab1161a2cf41248ae2842f139444a42118b3634620f2c2f50bea0bc20b1c75b1eae076c31e40a78dfe13fc39b407780ee13ca01ac00702c61f7c01a80a683c302ec0f041c58502166201ac7df065600d40c4416382c6001c3ef80a682d738b444a4163800e058c43087df0311058e3ec82110a3e001c3af85f103120cac0f287d90422147c111816302d61d7c26884dd0b36068c387866300be085c0c98485055a0f7431b810b038a1d64709801b18b9071616a8fd3051e) (ReplayFast.packedGroup 6 0x11743a0875912962daa00cc02f0016028c40084b10b7619245b18e2b1842011450f819c801700bc0b3800b00320d3c1a986b7045e0d7c1ca8fa101562dec04d80888157061c0c185bd090202aa04dc02f02ce00641a9822f06be0e541c28fa1100219247294019801600bc0b38019100203e404d8f4106fe12a409e882106d1026e0178167001600644008adb01de33ec0ac801301362d8c7158c8e81df00bc0b38019100203e407781570d8a29fc0ad87110076061c0c2812c82b700bc400859f0ff62f042228e2b0fb611f20abc019100203bc0ad40f9805e000a077c02f0032200407780031d7503be01780191002059c2cf8375163a0c740d54019801600bc0b38019163603bc18f831506122a8c56c8af102b205ac1fb40ef805e0064005816701de0df47a0837f095204f41b480f90ff50066005802f02ce0ddc7e084a917be0da407c801881df002c017816701de1c440ac816b0156055c2178419068a0f3c1f0416b805e059c00581590e223bec01b8aa300762cf453f8589011105665ef8999095e11e2077cb1b15b20d5c005802f02ce08cc57880ef02b233ec0098ff482b31efc05580cf19ae23dc47c88eb122a34741f98895041a2afa077c157085e10641a286f8801700bc0b380ef095212bc37a86ef06aa0d4c81580791e8200ec00583cf02b1056e017864902d505665c1802f171e20040d7809a81df16f4017816701de141c2b98369072a3e84022834f04b60f5c05584611002000c6f48b1d0ff602ec18f8aa481df08bc1a982670df9028e0178167096230842dd80a301f203bc26340f9872a3e845ab858b165903be283822f20ee099c1a88f0b05260052074c02f02ce04a42d880e9019a0e440778be3203503be017816701d203342d8812f01de0054149822909ba013c16240ef805e059c07480cd072204bc12b90e916e61d045b085b102522ddc3e380270eda14145b48a15087a136403090770e021a244b5896d17fe265c3538c6d0f1a082455f40e98b6200bc0b3812f02522ddc3e3823717be1bf412b870109ba013c0098b7300c20b145b090e904ca401c5cb81e700ea429427d8b6901f236244bb896d0d121a5421e826e8113028c0178167011203342d88bde811300bc0b380a301de01740ad85e502b217ac49482c50d6e2d5c04480e90076077458d8efb19862a8a077c02f02ce03bc11b848881df00bc0518019163603bc25785bd0c422d5c6618aa3048602ac77d850e848702f423040ef80322c6c017816700761c4428740a3805e059c25880a3025204bc121802f02ce028c1c890e481472cf400d802f02ce006458d80a300162cb483285d68147308401781670146131c50f839501de0bba051c6c1072a41bc051822f04ce0a4c1a84391825e04a425880a51f2608a4030844f00750c160178167019a04a42938a3f002643a434a802f02ce0334293801301f7361459687df1fe900660178167003203ec1e680e881f729fc2dd80790c1503a6596802f02ce0c1407d83bb077e2bc40748b3d0bae0c0c01a8ad881f700bc0b38bbf15b231dc5518efb01f62cf2182c02f02ce12c461080ef030a01e42438014803300bc0b38305079a00641c84487846a08a426e8d4e81f703ec5784391860a2cf4596802f02ce02ac0778079177e130c2eb40ef984200bc1c8862117d6004c0774019805e059c0ac8461184200645df8079008a188424344619b6e059c3fd84c301762a8c230831f16360eec5df44c395b239140064305805e059c2dd84a906be3f047a08b1b060a2b621c8cecf16ee402c1c884af0b7a14e431082cc86330c645b4448d95462c6c18f8d37167904663368118891700bc00842e59332366c0a782e488b7141c27d865c803b00745864409873222c21e6c5e71f423f041178352877b1fc4317805b029e150a1cdc15b07350b9620c82e4876f070c0e08da0876b367440c8acf06d62c421c7c02100460b4a12ec499092a09721c3c84f08b505961e0816481c3214c7878c4f01c10cf642e837b07823704423824b0d810bc619282f08633096c67342df829e005a0b6c181218900460b680110809076e0ed88488543149442a8386850f0f340e0c3b706a900465598011161e0c7444a86cd050d020e1b581c10562020a143c28716850a7e19484928023004419e8b4882f728cc62641418f2e1e644308733140a0e3c2fc81a108461984022c293030e141c01d401182da01140a087970f32218444a87fb0afa05ec33282ad0cc6013c008417b828201140d0819b0e5e1814276414190c201142618acd15660c640a086c7168a18140cd817b18521fea0bdc29f16962acc0a086cd16860a842df852510c205ea0a0c4c3159a2acc18c852510c231b47068b4d0afa05043158b210b1e2a5a150c4c3159a2acc18c852510c21d7c54b82a118da38345a6858f02822c82150c52510c21d7c54b8ab309862b342728c7716410a7e2618acd15660c642928861053e1d7c54b87d71642163c70d87d516850a7e2618acd15660c6429288610be62f8459082a90f7a1aec2458e0c850b21846e6836c83270ac41da413b8a4a1c8a022c48d16862acc022816d067a2d24430813b09862b3470d81b3169a18f459882a70b120a842114045867a2d24292835702da0cf45a48861050a1c04027819316861cbc0d0804483272acc19e8b490326)) (q (ReplayFast.packedGroup 6 0x1dac1ea800b16c2030c009802d0fba006c4e782f91a7e00640718fc1066100b60018011100a3b3c003876b0eb6400425240198026000c0038ecf07320044402876b16d21d6c25286c30e821f243e384a71bce10ec73a845d167a2f140a9894a802b11447544013800600444028ecf000e1dac03b839907aa1dcc0098999002a00e457880030022201403b8ecf000e0e641ea8013069e002c5b0876b16d21d6c25286c300a238343ed8db6802b000c03b8ecf000e0e641ea801313320044402800b16c2037c55187dd0fb62b6463b82988027000c03b8ecf000e0e6409580031d9e01dc003839907aa0044402800b16c21dac5b4875b094a1b0c3ee87db05ca39d4824400b800600444028ecf000e1dac5b4807707320f5400586f1069a2864039400b8016000c00888051d9e001c3b58b6900ee0e641ea8013008a00b40be80668027000c7678077000e0e641ea8011100a1dac5b4875b094a1b0c22e834d04960d3c117817d024205d4030801915e2004c17d830906062c6c56c842110b21f7c824400b80063b3c03b800707320f5400580151b360fc200ac00b002a000c03b8011100a3b3c003876b16d20e641ea8073808a019e00c8af100a30c241818b1b06ea2b6200ac00300ee00444028ecf000e1dac5b48399143205f411b802d01be2a8c0508b3c8017000c03b800b0dfa41dc00a8349005a01160018011100a3b3c003876b16d21d6c1cb402d800600444028ecf000e1dac5b4807707320f5417d802d15e20bcc0718aa3167a1624673401580063b3c003807707320f541a78121002a018200cc5b305e50056223843a8027000c0088805167a19e476780070ed62da43ad84a50d861d043df810112fa253425c8e0d002a236c2be8db70be2197a005c0031d9e001c03b839907aa1bd41a684a7000e000c00888051d9e1dac5b4875b094a01dc7e08f4114d9001e0018ecf00ee001c3d0801900063b3c00888050a2a096c00985390d29001e00180770016001c37c80410ded00e610082f88033000c00888051d9e01dc7eb8af1000e002c37c86f700820064016c30906062c6c6168ad88033000c00c8ecf002220140098b61002a212a00cc00300ee3b3c00888051fae2bc41e08b1b0612004c5b08845002b00444028ecf173a1fec25288551789004e0018011100a2cf40098b1b1d9e01dc00a8fd715e20c243ed85d7053100560018ecf00ee001c37c82350a2a00444028013002a1f7456c40158022201459e80771ffa0e12009c015000600444028ecf00ee001c37b86f9001601040098af1185a2b641e0816509aa2da402884a4802b000c008880500ee3b3c00386f900161bdc0208c2d15b208d40098af10606145420240139fae296c0c785131875001e0018011100a01dc767800718f2030c00983790286059400a821b04963efa00ac0031d9e00444028007018601dc0098165028631e4005843115e200b412d850305de0484616835c8027000c0088805000e1c6c2528073000600444028312800f000c008880500ee3b3c00990e9000e0f4400c8f5b002900660018ecf031e0b32003c0030022201400990e915e2006444a8303061e2b640038aa28033000c0088805002600e200ac84704da2132009c71f000600444028b6100ee3b3c00983d10316211c3d2831900063b3c03b8fd705ba00444028f8721563fd46838f410495004e0018011100a01dc7678af10026010c31a8b1b0612119a009c00300222014348400b80060044402807717be33ec269800b0d6e3d047fa8003003601dc11b873717be3b3c64a83c100161adc008880519f6134c7a08ad906ae2c6c27e839d07a62bc43df871b018612947648abf03ce0a72005c0030022201403b8ecf07a62bc464a83c116360c245ef801b046e1cdc0538cfb00161c6c2528c83157d002e27a80031d9e01dc1e0817f02a2052c008880516362d8451e800b00261e9431180668027000c00888051d9e34b418c400b90aa1982001c02f02ce002c0978015019a08dc00186ff0e7233ec47f84af00f211e41f14003805e059c0058015019a08dc00185b100261bf2001c02f02ce002c0978257094a00642cf8015019a20040228003163a05bc11b81290112389c377803b218e026c1574045825e04a432480448033002c0178167002a0334097812901d20064022c0a50111006600580e9005e059c0978257094a005406681290b3e1f2c3e3804521d2022438086ef0b6a3f44283807b1b3611341ab8267038e01845e6869509b625cc2be801911e6158c3ef80ad05a229e2044c49b18ca018401d82631c51004e009802f02ce002c0978257002a03342cf80e9009e40e44008d9b04ca000c2048a87163a07ec0d5831d0f21005601781670016167c1c88045011238ac05180150d29028e01780890b3e059c00581290b5e149c51f84a500062c7459f809b944e06aa044c801001603a400d8304808b2d84400847c803300bc22281d71002361200ac02f02ce002c0978015098e095c25885b501d220040b785df114500560178167002a41040a48b7a802b00bc0b3800b02520e4409785af002a200407d40158962018429384db1c2e005411a86ff008a00bc22280030fbe0422005c019005e002c0518801096216ec3248b631c56308430081670f921f1c1a78275216e0b1c0278395088a10ec37b816f167e) (q (ReplayFast.packedGroup 6 0x3a629583ee81cf1fb42e940df84221212069c80b0c05024642c809081871fb42ba402380460cda055c85f03750096012831a814f010c19e40a587860a7a051c6d704d5028642b8ca8813f1fbc7aa409b864a3dea044c04f02a901ee36a853480df215c03740778daa0bfa039c05f0545010611b804080cb1d844664051909e07a2022cffb161500e62de8010805b203441a4015807200b400a8066805f392c298809f1dbe23144ac85a6802b01140288f210eb604c401785c10dae387c3818a7b099a0052028c04502621d6c37c802f14be35dc02f8a7b1c3d011602283e7005a00bc390805100ca0d6c3d28623121235dc5de406784b608b2028c02d04b6011401c806700a229ac5748ce715d50146033802d04b6009c3808051008a0f9c01c875b005e00447eb83d114b6086c30087a500e6022403b89b912921fec17d82f3019e392c03d408980a200b412d803921ed01ee59a8ce71dfd01de0018817076a1f7c20d407387a20f740994067805a096c38f870100a201141f3875b005e004421880670d62117403987031f4e21340c0860100ee31547a090ea80ef096c01383e700ee01ec6dd829480f7000c4a389b5102e143a03bc25b08361f7c86b40738eb61702033c75b0f4a296c422872b108e061c27f8bdf03fd014638e884f005a1d6c1cf8bc8808b01440224065805a0192028c02d00a2019612d80390459014642b802d0eb612842e283ed05dd0116022803908fd0116166802d807200bc008802d10aa009c01e8051000601140218c2f00ce019457a8b1315be2c3415c86670d7e14c44aa88f712ee2e345568c2503de0b9a032c039005a215401e8051008a30bc033806515d21afc411406795d62c54032c3090441014601e8855008606b2022c043008a00f442a802d0eb610040288b15008a1d6c42a803d005a10040288aeb00ca145401d817914d6143407540658eb62154032860110890196022875b10aa00f4016840100a22bac184828b005e0044022875b166e14c45b4800320561bfc38084910ff6085407585bf00c901460178d2d030e145403a828b1d92431c21c8736808b1d6c01c802d10aa00f40228703035a149402886bb0d7e1ecc3dd8b6115fe2ba45898701052e0c2413d4051805a00f4022870300a217fc56e4051805a00f41a38039005a215401e839d008a1c0c0d6802f002214c402840658a4a21542cd86650cb6067c28a8a3f0fc50146001802700a20ae467c8b130cce255447b8b8d09822ab2028c21715bd01163ad88550c4e211201ec8550d0100e601c88550eb61c6c09d40398eb61c6c37b8039005e096c01e838719f6010465c87dd008a21341a784ff07ae379c53d80a900ca435a022c25b220500f63ed803d04b600e410c875b005e1f743ea83db109a211420d839d01a6215c23a8cc5085100f63ad871b0dee00e401784ff0716191c48786d90d3d00e638d873c805b21540b140138d8e32fa003c02f07a200f40168013076e34fc17d80070072002a016c02d007900e601783d1007a00e400983b71a7e0bec022403980861da401c403d87a20bcc17d803d008b010c202403d87a20bcc17d8007001500b6003802f01020f44143828d1fae0e2c02182891a7e0bec00540138fe2004c0b040158c6a41f43db400b88e62252003c00711ca0f4400582f90512368401e8014800f0f4400582f9000e070c14483490fe100561e8800b0029001e1e8800b000e005601682f2800f0f441aa814f06ae002c00380030e5e010c1e882f9002a00f4148803987163f5a00ac04307a20d5408982f9005e06fc00a818113c61a7c21e87db16f600e201ec2010ec202a43698fd70a061fac7d34039805e00444168db505ae206c4dc89b3127e246c2a48e570b4d002e1e8802f001607041a6402d85f60062005c02f07a2002c009828d1fae0e2c005802f07a2004c1448d3f05f6010c00cc7db0311004e3f8823b00b618ba005c3d1005e004c118800a8027286400a400b805e0f441db8d3f05f6002c193849c8017002c28a840d1fae08ac01783d1076e34fc00c80e301fa03fc009803a8033002c28a840d005e0f441db83311a7d002e01783d1076e34fc17d8404800f0f44017800700163f5c00c80150462070c28a82f91a7e2f140738329064e43aa00cc3d100320be401681fd157e2da436387db1d5100b6005800707a200647df803880330f4401783bd005e0f440408287051234fc17d82268017001c1e8800b003200b43f8828d06a900b6017862f00b6053c6bc88e480330f4417c82f31d360bec3b3877505da2dca005c00707a200bc00a81c300160be200ac34d05be0d52005c00707022da4146803b0ece002a009c45b073606a400b8c5480172dcc01783d1076e377469f400787a200bc03f807d000e06140be80e31fae349401e834f076e35d4246400787a20be40038fd70fd606047a9400787a20bcc17d800709560f7c811400787a20bcc17c807d00fe006c0b690c51a4a04840ba80070ec21abc3568b73157e004c0058dc7069a013c133841100c221a426b82110cb9004e367801480171a7c3ee81de800f006c1e882f900fa0802001c003077200bc814400380063b3c03b800707321dcc3b583d50026006c0168039000600444028ecf00ee001c1cc83d500162d84009817d069e112c0018011100a3b3c03b80070732) (ReplayFast.packedGroup 6 0x2ac0688ae881570104104802310be1b34055837b02421a1409a810d1c1904d61948134824308245618329006102ae02082090046068c05580d115d902ae02082090046068c40580e105f602aa070c0410412068c70d80e102420344570412181e616043aa40e18412068c56180d1865202ae055838c8047202c02082090452008c55b8abb15522a9c5578a890cd214ac2c780b10c66094c4e18227184a2ae406886bb031e42a40788a05024200ea068c6591511008e114802316ba2ca40e98a9e8047010407082291016008c5498a8b15362a3c15980f2804701040708229007e202c0a889f715a22c9457f852b0b1e02c4159817d166a184c0388947023e392c22e80d101ea10f42a6817f1276250c48d892711e603a433a8023059d038611481c301c22a6a0e1c22903862ba457081d38d9a19620e1c20910be0eec4e1822702a22b445928525197e1aec7d78283031e371c53183de82a308a4070ca331c3501063ec87d50fae085c0208e470412096c0a8817d01c214b43b083cb05de140c79686b082fb3ebc3fe415183860104723815104b605f20e1c25b0082391c12541519c5a05420bec041048505465398b2e81e714ac0e986cd0cd2151c70640418fb21f54104823310ba0104079837b0776270c11382390652298c6cb82f904d2108c0e182a9047503ce12d8209046621740a883c7010a30bc34280f282a3096c2628aff0ace2b12020c20904661f5c00a871d03f20dec1dd89c3044e05e46cd804102a239742328257139e05f2125cb4f1c362ad2094c20906f604a40dd412382b2048a121ce47189908e6104837b026908de0cd83c50849048e104819b02a6056c1428123140908ce3ec82178faa08cc10b42358b2a123a119c0850d0a002a10bc7d5042d07e626281f9158908c63428404845f0f0c249422784120eec79d413d827a00e210bc167042e089c3eb88a2842f1f5410b87d7044e082442f802714660ca43ec84df20c216046c1422999b6003210bc473044e082410b8a33006a410a10bc4732111046e104885f00f20e0c79d8be1023501c61598613004e24f4475890512a6325c26482171d3a03a433b82e1048e01c424b86e705aa0d0a08dc229023508ae2958dce845308241bd83bf10560d3c0908728844f1f5435e415d899e0572010c52b127a152c2a4852f12a6203c113843f0041089e407852b127a254c297854b04ee097445c85a8843f0cfc6e58af6843710dc3fd42098faa082210cc053155d085e29585cb1e4508565688acb154e1b347fd41e3964a078c56442098fb2082472485d7074d08263eb8211161504a610a8153140a209c09489290412056a04bc6690cfa025a10ac153025e05640ad4201973e0e82022cfb5008a0c7410042139016185c27585a481ef03dc60c8f3684232c9418b8aae8413055c01d42019ff62aba0ffc669179907f62398ffa83e3056401d417382e6187a0f4c3a506b20acc1658c4711d20a5c60b82390f6d04960138acb0c2604920e8c1d11b15079615f83390bda126424b834080230044750815a83bf161c58e41dd871a1bcc2cb41db83f607920e6c05116e101763e8833b0b4d006e00d8cb317be01740ae41c98b9216420e0c001075e271401641bf80023e5a09dcf2119f61bdc0a4813d027601e401d8fc107e106f63a583a2836f1db40db41bb90be054c41541b782921bda0d7c25b178d05fe2e5811502fe15220bec17d05f1017e25d821280b7017c02d8160835b1fb43098d268357053c0aa8060835321844158be10c9e192c12882a90a0e0f0c211419f90c205640cd84e8833b14740ab8660832709541528704831f217c1bd882b17c20aa47ce87bd1bbe0fac32b818b84d200ea0c0c03b217242a40c0418383de0c2a0c0c0cd06a905fe20b893a826b0eec1a68fb91f86107c6d090b4802f04d400b80ba82f3217422141758cd2087c0e681f1037905be22f8441081505b64a989550e260af4038416784b61af2042c0c902ce2b3c0428ad701220a82042caa7012202120b3c0910c721152093c0271a3d032656980911c92328c44a40a183b63d5c28a40999ff62b22012c6770cea24f44a98cfd1a0603a43898099004902460508091147643ca050c09102d62b5c12d87fb02ce02440b580a115ad0246064812715ae024455386cf19b62252093c06f01932a9c064816d1c8e225442c86c715a6149409385151fbd05b68218143172103261e483cb07fa05b4064889502de2e4485987751f7d05be35d83c90a2a0ff41e58859002a1d9c28e87bb0f66101c1548661154e2834363847115a505b61e485150aba0ff20b5c25b0d461a520b3ce4905f6391c1e381b682cb14ac6848ba280eb01d4237416383f6186a08cc19f02aa197208bc1170231044e369811281ff0eec07f40e9901e03a20b0c59f0bf9005e2cf8016826b167c09a415d8b3e12ca008c5bb0021056e2db8010819b0334008412382460042094c129002104be097801082b3189400841578c4200420aac5e50021054e2f18010829f1784008414b8bbe00420a4c4af002104f62588010827712a40084133902a000c65e402180420572098c38f05b104b63f9887a82570c0c0c941138e3610d2084c30106e5040640482ea81ff0ca42c640fd900a085207dc36307f5036606c827881f30ccc52340ef8dae0722075c7ef0621)))) (q (q (ReplayFast.packedGroup 6 0x15600f82b305622c1c57880a1000d0126463838d03ba3b641e1872105523ec2015c0050441006e2ca86d70a4a02ac0708ed904ce09843dd860503360762002c405000a225423981430541004600f8b3c800b0ec4202801f007a00140a5801116c62dd45bb80b3158202ac58e804917ad004600f80030036001405986a1007a01544fb8b6116be2adc589808b17721fec4dc89bf0afa23b444188950d7602540418ae904b6052c2928449005601b400840838752020a008c14b002200aa04acb1315fe40743cd820d19a1022e00f8b61012a219c0454095803e01245b040558016006c00280550809022e38080690eb21b5c37c81910f6a0a0415540558166009c01e80f3009222543668aad156201541b58aa90ff60ea422c89a880ab052c36b85250b2a1124015805500db1d644848f87008e15840fd8a67081e28fa02ac43d00aa0046008812f019a181429f40558006009c875877f103226e44d9896f11da305c75181b31cc641c404b8aad1556249c2b2860680931c0403480478eb20342015c6d70b2a149422480d90ac600fc08181630179006e2028005001600f40a580aa800b007c059803d000a2d845b18ab70056012481387fb04b6007c5b08b131bd626e444a86bb004e26cc60b80d3137e220c48d894911da1fec2be8b5f0d4214ec31c852508922cd429886131a9a011c00d85cd01fa125417a4047808e073c14d89f505a60fe415b8195114202da00dc01f000622545898b6113ee14c43098dd51a9a407400d85cf00aa169c106813907f1006e00f800308ae1d04013861304fe31f429880d316c227dc12382451ee222a408084e109e22d7400d809480932d7c44a86bb080a007c5b080ab0b7e3b646a882a91366364c60b874108ae2cd2015c01f00062d7c5b089f70d42009c01e870100d21b7444a86bb166a14c4309840501c214945899027009200ac26584bf1e4a04ca024c2b516262adc12081cf055607a47908afe8057000c309853100561c640f985cf131226cc0d6898f00da0bd2002c0050166009c01e853b01ca041c44a86bb08e61b344ec84050c7214942ca811b08922ab41b58deb0ff626e44d989bf12de23b44a48c171236220c06980db117a238c0458271024201240ca85fb074d022e12081d506ce3b643e780ad01161a3a06dc003155a009c06986a1114e263c08090710eb22ac4298861308ae375469b8f7d18fa09fc3ab839d155613c464a80958af6025406d41218006238c4a7824504e2173c0c681390b2614c430985a68203009c0698101061a0eac658411b815616fc76c8d51055226cc6c98c170e82115c5584107803e3fd2072c70101ca03cc034889508e61d643fd825b01a3034437c40f3803e14e444a40e5807a22543808473080a038643086d7015614947728ed881b31b5c2928234816702cc56840d18a4a1b5c17440b3990e2a9a055c6d70b2a0e346ff803f0c0a028c6c982a70075029e29286d70f65021e0018259037a139c7974079800618b2035c00306e2176c0598d8e80a30dc42ed80b30d39010e00f8ea88083000c2948cf319963c7a01ec1e3042a00f42c081f6807b085434287fa806304bc0cf82750355000e001801f804e1f543ec87d7003e08ca011c4151a25007e104804110be007c01e80310086008c5578c0b1561008e104804110be007c021803d0062008c5928c0b1669010e35d81451f5d00c6342803115b5008e00f82090082010c38e803d10be008a021c2090e3a05e408d8be10eba14ca011ce1b0afa008c17b8be10552041c21384232056010c1f2832f125a231a021c20910be06a4331851d0785008e38e820910be20ac1b685230f86196c0cd865508263ec401d401f8412010442f801f0086048c0358023001a3832011c041003e010c09481a709160824028847d00462cbc5b880e50d0a14f403c8701037501ae35d8faf0c0a149404340518082007c0188123008604a41ed81530412217c0288b5d00f206ec0358a0515d20684277819d16b600ec15384231e5a2ed203cc041024608244138e0d0d763ebc3028f9c80d7054c104885f0376050450281a1033a0f0c211806b054e07c2018c20905f61a1401840518082386c021c15304120e34519401f8082082400f80230d0a01e40218ac1155e050c0288ab080f3007c0118685008208245928b6302862cd4028c58102f9010e00f80230d0a0104104804300a22dc40a1821d02f9014615886cd0d0a0104104880f0cd203cc59789eb014e050c16b8b1f0b722c9c10f87d303de05d409688f712ee2f6c354874f01b1010e01186850082014402181cd15d901461048b2f00de2b82021c80f0d9a0104706858f0b0201440708043167d014654680511549008e0428ada803f0824020885f105a202c01182dd1c8e007c55b8abb154e2abc33482b10a56149403c8a8903460e342cd80ab05ee17e45f08251140a0aa415687830fc6108a03cc58f016218ca00fc02305ba391c02080d115a22d74592801f15fe01e459a8581015605f203cc04104120dec16e8e4710be0cbc54d8fc30b1e05f407880790076066c210401f80820ebc2778b5b003e02ae2cd80aa803f0824020885f1536149400f8b3481a3008c36682dd208502ae10481a310be0e3429286d705c62f840a08ee4804701041048023034602ac0688aa88157010410480230346) (q (ReplayFast.packedGroup 6 0x83c0144003946608ac012866f0062004c1588c27000604b455780b11102172476d401395c22a340098aa88063309c558402596522a7c0098aba8043068c42b85250b360e34315804f047e108a00ec1a310ae14942cd838d118e18ac02786270a2a1a6c7524009800201bc2024003953a309c5444001804e057401c8001036a000401c815d00e600c40e586a1005619e400185c90ff616040d9400384562b2458f8b0b13d62b8406182b10c2609f407583a911da04840dc8e7d00b1000601c815d00122b6c5978af300020424552400180122b6c018815d045600e45798b2f167e0004199802b00e61b4c350840502762dc40018601118d000e05982b10b0201442e48a0b0006251c7258dbb01ae117429280df087a340c0be893b0cee246c72c81008007172415889530246000c00e400982ba11ec0008039006205740398405005604ec004401d8b9226d40e1802106de0252004c22b00561b4c3508679003a046c068801102ea02f406c80e50c260ac4292859b071a16fc02080630cea19dc0128009128e24ac08f843308ba084c06f8957087a3e6a00ec7fb03462184115857d021a087475688c70b7e1804038858113de2b2c158801d00d623dc4e2810702560d2c07e86e5039101c61158ac9163e0ac400e89c508ae1d04053870101fa1b940a2401d936a254c0918d5100071b84080400180720574018847b01da0004216808d039620ec03b8c4d0c26186430b8093021a27bc57c8acb163e007412681bf015e23e406e4001805610140398177007220ec018815d04561b4c00180b315b62cfc5978ac116122dc41b085810b9200044788051128e02bc29288c70c0236ec22e80df087a340c0be893b128619d448d88f301d204c2001c525118e166c1c686010b7e20ec115807702360344041801102ea02f4045815301b203940388063008223dc4a389c50cea19dc04f82c9000607aa03bcc4d021a01dc2c08af903822b2a03bcac903822bda01cc15d08f601dc01c80730056101436985250b36044c03d81a501c60f3c1ef84aa80ef057423d80ed02ba00e40468073006210140158525022601dc0ae802b00e61b4c01884050c7204940e5877f029901de4e289b500ee02e40ba90ea8173172484d407783a62b2201cc02b080a01cc43080b9018a0f1401f86d30a4a01dc01c813b09560f7c0b18a631fca20bc5fe4039880a00ac03980b902ba28cc018817b016600e456d40c58da6069205cc86103460ca42f780b900fe029205cc6d30c0a00ec35980a90a3a07ec23687b31df61cbc05c81b081872c2c4f580c515c101ce015807300561f6c11e87db020a05c203ac7db039501ce5b587db165e1a6459f403996122a943988b2e806300ac03984050186075c0188075033204bc0ac807f0da614942cd807b02321974397814f035609d41e780f7056a12d401c40f784be064a03ac5250b3601ec0788074806303dc1df803081ef2184369860501ee068408e40f790c21b4c30280f7023b1cbc3d987b50a46190207bc86102aa0de40ce818a80eb1b4c03a8180818700ac0618b3f0bae3bba061c02b19be01cc202802b0f0a066c0ea80d30022020c0a88359027e181c69c80c3056604cc08e879b07ea09cc45e80f71a6e033207bc0110c7203b43ed8195017a05d407b41d5880a01cc0cd802b0efe07540ebc49d0055075607686d30c7214943ed814d0e36011a0a6c4830002244c4e287fb012608741d2879b07ea34e43a98133052e05343a08a0f1d4d066e01588610da6149407882830076066c0ac866102aa06ac3978ee482ef2184369861502ed060e158818280e70574046815d00e608f40ea810598da175c7dd4073880a0414039815d02f501ce43088c703460e340ab8159035601cc01d41719c9a2aba082c15d011a0574202802b0a4a1b640b881cb18461dfc01584830002244c4e287fb0afa28cc04983a50c0e34e41f986010e820a5c08c810482e305c405b81751c1a1b1c0454171805605c46118001090505c64308525138a1fec51988c7071a18040aa81ab020e1cbc3a085a0825704ac0b8830d049e185c083415d8fb600aa09dc6d30eb205dc38d813b0dee2824848869f174e05720eac2191615074e05e800115ed073e57a8b0100a62aaa0e6c6190059000e0018c4880e3000c038405d800601720e4c0030391017e00181e480b7000c02f401f803e016a0b6c00302d90096001802482cb000c0b24161803e05820e5c01f171d00be001802e800f007c003401d803e0072095c00302550476001811c8387000c15d413f800604fa073c00301cd06f600183068377000c2a741b3803e088a0b8c00302e106b600f81ca8187000c06141a980060bf20d3c01f08c5067e00f90728323007c157418f803e2f120c6c01f071105fe00f8a7882fb000c78f4179803e075a0bac01f1b6d054e00f8e1882a3007c6f1414580063dba0a0c003097904e60018712826b007c5d74133800630fa096c003118904a6001889a8247000c4aa4121800631f208dc01f140d041e00188308207000c2d3410180061692072c01f16dd0386001883481b7007c43140d9803e2bc2069c01f1635034600f8ad8819b007c55140bd803e2cb205bc01f16d102ce00f8b768157007c5b040a18006205a04bc00310310256001881c8117007c55f4083803e2c1a036c71709c5) (ReplayFast.packedGroup 6 0x4421b802303be009c00082fb0dae14942cd80f1034a058c249819901c6061c1ce810b0cba02ec2df84690d623a7c3a081ad1a510046004800104b6002c00e80231f6a077c3ef8011063a160c589401d8012003c00582fb004200bc0ed803f00020074014807f078a026c3218037088e11a407a4021801e002c01080ef008d0086004825b0042022c2c180aa8043001c007800b005e00ac028859d007e000412d8021014626e404d8949019e160c0478aae805f03bc007c00f0016001c01680010fba08b2016cfb50b020894049402381a60c740454011955a2ad41f48aae801f003c005801100370334190808a8023003c041800b05f6000407680b3016e046c013803500120b7404580ab0cce006c3ef81a3118e0e3402680bd002205d40cf86010b7e05bc011894712ee18440178e8903da033c05f81b102d202b4728810280470014013893d12a6048c76d8139057e0af405a401b9f5e008a007c0010016006c029800100aa00b43ef822b0346218400582fb004e1434004838d0c023ebc2df805d16d6282c5848ac1167e2d8c59786670b0205bc01d804f096e01641b2836302da09144a3805b005e25ac00740598b02199c013809500f226e44d9896f1292246c0dd8ee71f4600bc0d4404f8002068c1018161018206c416d80cf038e392c603868a8077000400582fb007616041c685bf0346218428686010b3600241d680270e0206b438b871500b205b438784d1128e28dc22e80df0f3a1bda01dc38d0346218428685ef046e027401d804f1f61017600087df071a16fc0048faf03462184286860100160bec115802700c61a546a880fd007a26e44d98491182e246c070839d00ba1084044812900c2358a031c5bf10c20bec0d18701035a0164268806108420f1412b86f680c30d5c69387410ded016600087df0406190c0b083c301821cec10282da80ab0004005801b00160bec016804d00a700240038a330459014655b83211535013600083ad10c2068c2f7804b0cc2053c0d582030552031a025c15703e101265198694808f2b041908aa48083006c005402d8012019a015cab506422a6200dc0351c69002e00580750035008e0c786948037002c0794019982a18c2006c001064a006c0db822e8017003400c800d0015006e0008325036e0f0c04d82f12146298c0fd803b006e061409e400d801a101400d82a10002006c011800700561c043ee80270ff6024c086803d005a3d444dc88f919ca15ac1d3402d804e024c01e8f7d206100ae003847b001a101400d8047000e008c21685250dae166c004802b085a009c03487fb01260434016803d0b7e225413d8e2d052e3414694402b8056100c44a89b31c5a305c6ea83a6805b0034049810d005a19740cc86050f6e0a5c13d803d8afe2bda016c1590c0a1edc14b827b0905008e003802308f500ae0d385c90421008e000800d0036101429286d7004e166c19381a502c601f40cc803301c60e746b9810b0cba02ec2df846900f63a7c35880690e8222546948e2c803700040068405004600d4430801b08f500a636b860507fe364c09a82a70552018401d84db0585008e202800d10c2006c077847a8043000400e80ef0b3a06f403485bf004600fc051809b14c60f5c0ad401d80021b5c19281631d3e03c40d28469006e026a009c001028e00d2006c22100131f7400040078fbe0002002c2c10003001c0028e4900020622003c0051c920572002c021000a00740684005800a19340028001003a2b5c565800d0d9e02643ed8ad1002608a40d1800d00022b5c4ee80071c8e0bec0048ac518ae3ee405280ff03f63f0477d8453093e4492004c00700260bec72380290c2614c4386853b0d9e009c09b802b132e271407380091baa021c48f802d137226cc4b7891b007200c601885cf022a040a01cc04b03a100c612385cd028201740a28117020100b600080f9012e173407d402b800e004c17d8e4700521c3429d86cf0c7200044b689b50ad203e42e785cd048e01341178937124613842888d8b051e082c6ea89c10f2500a60a5822f02ae146428b402587660732002c007000a000400c40239b3a02842e48b228043024400ec001000e1a1400c800480270004118816b15ad001e00980070d0a2b4a003c01d019200040bf80070fb62b2c3618098803b1a14009c201000f00045b3800715ad002630e83b30059001e3428334800300047248001000e391c0778228800f000400386850109001e0008229000239240038acb15a6000400686c700121f6c04c4009801221840038acb15b600f400986010c26052c78e4013800e2b4401e800100122b6c06880271c8e0e3400985bf09ee42f2009c861009100260038ad304b6328c34a40078d0a0002001c3650b9e4272000c0270006101400382a10001001e01580750002122c00a8085000605740038eab0ff60dac08682b10011001e0ae80030002021400a848b000e1dfc75581cf05661fec004c21d215a19bc0298165155d000e0048001010a122c01584050006004406c8531003a02dc3b080650152079c22e8013019a06342c48110803b122c298885700aa0054072810f11ee007404581830199000e20280010286000a009c3931f4a0082001c4050012000404280150916057400e8a3300062cdc5938aeb153a2ae42e482b10162035465f8023040e))) (q (ReplayFast.packedGroup 4 0x540de825b1372252409385831561003e00480030026000401a825b0d7a000c4eb8066800700043ee800b001e000c008c473000e0112006c2251615000e00087dd000e003c23980030091001627c8aa08007000401a800f08e6001c670800f08e6001c021800f08e61a54002802100160bec11784e1003a0b740d180ed001e11cc00383e7004e15f4727803d0a3211ac00189b9137626cc4b7899b130e305c48d80191e2e00341158025049e0964480891d064600442c08b350e1a057c0dd86010cba007c011821d1d6e015c3a2805f0391008e000822f0eda33dc28484ad0946080c0f0401184563c5c00c8b25163e1c3401c861300623752006c5191c9e15f427080810c72009c025865d0b7e06ac0068011043a16046d7817300ad00462398aaf164a1c34594909f209e082c0ff400d8eda052450840038042002c17d822f003a001c28c803d001e393c2be84e10102068c31c8473004e345c0068003005227ac00889c7139225bc4cd8022805316040fa402380322abc592870d1aa21734124893512421e4c1058d8a8023000c78b8025065a0964592806d00210036025865d0b7e06f46a8870100190086003800f032207f40bc401d801e059a008c5691aa2000c2e68246801f003c0088b8d001500460008041001f0024005801d001e) (q (ReplayFast.packedGroup 3 0x145c68895001e1fea005c0030016001c7d780050d2a00b4110400f801e16047de400f955e1b34592400b80021b5c0d283cf0065001600087dd00060014005800106560dd42458c2d07823cf410281c505b610740608197002d002e0008003001610ac01a400b8002001400180db006a000419583750776107c0e29062800b0004001803501de10ac03340038016001421b80010fba0014005801100160014003800d00062e3417d8fb51ff61aec7d781a501e20f64249400580021f74001800b001e38d4002806f08e61a540038a32800b002c0078051000638d400d802b002606bc00240138002122c2e18c63019e) (ReplayFast.packedGroup 2 0x9000a001c519821b000e001451984770006003c00280031fca418c00080cb040a0042002c005001600242394005800e00140098ffb0019004e0028fb511290036006889480030c94000401185b60002007c3750001002e004800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2436922 : (runProg 6 (evenMask 217) (s2436922,get4 s2436922 0) p2436922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h100 h107 h122 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2436922 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z3106 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z947 u84 84),Z3930,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1618,Z2382⟩,⟨⟨(R u71 Z313 71),Z3337,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),Z4011,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1842 100),Z2548⟩,⟨⟨Z564,Z3581,Z564,Z564⟩,⟨Z1378,Z4084,Z1378,Z1378⟩,(R u71 Z2000 71),Z2753⟩,⟨⟨(R u71 Z727 71),Z3795,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,(R u60 Z2226 60),Z2857⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 Z3195 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1025 u5 5),Z3953,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,Z2410⟩,⟨⟨(R u1 Z383 1),Z3413,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1186,Z4028,Z1186,Z1186⟩,Z1880,Z2594⟩,⟨⟨Z609,Z3635,Z609,Z609⟩,⟨(R u60 Z1395 60),Z4114,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u100 Z2049 100),Z2783⟩,⟨⟨Z781,Z3835,Z781,Z781⟩,Z1536,Z2280,Z2894⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3247,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1057,Z3971,Z1057,Z1057⟩,Z1701,(R Z2456 u64 64)⟩,⟨⟨Z459,Z3472,Z459,Z459⟩,⟨Z1269,(R Z4047 u84 84),Z1269,Z1269⟩,(R u6 Z1918 6),Z2651⟩,⟨⟨(R u6 Z647 6),Z3713,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1453,Z4132,Z1453,Z1453⟩,Z2124,Z2806⟩,⟨⟨(R u65 Z824 65),Z3880,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1564,Z2330,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3310,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1099 70),Z3993,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,Z2485⟩,⟨⟨Z503,Z3524,Z503,Z503⟩,⟨Z1334,Z4066,Z1334,Z1334⟩,Z1958,Z2706⟩,⟨⟨(R u7 Z688 7),Z3758,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1488,Z4151,Z1488,Z1488⟩,(R u122 Z2163 122),Z2837⟩,⟨⟨(R Z894 u84 84),Z3909,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1584,Z2357,(R (R u122 Z2998 122) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3116 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z956,Z3936,Z956,Z956⟩,Z1622,Z2388⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3373,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1148 71),(R Z4015 u84 84),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1848 100),(R Z2562 u58 58)⟩,⟨⟨Z575,Z3596,Z575,Z575⟩,⟨(R u60 Z1382 60),Z4089,(R u60 Z1382 60),(R u60 Z1382 60)⟩,Z2005,Z2761⟩,⟨⟨Z739,Z3810,Z739,Z739⟩,Z1519,(R u60 Z2233 60),Z2871⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z3203 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1034,(R Z3959 u107 107),Z1034,Z1034⟩,(R u1 Z1644 1),Z2418⟩,⟨⟨(R u65 Z405 65),Z3424,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1204,(R Z4033 u84 84),Z1204,Z1204⟩,Z1886,Z2618⟩,⟨⟨Z616,Z3645,Z616,Z616⟩,⟨Z1407,Z4118,Z1407,Z1407⟩,(R u57 Z2067 57),Z2787⟩,⟨⟨Z789,Z3841,Z789,Z789⟩,Z1541,Z2301,Z2900⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3260 u123 123) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1069 6),Z3977,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1721 100),Z2462⟩,⟨⟨Z468,Z3491,Z468,Z468⟩,⟨Z1280,Z4052,Z1280,Z1280⟩,(R u6 Z1924 6),(R u60 Z2658 60)⟩,⟨⟨(R u6 Z653 6),Z3719,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1462,Z4136,Z1462,Z1462⟩,(R Z2138 u58 58),Z2814⟩,⟨⟨Z847,Z3884,Z847,Z847⟩,Z1569,Z2335,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3316 u124 124),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1105,Z3997,Z1105,Z1105⟩,(R u100 Z1775 100),(R u57 Z2493 57)⟩,⟨⟨(R Z525 u107 107),Z3563,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1347,Z4070,Z1347,Z1347⟩,(R u7 Z1968 7),Z2721⟩,⟨⟨(R u7 Z697 7),Z3763,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1493,Z4156,Z1493,Z1493⟩,Z2175,Z2841⟩,⟨⟨Z902,Z3914,Z902,Z902⟩,Z1588,Z2361,(R u60 (R u57 Z3003 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3123 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,Z3944,Z972,Z972⟩,Z1626,Z2393⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3380,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1155 71),Z4019,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1852,(R Z2567 u58 58)⟩,⟨⟨Z579,Z3614,Z579,Z579⟩,⟨Z1386,Z4094,Z1386,Z1386⟩,(R Z2033 u36 36),Z2767⟩,⟨⟨Z758,Z3823,Z758,Z758⟩,Z1528,(R u60 Z2242 60),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3232 u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,Z3963,Z1041,Z1041⟩,(R u1 Z1655 1),(R Z2430 u107 107)⟩,⟨⟨Z437,Z3432,Z437,Z437⟩,⟨(R u57 Z1220 57),(R (R Z4038 u84 84) u107 107),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1895,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z625,Z3668,Z625,Z625⟩,⟨(R (R Z1427 u84 84) u124 124),(R Z4123 u107 107),(R (R Z1427 u84 84) u124 124),(R (R Z1427 u84 84) u124 124)⟩,(R u57 Z2076 57),Z2792⟩,⟨⟨(R u1 Z798 1),Z3868,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1549,Z2311,Z2904⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3293,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1076 6),(R Z3982 u84 84),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,Z2467⟩,⟨⟨Z478,Z3509,Z478,Z478⟩,⟨(R Z1294 u58 58),Z4056,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1940 70),(R Z2670 u36 36)⟩,⟨⟨(R u70 Z668 70),Z3732,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1478 u125 125),Z4141,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2143 u58 58),Z2820⟩,⟨⟨Z858,Z3898,Z858,Z858⟩,Z1573,Z2341,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3320,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1118 7),Z4001,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1826 100),(R u57 Z2502 57)⟩,⟨⟨Z540,Z3569,Z540,Z540⟩,⟨(R (R Z1370 u89 89) u123 123),Z4075,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1977 7),Z2730⟩,⟨⟨(R u7 Z704 7),Z3780,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1500,Z4161,Z1500,Z1500⟩,Z2185,Z2846⟩,⟨⟨Z913,(R Z3920 u107 107),Z913,Z913⟩,Z1608,Z2366,(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3180 u58 58) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z3948,Z1004,Z1004⟩,Z1630,Z2398⟩,⟨⟨(R u1 Z373 1),Z3386,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1170,Z4024,Z1170,Z1170⟩,Z1869,(R u122 Z2582 122)⟩,⟨⟨Z599,Z3619,Z599,Z599⟩,⟨(R u60 Z1390 60),Z4098,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R u100 Z2042 100),Z2776⟩,⟨⟨Z772,Z3828,Z772,Z772⟩,Z1532,(R u100 Z2264 100),Z2889⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3236 u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1051 u69 69),Z3967,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),Z2435⟩,⟨⟨Z448,Z3445,Z448,Z448⟩,⟨(R u57 Z1229 57),(R Z4042 u84 84),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1909 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z635 6),Z3696,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1439,(R Z4127 u107 107),Z1439,Z1439⟩,(R u57 Z2083 57),Z2801⟩,⟨⟨(R u1 Z808 1),Z3876,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1555,(R Z2326 u125 125),Z2909⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3300,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1091 70),Z3987,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,Z2480⟩,⟨⟨Z493,Z3517,Z493,Z493⟩,⟨(R u122 Z1315 122),Z4061,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u70 Z1949 70),(R u100 Z2685 100)⟩,⟨⟨(R u70 Z677 70),Z3739,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1482,Z4146,Z1482,Z1482⟩,(R u122 Z2159 122),Z2833⟩,⟨⟨Z868,(R Z3905 u84 84),Z868,Z868⟩,Z1579,Z2346,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3328,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1126 7),Z4005,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1837 100),Z2541⟩,⟨⟨Z555,Z3575,Z555,Z555⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4080 u107 107),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1993 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3787,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,Z2195,Z2853⟩,⟨⟨Z937,Z3926,Z937,Z937⟩,(R Z1613 u64 64),Z2371,(R (R (R u60 (R Z3074 u58 58) 60) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z3110 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z952,Z3931,Z952,Z952⟩,Z1619,Z2383⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3339,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1142 71),Z4012,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1844 100),Z2553⟩,⟨⟨Z567,Z3589,Z567,Z567⟩,⟨(R u60 Z1379 60),Z4085,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u71 Z2002 71),Z2754⟩,⟨⟨(R u71 Z729 71),Z3801,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2227,Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 Z3196 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1027 u5 5),Z3954,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,Z2411⟩,⟨⟨(R u1 Z386 1),Z3415,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1191,Z4030,Z1191,Z1191⟩,Z1881,Z2604⟩,⟨⟨Z610,Z3641,Z610,Z610⟩,⟨Z1396,Z4115,Z1396,Z1396⟩,Z2051,Z2784⟩,⟨⟨Z784,Z3837,Z784,Z784⟩,Z1537,Z2283,Z2895⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3257,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1060 6),Z3972,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1715 u36 36),(R Z2458 u64 64)⟩,⟨⟨Z460,Z3473,Z460,Z460⟩,⟨Z1272,Z4048,Z1272,Z1272⟩,(R u6 Z1920 6),(R u60 Z2652 60)⟩,⟨⟨(R u6 Z648 6),Z3715,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1454,Z4133,Z1454,Z1454⟩,Z2128,Z2807⟩,⟨⟨(R u65 Z830 65),Z3881,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1565,Z2332,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3311 u124 124),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1100 70),Z3994,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1768 u36 36),Z2486⟩,⟨⟨Z506,Z3545,Z506,Z506⟩,⟨Z1344,(R Z4067 u107 107),Z1344,Z1344⟩,(R u7 Z1962 7),Z2707⟩,⟨⟨(R u7 Z691 7),Z3759,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1490,Z4152,Z1490,Z1490⟩,(R Z2165 u105 105),Z2838⟩,⟨⟨(R Z895 u84 84),Z3910,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1585,Z2358,(R u60 (R u57 Z3000 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3117 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z962,Z3937,Z962,Z962⟩,Z1623,Z2389⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3375,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1150 71),Z4016,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1849 100),(R Z2563 u58 58)⟩,⟨⟨Z576,Z3598,Z576,Z576⟩,⟨Z1383,Z4091,Z1383,Z1383⟩,Z2011,Z2762⟩,⟨⟨Z745,Z3816,Z745,Z745⟩,Z1520,(R u60 Z2235 60),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3208 u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1035,(R Z3960 u107 107),Z1035,Z1035⟩,(R u1 Z1647 1),Z2422⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3425,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1210 u84 84),(R Z4034 u84 84),(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1889,Z2620⟩,⟨⟨Z618,Z3651,Z618,Z618⟩,⟨Z1413,Z4119,Z1413,Z1413⟩,(R u57 Z2070 57),Z2788⟩,⟨⟨Z790,Z3854,Z790,Z790⟩,Z1543,Z2302,Z2901⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3261 u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1071 6),Z3978,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1722 100),Z2463⟩,⟨⟨Z469,Z3495,Z469,Z469⟩,⟨(R Z1291 u58 58),(R Z4053 u107 107),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1925 6),Z2660⟩,⟨⟨(R u70 Z661 70),Z3721,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1468,Z4138,Z1468,Z1468⟩,(R Z2140 u58 58),Z2815⟩,⟨⟨Z849,Z3885,Z849,Z849⟩,Z1570,Z2336,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3317,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1110,Z3998,Z1110,Z1110⟩,(R u100 Z1778 100),(R u57 Z2496 57)⟩,⟨⟨(R Z526 u107 107),Z3564,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1353,Z4071,Z1353,Z1353⟩,(R u7 Z1971 7),Z2722⟩,⟨⟨(R u7 Z700 7),Z3775,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1494,Z4157,Z1494,Z1494⟩,Z2177,Z2843⟩,⟨⟨Z903,Z3917,Z903,Z903⟩,Z1589,Z2362,(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3124 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R Z3945 u84 84),Z973,Z973⟩,Z1627,Z2394⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3382,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1156 71),Z4021,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1854,(R u122 Z2578 122)⟩,⟨⟨Z580,Z3615,Z580,Z580⟩,⟨Z1387,Z4095,Z1387,Z1387⟩,(R Z2034 u36 36),Z2768⟩,⟨⟨Z760,Z3824,Z760,Z760⟩,Z1529,(R Z2245 u36 36),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3233 u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1043,Z3964,Z1043,Z1043⟩,(R u1 Z1656 1),(R Z2431 u107 107)⟩,⟨⟨Z440,Z3437,Z440,Z440⟩,⟨(R u57 Z1223 57),(R Z4039 u84 84),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1900 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3670,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1428,(R Z4124 u107 107),Z1428,Z1428⟩,(R u57 Z2078 57),Z2793⟩,⟨⟨(R u1 Z802 1),Z3873,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1550,Z2317,Z2906⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3294,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1077 6),Z3983,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1730 100),Z2470⟩,⟨⟨Z481,Z3510,Z481,Z481⟩,⟨(R Z1295 u58 58),Z4057,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1941 70),Z2674⟩,⟨⟨(R u70 Z673 70),Z3733,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4142,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2154,Z2821⟩,⟨⟨Z860,Z3901,Z860,Z860⟩,Z1575,Z2342,(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3321,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1120 7),Z4002,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1828 100),(R u57 Z2503 57)⟩,⟨⟨Z545,Z3570,Z545,Z545⟩,⟨(R (R Z1371 u89 89) u123 123),Z4076,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1978 7),Z2736⟩,⟨⟨(R u7 Z706 7),Z3783,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1505,Z4163,Z1505,Z1505⟩,Z2191,Z2847⟩,⟨⟨Z919,Z3922,Z919,Z919⟩,(R Z1609 u64 64),Z2367,(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3181 u58 58) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1013,Z3949,Z1013,Z1013⟩,Z1632,Z2399⟩,⟨⟨(R u1 Z376 1),Z3388,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1174,Z4025,Z1174,Z1174⟩,(R Z1874 u5 5),Z2583⟩,⟨⟨(R Z601 u5 5),Z3620,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u60 Z1391 60),Z4100,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u100 Z2043 100),Z2780⟩,⟨⟨Z775,Z3829,Z775,Z775⟩,Z1533,(R u100 Z2267 100),Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3237,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1053 u69 69),Z3968,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2436⟩,⟨⟨Z450,Z3446,Z450,Z450⟩,⟨(R u57 Z1231 57),(R Z4043 u84 84),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1912 6),Z2647⟩,⟨⟨(R u6 Z638 6),Z3707,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1440,(R Z4128 u107 107),Z1440,Z1440⟩,Z2117,Z2803⟩,⟨⟨(R u1 Z811 1),Z3877,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1561,(R (R Z2327 u105 105) u125 125),Z2910⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3304,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1093 70),Z3988,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1744,Z2482⟩,⟨⟨Z495,Z3519,Z495,Z495⟩,⟨(R Z1316 u89 89),Z4062,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1950 70),(R (R Z2695 u84 84) u124 124)⟩,⟨⟨(R u70 Z679 70),Z3746,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1485,Z4147,Z1485,Z1485⟩,(R u122 Z2160 122),Z2834⟩,⟨⟨Z876,(R Z3906 u84 84),Z876,Z876⟩,Z1581,Z2348,(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3331,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1127 7),Z4006,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1838 100),Z2542⟩,⟨⟨Z556,Z3577,Z556,Z556⟩,⟨Z1375,Z4081,Z1375,Z1375⟩,(R u71 Z1994 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3789,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,Z2196,Z2854⟩,⟨⟨Z939,Z3927,Z939,Z939⟩,Z1615,Z2379,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3111 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z953,Z3932,Z953,Z953⟩,Z1620,Z2385⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3341,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1144 71),Z4013,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1846 100),Z2554⟩,⟨⟨Z568,Z3591,Z568,Z568⟩,⟨Z1380,Z4086,Z1380,Z1380⟩,(R u71 Z2003 71),Z2755⟩,⟨⟨(R u71 Z730 71),Z3803,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,(R u60 Z2229 60),Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u122 Z3201 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1031,Z3957,Z1031,Z1031⟩,Z1638,Z2412⟩,⟨⟨(R u65 Z396 65),Z3417,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1193,Z4031,Z1193,Z1193⟩,Z1883,Z2615⟩,⟨⟨Z612,Z3642,Z612,Z612⟩,⟨Z1402,Z4116,Z1402,Z1402⟩,(R u100 Z2054 100),Z2785⟩,⟨⟨Z786,Z3839,Z786,Z786⟩,Z1538,Z2297,Z2896⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3258 u123 123) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1063 6),Z3975,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1716 u36 36),(R Z2460 u64 64)⟩,⟨⟨Z463,Z3486,Z463,Z463⟩,⟨Z1274,Z4049,Z1274,Z1274⟩,(R u6 Z1921 6),Z2654⟩,⟨⟨(R u6 Z650 6),Z3716,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1456,Z4134,Z1456,Z1456⟩,Z2130,Z2808⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3882,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1566,Z2333,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3312 u124 124),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1102 70),(R Z3995 u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1769 u36 36),Z2487⟩,⟨⟨Z512,Z3546,Z512,Z512⟩,⟨Z1345,Z4068,Z1345,Z1345⟩,(R u7 Z1965 7),Z2712⟩,⟨⟨(R u7 Z694 7),Z3760,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1491,Z4153,Z1491,Z1491⟩,Z2171,Z2839⟩,⟨⟨(R Z897 u84 84),Z3912,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1586,Z2359,(R u60 (R u57 Z3001 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3118 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z964,Z3938,Z964,Z964⟩,Z1624,Z2390⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3376,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1152 71),Z4017,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1850 100),(R Z2565 u58 58)⟩,⟨⟨Z577,Z3611,Z577,Z577⟩,⟨(R u60 Z1384 60),(R Z4092 u107 107),(R u60 Z1384 60),(R u60 Z1384 60)⟩,Z2019,Z2764⟩,⟨⟨Z751,Z3817,Z751,Z751⟩,Z1522,Z2236,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3211,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1037,Z3961,Z1037,Z1037⟩,(R u1 Z1650 1),Z2424⟩,⟨⟨Z421,Z3427,Z421,Z421⟩,⟨(R Z1212 u84 84),(R Z4035 u84 84),(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1890,Z2627⟩,⟨⟨Z619,Z3661,Z619,Z619⟩,⟨(R (R Z1423 u84 84) u124 124),Z4121,(R (R Z1423 u84 84) u124 124),(R (R Z1423 u84 84) u124 124)⟩,(R u57 Z2072 57),Z2790⟩,⟨⟨Z792,Z3861,Z792,Z792⟩,Z1544,Z2304,Z2902⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1073 6),Z3980,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,Z2464⟩,⟨⟨Z472,Z3498,Z472,Z472⟩,⟨(R Z1292 u58 58),Z4054,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1935 70),(R u60 Z2662 60)⟩,⟨⟨(R u70 Z664 70),Z3722,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4139,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R Z2141 u58 58),Z2817⟩,⟨⟨Z854,Z3886,Z854,Z854⟩,Z1571,Z2337,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3318,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1113 7),Z3999,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1784,(R u57 Z2497 57)⟩,⟨⟨Z527,Z3566,Z527,Z527⟩,⟨Z1354,Z4072,Z1354,Z1354⟩,(R u7 Z1974 7),Z2726⟩,⟨⟨(R u7 Z701 7),Z3776,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1497,Z4158,Z1497,Z1497⟩,Z2179,Z2844⟩,⟨⟨Z905,Z3918,Z905,Z905⟩,Z1593,Z2363,(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3158,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R Z3946 u84 84),Z976,Z976⟩,Z1628,Z2395⟩,⟨⟨Z368,Z3384,Z368,Z368⟩,⟨Z1158,(R Z4022 u107 107),Z1158,Z1158⟩,Z1860,Z2580⟩,⟨⟨Z590,Z3616,Z590,Z590⟩,⟨(R u60 Z1388 60),Z4096,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u100 Z2038 100),Z2770⟩,⟨⟨Z761,Z3826,Z761,Z761⟩,Z1530,(R u100 Z2260 100),Z2887⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3234 u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1045,Z3965,Z1045,Z1045⟩,(R u65 Z1670 65),(R Z2433 u107 107)⟩,⟨⟨Z442,Z3441,Z442,Z442⟩,⟨(R u57 Z1225 57),(R Z4040 u84 84),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1901 u69 69),(R Z2643 u113 113)⟩,⟨⟨(R Z628 u69 69),Z3689,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1433,(R Z4125 u107 107),Z1433,Z1433⟩,(R u57 Z2080 57),Z2794⟩,⟨⟨(R u1 Z804 1),Z3874,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1552,(R (R Z2323 u105 105) u125 125),Z2907⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3298,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1086 70),Z3984,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1731 100),Z2471⟩,⟨⟨Z484,Z3512,Z484,Z484⟩,⟨Z1312,Z4058,Z1312,Z1312⟩,(R u70 Z1944 70),(R u100 Z2676 100)⟩,⟨⟨(R u70 Z674 70),Z3735,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4143,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u122 Z2155 122),Z2824⟩,⟨⟨Z863,Z3902,Z863,Z863⟩,Z1576,Z2343,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3323,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1122 7),Z4003,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1829 100),(R u57 Z2505 57)⟩,⟨⟨Z550,Z3572,Z550,Z550⟩,⟨(R (R Z1372 u89 89) u123 123),Z4077,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1988 71),Z2742⟩,⟨⟨(R u71 Z714 71),Z3784,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1508,Z4164,Z1508,Z1508⟩,Z2193,Z2849⟩,⟨⟨Z921,Z3924,Z921,Z921⟩,(R Z1610 u64 64),Z2368,(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3183 u58 58),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1019,Z3950,Z1019,Z1019⟩,Z1634,Z2401⟩,⟨⟨(R u1 Z379 1),Z3390,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1181,Z4026,Z1181,Z1181⟩,(R Z1875 u5 5),(R u122 Z2584 122)⟩,⟨⟨(R Z602 u5 5),Z3632,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u60 Z1393 60),Z4101,(R u60 Z1393 60),(R u60 Z1393 60)⟩,Z2045,Z2781⟩,⟨⟨Z777,Z3830,Z777,Z777⟩,Z1534,(R (R Z2272 u107 107) u124 124),Z2892⟩⟩,⟨⟨⟨Z141,Z3245,Z141,Z141⟩,⟨(R Z1054 u69 69),Z3969,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,Z2437⟩,⟨⟨Z451,Z3469,Z451,Z451⟩,⟨(R u57 Z1234 57),(R Z4044 u84 84),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1914 6),Z2648⟩,⟨⟨(R u6 Z642 6),Z3708,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1450,(R Z4130 u107 107),Z1450,Z1450⟩,Z2121,Z2804⟩,⟨⟨Z814,Z3878,Z814,Z814⟩,Z1562,(R (R Z2328 u105 105) u125 125),Z2911⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3305,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),Z3989,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2483⟩,⟨⟨Z496,Z3521,Z496,Z496⟩,⟨Z1322,Z4063,Z1322,Z1322⟩,(R u70 Z1951 70),Z2700⟩,⟨⟨Z682,Z3756,Z682,Z682⟩,⟨Z1486,Z4148,Z1486,Z1486⟩,Z2161,Z2835⟩,⟨⟨Z878,Z3907,Z878,Z878⟩,Z1582,Z2351,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3333,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1129 7),Z4007,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1839 100),Z2545⟩,⟨⟨Z559,Z3578,Z559,Z559⟩,⟨Z1376,Z4082,Z1376,Z1376⟩,(R u71 Z1997 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3791,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2223,Z2855⟩,⟨⟨Z942,Z3928,Z942,Z942⟩,Z1616,Z2380,(R (R u60 (R Z3076 u58 58) 60) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3112 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z955,Z3935,Z955,Z955⟩,Z1621,Z2387⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3372,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1146 71),Z4014,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1847 100),Z2557⟩,⟨⟨Z574,Z3593,Z574,Z574⟩,⟨Z1381,Z4088,Z1381,Z1381⟩,(R u71 Z2004 71),Z2758⟩,⟨⟨(R u71 Z732 71),Z3806,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1518,Z2230,Z2865⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 Z3202 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1032,Z3958,Z1032,Z1032⟩,Z1639,Z2416⟩,⟨⟨(R u65 Z399 65),Z3422,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1198,(R Z4032 u84 84),Z1198,Z1198⟩,Z1884,Z2616⟩,⟨⟨Z613,Z3644,Z613,Z613⟩,⟨Z1404,Z4117,Z1404,Z1404⟩,Z2061,Z2786⟩,⟨⟨Z787,Z3840,Z787,Z787⟩,Z1540,Z2299,Z2897⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3259 u123 123) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1067 6),Z3976,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1720 100),(R Z2461 u64 64)⟩,⟨⟨Z466,Z3488,Z466,Z466⟩,⟨Z1275,Z4050,Z1275,Z1275⟩,(R u6 Z1923 6),(R u60 Z2656 60)⟩,⟨⟨(R u6 Z651 6),Z3718,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1457,Z4135,Z1457,Z1457⟩,Z2132,Z2811⟩,⟨⟨Z845,Z3883,Z845,Z845⟩,Z1567,Z2334,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3313 u124 124),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1103 70),(R Z3996 u107 107),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1773 100),(R u57 Z2490 57)⟩,⟨⟨(R Z522 u107 107),Z3550,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1346,Z4069,Z1346,Z1346⟩,(R u7 Z1967 7),Z2719⟩,⟨⟨(R u7 Z695 7),Z3762,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1492,Z4154,Z1492,Z1492⟩,Z2172,Z2840⟩,⟨⟨Z898,Z3913,Z898,Z898⟩,Z1587,Z2360,(R u60 (R u57 Z3002 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3122 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z3942,Z967,Z967⟩,Z1625,Z2392⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3378,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1153 71),Z4018,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1851 100),(R Z2566 u58 58)⟩,⟨⟨Z578,Z3613,Z578,Z578⟩,⟨(R u60 Z1385 60),Z4093,(R u60 Z1385 60),(R u60 Z1385 60)⟩,Z2025,Z2766⟩,⟨⟨Z755,Z3818,Z755,Z755⟩,Z1523,(R u60 Z2239 60),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3231,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1039,Z3962,Z1039,Z1039⟩,(R u1 Z1653 1),(R Z2429 u107 107)⟩,⟨⟨Z431,Z3428,Z431,Z431⟩,⟨(R Z1214 u84 84),(R Z4037 u84 84),(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1892,Z2639⟩,⟨⟨Z622,Z3663,Z622,Z622⟩,⟨(R (R Z1425 u84 84) u124 124),Z4122,(R (R Z1425 u84 84) u124 124),(R (R Z1425 u84 84) u124 124)⟩,(R u57 Z2074 57),Z2791⟩,⟨⟨(R u1 Z795 1),Z3866,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1547,Z2306,Z2903⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3292,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1074 6),(R Z3981 u84 84),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,Z2465⟩,⟨⟨Z474,Z3500,Z474,Z474⟩,⟨(R Z1293 u58 58),Z4055,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1938 70),(R u60 Z2665 60)⟩,⟨⟨(R u70 Z667 70),Z3725,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4140,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2142 u58 58),Z2819⟩,⟨⟨Z856,Z3897,Z856,Z856⟩,Z1572,Z2339,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3319,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1116 7),Z4000,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1798 u107 107),(R u57 Z2499 57)⟩,⟨⟨Z531,Z3568,Z531,Z531⟩,⟨Z1365,Z4073,Z1365,Z1365⟩,(R u7 Z1976 7),Z2729⟩,⟨⟨(R u7 Z703 7),Z3778,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1499,Z4160,Z1499,Z1499⟩,Z2181,Z2845⟩,⟨⟨Z907,(R Z3919 u107 107),Z907,Z907⟩,Z1599,Z2365,(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3179 u58 58) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,Z3947,Z977,Z977⟩,Z1629,Z2396⟩,⟨⟨(R u1 Z370 1),Z3385,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1163,Z4023,Z1163,Z1163⟩,Z1866,(R u122 Z2581 122)⟩,⟨⟨Z596,Z3617,Z596,Z596⟩,⟨Z1389,Z4097,Z1389,Z1389⟩,Z2039,Z2771⟩,⟨⟨Z771,Z3827,Z771,Z771⟩,Z1531,Z2262,Z2888⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3235 u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1048,Z3966,Z1048,Z1048⟩,(R u65 Z1673 65),(R Z2434 u107 107)⟩,⟨⟨Z443,Z3443,Z443,Z443⟩,⟨(R u57 Z1226 57),(R Z4041 u84 84),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1905,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z633,Z3690,Z633,Z633⟩,⟨Z1434,(R Z4126 u107 107),Z1434,Z1434⟩,(R u57 Z2081 57),Z2800⟩,⟨⟨(R u1 Z806 1),Z3875,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1553,(R (R Z2325 u105 105) u125 125),Z2908⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3299,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1089 70),Z3986,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1733 100),Z2476⟩,⟨⟨Z490,Z3515,Z490,Z490⟩,⟨(R u122 Z1313 122),Z4059,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u70 Z1947 70),(R u100 Z2679 100)⟩,⟨⟨(R u70 Z676 70),Z3737,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1481,Z4145,Z1481,Z1481⟩,(R u122 Z2157 122),Z2829⟩,⟨⟨Z866,Z3904,Z866,Z866⟩,Z1578,Z2345,(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3327,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1124 7),Z4004,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1833 100),(R u57 Z2506 57)⟩,⟨⟨Z551,Z3574,Z551,Z551⟩,⟨(R Z1373 u123 123),Z4079,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1991 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3786,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1509,Z4167,Z1509,Z1509⟩,Z2194,Z2850⟩,⟨⟨Z935,Z3925,Z935,Z935⟩,(R Z1612 u64 64),Z2369,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3184 u58 58) u64 64),Z35,Z35⟩,⟨Z1022,Z3952,Z1022,Z1022⟩,Z1635,Z2404⟩,⟨⟨(R u1 Z382 1),Z3412,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1184,Z4027,Z1184,Z1184⟩,Z1879,(R Z2590 u113 113)⟩,⟨⟨Z607,Z3633,Z607,Z607⟩,⟨(R u60 Z1394 60),(R Z4113 u107 107),(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u100 Z2048 100),Z2782⟩,⟨⟨Z778,Z3833,Z778,Z778⟩,Z1535,Z2276,Z2893⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3246,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1056 u69 69),Z3970,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1698,Z2442⟩,⟨⟨Z454,Z3470,Z454,Z454⟩,⟨(R u57 Z1235 57),(R Z4046 u84 84),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1915 6),(R u60 Z2649 60)⟩,⟨⟨(R u6 Z644 6),Z3710,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1451,(R Z4131 u107 107),Z1451,Z1451⟩,Z2122,Z2805⟩,⟨⟨(R u65 Z821 65),Z3879,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1563,Z2329,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3306,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1097 70),Z3990,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,Z2484⟩,⟨⟨Z501,Z3522,Z501,Z501⟩,⟨Z1328,Z4064,Z1328,Z1328⟩,Z1952,Z2704⟩,⟨⟨Z686,Z3757,Z686,Z686⟩,⟨Z1487,Z4149,Z1487,Z1487⟩,(R u122 Z2162 122),Z2836⟩,⟨⟨(R Z892 u84 84),Z3908,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1583,Z2356,(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3335,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1130 7),Z4008,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1841 100),Z2547⟩,⟨⟨Z563,Z3579,Z563,Z563⟩,⟨Z1377,Z4083,Z1377,Z1377⟩,(R u71 Z1999 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3792,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,Z2224,Z2856⟩,⟨⟨(R Z945 u84 84),Z3929,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1617,Z2381,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2436922 ok2436922)
