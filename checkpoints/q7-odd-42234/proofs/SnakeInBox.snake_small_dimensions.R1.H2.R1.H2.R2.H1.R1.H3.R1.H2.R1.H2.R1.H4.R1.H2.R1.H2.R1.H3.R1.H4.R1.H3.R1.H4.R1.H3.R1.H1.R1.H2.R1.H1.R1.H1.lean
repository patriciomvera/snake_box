import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s1847690 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3211529) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 109963645616186) (lf 128104984289445) (lf 128104984289445)) (lf 14161584323) (lf 106390194929471084095537232)) (node (node (lf 1812111379) (lf 3342667) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 136354475212896) (lf 35737416605737) (lf 35737416605737)) (lf 12175256455500821782594) (lf 136904835899593)) (node (node (lf 1269787) (lf 14228168788) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 14698586323) (lf 140203907735787)) (node (node (lf 123708011454617) (lf 15704342545) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138589) (lf 999920078253867162) (lf 140754468831452))) (node (node (node (lf 1122437) (lf 3162395) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 125357211287616) (lf 129204361732267) (lf 129204361732267)) (lf 97926090784102505085681668) (lf 9445746397716005191840)) (node (node (lf 29139004497941) (lf 3440993) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 136355548954736) (lf 12148170915) (lf 12148170915)) (lf 6241755205) (lf 131407411765419)) (node (node (lf 981886983818403986) (lf 17046683653) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288604825) (lf 121510599237781) (lf 111225898279994892218925104)) (node (node (lf 15235080355) (lf 128653061865496) (lf 15235080355) (lf 15235080355)) (lf 69823350956091) (lf 53332555767837) (lf 70927023841377))) (node (node (node (lf 6198790635083801870468) (lf 3244331) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90673421238059478307651620) (lf 139651399532616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8412670172895966150788) (lf 130307766132963)) (node (node (lf 7822230220957885309060) (lf 3408241) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 99517816152213) (lf 6375989323) (lf 68727060930605)) (node (node (lf 14832378013) (lf 14630469639) (lf 14832378013) (lf 14832378013)) (lf 105015911276699) (lf 48934106505241) (lf 15168323762)) (node (node (lf 99517413499043) (lf 131952670539816) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 139103322218653) (lf 70926084087873))) (node (node (node (lf 1302663) (lf 3350935) (lf 1302663) (lf 1302663)) (node (lf 91277957943850287122169894) (lf 16107044950) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128106595147973) (lf 13208364209916567142438)) (node (node (lf 84628054252200188107210760) (lf 3473789) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 855785096552530070) (lf 53331750412361) (lf 139104127590573)) (node (node (lf 14966579355) (lf 12080021521) (lf 14966579355) (lf 14966579355)) (lf 35738221977629) (lf 1794139) (lf 140754200363192)) (node (node (lf 100616656707747) (lf 139650057355316) (lf 100616656707747) (lf 100616656707747)) (lf 106115691389105) (lf 52232909938767) (lf 141303956250817)))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (node (lf 8560081976655523119240) (lf 123157785346106) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235342531) (lf 106390194929471083827036192)) (node (node (lf 12013707411) (lf 3375445) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 128658162139236) (lf 106114751783085) (lf 106114751783085)) (lf 129207314784459) (lf 136905372803241)) (node (node (lf 10404224882845128286226) (lf 15033171973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974297) (lf 14698569875) (lf 140203773485263)) (node (node (lf 8265006124671624741008) (lf 92369177608216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100905971885) (lf 1810525) (lf 2089087))) (node (node (node (lf 73735) (lf 3408159) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 136352327729216) (lf 102816082649251) (lf 102816082649251)) (lf 117111478853827) (lf 15772459235)) (node (node (lf 117108257235091) (lf 3539297) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 139654620758136) (lf 12282388627) (lf 12282388627)) (lf 14832738507) (lf 1071986469458493610)) (node (node (lf 1946378261) (lf 11275395112) (lf 1946378261) (lf 1946378261)) (lf 7084382990303170461848) (lf 990910679573217428) (lf 132507192074449)) (node (node (lf 1351717) (lf 98967321215016) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 123709890978005) (lf 70927023743073))) (node (node (node (lf 368657) (lf 3375413) (lf 368657) (lf 368657)) (node (lf 15906218155) (lf 125358553464916) (lf 15906218155) (lf 15906218155)) (lf 56630151028807) (lf 125909316706469)) (node (node (lf 47830836387863) (lf 3506545) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163571348) (lf 14027448523) (lf 132507057873069)) (node (node (lf 8117414157133615939732) (lf 1106022) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221082) (lf 48933972287513) (lf 1040471)) (node (node (lf 125905692598437) (lf 102266661453876) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751483038) (lf 8265136760400524181660) (lf 141304359002305))) (node (node (node (lf 1695903) (lf 3506497) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 123159932829786) (lf 16040468655) (lf 16040468655)) (lf 119310502109321) (lf 57731273498665)) (node (node (lf 119307817394327) (lf 10201636888) (lf 119307817394327) (lf 119307817394327)) (lf 1515577) (lf 62128917192781) (lf 9298240007368015970476)) (node (node (lf 8191210140627843104918) (lf 12482723857) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 52232909840411) (lf 1153058409375531192)) (node (node (lf 819747502366670982) (lf 116560447045686) (lf 819747502366670982) (lf 819747502366670982)) (lf 106115557171377) (lf 140202833862875) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 131953878499386) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 141302345490649)) (node (node (lf 14161207443) (lf 3490133) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 15704342630) (lf 132504104607917) (lf 132504104607917)) (lf 129207314768067) (lf 61030211084363)) (node (node (lf 120407060603027) (lf 835589) (lf 120407060603027) (lf 120407060603027)) (lf 101717107875993) (lf 1531274456747122708) (lf 1080995317913600174)) (node (node (lf 2885984291) (lf 105563317338136) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401697948) (lf 53332555816989) (lf 140203773386943))) (node (node (node (lf 1122439) (lf 3227941) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 13422477384) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377182403) (lf 15772442787)) (node (node (lf 99516339658901) (lf 3457381) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 15906513101) (lf 62129722712165)) (node (node (lf 6241624093) (lf 12483354682) (lf 6241624093) (lf 6241624093)) (lf 1414164371881811994) (lf 1777753) (lf 9445818464107210014928)) (node (node (lf 55528357437477) (lf 109962437656616) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372703) (lf 121510733455565) (lf 70926889590881))) (node (node (node (lf 1679517) (lf 3506485) (lf 1679517) (lf 1679517)) (node (lf 12684992677) (lf 136353669906516) (lf 12684992677) (lf 12684992677)) (lf 109964519030918) (lf 130307497435301)) (node (node (lf 100615985504407) (lf 3424633) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 13893198023) (lf 139104127639757)) (node (node (lf 6375858207) (lf 16107233392) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 136904298930389) (lf 712759)) (node (node (lf 8412490009117514285188) (lf 12080300084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35737953509409) (lf 1826911) (lf 141304358904001))) (node (node (node (lf 270353) (lf 3342661) (lf 270353) (lf 270353)) (node (lf 12819226791) (lf 131956025983066) (lf 12819226791) (lf 12819226791)) (lf 8560226109437932765320) (lf 62129454227529)) (node (node (lf 119307280490633) (lf 12080685108) (lf 119307280490633) (lf 119307280490633)) (lf 35737953558569) (lf 114912858317001) (lf 62129856929895)) (node (node (lf 35736342732825) (lf 704529) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187741) (lf 122610379350227) (lf 1711438235534458940)) (node (node (lf 57727112241161) (lf 125356540198966) (lf 57727112241161) (lf 57727112241161)) (lf 9445602264933595545760) (lf 140202699612367) (lf 3326211)))) (node (node (node (node (lf 73733) (lf 3408153) (lf 73733) (lf 73733)) (node (lf 58827831861283) (lf 116561118134336) (lf 58827831861283) (lf 58827831861283)) (lf 46734412161093) (lf 123709890961569)) (node (node (lf 1220629) (lf 3440987) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 17046683750) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5436448843) (lf 131407546245323)) (node (node (lf 120409073901723) (lf 16107044869) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184565) (lf 121510330785989) (lf 111225898279995991999184976)) (node (node (lf 12013838499) (lf 119856968712216) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 68725718605901) (lf 1153061708313116862))) (node (node (node (lf 40134926082057) (lf 3408169) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 13422608456) (lf 1417261) (lf 1417261)) (lf 125908377247941) (lf 1603340847951945796)) (node (node (lf 6641530511650192507012) (lf 3359083) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464596172608667668) (lf 8707854109071898132676) (lf 59930565189709)) (node (node (lf 12684861595) (lf 13422878792) (lf 12684861595) (lf 12684861595)) (lf 103916399648939) (lf 48934106603545) (lf 9445818463007429755056)) (node (node (lf 88255274378863047984037892) (lf 123156577386536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309487) (lf 139103053766813) (lf 70926889394241))) (node (node (node (lf 385041) (lf 3440955) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 15033172054) (lf 1433647) (lf 1433647)) (lf 99135754527527676485877828) (lf 1062975421309026468)) (node (node (lf 819742003801809030) (lf 3375485) (lf 819742003801809030) (lf 819742003801809030)) (lf 105015777091735) (lf 16040714439) (lf 132507057823917)) (node (node (lf 12819112095) (lf 17046757502) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 136904298930377) (lf 141303956185273)) (node (node (lf 1368103) (lf 12080431156) (lf 1368103) (lf 1368103)) (lf 96718788228421268019740704) (lf 53332690034719) (lf 141304224751809))) (node (node (node (lf 1319057) (lf 3457353) (lf 1319057) (lf 1319057)) (node (lf 1450033) (lf 125359358771296) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 62129453998121)) (node (node (lf 7969714099905612644488) (lf 12885426181) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542169) (lf 8265082710607389065360) (lf 69826572574823)) (node (node (lf 106113677910169) (lf 15033573472) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021045) (lf 121510733373595) (lf 14020102025498287898684)) (node (node (lf 128104447402149) (lf 136351656640566) (lf 128104447402149) (lf 128104447402149)) (lf 4765294659) (lf 1843297) (lf 3514795))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227913) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128105521160357) (lf 116560715481146) (lf 128105521160357) (lf 128105521160357)) (lf 15235326147) (lf 106389051217826615441096736)) (node (node (lf 1234000593027235859) (lf 3178833) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 62126769446957) (lf 138553498501216) (lf 62126769446957) (lf 62126769446957)) (lf 12175328513094859710530) (lf 136904835899561)) (node (node (lf 50031738724379) (lf 704517) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023593) (lf 14295916739) (lf 132507192090831)) (node (node (lf 7084274890716363292816) (lf 16107044881) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472885) (lf 999920078253801626) (lf 140754468831420))) (node (node (node (lf 1220741) (lf 3195163) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 12885737536) (lf 102815948431523) (lf 102815948431523)) (lf 97926681079912863791333380) (lf 9445746397716005126304)) (node (node (lf 46731190542357) (lf 3473761) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 138554572243056) (lf 12148170899) (lf 12148170899)) (lf 7315628109) (lf 129207851638955)) (node (node (lf 981886983952621714) (lf 17046741118) (lf 981886983952621714) (lf 981886983952621714)) (lf 136902151184553) (lf 119311307415701) (lf 132507192107241)) (node (node (lf 12013887651) (lf 131951596797976) (lf 12013887651) (lf 12013887651)) (lf 35738356211759) (lf 68725987057741) (lf 70927023841345))) (node (node (node (lf 7379382255801213173892) (lf 3309867) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686315) (lf 14227783764) (lf 11879686315) (lf 11879686315)) (lf 8412670172896167501956) (lf 128108474425541)) (node (node (lf 30238247673875) (lf 3441009) (lf 30238247673875) (lf 30238247673875)) (lf 103916265447589) (lf 7449731147) (lf 132507057873125)) (node (node (lf 12684861589) (lf 15033491552) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 53332287332425) (lf 991335)) (node (node (lf 125905692565667) (lf 138549740404776) (lf 125905692565667) (lf 125905692565667)) (lf 140200551833775) (lf 139103053717709) (lf 141304359002361))) (node (node (node (lf 1433735) (lf 3408193) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 16643981398) (lf 11879702699) (lf 11879702699)) (lf 119311039013061) (lf 1908841)) (node (node (lf 84628054252200188107194376) (lf 3506557) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 828762948696850582) (lf 62127843434569) (lf 9298240007368016167116)) (node (node (lf 12819095703) (lf 12080783412) (lf 12819095703) (lf 12819095703)) (lf 68723839311925) (lf 52233044189259) (lf 140754200232120)) (node (node (lf 100617059377319) (lf 102266795671606) (lf 100617059377319) (lf 100617059377319)) (lf 106115691389089) (lf 69825364451415) (lf 141303956119745)))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 125356808634426) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161633475) (lf 106390194929469984315408416)) (node (node (lf 14161191059) (lf 3391829) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783081) (lf 131956697071716) (lf 106114751783081) (lf 106114751783081)) (lf 120410416439491) (lf 136904835670185)) (node (node (lf 10404368998033204142098) (lf 15033475168) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297269) (lf 981901281160872082) (lf 140203773485231)) (node (node (lf 8265006124671490523280) (lf 98966247473176) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100905971869) (lf 53332555817045) (lf 141304358887647))) (node (node (node (lf 188423) (lf 3522847) (lf 188423) (lf 188423)) (node (lf 129204361715875) (lf 138551351017536) (lf 129204361715875) (lf 129204361715875)) (lf 125907571876035) (lf 15369789635)) (node (node (lf 99516339626131) (lf 3375461) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 139654889193596) (lf 12550824099) (lf 12550824099)) (lf 15906480331) (lf 1062978719843958954)) (node (node (lf 2214830101) (lf 12080021511) (lf 2214830101) (lf 2214830101)) (lf 9150449853405299277976) (lf 972894631594852500) (lf 132507192074417)) (node (node (lf 29139809902627) (lf 100066832859176) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405487) (lf 123709890977997) (lf 70927023743041))) (node (node (node (lf 630801) (lf 3391797) (lf 630801) (lf 630801)) (node (lf 11879686309) (lf 14227914836) (lf 11879686309) (lf 11879686309)) (lf 56630687899719) (lf 130307766132933)) (node (node (lf 47832447000599) (lf 3539313) (lf 47832447000599) (lf 47832447000599)) (lf 828761849185206420) (lf 14027448519) (lf 139104127639781)) (node (node (lf 1302559) (lf 15704342535) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 53332287234073) (lf 1040439)) (node (node (lf 125906229469349) (lf 105565196386356) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588483047582) (lf 9298167940976811344028) (lf 141304358969585))) (node (node (node (lf 1695919) (lf 3522881) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 128106595131529) (lf 62129454243913)) (node (node (lf 119309428007063) (lf 11274616837) (lf 119309428007063) (lf 119309428007063)) (lf 35737953558581) (lf 62128917192777) (lf 9298226494919463764140)) (node (node (lf 1318945) (lf 12885426193) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 1558297154291458122) (lf 2072701)) (node (node (lf 819750800968704134) (lf 12214517814) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115557171361) (lf 123710025195679) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3293455) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 138550948364346) (lf 58827831877675) (lf 58827831877675)) (lf 46734143692867) (lf 123710025179297)) (node (node (lf 12013756563) (lf 3539285) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607913) (lf 16107044966) (lf 132504104607913) (lf 132504104607913)) (lf 981897982156300482) (lf 1630363545496281162)) (node (node (lf 120409073885339) (lf 1089638) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297257) (lf 1531272257522401300) (lf 1144046262788145326)) (node (node (lf 1306066984232058915) (lf 109961363914776) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 9298023808194401632412) (lf 51133398294605) (lf 140754603065566))) (node (node (node (lf 1237127) (lf 3309861) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438178) (lf 119860189937736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747322053) (lf 1053967672365564066)) (node (node (lf 117108525703317) (lf 3506533) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674337476644) (lf 14832738501) (lf 68727060930667)) (node (node (lf 85837127663781805736280084) (lf 12885426183) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414163272302936090) (lf 53332287348821) (lf 9445818464107210014896)) (node (node (lf 55528894308389) (lf 116559507521576) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117047) (lf 139103053766869) (lf 70926889590849))) (node (node (node (lf 1679533) (lf 3522869) (lf 1679533) (lf 1679533)) (node (lf 15906218149) (lf 138552693194836) (lf 15906218149) (lf 15906218149)) (lf 113263121064070) (lf 1062977070778040516)) (node (node (lf 100615985488019) (lf 3449251) (lf 100615985488019) (lf 100615985488019)) (lf 4228325431) (lf 14966972619) (lf 139104127639725)) (node (node (lf 86441664369572614550798358) (lf 16644104312) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738222026805) (lf 136903762026697) (lf 13798732086665336766518)) (node (node (lf 8412526037914533249156) (lf 119858847760436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 96718788228421268288241712) (lf 53332690034775) (lf 141304358772929))) (node (node (node (lf 401425) (lf 3227975) (lf 401425) (lf 401425)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (lf 8560262138234951729288) (lf 62129454227497)) (node (node (lf 101715631349897) (lf 12214902838) (lf 101715631349897) (lf 101715631349897)) (lf 35737953558553) (lf 123709085573321) (lf 69826572574827)) (node (node (lf 53328528777241) (lf 1187926) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472891) (lf 122610379350219) (lf 1711438235534327868)) (node (node (lf 89464347826474012186542088) (lf 12214648886) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933595480224) (lf 140202699612319) (lf 3416479)))) (node (node (node (node (lf 172037) (lf 3424537) (lf 172037) (lf 172037)) (node (lf 10994520702001000833058) (lf 12885606464) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505183301) (lf 123709622460577)) (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (node (lf 8855301943827497287824) (lf 131957099724906) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5167996997) (lf 130307900334283)) (node (node (lf 120409073868947) (lf 16107217008) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 121510330785941) (lf 111225898279995991999184944)) (node (node (lf 15235063971) (lf 123155503644696) (lf 15235063971) (lf 15235063971)) (lf 35738356244535) (lf 68725718605853) (lf 140203706269886))) (node (node (node (lf 79790579942186610048679940) (lf 3424553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288703019) (lf 128656283091016) (lf 3288703019) (lf 3288703019)) (lf 7822338331541218279556) (lf 1603340847951945764)) (node (node (lf 7822122132367603810436) (lf 3391851) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973740197) (lf 1695823) (lf 68727060930661)) (node (node (lf 14832345243) (lf 14228185172) (lf 14832345243) (lf 14832345243)) (lf 103916399648923) (lf 53332287348809) (lf 1859795)) (node (node (lf 95119098552483) (lf 125355600674856) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309471) (lf 123709890928845) (lf 70926621089889))) (node (node (node (lf 647185) (lf 3473723) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 15301640278) (lf 3288719403) (lf 3288719403)) (lf 99135754527523827993837576) (lf 1062977070777794724)) (node (node (lf 819742003734659206) (lf 3391869) (lf 819742003734659206) (lf 819742003734659206)) (lf 101717107859607) (lf 16040845519) (lf 139104396091597)) (node (node (lf 14966595743) (lf 10200743953) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 136904298930329) (lf 141303956054201)) (node (node (lf 56627600613411) (lf 128654940913716) (lf 56627600613411) (lf 56627600613411)) (lf 96718788228420168508112928) (lf 53332690001999) (lf 141304224686273))) (node (node (node (lf 1450129) (lf 3490121) (lf 1450129) (lf 1450129)) (node (lf 35737416622121) (lf 15033221216) (lf 35737416622121) (lf 35737416622121)) (lf 58829979623499) (lf 136905372803301)) (node (node (lf 7969822186296669536392) (lf 12885991488) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 8855378520966094717072) (lf 62129856897103)) (node (node (lf 123708011454623) (lf 15301640209) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021037) (lf 122610245066907) (lf 141304224653533)) (node (node (lf 128104984289447) (lf 138550679928886) (lf 128104984289447) (lf 128104984289447)) (lf 5033730115) (lf 53332690051153) (lf 3547567))))) (node (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 12482953274) (lf 128104447385737) (lf 128104447385737)) (lf 13624729795) (lf 106390194929471084095537184)) (node (node (lf 10134659219) (lf 3211601) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 139653010145376) (lf 62126769446953) (lf 62126769446953)) (lf 120410416455883) (lf 128108474212521)) (node (node (lf 50031738740763) (lf 1089622) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719541) (lf 14295916691) (lf 140203907735759)) (node (node (lf 8264866511433774596240) (lf 16643981329) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472877) (lf 990912328639266970) (lf 140754468700348))) (node (node (node (lf 1351813) (lf 3244315) (lf 1351813) (lf 1351813)) (node (lf 129204227498147) (lf 128655746220096) (lf 129204227498147) (lf 129204227498147)) (lf 97926681115943859833552900) (lf 9445746397715736690848)) (node (node (lf 46732801155093) (lf 3490145) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 139654083887216) (lf 12550856883) (lf 12550856883)) (lf 14027432139) (lf 1071986469458690250)) (node (node (lf 1286173) (lf 10201653272) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 121510330671253) (lf 132507192107185)) (node (node (lf 15235113123) (lf 138548666662936) (lf 15235113123) (lf 15235113123)) (lf 35738356211743) (lf 68725987057693) (lf 70927023808609))) (node (node (node (lf 7379454313395251101828) (lf 3457325) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234469) (lf 119860995244116) (lf 11611234469) (lf 11611234469)) (lf 56629748359235) (lf 128108474425509)) (node (node (lf 47830433718291) (lf 3457393) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447573) (lf 6375989319) (lf 139104396091627)) (node (node (lf 14832345237) (lf 15301927012) (lf 14832345237) (lf 14832345237)) (lf 102816351084699) (lf 66526963769429) (lf 991319)) (node (node (lf 125906229436579) (lf 139649252048936) (lf 125906229436579) (lf 125906229436579)) (lf 140200551833759) (lf 139103053717661) (lf 141304359002353))) (node (node (node (lf 1695879) (lf 3440961) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 16912449622) (lf 11879702695) (lf 11879702695)) (lf 128107132035269) (lf 62129454243941)) (node (node (lf 101715094462613) (lf 3539325) (lf 101715094462613) (lf 101715094462613)) (lf 855785096552431766) (lf 62128917192783) (lf 9298240007368016167084)) (node (node (lf 14966579351) (lf 12214255633) (lf 14966579351) (lf 14966579351)) (lf 68723839311917) (lf 52233044189211) (lf 136904768684216)) (node (node (lf 100617059360931) (lf 105565330604086) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744825) (lf 52232909938719) (lf 141303419248833)))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123400) (lf 12483084346) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235375299) (lf 123710025212121)) (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 138553766936676) (lf 132504104607919) (lf 132504104607919)) (lf 129206509461699) (lf 1080992018976014504)) (node (node (lf 102815008792731) (lf 15301640197) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719529) (lf 1744981) (lf 1144046262788374734)) (node (node (lf 1335331) (lf 100065759117336) (lf 1335331) (lf 1335331)) (lf 7084401006900703232156) (lf 53332555817037) (lf 141304358887615))) (node (node (node (lf 319495) (lf 3359011) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 139650862661696) (lf 129205167055019) (lf 129205167055019)) (lf 117111747289283) (lf 15369789603)) (node (node (lf 117108525670547) (lf 3391845) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 14027432133) (lf 1071985919098699946)) (node (node (lf 4093911069) (lf 12080701492) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 990909030104334484) (lf 132507191877809)) (node (node (lf 55528894275619) (lf 102265856147496) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117051) (lf 139103322218715) (lf 70927023611969))) (node (node (node (lf 9887797121271134814212) (lf 3424565) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12685025453) (lf 128657088397396) (lf 12685025453) (lf 12685025453)) (lf 98530627489893313900199942) (lf 130307766132901)) (node (node (lf 84023517546408279781031942) (lf 3162487) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846776247694688404) (lf 14966989007) (lf 130307900350669)) (node (node (lf 2214846491) (lf 15704580202) (lf 2214846491) (lf 2214846491)) (lf 846779546229620890) (lf 66526963769369) (lf 843863)) (node (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (lf 1581121) (lf 9298167940976811278492) (lf 141304358969569))) (node (node (node (lf 927837191354318982) (lf 3547567) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226795) (lf 14630568026) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769540) (lf 62129454243881)) (node (node (lf 119307817394325) (lf 11275378728) (lf 119307817394325) (lf 119307817394325)) (lf 31339772813353) (lf 101553310987325458780586000) (lf 9298240007367613317292)) (node (node (lf 35736342749209) (lf 13422362641) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187765) (lf 1558297154291458074) (lf 68726792364093)) (node (node (lf 819750800901554310) (lf 119858981978166) (lf 819750800901554310) (lf 819750800901554310)) (lf 141300197728433) (lf 140202833862863) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 3490067) (lf 1597603) (lf 1597603)) (node (lf 32438747488291) (lf 139650460008506) (lf 32438747488291) (lf 32438747488291)) (lf 55530236715075) (lf 123710025113761)) (node (node (lf 14161240211) (lf 3359067) (lf 14161240211) (lf 14161240211)) (node (lf 7084346957107568115856) (lf 16643981414) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1053955576194228418) (lf 1630363545496281130)) (node (node (lf 102815008776339) (lf 15704342533) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297241) (lf 12544200349672429617172) (lf 1144045712696787118)) (node (node (lf 11208532131) (lf 116558433779736) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 68725718605909) (lf 140754603065534))) (node (node (node (lf 1368199) (lf 3326245) (lf 1368199) (lf 1368199)) (node (lf 1053944579064430763) (lf 123158724870216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840344261) (lf 1876069)) (node (node (lf 117110136316053) (lf 3539301) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674337476628) (lf 15906480325) (lf 62129722712109)) (node (node (lf 10805813403) (lf 12886007872) (lf 10805813403) (lf 10805813403)) (lf 105016045559987) (lf 48934106603593) (lf 9445818464107209818288)) (node (node (lf 55528894341157) (lf 11274993704) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 121510733455517) (lf 70926889525345))) (node (node (node (lf 918828892453732484) (lf 3359035) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906349229) (lf 139652204838996) (lf 15906349229) (lf 15906349229)) (lf 113263053914246) (lf 1062977070778040484)) (node (node (lf 711652314142883974) (lf 3187075) (lf 711652314142883974) (lf 711652314142883974)) (lf 105015777091763) (lf 16040714443) (lf 139104396091621)) (node (node (lf 10805829787) (lf 16912539772) (lf 10805829787) (lf 10805829787)) (lf 68723839311931) (lf 119311307448473) (lf 13872528070709319761976)) (node (node (lf 8412526040113556504708) (lf 123157382692916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96718788228421268288241696) (lf 53332690034767) (lf 141304224751857))) (node (node (node (lf 663569) (lf 3408201) (lf 663569) (lf 663569)) (node (lf 16040583343) (lf 138553095848026) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769480) (lf 57731139051561)) (node (node (lf 119309428072601) (lf 12482723845) (lf 119309428072601) (lf 119309428072601)) (lf 31339772715033) (lf 132505178579145) (lf 62129856929871)) (node (node (lf 53330676293661) (lf 14630469649) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665325) (lf 122610379350171) (lf 14020102025498287898684)) (node (node (lf 89464347826477860678582280) (lf 128655075131446) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933327044768) (lf 1008928926708908190) (lf 3449251)))) (node (node (node (node (lf 303109) (lf 3490073) (lf 303109) (lf 303109)) (node (lf 10994736874783114616866) (lf 119859653066816) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 9445746397716005191888)) (node (node (lf 46731190509587) (lf 3375457) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282405043) (lf 138554169589866) (lf 12282405043) (lf 12282405043)) (lf 5436448837) (lf 131407411962059)) (node (node (lf 837756402579759250) (lf 16644087928) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 117112149942421) (lf 111225898279995991998988336)) (node (node (lf 11476983971) (lf 125354526933016) (lf 11476983971) (lf 11476983971)) (lf 35738356244527) (lf 53332555767885) (lf 2105473))) (node (node (node (lf 79791760605864921497911300) (lf 3457321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3020251173) (lf 131954818023496) (lf 3020251173) (lf 3020251173)) (lf 8412634141899923931268) (lf 1603338648727093284)) (node (node (lf 7822230218758660702340) (lf 3457387) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 101716973740181) (lf 6376005711) (lf 62129722662989)) (node (node (lf 10805813397) (lf 704519) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 66526963769431) (lf 1859763)) (node (node (lf 99517145063587) (lf 11275124776) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866551) (lf 139103322218709) (lf 70926621089857))) (node (node (node (lf 9961593105864873607174) (lf 3522875) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228243499) (lf 835670) (lf 4228243499) (lf 4228243499)) (lf 99135754527527676485877768) (lf 7449927751)) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 8781650092566125297862) (lf 139104396091565)) (node (node (lf 10671579287) (lf 10201735192) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 136903761928345) (lf 136904835801273)) (node (node (lf 56628003282983) (lf 131953475846196) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421881) (lf 69825498701911) (lf 141304224555201))) (node (node (node (lf 1712273) (lf 3162443) (lf 1712273) (lf 1712273)) (node (lf 62125695688745) (lf 128657893703776) (lf 62125695688745) (lf 62125695688745)) (lf 58829979639883) (lf 132506789388489)) (node (node (lf 7969822190145161576584) (lf 13422362629) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638497305) (lf 8855446076609906966672) (lf 62129856897071)) (node (node (lf 106113677893785) (lf 835601) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 122610245001371) (lf 141304224522429)) (node (node (lf 128105521160359) (lf 139650191573046) (lf 128105521160359) (lf 128105521160359)) (lf 13356277955) (lf 53332690018337) (lf 3383707))))) (node (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (node (lf 6789194545579406164104) (lf 119859250413626) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161600707) (lf 106390194929471084095471648)) (node (node (lf 10403094675) (lf 3244369) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 15301656676) (lf 97318524526761) (lf 97318524526761)) (lf 120410282221763) (lf 136905372803273)) (node (node (lf 50031738707987) (lf 14630469637) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974313) (lf 14698569923) (lf 140203907735727)) (node (node (lf 8265006124671624773776) (lf 17046683665) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472861) (lf 999919527894007962) (lf 139104060407996))) (node (node (node (lf 1613957) (lf 3490077) (lf 1613957) (lf 1613957)) (node (lf 129205167038635) (lf 131954281152576) (lf 129205167038635) (lf 129205167038635)) (lf 112713432342723) (lf 9445746396616225063072)) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 138555109113976) (lf 12282388643) (lf 12282388643)) (lf 13758980293) (lf 1071986469458690218)) (node (node (lf 2214830107) (lf 11274616839) (lf 2214830107) (lf 2214830107)) (lf 136901614182553) (lf 990910679573217476) (lf 141303419363561)) (node (node (lf 8338730055520019054755) (lf 139648178307096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 96114251527134608588390430) (lf 68725718556749) (lf 70927023808577))) (node (node (node (lf 237585) (lf 3522863) (lf 237585) (lf 237585)) (node (lf 12684992683) (lf 123159530176596) (lf 12684992683) (lf 12684992683)) (lf 47834058006599) (lf 130307497681093)) (node (node (lf 30238650343447) (lf 3482023) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163571364) (lf 7449862223) (lf 132507057873101)) (node (node (lf 14832607389) (lf 835591) (lf 14832607389) (lf 14832607389)) (lf 855787295844221098) (lf 53332287332377) (lf 1040487)) (node (node (lf 99517413531813) (lf 100067638165556) (lf 99517413531813) (lf 99517413531813)) (lf 7084410014100092207262) (lf 9298167940976811344076) (lf 141304359002337))) (node (node (node (lf 1433759) (lf 3473729) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 17046683734) (lf 12819243183) (lf 12819243183)) (lf 128107668906181) (lf 57731273498697)) (node (node (lf 119307280507029) (lf 3383707) (lf 119307280507029) (lf 119307280507029)) (lf 855784546461073558) (lf 62127843418185) (lf 8855504637150434525356)) (node (node (lf 14966841503) (lf 12215001142) (lf 14966841503) (lf 14966841503)) (lf 68723839311901) (lf 51133398212635) (lf 1153058409375531192)) (node (node (lf 783718705347707014) (lf 109963377180726) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197744801) (lf 123710025195727) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034107016) (lf 128655343566906) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8338874188302428700867) (lf 123710025212065)) (node (node (lf 12013723795) (lf 3473749) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766697) (lf 139653278580836) (lf 106114751766697) (lf 106114751766697)) (lf 129207314800843) (lf 1925227)) (node (node (lf 120407194837147) (lf 15301910628) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184567) (lf 1531274456747122756) (lf 1144046262788374702)) (node (node (lf 2617548835) (lf 102264782405656) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697964) (lf 68725987057755) (lf 141304358756543))) (node (node (node (lf 581639) (lf 3178789) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 116561655005256) (lf 129205167022243) (lf 129205167022243)) (lf 125907840311491) (lf 15772442819)) (node (node (lf 117110136283283) (lf 3424613) (lf 117110136283283) (lf 117110136283283)) (lf 6863008549520194945170) (lf 14832771277) (lf 1941613)) (node (node (lf 6241361941) (lf 12214919222) (lf 6241361941) (lf 6241361941)) (lf 1414164371881812010) (lf 990910679573102740) (lf 132507057856721)) (node (node (lf 29140078370853) (lf 105564391079976) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372719) (lf 123709890977949) (lf 70926889590897))) (node (node (node (lf 1417373) (lf 3473717) (lf 1417373) (lf 1417373)) (node (lf 15906250925) (lf 131955623329876) (lf 15906250925) (lf 15906250925)) (lf 113812943986883) (lf 128108474179749)) (node (node (lf 100615582834835) (lf 3252619) (lf 100615582834835) (lf 100615582834835)) (lf 846777897163456660) (lf 16040730831) (lf 130307900350637)) (node (node (lf 6375596055) (lf 16107044871) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 123709622493385) (lf 843831)) (node (node (lf 6641602578041397330052) (lf 116560312827956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356228129) (lf 9298167940976408625308) (lf 141304358969537))) (node (node (node (lf 139273) (lf 3178821) (lf 139273) (lf 139273)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 7969930299079227113608) (lf 57731273269289)) (node (node (lf 101715094446217) (lf 12080021509) (lf 101715094446217) (lf 101715094446217)) (lf 31339772813337) (lf 101553901283135817486237712) (lf 1957999)) (node (node (lf 53330676293663) (lf 14227767313) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187757) (lf 1558297154224209946) (lf 1711438235534458972)) (node (node (lf 1384489) (lf 123157516910646) (lf 1384489) (lf 1384489)) (lf 9445602264933595545776) (lf 140202833862815) (lf 3227907)))) (node (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831894059) (lf 109964048269376) (lf 58827831894059) (lf 58827831894059)) (lf 55531042021443) (lf 123709890961617)) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855234388183685070992) (lf 16912449638) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1679437) (lf 1630362445917274154)) (node (node (lf 120407194820755) (lf 15704563818) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703145) (lf 119311307530437) (lf 1974385)) (node (node (lf 11476967587) (lf 10201251864) (lf 11476967587) (lf 11476967587)) (lf 9298023808193998979228) (lf 51133398294557) (lf 140754602934462))) (node (node (node (lf 1630343) (lf 3227943) (lf 1630343) (lf 1630343)) (node (lf 1053944579064422562) (lf 125357748158536) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377215173) (lf 59930162274341)) (node (node (lf 117110136348821) (lf 3424615) (lf 117110136348821) (lf 117110136348821)) (lf 1387139475112755220) (lf 15906611405) (lf 68726792478821)) (node (node (lf 10537361557) (lf 13422362631) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 66526426882133) (lf 9445818464106941382832)) (node (node (lf 88253503491431971867082756) (lf 119858042454056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117023) (lf 139103053766861) (lf 70926889525313))) (node (node (node (lf 253969) (lf 3391803) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 14630469718) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1646665) (lf 1044961022799544484)) (node (node (lf 819738705199775878) (lf 3219847) (lf 819738705199775878) (lf 819738705199775878)) (lf 105015777091751) (lf 14966972615) (lf 132507057823949)) (node (node (lf 10805829783) (lf 17046683655) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 136903762026649) (lf 141303956185305)) (node (node (lf 8412526040113757855876) (lf 125356405981236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 96718788228421268288176160) (lf 69825498701915) (lf 141304224751841))) (node (node (node (lf 1187977) (lf 3424585) (lf 1187977) (lf 1187977)) (node (lf 8781505959783715651750) (lf 139652607492186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443753096) (lf 66528037642281)) (node (node (lf 6789122479188201341064) (lf 12483338298) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953542185) (lf 132506252353737) (lf 62129856929839)) (node (node (lf 53330676293657) (lf 15033171985) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 121510733439131) (lf 1711436585126035516)) (node (node (lf 89464347826477860678565896) (lf 131953610063926) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602263833815416992) (lf 1144037465621381278) (lf 3482023)))) (node (node (node (node (lf 565253) (lf 3522841) (lf 565253) (lf 565253)) (node (lf 102816082665643) (lf 123158187999296) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 8302034753247350751392)) (node (node (lf 46732801122323) (lf 3408225) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550840499) (lf 139653681234026) (lf 12550840499) (lf 12550840499)) (lf 6241787981) (lf 131407411962027)) (node (node (lf 981871590655615122) (lf 16912523388) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 121510599237829) (lf 111225898279995991730552880)) (node (node (lf 12013854883) (lf 10201382936) (lf 12013854883) (lf 12013854883)) (lf 35738356244511) (lf 68725987057749) (lf 70927023841393))) (node (node (node (lf 110512261243017) (lf 3195179) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009381) (lf 138551887888456) (lf 4094009381) (lf 4094009381)) (lf 8412670170696942895236) (lf 13134568226422339960868)) (node (node (lf 7822230220957683957892) (lf 3375473) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996995733) (lf 5302214727) (lf 68727060930637)) (node (node (lf 12684894365) (lf 1106006) (lf 12684894365) (lf 12684894365)) (lf 105015911276715) (lf 53332287348761) (lf 1728691)) (node (node (lf 125905424130211) (lf 128654135607336) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 139103322218701) (lf 70926620958785))) (node (node (node (lf 1302673) (lf 3309887) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 15704342614) (lf 7449468971) (lf 7449468971)) (lf 99135754527527676485861384) (lf 61029808136231)) (node (node (lf 84628054252200188107210772) (lf 3441021) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 855785096552530086) (lf 1712209) (lf 139104127590605)) (node (node (lf 12819095707) (lf 11274616849) (lf 12819095707) (lf 12819095707)) (lf 35738221977645) (lf 1008925627771322520) (lf 140754200363224)) (node (node (lf 88858040197222780681601030) (lf 138550545711156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197744829) (lf 53332690001951) (lf 141303956250849))) (node (node (node (lf 1543675923) (lf 3195211) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 131956428636256) (lf 62126769446959) (lf 62126769446959)) (lf 58829979607107) (lf 132506789388457)) (node (node (lf 7969822190145161560200) (lf 13422862408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119913) (lf 8855446076609772716176) (lf 69826438324327)) (node (node (lf 123708011454621) (lf 1187942) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138605) (lf 999920078253867210) (lf 139104127525053)) (node (node (lf 101716705222821) (lf 105565599039546) (lf 101716705222821) (lf 101716705222821)) (lf 13624713411) (lf 53332689952801) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p1847690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffc24a4c418046050c5a14c3f8e9a296a61ec023004e14b261dc50f116218f261cc3bd05cd30de332841d08b22c6c2874c358f861e4a619c6b70edd1c8614287209863199431c4c2f8d761074616c76f18572d44287488d91a62232614c8b10c71309e1528740915f234c457481b91a6206a612c7cf0ec5308e0cd863290ef234c43b4c218d460d3a60fc0930239307614e874098371aec5d54c19855e1d0260bcc0d10cd2f7e29d8bde982b0e6416f4c1386c61dca608c6450e81303e38f8c0d918e2312605c44b09d61162604c2a30e812c76288889191222c7415a450b80220054285481190220172603c75d07e930163e48b7a914b229c4524baf8d661dba3fac7f501322eba601c6b10c753006570869496df06a431d48db96de236a5ffc30f07e92ff61ad877297f7239442982b297f30a7c1a44bf7816a03fa5fac6050ee62fce596889e97e30e643ca47f78fee1abc4628bbc97df0e6438d8bed8dde1e525f5cbdb0e812fa60d9863a97cf1abc31c4be58a8e2f8e0bb860497c3150c5efc4eb0c0122de46988b697bb06cc1598b1315f12f6e00880130c6507d614281f497b30a1438d4bd78f6a1dba5eac41d0a1d2f4e284811c97a30c4c1714bcf863a1d825e6c5ad0f092d860bb8b60979712542c34bc98f8a1e0a5e3c7c50f0121ae31987408ff71fec4354bc58b3e14445a88776978713ac3da8720955b2ab44574bc186160a741634bbf89d61c625dec7c109d61c825ddc5a10a212ee635b87708d731ae420f863892ff1f0c3c0497392e625fa3f5c8d70fd5201e403805c976f028415a4bb5814a144a4b9c74d12e52016402804c97671dcc5d8c8df0fea2ebe42682b4975b02942884bab883a18e23f4cb210c711f9e3f487e69753029415a4ba7883a2e9631c8ba39162143a23fc213043215b42b58103020e11fc23d8abc856f06cc15b8ba1962618ea15bc0a503660bf415b487d91aa21f21c8c3ff094e11021c7c391009e0e3a16dc19505b60b2a5cfc5010b012cbe3ed8b9d16461b6c5974b9d8f0a1e0c2e28b4296470e1c5914b9997322e6e2df86df0f012e6659987810f0617045914b9795b6124a5cac7930f2e0edc56f46eb896e01542e086ea972712cc21d4b919462156452c4b8f896611025c0cb81171e26c43398a36971f19e433889ba971b296c3328a5c97172e2c4e089b10cd626f25c5cb8b0cf219bc5494b8b947a19b451c4b8197022a2a5c3c3850dbe1b845c34b89870a1b7436d8b87958e01545c2c3870f090e163c08783070a2b1a5c1c2fd0072038a5c0ca3d0cea27025bfcb7f147219d44de4b7f8cce19a44d84ac78b722b1a5bec3b50e0e1e625bdc3b30f2d2de6215865690f3231c43c4b778d5e194a5bac25100a92dce18f876096e31c0456e4b6f91ba20e25b6cb1305712dae18f876296d30a140fb4b678c521d0228ac01f003614525b2c29f06da0b1a5b1c35b06612d86275860896bf1cf4353488b9116237444f4b5d86161d925adc11b069d1b5e36b805496b30e0c3c2483b91a620ea5abcb530ee52d5600f801d0c792d0e36d8b42964f0ecc5934b53955a21325a8caad11192cf61d48b3c92330a941de834891f3007c00e80190ec61d7c189830f0cc61a1c34088eb11f22464486828503ee18f44568838969f0d6c5884b4d909620625a5c27100d92d261858762968f212c4314b4586321d8a425c8dd109522b646e88ac96871b7402a481d914e2072410c8d51041234646888d310c92c5e3458b169047235c4114b418d76199431d4b3f86f20d2259ec2a505c12cee21c805496730a7418582e0966f0d543b9483d8fee20f259ac48f0b0d2cce370805496630c8c3b045158b3e1452597c5c30f012cb646e88da9657007c00d851296530c643b04b27853a0c141704b258a0216a42c048538ff6214a591c38500a91fe63fc88909643144c458c8b1118e223a58fc2b711222c764538850963721d458cc8dd11152c5e18e8764962b18f4589cac9109d2c462c78772906f233c41b4b0f8fb22c36187876090ab2c2c47747fd8ffa2152585c01d00360ada584c30f0ec521ee3fc887a960f1b2c3c14b058aa61d7a581c3190fc21d82439c8cf10e52c0614e830b05c52bfe3ef875e95fb0d6c1594afb8966015257cc41d0c792bde0a385cd095212dc3554af58f9a156c3b14af3815e14a2578c37f00a92b6e2548ada8437096c10d4aef87f6126c240842315db21f446a886e95d7195c32a84b50db20152574c6570caa12d421d4adf89b22b7a573c22f0d592b96358869495c71adc3494ae191b222e647388b895bf09d40364add8f961e4a56dc4ab0f012b6639f833b0b012b5e10f834a95ab18b43a04ad38e0a1f143c94ad1933602944ea4acf83521962566c14706912b2e08d858095931fdc45847f38fe6222c2884abb800606d455d4ac78b6e0152562c37d0da52b0e35386ad04aa12ac02a480f8f861e5a403c80f0fdb01343f6880695831bc453d47e78fce000a55fc62f09221aaa55ec003157701343f388d510092ae63e187948da71b4c3688054956f123c2f8857e956b1aec559c3630ee12ac6001805d0fd6235c4074aaf901e0172556c7f511bd294620183ff0d4915160de82ca8a7b02d4295453794a214dc521853d148d14de2a2853714b129465288a630a662a0202fc023010e04dc08e805f00a9) (ReplayFast.packedGroup 6 0x1b1c3524ba780d6134c5ccc6ad11ce08c25cac9a3133e2b7c4c94b9389ae11525c7ca7d0b1e29ba560c6f10d252ad60b0811c92b31adc31c493992722a6c35b8a8a80bf0024314890f00bd2556033871292a718c44a8c2a10e81253603280610bed2526281862f0e8125160b280d492872b0453e493f85421d040cd82c680ef0b2416782a103a1010e03b8042927724ec4d582f3131124ee18082f1131924e635986bb1511017e28086290862124429686a511ce1614366805e926b29e42c78a6a926327c448989c6925f24b42e68526925b14ac0a2852692530a8c2828740921f25cc2d8890e924b0ffc216891692170044151890a92472ff43b786bb13ad247e1ad86bb12262d4c3b8491d855e00cc01a82e49237014408e49178d4a239c37648d7832e235a489c1b315f9243e2b985b511ce0152485c0af12030b2c164825103a123fe2808491091215cc21e852691f70bdc0d982b291ef0e6c17883d291e7279c15382a9108923c6248840e91db154c474c6810ec9239e35282490d5923760bb830107b5235e12281ce91ab06c431d48cf8cd23112466c5331789231e3ee8b98914f1edc55a40179236005a44dc905119d225e48088cc912b23ec463487f91e6229a436c91f11352186485889690bb247444a4857924621fa423c91710d9211647f8860907f23c442e483591d2215a03dc913108d01be487884480db23b441f403191ee20d2010c02100610116131807a8087008402240418042010201ec021008500660378018805301bc01e40198052006201ec0290079003e007806c801b0034036400b801601b200bc951002d233e49f8016919b24ec00b48c7926a005a453c92f002d226e4aa8016912f250c00b489592a6005a43fc959002d21b64a6801690c324e400b485d925a005a42bc925002d211e4a48016908b251400b483f9252005a41ac931002d018e031801680c3018400b4037806e005a01ac035002d00c6018801680cb019400b40338066005a001c861000520c6430883480bb226c02e47ef919e1fba416c8cf1061205e46788169007233c401482b91ae21fa414c8d7107d1d4e46a8752904f237444b481f91ba215a0c9c8e703252056473889484c321b4130415390da054a409c86d10b92026436881e8267229c0994083914e020a120c8c704811d4e466875284c3211c1304241908a09020c9c82d0325054e41581528fe320a40a94133904e04ca041c81501050176409805c809b202402640038fe2000a3f7c7ef00052b9e3188ae6971319d45ee4b7d8cce2e9a5b2c09317d52cfe3358c1a95df00dc5ca47db8fb62e2256fc7b518d50b6e15382da89ff0c9c64d444d853e2cfa0efc66917d106e63e88b7c836f00740db40cd803a06e2015c02b019900b601681de805f00bc2264423803e108a276c01f15dd108600f8420884b007c212403b80ea13b200cc019007513be03a84ee807b006401e44fd8fb2327227dc31916c901ee03d8cb4804f009c5c944f9804e2e3a22ac03708a9114601b845088a700dc229443f804e10fa022c031008901f603e84fe853701f427c429780fa13f205cc07d09f5008e01180b8817b008c05e40bb804602ea05fc023017d0a5603d8296847701ec14a418380f60a6a03cc0790305062603c8188808300c4020418b80f2062a021c0310085086e11d821a830b01e40c2443b806e2b7a06ac03301a9036601980d881af00cc06b41eb806a07aa06dc03301b50a66013843a8183008c06041d780f60a62012c02503ad061e03c818683d300d40f441ed806a07b20f3c03503cd11060138440887b009c21e4443804e110a0eac02503a9074601281d083a700940e941cf804a073a648c0791921310e2538c428723009c1c84cb98d061d9265bc1bd038e08ca65ac243053132ce0bb82f907a932c60298396995f123c2bf4cad891e1aaa0c0c1810c4d32ae24786a48e6f136c26687368e671ccc26787389953123c26e48bd918e22f201fc03f01fd234e1918c8c909b234c42648bb91ba22ea653c13507e11b1e36386c900a92036406805c994b0924119412f825e0ad2405c04d1136202a651c6b30ee132862c78a448c37186c39c48c5918a231c4514c9f86a23212641cc830e311fae3f5800296bf2d7c1a34c9d86e61e0a64dc68b0aba1d9a0cfc19f033a0d1a64cc58f0edd325e1228346992b08bc1a34c938d662932648c155026a0612647c11902d132363418760991729543a38a4a991307ec1fa4c878e9a290a642c71b19071dc4372cb2d11811b661a7834702722b0a36bc6d90dad1b8e37180530dc92fae04a8bea990319cc5ec474b99021d2c3a88a66990327ac3a489fc98ff2a6463ec74914b931ee028804f0dcd31e628085b30f0a2e7c63bc57f04aa04e456d805498eb09bc1194c738b8a170c02a4c718b7e170402a4c6f80a2014c1c64c6d8f961d7a635c4eb0de219ac359871898d314cc2874c6785960b1c0a180ba98cb283c1aa8a2495d32ba4013865698c71ee46094c618d122f3a5d2c5431749317e4ec874f138d2d2e01a8b4a98bb1c1c1df8794989b31345254c5b94721d3c4f34c598a862f5262bc67b0cb531565438c538e9e27c2628c74f13d531160d98c4517d1313e4a9806c989b1d3c4f44c4b8e9a292a624c5810b06102c24a4c4782721612406c8d51019311658982b29887)) (q (ReplayFast.packedGroup 6 0x2be60d9867515f1380e5d887709af709ac119436986d235ea273c4e7100d3806280852c9bff10746d844c389860fec2404dfd87c618826fdc32515e937e60528d9e9bef09a414a4cfd873e33f26fac5d317bd04b61ec812d07a537ce3e38792893f127424f850e9be30ce41184def8bd21e5a6f6c5d31b85217642e874300f537ae2f68ad29bd31f8c5a24de790f621a26f2c3270ec5378e31a868c9bc3188c3ab861e91ef0a1447b4ddf8e8e01ea6eec41d0fd1376e07f80fb1bb3055c0c34dd78a6637560bb8bad111618126e9c74f00f537460bb83630c162fcc3bc4905875a1f3c3cb4005800a24126e7c6bb002d37363458764801323045968778800f1cfc0c381551b8a1602002c009000e00146e5c74d00f5372626985849b8f062c03c861302b21e5a6e2c15b030d370e3e08bde9b831b3c36680549b7f0c7c6dec0b5059136ee34384769b73101c26584549b6f0e241c5805495f71e0c3c0838907162bea5bac7830f0219540a38b749b6b30f42d987850f020dec1be84b500a936ce2c58cec9b6314e405288910a250ff61fe84549b5f14e45d64dad8692091c1a74ca597f20d341368ca49b57072c32a4da98366164a6d3cc811b1722b446048d5807623544424d8586ce05c41ed45bd8a0236142d48d3b0b0223fc2c243eb8b7a1e043c282551b160154258861d0c4e0fac0ad80789b1704fc0a18d8a9b4b0ef41a34421893610824bcc979001a002c4304abb835a2aea6d1c3c501a9368618582de9b3f0d6c2ca8b1c9b3b026c15a4d9b86c60be442682b29a531f846944b3b8a5214ac0a38b3a95e331145784b998e7a2e626ccc00d001e00ca6cbc551161119a658986689b2b0a4439a4d93832208f410e4d918fc62c226c7c8d9102a15aa6c6cbfd1027204c4724ba985f22ea26c5c7d70b7a14bc3138621099a12b43af84650171362612a838c9b0f11841fe843c9b0b14042d48528980719cc6014d8386a20aca6c0c5c10f09300e0d98c0280e701d4039871e96671b7c5994593915e18ea2b7c56f0ad6041c0818593157935fe35886389afb0d4c6744d3d854e34f26bdc6c10ee135e621b86529aef0c040bb83d89aeb0ffc6b9c4a70879235646a87ec9ae334ec2964d6f9a5a2ff26b6c44b08b10136401804c9ad704042c34d078352341a6b4c73b0a59359e28085b30a5135962ae88e89ac7195432c8681053135865a98bfc9abf0bf45d44d5d8a621d926adc6630ec935662c78d5797fa2fcc3004c9b80ea326a675c91119d5343617c8d0c9aab034c1704d5385520a9c44a4d51902a2272669c35319a5353e55a85849a9b154c6914d3f9a7e15fa6a5c65911ae1aaa6a4c50905521d026a0c5911a81351e1a98cb29a8b0a9c6a1c6310e813506081856c88b700e422d4d3f82c2161269ec1e505bd34ee09b808700450d6640f8862825f0d640974bb786b22eda69cc2110d4d1386270844708b934de252829a9a6b0d540bb83d492c7258c005800f001a20fa650c59f194119a6334863c9a6700340364d31909e21e422c4d2f801a2172696c8e3114a1812695caad0ee134a633d8b0c9a4f13843044d258aae265a691c4370a4d339e1598ce71a4306ac55e4d1f8862149a68ec09f0a2131e62d987810f0a140463c8c769a37028c0714d198f0a1e0c3708ac69a2f05dc4c5459d8b3a33b268ac4110cad344e31486549a2306741184d0f970a1b4c1c24d0d86a63402682c55d1a09342e15382a910ad342608085809a0f104432c4d058d021d7a5c2c5b91709340e33d87609a0302946598b47056933fe31882250d4d33f61a9816f07a933ee1ac8cf9814e0ad267bc00f001600d2679c6290d9e196222fc03908bd1af635e84e90e3131e61c38b2315b612d42c28cf30a5931de3c2878118ee1602623c6d30f0530f62d987850f0209542808c3d18f2311c36586df00aa04e40a185850a5a33d62698c42988f16cc3c2878104aa140461e8c79188e050c02a8adb0b0a33ce0438ab4988f095428085b3187a14a42968553096a10f402a83ff188d16762d0859d0fd933c6446850e963f029458f8cec99df13ac2a5860099db151c5d64ceb92fa251c40341cf8cae194c12981ce99d30a141e94ce786ae33960d782b299c70a1446e4b978d962e5c6398780999f33842758ccf13ed338650b830f13cd337e54d84eb14752e5e37086290f06094412386590d4e1aac21884d5172d337633d8cd109d62a4a66dc88b0a1d336631486cb0f021e0c32984b319af051c2e44cd599aa291c29a8a3499ab14cc29d8a2e99a70a1417b83d299a31a0451c4769864a1da2667c30f144d33362818431081d332e2ab8cc9862a1d8a663c107157933162ab8cc494ef29dc2e285c30da62c8c3c1487194f2296c2e98a6a8007108c0018870998b0c943b1447f902a22e423f869499872a3c3a48a5a997b32f4660ca67197f1d1c63f4cbd8e9232ee3a68a98996b0c543b04a778f021e141c386d291f70a9c0f3482393a6174c4e84303948e29142e98a4285ff208c55742fb85fe0c0c17d89a885ff26bc17f89ca8bc70d4c47d45d794ee175c53485e314b1175e2eb85dd14ad29de5428a670ba629da64ec2210d51135e26684d708e91b6611786d8993713a4272880698d7297c5308a5d0de21a52622c0b707020b2260dc15b03092fae21c865897bb09bc13981a6978b) (ReplayFast.packedGroup 6 0x3cb60d48b409e57296c50d8a61136a0d8c35d8f2985ee233a793c27318e53c96693899698e725cc6394bd799422f5a770c99f1a4e288a387c7b51dc11c364b9813700a9172e386806b0e1d171e2e380510b95235603a88d49d6319c47584f018d763a32770c6711dc138963db8e24861b00741864d358f7234d2492c40312493b463db8f009d4f1edc7684e4385ee390a5d6c53b1759339617b8ce489c314ec2704ba789b62e9a74ac6311d2910861fd84209b4b0a946d24ccd8c563332688c26b1a21191e3238ea69be3068c6f84e5b832e396a791c473099611da790c973001a002c007807a9e3f25cc006800b001e225278ec7450e9a2a52590c08d16412d2e4b98b4a98e700346394f1b95561d245324f19862a359278bc3730f093c5618283b305bd3c4e2cf8c689e2300440e28b869e1f0d8c786c2eb05653c2e15587409e13336c5f041f780720c040fb4f078816124a782c2a5077a0b7a781c29d170e3afc0088e48960719ec5814ce78b4e104c6734e0386b6380a780c35511ed3bfe3dc8aba9dfb1a0c77b4efb816a0c6c1654ef986b61dc277bc5571deb0c9c3b247698fc21da2779c7cf19893bc62ae868c9ddf065c0e84eed86f21e1a775c3631b52237c3b84ee983c20b7a1d2c3a507a93b9e1d687949dc700447714ee58f922d62771c195170d3b8620e859f1d59063e0c7863a9dbf33145a280229dbb19d401c830102ee0a1427586091142228c41d8877181a07dc22f86371779349e17c8d269db70a746d04ed9832a074276bc6c50f01249621889249dab1c4c35345a78b4e10642874ed3862a1d9257dc27f15f53b4636082830e3523ee17088fb05c93b3e2838740959714245654ecd8cf22da601c830116d12dde2088b769d97304c5a88e189d930d543b84ec7897a131c38c4ec5892215fa5f7cbef07a53b0e14283da9d830f445de4ebf859602145c34409881211520fec2e703fa0b8275ec11b06993aee35b863a9d5b1aec75686389d73167c616c6b318593ade2018440975719c45d54eb582361612759cadf0b3e23045968bae9d6313ac20e87191b1618e2757c59f0a862df2756cac911c21dba755c40308793aa617688ce9d4f100c7324ea58122023c3a04ea381fe03f404280da9d4302d42944ba18cea06cc5d085e29d3f1a2474ec3130ec13a6e35886929ae729446b94e998ff60f4a724ce4905c53a5e1ac832e9d2b08bc3554e8f85960b1c0a18e8e9d270a7c163837786ea0ddc02a4e91854218b416582c70caa195c0a184b51d1f095402a487f85560ab443f4e8d8f6e32125d5c6b117553a2e31686589d131424283887e9d0f12dc0a380549d0b1ed448f4e8386f61e0a740c7850f020df45974e7f8da60e2c3c24e7d876e1e5a4b3c967001a002c007887e9cf7007c00e863e9b9314046e48b9e9cf314cc0538e751116144273bc091128925764ae800d001e002c41a4e7582ea16843024db98e7e0b7c171816301a902f623b8db908e5022e04580bc9ce7050c0114e718e9a2742737c6f113b539b65308a0514b2286c3e08cd29cd71e5c4a282e69cd31d446e0c74f14b936de233802695f70a0c4034005800a2bea6dac0051b692bc60028af09b3300146db4d19800a3662599c0051665343e0028dc0988f00146234a77800a29da5bac00516e92cee0028b3a87d700141f54c77800a31da67bc0051a3131e60028d0e870b00141c24c73800a33da638c00518f12e5e0028b968db3001436c4063800a018a4a6c00512992f160028bc4921f00144874061800a0182019c00500652476002891c80cb00140324035800a00d201bc005006d319e0028c728daf001436b4b9d800a31c2363c0050d8d2e1e0028c66968700145ce46eb800a1baa597c00516852c8e0028b2e95d700145c348c7800a231a563c00516451f6e00287da958b00145634ac3800a2baa02ac00500a920060028ac28da70014369459d800a2b1215cc0a502ee0ae4071859d100200a2733c14702760d2a732c4b50879398e2aa80f89cc3129c2494df1848e37c272fc24d03ad397609c811c9b97372c44d4237846e095a72dc245046139661c181410f09395e09e83f29cab05040c24e538276047a728cdd310fd393e16482cd063a0742726c7c70f012aee1b18778861b107c20b8aba81bf0c3417240cb8196037a725c6871c0d392671482e095f3029457c4e4785ee2e22722c6890ecd365e3f18d969ac3358457e4dbb8f8a1e52590c15d01a92be620e8b2115f10ae61af81b50571054e082839f02a513de27b8dba9c870d4c467436b86d6028415c4e4184e61e52708ce1103cd38fe13283f49c2309cc7084415882a18f271ec17701bd38ee2af87629c7318145f98c129c6f15443e687629c6b1f143cb4e338f9e1d82718c59f0a1d38be2bf84db0d4938b638485f10f351c9e3cd87270f2d38ae3fd88929c5309c40f34e2784e6079a712c28506c63212711c3d30ee2388659688629c3f1f441d987949c3b104c55e4e1b8b2a1dca70cc5950a21385e1428e1589d61c7a672c35f19c90136116834e8033013400c4e1390c62cb46094e1184d61a9a707c22d077e0d3a690c1af1a4133e61b08cf89c1b055c06d4d2786c602942cf854716392eb62ed8d269123029429c88911759382e3b1875f0d060ca2704c7b70d761de2703c5590ebd38163f086870ecd))) (q (q (ReplayFast.packedGroup 6 0x58c0ae834ea0472a5c2ca8a6ca043014402983949d8b03fc65c804283e706cc17b81f29b03141c76248c78fba36044634fef801a3fba80fc3af07e940761c486dd0f05406e2808dc91886161280cc5b30a0233dc3c086cb166604e40a18dc90b0a310c296467f8e6a1cc413182430cfe08ea80bc06700d21c4280ac73d0595404e0df8ae8a023071c167401982ea05dc00c485f82a23b1c1d3c05d10be0e9a663c103198d403e3598e24a01b300c3588da6a01700d4173500986b63be44098330a00f0a9c0304dbb8e0e36ea802c18507e9400e01e8206a0030f0c1e2800e9fff14ac49680229ffb14b407385269ff717b46f94ff99a1a267a7f8c3c501a60b9a6cfc0a513fe367c515456f882615ba70ec4191c39346e68d8ff09fef1aec3b74ff5914a18227f9c2670e693fc60b384db04ea3fbe005800f10ad346e26d816704ea00320b8c1711a352d2e1d88b4b053a0c141d78f4905c53fb62488f729fd70d543598fb7850a3a323aac00f0016003444d402b80fe00aa33bc80d0ffe00a22a6c54d0cee1d547d94d098b123422125c3551a6a3edc43141d7841a082c12581d69fd31c243cd4fe7853a0c1c7a04fe5970e02ec02781d09fc72cb464c47458e861d127f0c24b05293f7e0e282ca91a3073474786588eab23443aa4fdd877a1e6a7edcc3f150d324625b87d91fb60fcc1f78141064a0154124834b068e32440aa82ad0b5a047a7edc4b7049e015409d8e670692098c15582950d8a08ca7ecc32307de0fc4147814100a93f5e1db87949fab31743ca87051e910e063bf82c901622cba1bfc38106fe01527e8cfd10b013f4e2808b9f1fa315fc089848900a93f3e39d86ad11ce34427e6c5070a1201ea778cb731de22daa5a3c3d3168e0aca7e5c315062601027e4c68b0aa60c4c3b24fc7860e0a747474fc59b72078401a46db96861b6c7df4fc38aa61a1c6364b4f8f722d3a7e0c35106a624645064fbf8f061e042e18d9899b7162c20e8cdb1ec13ef66018b1312253eee12382349f671f047d94fb9837e195a53bc7d914ed3ede5968b109f6b1ac452f4fb3850a35da7d8c7850f021b6e36d8d989b8337044f54faf808211ba115c22b00193eb6124878297d717d43cd451b8a360e241c58bea8a371cfc1668fad0a362ccc3c34fad8e7e02dc1664fab8e221e6a7d4c37106de01527d3c37d06f601527d2c7850f020df4599480788f6201a5f5c73b00aa2ccc5f5495580d225527d1ca610de229727d0c3a905bd3e7e08f805502be0dec7cec223068d3a1e1a18f6c92e725cc7434e8f92e63a3a749c9731d253a064b98e809d2325cc748400592e600126dac9731b692bc64b98af09b3325cc6cc4d1992e63462599c9731665343e4b98d0e988f25cc6234a7792e629da5bac97316e92cee4b98b3a87d725cc1f54c7792e631da67bc97319ed30f64b98c3c98f325cc63c438592e60e12638c97318e12e5e4b98b968db325cc36c400d92e60032005c9730015003e4b9800e98cf25cc63346d792e61b5a5cec97317391b1e4b986c6988325cc6204b4392e62d0a375c9730dd52cbe4b98b2e964725cc5914aeb92e62baa463c973118d2bbe4b98aee958f25cc56347db92e61f6a562c97315892b0e4b98ac2808325cc020403d92e600f221dc973087501564b98054900325cc40046d392e61b4a2cec9730b39394e1a6834702be394a7cdc27f04be1c727ccc9730b6a16c402a4f97816a04fc0a08dbd0e7e14a27cac25103a93e4e17c8d9c9f2325cc6cc878304a60b32697c973001e34ba627c9730be217cc6274f8f8f2a3c9c1734f8d92e6319c3744f8b92e6072c6d58657096a3a3a7c4c6210c4a12bc05c437792e60dda7c3c2511f0b051c1c94f8384aa094c1674f818b3e30ca7bfc16f0bbe34b27bec3990f3534ce4b9800f1a651d163a28a5c9ef71b9438c4ae382762b8a3d7cf7b0f5e1ec453f4f7b95021ed45504f798f5e1ecc5134f778b6216127bac7c113fd3dce35586a504de08c27b8c973001a002c00780309edf1a947b786a8978b25cc3808bc50d521e547b7c6311edb09b41184f6b92e616dc2dc8d99188d39fe4b98e7f0f0139160a282c89a4725cc21b8d230ca6195c49684b704a60152268c3230fc23912202c4d1080a124a7a7c01301a92b8e0ae8f4e9057044c1a64829878a0f0c4b147eb8e0a1e4a35cc535185d0d7605c861c84b739c44ec421b93c204ce3a389d8813b1ed42cf8c3311c222f45728ae311b2205460688df115e238c35b8ead0d7218ec38c871b082e064411e84e504b6326c557882910561fac10d8481020e02746a0835d0bfe04ca7b4c30f05bd3d9e3a689d89ecb14d45be4f63895212527b0c5330ba618027afca0d0e9e278a7aeca0b036626b2498c93113553d6e17582f713553d660b183c69eaf161c2bf813b02393d5602785ce9ea7284435d8a0a9ea302947014f4f811a04727a6c2f3073634d27a5c6670cca28f27a4c973001634627a3ca4b1dc327647708a7a9cdf277473789d899433284523859514d13d1611483468993132425282969e870e442c3857f027612cc2e74dd58a8e37527a0c1e305bd38f605282f91c793cfe0a183969e7b0c4c1a7819d03cd3cee0b28f269afb178c5a38d7c9e730f0c79a4f378e121e4a79ac70b0f293cce13a87109e6325cc006800f001621b2797c7b51d65) (ReplayFast.packedGroup 6 0x211e1c8906507be211c84b857f174e136c75b891b80a63dba423c3911236003c2c284410e7610be0298f7287bf09d464e8f6e86570b5c1ef832b108e1e1c19b837b06fa406c02a8435085e4302423c3df0656190c4238501203640ae1a08740908f0b5c1ef864f065641b485986430cc640ac33d86830d0221ac75a909f0e9638a415283a90e82141c84b8fcd112a21b442b8847002e01b401986ff0d662c047128962a05740ac19550c5959618442bf506d80d609b4133908918863ad42c28063066e044c217906ca187002c2698eb4a18321ac85fcdcb1d6b142475a4af1853a0c1457882c6a16f28ec4df8a9114be42dc4d050bd8ee6167c5268ca3149d42ee16790530b090cae1958cbc9bfb0f946fe486b894e0ffc14c432b86560f7c16b83b5076642cc321886b212e426c744486ba16621ac85cc5f1213941b612b805486570cac65e5041a08241b43db8a2ca16f112c22d4eb9941e1acc508432ba1660f7c32182d707320cac218850120360404829886b0f1e17c42f490190e82024c08e8063112a21b401080330062218409a83c706aa1ee460e82d5066220a407b881f12ba218c659432b87be193c32182d707321044195878f0be217a43c08c430a6e19ec3408eb90e8216140498101156a01446b19001209a42d442d905ea16b312c521485ba072216c50b8a251446289c7598a1e90b70d54198885b181a39a48164eb98a0e14244368847112e218444d8017207214cc75c50b380d2310c832508386a60cc216cc0f905b203fa7f7c9dd13b227344ea89db1d66273a6b3c74714450cae16b832b1ace141c284908900c20f1a6b3c5810afe057c6218ba380d60f1a195c3df0c9e190c16b83c510d61cfc2838509006a0084019861105c6160c829811d00a204e409a82991ac60b34233868501f20caa435c7410b0215fc049861087bf2e8c28083df05ae406c08d86110afe0d0483b8d670e9614041df9099001e21aa6b3c3b9077a359c2f38fef20e31d243aa4d678a021d04201894c8c23310c1ff806487bf2e8c83b850120e21e1c80d878120a60f7c6b384671aea15fc3c7861121060f22858c29d05953d767ae89c8a15f14042c190530a5142b63f08b08a0e341c465e50ab988615fa839c08d01a941c65d185012036057c82990710be21e443c785e9212242ac007800b20e60472855c4110cc6099c1da87351273413449c9039a072289c3dc8a7e92733f6c49c90a9943642863a68a22927324e431c8ac911c23b2482f509188ca12b414d50719746406c0af90530a0215fc25383ff20e12e8e8488ba305ae428465e50a78a862962852c0331c91377e6ef8856a147002c697c7451a5d42861c89065213f0ef484c909d92ce426e3a88754a12341a45d1c39120ca0b5c8478ba321220f2482c87d90f0142461c890652132246c848858297470e448328663197a0e4484c841112362e8a84cc5f10afe425e283850900c92e8e82e8583001e002c79885e9112e226c4bc884700de14cc2cf8ba312b1246e007800b1236110284aca7b21271d3452c50918f1e1e02829c08720a5423e65e908d878640c2845caa314561f0454150898a0e14240315043a0862aac55187a9150535fe5468a9d1afe2a8a843c9390ee14216033908380d617da840c05100a60e4a83fcaab15461eac515507d94420d8c4eb507b8e9a29921accc5f20f20d643a7867d93ca278c4fa89ab06aa19f21acca0d0a9a0d645b1507993ee1d44530507782ce057c5cf5075850a2882835c93920d62a32839c05120e3418c21e506f877e0f04006506d8f3e4102835ca9d0d622a8a834c3bf1979419e13a826d0d4d0b5e16b8cbd20c240c2832c16702be160a830c3c507860032829c137023908d6027823485af32f416b850120a601a400885f10afe372424284d5023a04dc830906388ce14a2830c501002a10f4316852920c21d5c3c950618e820a9c4fc505f940a1d3450642d7802a417c316864f05ae121478ecd630a6d1ebe4de8a0d1446334c4ec467d850a1bc43598c8481fb03ec07e813d017d153653d8a0d144627646a3899e8a6f1d1478e8a6289bb284451389dd14fe34344d142fb949e27745da89a285af0b5c65e42dd86fe0c1416342d7a0be193c316905300d601a400a8011073210442f8905d0afe047439f8051009e04dc09c81350f0e358c14c82cd08ce11ac23084650d0a19f430f84dd0f5e1c2411a81a703d60b7416b83b301fa14dc5538aa31506270c51589a505f6153229bc5371e3a40ca82fd05300d2005400884410722014408e905d197940f681e8a48a0bb17c42c1505b8c7a25644ed81b3137d40ae8159059997e1d1455449fb952e1d3c4fd50578e8e29ec2ee8a5ca0ab2a9453085dd14fd414e81d8cbc997732ec533505194c2413e3a68a92a09b2994825c74d152d41265ca89a0a08f2a4c2258a3ca08b07ac0d35043a0862a943d08a7ea0871e7c3da8a84a0832a943d18a26a07f298c2ee8a80a07b167c53c503b877a40c281cc7b70f6a287a81bd0372072265429f8a46a07314cc29c899aa06f29645218547132d40d67d987fb116940ce52c8a4314c23ae452f50319cd240be4f5874d13e540b64f389f713ea27cc56f89eea0570ef44fc47af8f5e2a8c55387bb150540a6559876f1432409e2cf8a1e93f31d144fc875114c520ae1bb882aa04b)) (q (ReplayFast.packedGroup 6 0x1aac2478712867f27d435989f6866b40ec04740f98de2389206cc33f066a095a047c2d709660364321864f011e419c07c8fd31c16358c3a585010e8232fc6854fd3802a0f945d38167001d36de28f8db69c1703e482c4dc58042081a07cc08f01b2190c833864f05ae12cc2c48dc507ca14dc33d86830d02358c02185010b5216d4292851f0b663e643a08fd30e5603e41db8cad0f5103e61cc83c71eb20e3c0c1815904ae03e41088e0b0f3a317c7af89fb0af343342bc472b8e560f1c838c7cf16893f4e1cc83c50766307483882a70552354c7b88f31219a40e441f801700da334c75cce210ee537162b987910d491eae16382cf054602ea3d4c2af183e2cd400543e58a0e0f92395c74112a60a8c03043e5802612447e9408f811e32f21eec3dd07ca29fc3d58a1e87cb1ea43d68a2687bb2a1455287c114590b662d78054811f023c39582d8846f28c452c8a5f14ba3acc530408f997a0b5c1f28f990a3e14942da80d9086e16a416c81670ae2193c321878f0be214dc34187630086023c1da83dd07c2003411b408f8e820b540b38dc5011e0f1a657d0cf1d721dba16cc2d705b2004c2838caea083410483f50cf97fa43264ee8baf13b5431e16682c7061202ea860c145028e0b3216cc2d9197942e618390b085b30b5c1f280d90a02190c16c90309e3b09d43c942d987860b621f2c0d90c9e190c78e82d687c70f8c1f2862485bb0a7416e509f834e018a831c29d05993c762598f1c95d71f245754aa195022a843e08a289ef3293c52387c114311ef63de8f7915421edc51447bd94562a9c3de8aa293f30c2485842d9a0c641c43a040d985ae0b6406c81670ae60f7c4fc8a5119ff136c00749f985b20b5c06c857307be059c67f8f99195a12cc2088663087a427c65e85b30b52059c2c485f113f1427e343853699ff12cc27c8eb7002a2e9c00740d981b232f2656c225001a18c465640d985ae0b6419590c108523e642d985250b52119423584670966361c2c484110cc642e406c83b7076a4324384800d13f33cc40058979213e01ba06ccf990b6616a428090c713f21a2c06c82750f1a0f1c7ac876302b2057c07c83290b0e254c34e892900c103667cc85b30b6a16a42808589073233fc3c9879d0eb203640b1815f00c2025c485873d0d4e08444fd8c5f1ebe0d6c2bccbfd10260cba06cc187078e03fc83383df00c6036439e8579012d43361ad83551395432e04b8060a18f162433183c50786432438490611e62002c81c90c6a19332a467f87931e62002c3ce90c7802e3ab403750c1872213e400985071fa542e616c870115ba14da851ca0b166e2882195c4b3088635d421e85010b6a161c009832a85b30b6465e508f86fe0b3a7f9c2751fe5313e6278a830f5a28aa627c7a30f42287a423c7e11b290b6616b88470b66147c2d4850109661624208866305b2059c3c787910be24244627908f001e002c798800d12f210f40378687213f005c3da8eaca11f1d8c13383c3076a1cd48478013002a10a42018741055e0c74346508f8822198c21e868b13f641ac81c876f085e237c43188af0c72282c4f88a2115163b444dd408f8e82423c494808f1a5d423e03180db054234be07c8328989f34bc3a28c4e9a5f0f0c4fc42d9908e140416b82d9002632be1ff8fd285b3211c2808d7305ae3e642d9851f0a4a16d42d484b3087a11ac69790630a6e1a1c34582d90f9e1e4c26a8cae85b30f1c0c3818305b241c43a0863317b606840d2819b01aa095c580838ea0e30a9c1548064885f41ac217506997b63f4a831cd731886002c7e9c3410b0d35ce034815f1886161a697c2d7108e16d4280806b00ce310c657c58716ca047248dcd991831211e16b84f9072232f400983410a0e161c395c5f1200240c2217c8ad165a1dbc6bf434182760cae0af811c85af0b5c195842f1236190c3279067108e10c4280907706821cac8618065214619ec38990630d4d1cae1a0906715963f4c5cf8065044e0cdc35382570e561c4a1a0c50106821e44353833f0e810d062808b9f06822d9a423c91b1a5e211c3409058908f211c0b3842f0656246c32190671a5e21ac6b984db195e428a423cd2f0656246c321864f085e360442384891ac64162831c33f16cd346e1bb82cc9237423c48d9077085e418c83490c306560b5c68d84291bbd346e83b8d751ae6136c8388d1aa11f246c83b842f20c641a41de90b8a0d341a42175063885e0cac16b8d811596226c697874910ad34be81d842e923710bc19582d70722419475a8847123635cc3c884db001e10fc0328d2f0d0e1c4a6b9c6a50d521cec1a18584923709d45288062908f15fc2c1873b06861aaa217c42f20ee0cac423864320ce0b5c218891b174e002c42e491b8a02419c48d4caf8cf61c4a48dc91b0afe123c42ecd73113510be19588470c86419c16b842f02ce2e9c00782990d02059c851442f8656211c321906705ae360414c8681085e217448dc509195e002a217c15f00c214242c0429990d610bc14c4847a11e0b5c195884720ee14047b7909f0026002c6e484db20a6418c48d509fa11e0b5c195884720ee427c28090c1085201948388856a18335d42c2811d00a2013c859ceab1ee5427e84782d70656211c83b8501156e41b63aa8d738e9a3c8248dcd73123610f27b7c5010afe16046ba905320c5) (ReplayFast.packedGroup 6 0x28245068a11139228144ff844b09d614ec1b1913493cf02244f3886d054e27ea4f3c9e720a13d6e3a68a6093cf433404480992116279c4de8a2300f6276417b82a7056a27cc425886311ed34c63ab875d0f2e1e5487785f30be21c2c88b800b001a0aba4f3d0cd013243cc89c8c5f18a2279c4d889af089613ac29d8f5b2261279e4f38a1713ca112c275853b05da44c24f3c74f05ee279c15a844b09d614ec6985139811202641688d53054e23cc036883f1136112c275853b226b0bdc898cd31056943ce53d9127054e0aa44304299983a24a41508e5081db023c29b8def0822198c14c84f9088210fc1c8805100a6119c343868b01da1f3c5a287970f2a40842f98df707de0fcc192818481db37bc87980ed225744ac5058f5d1412280c8988a04a257422c8958a4914a63ab4527512ba256422c89a8a8d138629944ef9137836644c289ad11d11be22346348a5b225f3ab4530512ba11644bc53f40eda102014489080532256014c3a0850901da07440ca8da1206144c62998c3aa1e737bc88990f3226229245298a4b149e44ce4d98a19139e1aec7215131a1164494897859f162b2a344e18a2b13be06cc58a85e2a25f2a0c53c89b913aa287c896c2f7123d43ce84080512242014c879912b8e7641fc166819b1c9d43ce6f791132116014c3a0850901da06a40e881970d5635fc5248a53148e286431e8355155a42f26bfd06b2116439c89290f30b3e270c5158a9d1afe0a1437888ad21f3230438d50f3950629e44dc8a1f12860d54605c2851e010a6629b808f0c86193c33d86811ac6009c435805122421d0460587cf0f2e1e542f985f121e60a643884c0b8cc6104404785371bde19ec3408643004e21ac3278d6300a244843a086830a1203b48958c0aa14f33545008a13141228345018a1121f22812605d08b19aa302c28790b4a11740e48454cd599aa28c48538a429817223c446887911be4474605512b8a6e023c6f790f10e9a44a68738a4aa1e343c453251278e9e27ba892caa30b3e29fa873d0e7152d03b60298051224642043e78319168a1e541658b8701da37dc1fa5123859a0b1c18f80baa2431cfc2c28d3f183d37be3e68deea23f0a9c154886ca23b1dcc8668a091392318c4ff4c0b952e29945518a83181628fa87bd0cd21ee272288dd04d18cb1dcc3b78c650d66284459b8a2681cb0b7c07282e6a2332a7453e8e311499445e6398f4905c944560468032a227284c504859f140544460b29110a07f40fc554511182ba160a84fc5eb213e160a33fc67f0d4d427e0aa86229c5f123c717422b8456427a183c29d060e0b1a887c139183d427e3538f27213e1c4a886ca19145638c450f510b9e4e0b92884c74d1409441e2c085850be2310a882c75114b91d0e3a18a7aa2071e6c86c8582a20326544d98ce314312ed652389d5176a266a87fca231d8626f210ec3330662097410e50fd936a29847618a1aa1f71a841128583021e015287cc4eb089638c458d84589f57019c0348faaa1ef0d8c4ff4d6d93ce27bc4f584eb1ad9329e09c8ca69adb279c6b689f29d133c84173874f1d1143d639f81e505cd43ce39f8bdd2111395e0a18e56a1e329642cf8a42853321ac14c90e5001943be62190d90be21e62876ca27073627da874d0e913d141d683a89baa1d7021401950e987362862873c59f14f54396352826f0d5532763858c9c837706ec0d350e394222ff44ee50078e1608843534117822e018268cc2a9200d0c461888d18a1c318e45568ef88623078c16f82e7062241ca86fc79b21b215fa86ec1c7058d436e14583ee9c1b3be44ea46f98df2406c7068528a1b3135462150d78df2406c29485f320a543561ad8332a1a718c411586a6a1a318c411286aaa0ff15fc7068584a06b1cfc17382df061239da815c2e105be00cc0f28f489c1b05848294d198016346463982e6921703fc4858e0d01f5398e23384650c39361e5058f5d0c79187e2c1861f02aa42ba685cd75087a12cc2bf4a51851a1cd237fc00b02391be62bf8f6f00d2310a379d0a30ee630cc632433594262a0c51589df1a8e269216bc2d70df21bcc54842d795261bfc54d40d98ba2161a047c08f01b229442838d7308060ffc283902b219d036619a808f05ae12cc86580d91b0e190c32786831ac614047cc907f1a15361e06c82d709660cd4865808f0822198c6c38441087a16a42da85250b663e6423584650d1632f41cc83bf075a0f043d98187195a002c4bc8f491e623c7c699801700de398c35d8639206a257206cc2d709660cd4865808f01b2190c32786831ac614047cc907f219f309c3a5507f877e0eb40c1907e81b30b5c25983352196023c2c484110cc6110421e85010b5216cc7cc868b20d632f41de83ad01b227ec23c90390ede308e46f88e1115e22f431c8a8915162b0454340d9877e0eb40c180d91952308c3a04ca9853e32a206cc0d90e8218cc111906f04ae17c419b8586a19719ec343843ca0ff03643a0502b8a0e41fc8154cff8b0e04ec2e74a5188060ffc28386ab20ce29441a1858702ce33fa83fc3bf0be2003a815d02b0b0d3f4e11386aa9c170f2c6b9c1671ae532a615581d2954f1cf431890ca8f631ec45418aa70f7e28aa3d9c5f10e1232a23d8c7b114521ee454047b18f621ecc50f4d1b853e346a19ac33520b1342e83382270d4e)))) (q (q (q (ReplayFast.packedGroup 6 0x23c0768c211852023c0768c21004a134c5ee83390e81089e0038537004a03b433d86871aea161419e86a90e0230b2003c537004a03b4013808f14a232543c38e89159616047e8883f00c60184010806510da044c113834716be0a943898def120a1e5c4308895000e1d5c3ac8ea3004620d429490af9a4e225a744c08f01da29447448ed592fe372a744c08f01da2944614857d8afa0d241568dde992b023c0768a510a6e30b43e587010f2930b629b867b01da1a1c6ba8c299d6a377a610ce950afa13ea5eec73d0afa3082528c2ab19290ce6156833900c63b5227dc2ab09f525fe2f982ad0236383c86148ab951e2a7c5568aaa8407078416f8203034d1f4638387d114a115ee2bf8581094e044c02a402581da023c39d873f0a0214246168391004a3a548728035006601940308e88804b32f429b8501185a10fc345868708d6119c220805300a203b4013808f082243844bf8def004a140428480bf0e7e1cec331906b18522f743ac87cf072e43e40c38347069218e407f82110af622ac45990370f3622e43fc86ef22322b9417d4c2d8a0214dc28480ed0d0221ac6168e95215d30b629b8c2d0f0240ce3e18cbc985b1cec29b85010c9e358c02880ed004e023c8638cbd0a02142405f86810d0619ec327873f0e7610443318def21c233545ee87570eb21f3c0c38ec5209a2c6c3ce8c2d20652c6e66a90b716364462616c67b0e9a30b2600c6b31802328a616ca4b185a2a4a5eec7970f2a17c45ee8710a18f1424857d0d91f993b0e8198a64992f4494527470d86c6328a291ca9b144a3b0c4df44fb845e0d3a013c0ed011e0a7c01384fb096614947cc8377192e346a27dc0270a0203b414f853709f61c3423385230eba35d416587411d6a34fc0cd80631eef019442e470d8a6e03b4013850109f6023c294870d1a1635d465e85010a5202bc14f85f1218e40c2386c0b709f60a7c219837700aa0d1c3a08223044e18ca27dc29f0221009e076808f09f612cc27c802706ee2fe408d870c89f703b40478f771d6a3bb4208866309f6110421f80510a6e1a1c34590af18523a5488f835106da44b6835908b21f218e456488ad11c2230484389c3152e2a8c54e8a2b0de2320288fc29f068e065c89151038b3e293287cd08b20d62a1c5468a8b13762884544903d0de20a1421790f8a1c304642f991029853225c037801710da218444d86bb0a6630a47184aad92b22ab45dc44fb81da023c7bb864f0a6e19ec34090af09f63bb4845841121c23354888d04d20661d34879ca9314962a44616d0e71859438675a8e951b9543663a6889aa18f2ce41859111205542be6f78cbca00f1a9487287128e1b193c14f843506ee346c1a38bf902261c3486382231ca13dde14f84a707220ddc327834717f2346c08d870d044e088c3084e6da2220352698c50120fe14a262fd0eb1c91307e280907f2036310c0349052962b02e403484cd215d19a64fa874f15210446321874081db32f406cc0d90a6e1f0c61e87810f0612cc27c8ac504a2190c6b140d9811e14dc07680d90cd2119c14c81108d430c3c818467d8d3a1d02334c5011aea10f4685805109663ddc2f985f120fe2ad437f852916ca1c2c3ab879482230364047853701da307c08884110cc61a2c3348b15142519a629b868b011e03b406c8c1f02220e3c2808def082219a42c48f990d4219f45058f5d141228345088f53139227fc5a08aad1dfd19f61c7908b223a237c457884d16da19f454589c1144e178c4ee4b6d950e26f451185e313b119f6331867d16da41ac82d8a891376288407c89d696db3274868818303ce074c12b8b6d1aa60aa4037806d0bc620fa5b6c74105be1a7c3ac87948d4315cc350879b03a6436434e81990e8119a63458467183e04442808def08221be4294809920fe19a450589ad1eba283450889c913fe2d041b182f716d919a6845866915262a1c4de8a23225a2762334cc5f1516270451389dd036619a42f14c5fa116198c6988c5f18a61aec8704db7955a18e2698cd3101120a9c037891d00da20fc174891e9a631d0434e86310f2a43ac3ac8e48983f140434390cb0f961c9c6ba80511eee1e542f985f10e0e1bfa088c501022235d421e868d00a212cc840831d224241fc16441118d161404088852508c240c233ecead18a5118614e830b21621d040cd89008223119423084670a021be429487b312a602bc875806300c201ec59c874f12cd036629b80ed0a02023c321864f08721d0406c87cf022219f414c49e7a0f21ed453d87b5212519f63e78db70eba34c48908ca70b090a663e78b09206104465a2831906fe148c16740d98a6e03b428086430e821a04341867b0c9e023c6f7866305320e3c08885890b6a3e64350905f01b2447c4fd40d9a0a243cc84580d918be2ff447287fb0cfa44e43d7467d93ce0abc04985870be617c400590070cf9279e868867d8cfa44d43a88e6d1369036616882a705523464479883f1136307c275853b01b2355a350c5730f36436438586a106b3060c12b41118a6e03b428086430cf61a0c3a0808f1bde422c14c86810822198c4f387570aae1d7469887970f2a44842c28d3f0be2040408890731e4e247417281a320f21aac8268359226b417c89a913994460e6c4f951358cfa0e6c898c74d1435279e28085290132279c50089ad1426) (ReplayFast.packedGroup 6 0x14dc03b879d0aea12cc04780270ec60a2484587bb1de60c8c60d868d085203b41a58fa904860fca144c57d2195009e00385a90b663e6403b879d0a6e15cc259808f094e410c144908505221a1c7558027212217dc423815b0e2a0fcc42bc2470d551e8e4e08aa3151628444ee89a303660bf46b0434b9f520d2a03bc7a30a6e001c2b885d10966162404784110cc632f46f78077158a16cc1c287c3000a1e0c3ca835106f6091c37780d9157e004c00a84031236215c22184670d161d8c66482e9206e223c467ca5f14c2296c4da8a5d13a21ac4467488f90b622ac287888f11262b244298d87116b1d345b648ab936629345248a19201a273a42dc9c1149e2a2c53f913713b9215e3408cd50cc61a0c217904f0e9a334453d8f09149510be5308a4314b228c44da8a1b17c213ac1428c0f114501de65e85f30be2023c29b8def0f46001c2ba8573096616242088663085e173c02781450282051c42b8eb708861104345800f0f3e439487c906b0c7222cc56487f911c2216c895807718ca0c7c52990370a1d216e87c906b0c722b244708349053e0a9489689fb21920d8c6198a2490af001c259808f0a6e32f46f7842f0be617c43d185730822190c32786811ac6335400790e5222110be3d18cbd0f76001c7cc85250a3e14dc2f985f1011e37bc2ba85730ae212cc2c484110cc6216c06c8013002a100c214800f0e821a3464e8287085e0c740e38857059d10be83585d1055e10bc18981e3113e1d8c612911b0f16237c4708277115e22f4108863918d628dc53c8bdf1515216e6d682a505f60ab439e8fd310b610a4728485b8822198c21e800f043e0d2c42bc35120d641347ed8db70ef11eee0038f99011e15d42b88111086203b417d87a7855a372a1c2c7d907090a260038575011e10c47cc80ed05f636b4156894c83d30a2458483f303d2091c13b47a38a6e001c259808f219632f43e5857c8e872a843a187bf0f76289a0c0c26b03011be61bd8ad6887f36a446f42fb8556088c1a74007800e004c28383ff080610fc17d857e899b155c750443f8f0e161469f87410676397217dc43f000e0ffc20180250a6e141c00a8013011e104433186f9197a37bc88385f320fe2ad472e804f026a0bec26684290d1607443cf903120c641ac87c8639116a214c89591131afe2db44d989cf1c8628623cfc7cf07e637dc3ca44cda20e2ad40288def0822198c22190d70eae1d74266893885f717c42f9800f04b2141c8838013156a04d40928051020237bc1ff907f08060054208864f085610c43418111209a1e7c60e87a32072198c8538cd5209a1a0c7f7835b05f60c5476287570f2a1bbc3d288df11c223644468c0d0ffa44648868b6321aa0e7c10990510d661c6471288eb124e326c4dc47a5a17a1e9453e42fb99aa41348538fef06b62c6c3d288df11c223944468c0d0ff62ed488682fb2202349c5ca47a598ca328c64b47a38f9e0c3c266479f8cc60abc3cf9039216a417c42d913521d91e7e18c837f217517ae2f385eb001d1c4e53c87b515151be60038507080616f661390308af727bc2cf89e886db440c53e4263853e0db418c834704c60fba21fc00707fe10fc29b86870cf6141c009857b088601446a7457b811e001c29b857b0eae32f42bec5f10be61e54383800e8af714dc003850707fe100c012843f0cf61be2266cca71569129e6278aab150a1ee4516443f800e0ffc28384030a6e309c69f874b0be22d7c00743919cae3b7a1b7c5350a72264a19cc339155228a43d68a8086730ce43d387a5143d0ce654287bf145908ae4e781b313650606132825681cb0ddc1a34027899a136c39a40258a0e34fc71790e5001d001e04780ed004a14dc003879d0f02009c565857f0af6129c86587972086039473190c5188635d4155822300d6193c45540e581da129c865808f2082377c1b78a50804f03b429b80070f3a1e040128027011e039467a8eb50b0a34fc0898cbd1bde17c43ca8f271b960aac006811104522d7c1a3908b0e82066c0c084671612279c4fd422793de1d3c53d418197ba10fa072c08f01da3084003879d0a6e03946f7897f0f2a218443687010f6a005a072c08f01da30840038537004e039419c857d1d6a21b442b879f002d03963ce867b0d0e432c6ba843f095a3ad443688570f461e8444a88610aa206042de40078a6e00940768027011e10443318007044e0d441158acb0afe1604862857b15b211e42538c43067a0dec12890cb00d622ac685839120d6119c34585290e2639cc0d080e513f6308c84348ab8c861a0c389422b844e001c29b802501da023c67a8eb50b0a0cec11587810f861d643eb8741129a068416f874a845703b41138025000e33d42c2833b022634fc75a8537004e023c11588ab0be200340888741033606845af8c29088210fc029846705320e5a614cbdd08ce14a473980e520612f7621e868d00a60e5c779828b0646400a5afc7cb18b922ae0768025044e001c67a858506760d442088663022222ac78d874715222ab45434713984e4112115ccf5217d089e003802501da023c11390c50af60aac7ce422799ea3ad469f8cbd0be2372c1558f450019001e29b802501da023c0038227159615fc2c08fd115b20464128822b0cfa1e6a115c4a72196123c6ef86310455089e04780ed1842089c0038ed50673)) (q (ReplayFast.packedGroup 6 0x289c1a989dc9d531bc43598e2513fd3426596881f195e34245b14ea389aa3cca3e9c7d31cf916be68786990b5e3a8a08bc58721a2045a655c70919553a8e0878582959722ec5968caf06db162464b912906da15fc3598ea2911f3604088888e848b140444786cf19e6091455f488f892236044478aca9d4711e45604e89975e2a4255ac73d0c8a0b1a550c00d00162a8455a4e878c5201ac24788e70d5a1a9411886cd002a01f422887b291cf123c4734d718f2e09d46b84e638e12245e24789169ca3200412383929c5f428c6fbc76f0ee63d4c35d8355144d373e005800d1b9e01ba6efca93150e44a47fb4d959ede256268dc051096e2f4a33fc3c100c20b6628482d8868b18a41a244898c521c0436184891a361a9c869867f1b2a1f441184d3982720e4a67fc96306b63dc2619cb9f1c02057c829495992b22e7a456c62920ce1a9c72d8658826322b459688bb02611f163e28cfe97970d6c7544bb986aa2cb440f8ec9065e1abc69c4959a0a638022bac2a50ae91a5e5218a591f0229922bac3bd1faa3e3a261c00d001e01ba11fc6ef1fb904c6619895917721adc75d801f09420d44098823f068e2014108887d0d2a130c34b42898aea0a221b6c36d15391bfe37f800f1795361e3c98723178d35fe1e187949ae30f147984d4f8de6444c81e836d0d6e3b2450c8f81143d032e0bb80ca82ff17a42d7817f0c450c8619083f49a6f0efc51480629a6743343b84d1b99fe17c414d448980a2014c2444cff8e021e4a012c62f092200921acc04f06b11226244805499eb0edc2f987988a9f141c2a74bc594ca43c450d8b37140912262448bc49953287c59b8a08994f1e3c7438586993b027c1864c958b6614043c2878106f2366425a84ab20fe380262fcb1919d9317636985b9189f16743c24c438c760c3431c4c419a7614a25cac4c9052e133c352431784a209341034271862e0e0c2db8ac5038e0a3c5ca82dd058e0a840f6827104d60fbc3bd82568f570c5c1c185b3158a16e40e387aa985b0a5c2374c0f9ed639fa554cf831f31216e2808c0f016a216c5548f9886eb0dd47cc4c298a0e14247e24c23827a04fc1644c218e6a34dc3544c0f8aaa3a82554cf83000d1cbe3978aa9165d302600384b897a715fc5e9858297cf16cc5a18ed70f022cbc6208139203638025eec00f12f12e5618b81c7040d2c6e5ed82ad0e812b661a9908307ae05d40854ad78202420a038c07500e2182a567c2a71dd10dd61ba81c7053e0b1a565c0150c5e3fb255ac03117fa20fa555ca0d166e288a554c13f0c452a8644b859f10c120ae14f882b00a928a631882ab0db1279e74a8a5109123ea216cc2ad05b123c60058d328a9f18bc47842fb8a02153c17d497f8cc610445f38006929b09147774135826a01e249cc1b31d75249e02988d0923702bc70048eb94722a4c5df8a7a919f2a6c53e8cdf0e31223e2c3813b1a1d21fe1aa8fb690b7155429e4847819e00ca409c29d0cb20b2c315862d18bd203e32686cd1d1d1eee05882ce8a7b140429e479f90962cb477c8afd0d5e2b3a38ac5bd1f3235c2381cfcd181201ea1acc501016e0d6237cc35b065d17ae32580068bcf22ec34945bd9f322e7a2b8c5f10fd5119e1bd8ac488870ab475e44419dda073456243599f3214b216cc11b159636b41a485871f320b640a384a90b9d0d2e152887e85b316ac16c4345891e1c0c3524281850233aa17dc5a90a4d0a266d68f988223014c7aa40ed97f20d34136823281b318ac3168032811f3b4460b8720804f141c00781190b0d001e013808f000e044429b4007800e12cc06c80ed0882141c013808f0a6e32f46f78f4281db009c047853701da04464078cbc81db14dc08880ed07fe141c06c8027000e12cc0478cbd1bde33fa0c0c18103cd0446327864301b2009c00384b3011e044429b86811ac637bc3cb886b0a0e1f0c67f424380c61c420f4ca4709d628ba088c64f0c86036400384b320b2358c28390ce81b3009c0038589011e104433185010b6a14947cc85b30a6e32f43cb87270f361e743ac87cf022207a406c801307fe161c080811d00d2019c3888abf0422091c12282cf209a0a24121874d225d090e5498a2313b228341b182431c110a264eb8a0b2146090e40990d483d314dc01380070966044465e808f0f2e1f3c3ac87270b523e6429285b50a3e14040f4846b08521a2c121811b0232061c07f907305120b84818428999520aac19d834500c60d62121c2fb0f4e36b20f4ceab0b7904462808431022203b4152903081cb071c16540779a360a7c12280e4804f001c2598537004e090c03b879d0aea15c42c4808f0822198c0f48def0be217cc3ca85e71d6e110c22084670d16004c00a800f05121c2c5628385000a1e0c3b186f91ef20d4448d82e9062a233c1a5885b0f8226446d889ca8bcf07a4047800700ee14dc6f784b3004e090c3418289070a41442be90948b971d3453d457d8f8242a21a5ca5913aa36c44cd429194fa1f0451242898b9e422c0278141028e1e7a0f4c007096614dc013824300ee023c14482911d6e110c220868b03d10a4629b8077000e12cc01382430512023c321864f0d0607a46b14289a0860e141ee41e9802a1e742b985ad0c1a16bc2f3860f0bd6410402a90070b9607a2121c67b0d0e110a013c0070b5216cc7cc85b50a3e) (ReplayFast.packedGroup 6 0x1a0434183b10cc61d345308a0513a226d45218a591436410c693846501fa265a3fac7970f263ce41e28c5281fb14dc3ab8683062a03f4385878d0e1223ec068911681fb14dc18a86830d02010c3cd8e8707860f147a4800b01f911967e287970f263ce41cc83c50e123c7c66990011c422a8217dd07b20623dac1d887f5197a14dc7e290be82ab16a417d84651bc22c940aa8d948feb41ec61f8d3f20610cae1b185010f261e6c3ab90770b120cac704852b0fea237a83bd0771b2934fe86386bb0a6e431465e8d3f1ed614041d886631f8a422c3a68a051462296469984eb11be23844578c0d12fe2b7c38c8a5f0dde1e4c3cd875707860f14295875520a62cd2863cf6b1eb534fe28085a9210a36546ba8d3ea18b40c465e853707623dac3318fc51b9e37bc3e6879321861a2c85e8a13151a270c4ef8a2b1ae2390c384906aa18741ec1e283c3187e321c7ad9109219a1d3450d875514621edc384841d155a297a6e7cdcf20f642fe34590bd8e9a42ee79589d09cdb293c8998a029b9f3fb483d4da194c2293c5458f65147930b625b86ec984b29545338891134d2bc65308a4f1122268a1efc18107be0b9a4a9c8bb158125463168950924f073480a8f830cb11486612837f0a420b3a436c501124d1cae29b850112a60c7471b868b1ed6198c1ac80e5122e0184436806500c6005c01a884510c200844ac8dcf0f6a13ac2c48f99200e071c18b86ef21ba0b3c3cd873d0a421caa493cd751a16001c2bf842d0dda14947c140e592360a8c05780e51f31245e2a7820308a50ec61d890308c8b1e5c3c987871e6500de01b80651859121e16b86f1153d0ec648b85010a6e0c2c14e8da10bd61a0c1ac8641124e3e6402a891b0a4e1d5c2ab83b107260b1c0e28e490066121c73643b18a020a7418589271f32149c2ab891b06b201541d881c50cb212ac57843b1853a0c2c1d846418c8a19044094da1853a14dc18589170a023dac65e8741216e1b8c5ed800706b23a8c31981a103362c046d090b1078a02d406a4ea3853a1d04101840d20022b8c59c4c2986161e5c3c98ccb1d4630a285bc29d0a02254c7b789490d16342c84887570a5602bc8758035160142463cb87931e721c2482243b19c92035414e80670762079c6d050858a0216a42a88526922f245c82650738d060c2c8394917922e40c2608c5370f261d6431485370d0217ac3c9879b1d0e1d5c4568453101e153c39f82a30542018c3954917997a14dc48b86830d023dac331830b053a3f1483990430f9a2bd43c98f031e22090c6085043a1163d6c821907f8e9a297a821c6f10d66410c50089b110fe285a821c6b3190e3acc8218a08a0e70a742f58629101e307440985090a0e41a60e290a4a0c70a847885059a1d6240248bc9171ed6416437180070c3232f27d7c5591691186629b8def0f9a1e4c80b8f33087616ac26784d51f5e0c7457a876318521e1c1bf817f00aa2f4c147861907ed30a614e8c290e8241a42bf4faf8d1a3bc42ac8faea0b3245c29b8cbd1bde1f343c9870b0e1240c4822c3c51e4e3d24580502b969240c2803cf7b0edd400e4d9887f1431245e48b907a9a9f0a74185906116723684815819501a23c0a48bd109122e3dac29b8d4f0d16400c3898a37151629245448eb314f1400e29b8d4f0d163dac7e94d4f987e3dac29b8cbd122e41ac3318ff72116353c46f88af0c7606a48188fbb86160a7485882c701320d44801900720863eec4da8a5f14363e8c43f50439372287c4a1887ea00f29344d98a190de221fa801ca61149e233453f4ff79f8a40c27f7ca470f6a293a48bcf6b0a6e245c3458fed9fa630fa261c00b09853f4e3a68fd194c229645188a430d763aba48bc9172211314e3848f70922f3dac3a38537122e2a3c3898a4914f240f452d853318a60c2c14e8f6f1f8a1cec2848507214601bc46f888d0a22026485882c9032a07048408da10dda32ac8304917a06214dc7b58cbd0cc60c2c7b78fc52116141c284873b053a1d3453089b5178a286c44d86bb11be21fc45786ef16821e6c0d49061058e420448b4fbb8b3e14cc6fb88df115e22345a08fbb0a213f163e78b7a9f7706a404c90b09f6f0bf46d84b518a1e2d44555490b816a0c7c2ab890a9f5b26d450d8e4713a13e762ad8cc89f03065401a4f6f8616254c14e84610e82392431790ea95e3332c57885b10b0639b408e815f16713dae7b58cbc8b5701a402885ab090a2f4a7b5c5370f961e4c7aac7070ae21e5c8188f53878a41b27a2c74d0ea93d0e28085b318ed3c6e36f85b70f011efe3df8a2299eb405c67a4ae38afe2b8c2c3400986aa00245ec41bb83c206ec7dd8fac993b1444440c0a7193920c64408831036d3c2645c88be9ddf09fc37e8f0083871b840e186589dd328345088a0f0de228444d68bd913fd1ebe1cd87ae9dbf135424a4ed794fa05dc4d04ed5839642e260cc0150c5630625d1c7c70b5a37cc80b8ba30a122f343cb8e5d1daa3cca5d1cdf30b5a1f1c5d14ed589aa160a121c5090a0e425c1214ba38afe13547998796819728244ff89e3140a032c4c7478780d22e8a188c3c30f35080e0348013091604742c341fd84a204e402a410f8e1207f436986990b06043c09c83110f1a1e120fec70b0e121e043c3878d18de07f47a4803321f6080a75ec9ef13d2271c676898c9d6f))) (q (q (ReplayFast.packedGroup 6 0x13744558723137a276453d8a23133e0bb468047238e9a1c0e52d89d1143626d48068a5e8dff275c35889da89f32d9412244dd89ba293a1c2c797078a09d41cc87f50e1220a4800906112f2002c78f895d112e005c101c7c11a1903de05f868d197a023c29b87c30f2e30d41c28aef170a31e41db8f3309aa133c17d8ac50efe093c07b875d064a010423780fd89f2141c10140f78ec60fdc2ae8184817f03c40478537197a30d43e1879704ea1a1c3e287db0e462b4c0218d87179216dc2dc835101fa0f1c7ac815902be091405f80f70eba34ba07bc76301ee157a122c0130a123b7c2c340fd90520f1480090610dfe3d2400588970e7e3924037884500da0ba45c440f1997a023c29b87c30f2e30d407e8c0f1e66135417d85b70c3e366412280f1060e1912122c08f0a6e32f43e180fd181e30d43cb8f3309aa0bec30f8ef1048a19141858f0285f71f0c3cb878118f60bea30fc5b7158a366412987828c3333dc78d8d98862f1a0c2f5830b053a0c5c2848507214a0a740e28f111fbe204c0588b328a6b2f342d68b85158e2b6c258909f17a50e861d08d0c8a43157466443b18fb231e2195c3531c8d09c64d889cd1c86285a078c31d070a1f645ac87ab04e22b145b580f11f050bee8328bd2848b03f41c287d906322e141c18b59158a3bc40bfc2531f06382416341558fae3eba07ec7d5203a2b147d8408f8a6e3dac07e8a0d15262a5c0bf83b102aa17ac3419085137a29ec52e87b5011e27641228d951f8a12d2122c9bd13b20bb4506835b210a29ec3da85010c521d043cf8863048a27cc17d88f7144509167e28958811f055429b80fd02fe17ac8428a7b19ba2a5c7b58a930f6a1a0c4de83b10a022834331824515221acc18b89f30656023c511432b8f9e0c643cb8c330b623e640e68520862f1a0c1858641183909162808951048a18a43814155876214dc0bf80fd152e3dac5498a0d0cc62a1c0aa86bb14f61ed418b89d91df2237c47088e3109a303445285ab0d1628e42758a5d0e3214ec37787930f361f3c83b8a230b120cac760860a862f03f452e8317096b1d444f943178a6a05fc7b583b10a6e03f45068a9702aa29ec25a868b063a21b41ac80e50a020a746148ea30e821d5c03d81a10a7a149c49f803d062e3e6229acf6b02fe0ec429b80fd141a2a5c0aa8a7b096a1a2c18e886d216e1caa25aca930f6a2a1c35d86630d1a26f42a99071144621fc76486ef11ca1e4c3cd87fb0eb20e647d9885b133d05562d48551210a05546ba8007096a2c5430f417f81fa2a5c5068f6b152614dc3318cbd02fe27641ad86190bd61a0c66889bd14ba0bb429a8def0f9a0e643c986ef04ea2a8454886b311a12a8631487091e4216bc3e98659144606a43db8285168d14d65258535152e0d6c4be8947122229ec89487b517fa2c7446f809f014e22344268ce718d10bb617682f713e63f14511461981fa283454b817f13b20d6c65e853714963dac5498663150e18646f787cd0f262a843458a39083a297455a8709152240c45568fc50f6e288a55ac7cd0f2609d479083c50fa605644f98a231f120bac2ad8db1133d2a8665e85370c321f343c986ef01fa2a5c7b58a93150e1aec0bf89d90cc626f4468ce251fee288a30cc0fd150e05fc4ec8cbd152e28347b58a930a6e29ec89487b517fa237c42685ab0d1628e45f48a5c8b572a1c4ec89bd16da247c7e282ed13e505fe65e853701fa2a5c5068f6b1526198c30c85eb0d021a0c4de8c111bde1f343c986ef04ea2a845488f330d6616ac267887f14460c646fd817f06fe015455a892711a2382604480ba954318a43848f2108a616bc5504c1181fa14dc30c8683137a334465e8a971ed62a4c3318a7b22521ed42758c1115221acc5d7900711c21bbc60687930e421f3c5114c118a6e03f430c8cd11ed62a4c53d84eb152e1ed48948cbd0d0217ac33190730c5230443778709200e114c3578aa18a9e19640e287028c3314dc65e80fd1ed62a4c5438a5d15421a2c51c8be90f9a382437180070c313826848903097d3292c54b8a7b22521ed435c4aa181fa2a5c7b58a93150e1aec65e8537141a198c34689bd15421f342ac8793168a1bbc43f8a22954303f45258cbd14ba2a5c7b58a93150e1aec29b866314f644a43da85330ede237c457888d0a2202645508a911d7606a4818830b13f23c0a550d1291496297454b8a7b0a662a4c54386bb0f6a1dbc46f888d0a220264818830b053a3f147b7890105921cec28485071a9e420473147a9915e2fa44de43b198fe03f607e903085f714043e787970f2630cc1da83b70e1216d400687a881fb413429b82fb0bd603f48428f6b197a3f1484586830762198c4ac8aa11c1228444d68ea9141d38263318aa11eb636546f3c74d136936561ad8537210a14046ca83990f2e1d5c293852b0b12026488e88df109a0ad417b90a89b2b34244318cd321512a864ee8e6f164925662808629048a1d0415382a91a32354c0368031107e256417b85891f3235840d48cf281fb3dac29b82fb197a1a0c1d880fd154240c269fc2ed05fa2632550d07b1f8a1f343c986ef0cc63d6c5508b250e9a324e4da8a1b201e297a629cc9320052c964e489a913b63fac4e54aa18f9a1e4c6f783c504ea1c247a240fda06203f483d44659bce237207ecf6b0a6e32f47e2908b05f6) (ReplayFast.packedGroup 6 0x30ac88e457b8b02161c08884a90b9e3e14374814505921cf415186110ca514d603490170f36057c6b985810b0e044425486e9092a18ac32942bb9b5e2ea450d4235864e35920f5c08f15ba31b43e587070e0a15743cb81eb140a3dc41e2875113c507ae3e5879715ba1c14383808f03d614e48309001078a20a44bc8f1f12ba002c85741eb8f961e5c055808f0ec231b42988add0e0a1c1c5b883c702b2057c6268535034f1f2c3cb808f0ec22b74382870716e231840f582bb0e761cfc284850700c207145618235034d0aee0af8d730b02161c25484950c561d0415d86568a6b0e3c866832907ca1cec2848507011601840df8ac30caa195c0a486af0822162427bcc2b0eed0f962c08587095212541228c188157413405583e50fc6023c586903087cb3f6c82f90b507ca13dc29a8a93144628e435d87b70ce210746db8ec88a6b13dc1f280ab20623d2c29a83e5197a023c29c80ab1bde430c3c9453986161d8227bc0ab0ab20f9404784f71526288c52e86bb0f6e0d543b888df109a1d444f985350ece2d241898b6c89ef02ac2ac903109ee14d63e68cbc89ef0f94047876716920c4c85e43e587ca1a8427b436f94ba0dbc4ec89bd133e2be451c44f781560f9485a87df011e40c41858313062a13dc5058a05139226b44c7853915f2381c50044f787ca40c47e5831506260c2c05590b5219a14d45438a5d13b226f44cf853915f23edc51c84110ab213da29acc3f01561f7c047875f07ca40c418590cd062602ac85a85f90e9a3eb45c841d58526083410781951f2a07541fb82530c350f96055808f0fbe1d82175c2eb05de2642055ccbd01563f144fd8cbd01563f1442d83e505d20c6419183251ebe14d438990790f6a1aec53d89d50e5e27ba29acf5f0a6a16ac64b9129207a167c2bd86bb13aa1cbe5e589b88b573d7c3ed892311be21342d5874f126114d652489cf149e247c4d943e5997a02ac3e78844815741341f2886d07ca216c047876501562a1c29a855d1fd914d681e908b214623943fd88df111a29e45108a4914161d94298899d1e9a27c414e81fd0e561cbc28840ab811e1d9442d908b0156291c5048a7b14fe287c35d8ec911be22bc59f874d172102ae047876510b6422c055855d216a167c7e98a9314ba1ae451c40ab87ca216c84580ab0a6a28345498a231bbe267c35d835511ca1fec7a689f3053a07f452e872b119a1cbe2c0809902221cba29ac0ab0b3e0f9404787650a62216c8458df711be22bc4468511013214d2397cf85059114d63a6903114c23cb485842438b0e04442548f851c8a173a055c3e510b6422c5018a4b1432293c4ca83550d761dc446f88e5115e1fec5a091010352090c14e830721722e1c84080ab0a12173c3974243943243a412189e887cb216c845853511a20f9455a893f133a288453c8d2713ad24fe55a885b211614d446883e505d22544504893f14fd2ad629a8aa1862a40c24a8c85b211614d446883e50b3e447446f888d0e9e1d3475e8313217524fe4ea899b0d763d42468c2e9141a2a4c54389d91e8e247c19389bc87cb280c5248a471432273c5278e6d114e0c4c19388e521d20f944ca453590b6422c04787650a6214d45498a4b150e44a453d8a2313b230bc6938a390aba267a29ac74d14b6290c52c8a1b13a23f4429a8f2490b732f47fb8cbd0f9615c456e885b1ae240c242dccbd0f96023c3b0885b10db0c2c818485b997a1f2c3cb857115ba1c1c047876110b640c418a8f4690b740c43a683c50ea9211604787608fb727744fb89a321c60d6c17780a5176114d62ae876483fb14d416482cb210207f23e2c25100a91cbe14e85810e8214d480a82c908c2071c69c472b853a14242838db91f022e1a29ac087026e02ea121c2f31a69043e25b84af0e7102fe33789ba811f14dc04780bf0a0230f42d987570a522e7c2938137000e1b4c60f40bf811e14dc65e80bf0cf6080c2d6810e84071f0c78d8cf70f2e30d463b87810a0e1b2c5998edf1e6604e482e410f8a6e02fc33d8cbd011e1f0c67b86190d062bac2f58797073230d42c48ac50efe09446798e8b0cb23ccc32282430e7a13545718e49062a137412d810f141a292c53d8a230f563fe2087c74d01e328145218a591436080c4cb40bf8a6e023c65e87c301e202fc2d68bcd1c9a09543978535071a2e8c09c8116817f03c465e80bf0e56043c81844f9a20a27ca1f2c7fb1a8d06ee50b8a1b089613ac61b410f8a6e1a2404787c3186a06ec63b87810f0a1cec39f85090a0e31bc12a810f0dcd06ee29b8313011e1f0c3cb83c50d1230d413a85b7158a0f9479984f909aa0d042c3873b0e7e06ec12143e5958a16e413a870907ca1b4c6238cad18e6002c72f82511b891cae65e808f180a40c2176c9d9139e275c4e88f65139902fe05f9030822f1f0c61a87810d32160a07bc1170e761aaa05fc0f7197a023c29b8c350f8602fc34680f10f2e14841c28f3309aa0bec2c484dd05da0a4439187ab0e563dd450447ab94f61f04511472ba2621f041a98a7913721ac4794472393961f044ea44dd938228444ee8a271d6e0bdc57842ed997a023c29b87c30f2e02fc61a80f101ee1a3429083851e66135417d85b709f20d041cc86ef09ba1c8c17689d91f82288a176c08f0a6e32f461a86ef0f8603c405f80f70d1a14841c287970732)) (q (ReplayFast.packedGroup 6 0x43c45e288e3114a2f84518855d1e32373c3b2488f94b2286c53087c11486265c17c8d2702ee2ea4532884b0f86223a463c7cb0e0e1e52455c7c30eaa296452d874f13d63ce42908a5f1462225e37881fc911f1f9443190fc90d7257479c89a090b70be44c64845864e32323fac6f114991f961898e3b0fbb1a2c74e40f181e2299a3edca3106a63eb23e9c3531752178c4c444558faa1a2422a47af8d0e157463647ad801a0a9c83090f50e811dfe50c87b9148d131e00c8536897b131c25e871c8ecf029c5dd47338a66336a397c0110e65190e2a5872e87d71f5c1f546418c861902386c7b70e19173e2e784fc8af718bc2bd44878e2e121a3a9c2a91fe1122680c8b96860b1f744638b9b158d0ae617c82b8853739ec46a41d58fca0752004c7b70011092e14d848883d71ee412540f7860a07aa01bcabf01ed008601080368e673e7c090472f8f823b721f5c55107d51c8e3328eee81db0a7c07646a19aca3b122e7c77f192116be0298f908b5b168473c45ab853e32921d5c2752089098e1d5826280ef014c03b45838a4a307a2bdc73b154d15e62a48af88a6b151c71e44dd8b163d8221dcb9719b10fb63858d3687cf17bc3e943e5896e3e321e8c3e71cb10f3e3a28752819f0f3406741c38c5a070a1c2c2a11fbd0cee19d910e868b1e2465f430787fe398217fc25512e50bee3658d1283c32b3c0f083c303ad0bce2ef82eb82de181215dc6fb155d0a6e3618344840730944f041fd8d623ac208bc7ad1ba9006600c8cbc81fb1ce4399829a81e3286c3d68a588033006404787c30ec207f40788c0f06320c2c32240f183fa006461a87c30f2e09d40479031180a32d41e280f1070a1c242d68bcd0016397408b40f180321f0c3cb8c3520620f1421d808f0ec23f2c1898cb5180a1d7c0fe839917463ccc2af84cf08e2104407e8cf704060d442c484dd01e20aec5018a0913fe27244c78ced0f8238ac65942bb85761d343d542bb8f861d7c298876105d21e5c1cc82bb05d627544c589cb13523ecc678886485d736c43a6899e81fb30d426a82fb0b7203f215dcc350f861e5c79984d507321bbc5238a191156273c4ca8d4719ee3c6c10188630efe207c5ba90830e7635aa0ddca210376287a121c72313b903c607889d083fb006461a87c31ea907ae0e5830707da083a0d3c1c51d21006600c808f026b40c4055cb0d0f9e32f200cc019209901ee2ad81ea803302ac00c807b197a023c6f787cd0f2614e413a81fd034e0f1a03dccbd215200643e680ab011e1d8403d81fd06261d7c2ac8def0f2609d41e28b8b0ab60ba43778243026a29844e887550e12324a121c7930dde272450887f5141e403c4d64135878a1e4c13a808f219a04d431487091a9220a4800895d20c2225c00b87b70fb504d686686ef1e66133c26a8243057604d42c484dd11222c9209ac623026a160a15dc98b1346268480789888487314c52741fd811e1f343af85591bde1e4c13a8645078e18a42d786530caa21ac2d5407b803202ac03d8cbc83d70c9c3b340cf85d60bcc4c5407b8fbe023c6f78b7115ba31b43b085710e0e15642ad8f53078e0ca40af83e50e761424283901300c1006682680ab011e158400c8a4b225229ec5118a5d0f7214cc5a88aab0822237c471888d114a144404c81eb147207f45498be109d6176c2ef860b02ee267c03d831f124e40c414e872f05923f7c39d8629072604e42bd407b94f6288c3dc8a5d0a662aac47188a50c1605dc4cf88df111a144404c88e50ff623643fe88e1181a2d442088a0d12fa251c4ec8d1d20620c5403d86530b9e1abc1e783d10af22b647cd82fe80f71cec39e862b0c5a01ec06782e1012e0e6456b41fd83d632f404786a1206107ae00c912914f6288c3dc8aab11ca1fec65e8a5d0156023c0f58a93048607f425a424394f6288c3dc8a0d1e8e359478c83270f5e27ca00cccbd057602ac04790310d420064185829d0eca157c397873b0c5214d4121905313f20b240e68d388e5f0a7460e8f8b0a12141c8348ae88033023c05582bb20621a848458c8719aa1cbc47a89691412444c50289ff13922804508844b09d619ac75990a7141e104420c86290ca61abc77f88df11c2238c43b8c0d114a11745e180190c151cbe39790928fb7029417c8db116ee380a397c08f01560aec81886a12116321c3ed86290e5d1f6e845859f19aa023c397874d143627443ed85090a0e173c44d8ae905ee06fc4da47db8e82223c15382a91135006639080188e5f1d3411b46a198da1f2c65a855e80330a0c00c4651a1ca16ae72d86aa88ab0c9c3b042bb857632f2121c2430b010db618f8d64857744240f5908b0156023c81881fd219a321c78c82bb0e761424283836d0b563e046dc8fcb070a1d6c05e84350ca22e54655845508e916ae81b86570caa104435785ab0ee2167c46f888d17690db6845808f0f4a237c446836d0822195c32982530dd212ac25b8d1b20ca3eaa1b6d0371c622ed215dc2bb0c52223c3a08d53054e0aa4430883f1a4e20d215dd037219a422c56587a5113e237c470888d109a22f41b682bb13ba2754477892b1396262c4e889db1cde05dc2888c01042e084c30586050146177c64d42bba19a0aec30dc74d132d07f6185829d1aca3c440fe872b0af618463148c1c870b0e143c945cf9ac216ac0d48d148b57) (ReplayFast.packedGroup 6 0x3852075ccd51e3240da053c09d007e312c3a68a7b1446276465e82b9152e44a43dc83630ee6238c4528ee101d62a4c05386ef20623c647ee8a390ba22f7a075c67b18da2d7c3e587610ae203ac07a8f210be60f0464740a78e9a00fc04e8c4b197a029c81847038c520d0c38183c11e4217c438488e7091e1e4c3568ae71f9a329a053c7171446276415c8a9706c629ec3dc91290a6625f44a38911077a1c0c54890f30e1a1acc47088e3119a303445280a71dc23c6451c82f317c213ac20c85db15f61c72381c3431c5a046479046779e32267a1a5cc73001e3d244b3834b1871199e57386ad212e329a2fdcdad046516961b18ce28b470e8c13f83d8896b13ac25a45a1854a0b7a25acafb0e3d119e38b8b5f0f96119c2b88d27074a3cc2233c9a316be1f2c2b8895d074b17cc1e0879686c316942d18afa86bf0d8c3e083db10c6219c5968c0d157617ec38e42b98f8633dc78d8fa6850717cc3cb409d813a32f20b9c1730c09053e6d381de813b3f6c12d809d007e1f0c2338c5d0d5e248c0a790a883fb2f6c6a4414fa12a42d43e181fd120625c449e8a5d14c2297c33287c1112e3e8c5188703201a1a2c3ee84ff0ec227ac4cb903705d205dc15c88651142230c38d8719050609fc272814f0b1216843c28c9b06a20e920a7c177014a317c30288190a6a038c0a786768573223440d884d057107f685a87c30a66199c43288a11186413c3e0874d152207f44de82f7050a4034339872117de1bdc37a84e906a20d7c1b0878519d6162417941fd8f8214cc3e184b5147207f420e8bab0ce21bbc459879510f60ef43a88d6c896b1f0c3ee84b48ecf1c8438c86f1137d19fe13f871a8ccf14cc3e188af111a206c4268b2b0cce1d344be8a9118062eac4de8a39057213fc4cf46678a6622343b38b2b109a206c4578a931306077c4e087790b121e141a887a90cce3d2c15c867e8f53077c4e08983129e18e4621841d1f2619fc51e47799b5e368433fc4ff1345119e3c084670f050276491803f211619fc4ec89d1139e27544e589d713be1d1c4f0809d068604443bc8962813b27644ee86650b3e14cc477892b12c2276c8648e6f1efe027233fc67f20991de61e081188cff19fc7ed434386860ab408d8e0e8233046427d80268cff248c85a908b0cfe251c4be8a5d14f6288c8948a930a660d8c35d877911be22344268f131dc2144420e888114723c342ae89f3062a1d94331868b0f5119fe8458f5b0d7624cc46f9028804f019c2f980270cfd24ce35d88af111a2d0461889531436287c499896b0a66167c64e4953a1261aec45781df1a4e1d347e889b5132e0fb62ae868b1de9009e248802686871c2c11683ed0c5e124435641118be238b4247870915ce425c84c8587022230b41a186a892a30a941708f3d05cd248e4918cbc927f18bc76749318aba1a1c3b24923807e2d7c3e585711246249e2f9906c92471f2c46ad03b0f2d1f8e18c87e31b220a745a582df0c2638fc88b48d18d0636aa01fc03f0a6d07b60e581a70177083c105826503d900fe01f80bb003223544ec88d1197923567388cbd003223462f885f320621f3c18c83b31db6390488b45ad8f8639fa05dc03f017632f44688a930f5629745258a7b0a6627645118a0d003217442f885f31e4240c4185829d07863f9c69e8edb137a3f3413982850f2a1f0c8738a9706aa16b446f88e311ca223445287fb0a22370c46e80991472267c78c890091a3276400c8cbd0be217cc46840bb81764422395c5f10be61f947b840bb807e321c05d8cbc898f1d3c4f240bb91aa00642f885f3098e40c43a687c313a21d5405d846187863f9a05dc619181e0a741858ef11e061cac30f874108c21e145ed81430175131e83d80190ba223542f885f32062422c3a689d114b2286c878875514c22f141858355078634f446f88e311ca3f9c84488af114a1fec4da8be10cda0a1451888dd132e3c6452d84c70d762d040d48fba8f4b18447b745ad86aa422c2d68b370f4a1aec308903c91eb05dc69648d5997a00642f985f11ce2234681888c78fca3d246398b008fcb0f0c46345ad9d92409c3b744c79fce3dba01fc537098e00fc2f48cbc83ab0c8c0ea84d0867728b45d489a681d328845d4899c807f131c19d8cbd007e17c42f987cf1e420ed43ca8f2704d240c41878b0905ca0fbc1fa813f01d2061201fccbd1446283452e8a4b14f6174415885f10be63c8412c90310786231c54987ab0fca0c5469e8fcd007e1f0c65a8f390f2a14843318a910dde3c9c51c845305be13ac39e82a9123a07f454388450bd626f4207828508f215cc38f878111821abc2f3403f94f616b429990e7152e2cdc6ab8d6f11be13a427284eb02d605bc446884d19d628e42888ce50aba026401f89bc8fcb1eac5068a2306a6292c53d82b11e8e267c54b82f902ee2ea43e1884b0fca218c87f433b898e0cec65e85f10be61f3c818874d061e0ecc58487550f2a3c9c13482df05ca0fd415480e9128922ae1da8f34911f0c942ae8e04885f0ed4463433b898e17441588cbd20621d342f885f3140a290c52c8a1b0eaa0d4c1e188c714c21f0444783151a7a422446887c311561e542908cb51e72211467b86ef1e4e28c43318a5f136a10bc16f84eb050a162419d871f0f02161446086af08f2254a468c31514b2286c53087c11486))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c0328093091602242f88dc90f2616c412240898a021f3c46380650e82024c24582ad187a02246a48929002623bc779800b07620ed42f4879505161bbc134861f0ebe154c49981cf0a3e406a30fc5010c3e17ac37180068c3f14b42958e55180d122e455800b0be22cd2032c8c70a02187c2f88065091624147ab461f918e3bcc3e7894f0c3e22ac007885c929f231c3e78fc507660c3c3ca89452215187e4638ef3129e0c8c71b906d05170c8c3e783b50c3e0a2c3cb83f5027e306a4a7c5010e8223bc4638ef30f9e42741da80631bde1e5c3ca86ef04d2248c229892b16520abc08889330862073a499d04d20f22e2c7ed906b126624fe6f389bc926724cc12d874f03be362c816493394722a4453d89d909d61ed46018d8b0e3124ae280868d199a17ac2b9852d0a4e395c3ae900492473bcc214855320e23ffa477c8c70f9e15c4217906c91cf0ecc18788fa918f1f3c2f98e7c916727fc50889ad141e284c80789c88a0f3f9448044918a0e12447ab487b8dca1c8242dc4af052d20c60338061055a17ea1a6c94d069917ee2fd834e81d303a4524482b80a232c2111c2230699204e52a8a4113c227144d38579151d1ea6067885a8eab0c7c57a4019807e32f42f4875500311dee1e083bf0ef3426c1a54755a07637ba381c74714710a0e18982828dff056431246e98cda2f620a7ca97151a2a8c51589df029e270a36fc62b0c5a018a0eac2ad16b502fe5bf80bf146d01ee3ef868903aa01ec01e40bf817e2a1a34bc2e70ccf2c841a744c7898e288a24ac2a5184e0364315811b092a3ad230fc32321b518662ad8de50d1a1d7a2dbc74d06df0dbc5434495892a36b42db45cf807a083a06cc509054a309c31580d9201516e632b82530ca516de028839685b741ac16d8a8a875f0eb43cb4237851a0ebc11b457784e61ab2291c3230fc21a243b045098c5a3c2a276c7390e6209a411d44c18556350a256c7d51d3d121623a8473095a0a5a240ca09148e287c4cd89d506a62ea2226c8a506ed07b6341831d03d90dde1bb8a24888731cc0eb444186263732060c14501810f2e1898c8c8763161c7b1858086ef29f476b8cdf0c110dc653e8ed719be182a141c2a507723d02106c6ff13b904665a68534814f09a4106409d84aa0e5a03bc033006a0b8a01fc03f00ee027452e81190f9e0eb43cb83a50f2a17c479380a718a108de1fa83ef027e061208cccc1013b01dc04e87e1007e0a0c65e409d80ee00fc04e811882230eb43e783731e2e16dc7ec85ce813b027403b803f076232f43e78111068608da141c42f0ae208de1d283ca813b01dc04e81319a5240c204ec077007e027408cccbd0f9e0eb467a87970f2a17c47939031014f0c3c782409d80ee00fc04e8cbd0f9e0eb41a183a51c5a1d444b3409d8c520ea4152830f127e352459e82df0066067c4f383711a1d01de01f8561013a0ac403b8a4314ba296450d8cbd026229840538b8d0f82296c08c8a5f088641ac7d190f114ca1a5c80388df11c23ab427484e5115e303445e8417168232047538ac115ca12040c88830823304c41a1837702220464013875482632d7c3e58571074a1d52053c077007e32f404e80a70cce297c5328a4314b2286c3dc90f10c6a29742b08a61046e1acc7978baf06da23844718997206e22f445281771582181426084ed1d8501de04e8077007e32f481887cb0ae20ef414188c681cf1f2c630407780ee110401f809d053e158465e8443211641ac22680e7149625bc50c8a49149e293452989b30cca1bc43a78c8113d223041de813081cf039c8184317944a3b5c29142db950e28844dd8a8d151219b414286f11d19039e226844100ee00fc04e8cbd08861b8c14f830b077a3c1459c8317002200540ce819503420b6c6a78741069e3a4c78185f1090a15dc0738fdd0eca133c6044317813a00fc65e830b1e0a11342208077088641ac14f890103ce02641358da506a21d3418b8a7a889b113485a4467877a2b3a226c09d063a00fc03b8441197a110c14f874d206229ec5438a93152e0ef43878b391fce28e458b855d1d7e2c8465b834e88870a7c1bc87c30f061e1463d8ac50c3e09242219122888300fc2208cbd06861f2c5b885710be60f2a220c077007e027465e834306ee044408c802707971d441a5411986860034837811886ef1f0c60742b98a7240c203bc077206108a6028804f0dd101de01f809d197a0ae414f830b077a3c1459c82290c5618b406c90eb023601dc6bd834e8453027401f8cbd077a0c2c78280a7053e087c6138d490452141c7c081a7070a067c2f5809906a2204c35785cb216a1d3418bc8cd152d0ae6053874d0e0508a6185829f043e309c6a48e490a0e00ca089c31f0225087e341831d1f15044e14f83771d260b240e680b100a9029e14f861906f20ae4053831702261dec2db85b9158a11048918e930a12046c2218759089a087c705865a82270de47768b330dbe1b84089882b089a16ac11483cb02ce01a46244317814e0de414f830b062e069c16384411666044c2d540a78c521b2c2208659000e195204ec03f013a029c5218a1b13a232f42338dc08ccf18a41a1877907821d542f88cab091e1c243c986cf0ccd119e15c8a6514b20ef43bc87a90cf61f2c65a84668f5329643dc82371e323c923bcc3431c5a04643aa40f58cd6) (ReplayFast.packedGroup 6 0x28ec66f8d09089619ac43a8458839310340e4820f049e196a206c5010e290d0655988e111ca2cb445e87fb081a0d04548440d8d262b043778f7d0a990f1e04790a904b60d8c2808765062f0ba418982d90822160c2948589195e237c47088e510ee30343fd8317081a1acc5c583c714f628e42758360881b2e2c53f8a61147a411c4d189c10a76116a1e3c0f91bcd0b66293852b0b1202645d9411b854e2b5206cd03100461f0c0068501077a0a9406c811b05b224642f88289092a406c48d4391a062008c2808557062a1d942f585270a5602a406c808f0be217cc3c7857308a6445c6668d3d00c503661de80d8823b0034011879d0f9a1f2c85490310f86140483586e3023a155c13883150eca096c331868d000e149c295858901522aec4708c0d0722023c7ee86ef119e23ac1d8c74d14c2296456f8a30872317c42f9878f0ae6114c88b8acf03c6018c16f873d081d047600680230f3a1f343e590a920621f0c280837504b60e4418983a5023a3f741de82a51636405c06a82e0823b008c818800d0f3a1f343e187cb21520dd412d839106260e948358ab3165a023c3b28531023a11e41d88911128e25f45498a7b14ba28e4543899f0ce205dc19f43b19566238445e8b2d1eb62b041a0c9151296260453e8a5f14763b5c335833e823b008c3e585010afe161c2da8b6506823eac08e43a58be217cc3c7911703c60b9416f82a912890e4683582db15662e2c46f88e11b5230344e089b9136226f456f89be86eb40c4280829d06161d045ed8391034200d420683a503c6100c1ac83b11d460dd42bf43b18be217cc00743a583ce09cc7148e49128a1e6a1c8c30b053a2c046d182de86c32a4c5c5872113790b6e83e82da869722bc5a04187830e04f40a08528804f009c1a5433f89d6227c4608bad0c12182c5e185df06c10abe3148d22850f14042de8f99188109de0098015055e2522053c79b011e029c71684d50b0e2d947ab40a788863c9c053422184420a1c13b4297815214aa138c5570a023a8405a831f1552155c18f853d000e1d92136c5010aa6353421b8d230b62102414b846c8127154c58b40238046024c13690311e720c4c3b0808f0be2249a136c0230a0213041a183a504da1e4c384834b0016003c6e9426d8be21de2125c6bb190508a64ff8e031395024e011903105a23ce404983a5077a38b41a540938a02008c8188f391996024c0068c3d04521e5c716892684531e9479c83c504521e4c04787090ec2002c16a867d1ead08a61e283990be217a43c88f711e623c7c0058bdd11e2003c4b1906112ba422c6a380170602218c48f8bb90c52130a049c09301973a7c818409380462dc42f98571012615d4818409380461c043ca839916e217a42f98fc30ae22f9c347800d0a02092c04983c31ede332c395886b1e623c7c5ee88f1098620a417c8d350366366c432409380462dc42f485f31f86092c3808795073215c45f3800d0a0208a4136826718421abc36486c71f3209a41ac85270a5a14c404c85572152413427c8c5501964424764809304e1032e46f80cb115e26240ef898a857b34cc77f89c884d335d432386ac8047008c2f88797207609a2145c5571bc909a601185f11e8600342b885010f2613542bf85a92116161c08085890f2e1bbc1cc8645011e14e43af87610aa60c4c5c588b3209a096c6c68b628047008c8188f53124e1e5a114cadd0f2a17cc1e340938f7229e44dc8a0917422752011c09300461f9481840cb9276237c472881b0ff6032c69a9126841329ec3dc8a2282232db450640938a0216a484285e92155008e011908d0f29008e0118ccb2061008e137826900ce3c9c13a86ef0a02008c04981110e8208242a980650ebe1d8c37180071ffe0af429542098a0204443a0800d00ce1bbc13a8f2704d209bc011809321161e5c4a29031054a1eb459c82e500c60e3c1748313171622cc0ea906b0dc6053c0e98d3304b6433412b88df1c060b6c7cc88af0132416c2088e0083ab10c40e7875d1ffd066643f89bc8223019c37782751e4e09a413780230e7a39ac81840938a0216cc64a87851b6a39cc296402383aa008c6a49030811314048838e008047003461e908b0f2e17445ed8065007a008c1e58683191a08240f6905f209a1d7c17481a90c9207242988f991c02026412d8afd1c060224425833f144e268c53f88631e99022657e8e0310a21acc226402397b601940068c3d20623b6c82690511716096c649874d137a288c8078a90801b1f3c00685f116f640c2006c023001a1cf446387cf00160ed43ca8f271ed240c2032c6811609008e46387cf0a02008c2f889050111008e032800d0126008c47788c71de61f3c4a7909d076a0a2c3ca80410dde09a4204819900c618b40888553090a0e4430f41118d1a04420ccc00d0f9e3bcc46388ef00ca253c84e83b50f2e10243ca82690dde008c14580930a0218ac491892b02232ca449940938f9e04446384065801a231c3e786310c5e22ac7bb40238b5215442f48def1bfa38da006c8c70f9e14043a0806500220aac011800d0be202263c984d51ead008e3e788c700ca02242808741055630f40cc82a1054e00444778ef3076a37bc3ca828b0dde09a4011861f0ebe154c49986550cae08a4877851f2241008e72b8022811322ac00685f11e6d01962808741118e)) (q (ReplayFast.packedGroup 6 0x1f6c4e8405f8f0a017c3c040e58466369206cc3c303ca0a9c17340a7951629e44ce89bb20ea2374510408f8d0a3ee2044c69315c2421a030c061141901f6250849d0c0101be18482e080db405c0af879a80c71dbc826406193b20d6c54b405f98f63622003c0070a6d00d660b88f6804f3834504402393aa27745de89cc8043178c5898c02802f2cb419f400d9e123a6a003d03100461f2c3e187cd0f3a003428080170aa63f2402f8035004e3dbc00382e9062a1d647e58021082200c455b8e2d091e16241cc87a300c617c42c3810100c1018e51589c3151a284c6be89de80c3018c03089ff1442247c4d7406393b2275c33280e480c30d8c3b988d911ca1ff43fd8b6307aa28240bb898e80630ff42424021a062001c7e580230eb20c543e687cb002e017c7e48501006a3dbc6a281d30aa63ffc053847300262e4a003c0230f861f343e59031002e017c2808fc9006a3dbc6a280270aa61e740068765006217c42f9878f0f16061c88b802100c210a400380630d5e352434d8d310b121e8c03784110cc603940368ead144101b600386af06c62aec46f88e5115e1fec4bf8a7920ea267446e89ba80c314ac7ff82a9010a0b82010c021085211ac03180a901fd008628085270a5616c448780a90c5e008202fc55311d21a0421b8fcb1e4609b201ad031002e3f242a980230f961f0c3ce800d0a0241ac01a83150616017c208842900c2160c29485890f4601b4037ca971456270c5468a131c86277a036c2db195e3ab446f8665109a0442030c3bd184e0a9431981a503421a5a01bcb2105cd00d601187cb0f861b8c8359031002e3f242a9879d001a14043b280070a4e00c43c7803500be09c401b8a9715462a74378814e80bf40c40fe80170aa614041ba8ffe806f41ac2a987650cc63f2428086e3000e149c2c486f311c2303477488df109a09c403e4035854a0a22018c08f1fba309c78281a11c4d005e01187c3209a40c416880230f961f0c3e6879d001a140404480271a8a00dc308862907221d046a4803106261d6416a8b8b03aa073c71680631a32354c479801700da20d4430889b082233fc29d84eb050a119422f4031806e0e4401e9031011218a46a485010e8218446a280230f86009c01a80310f1e1e2c02f891c8063008c3e58b8b0a0218a43a090311a9218446a287c3004e0b443e6879d001a023c4ac8765082210c42988d53123a23cc00b806d106a00c443083990f1a13ac22f8bb910e900d681880230f96003434183a5039210c4031803503ad00de28090310112351401187c3004e1f2c3e6879d001a036403082e906261d6c1858b8b03a60e3c01b85d10be217cc3c588ff1a6216247cc85b1121e1e8c39e862f1d5601bc295800b013202141ef86af045204744ea89d71316273432189a8823b380c55d8a0b087e26b201bc0230f8640c418585011a8a0c4c0e987cb17161d6c17480d9004e0b443e6879d001a0a1c05384111a1635d400989251b02161c24886ef0b1204043d180e5006e27fc50f8ccf1442433412540e59d5a275a01bc2390d1e0d8c3b988df11b222bc42687fd05663d745b6908321aa0e7410881911b2600dc42086af105a389461880cc814f0a1c006850100461f0c8188027071e1f2c2958fff1a7635242c3869d0d361a8c3cd82570786060a030c08901b214048188d4500461f0c01387cb0f9a1e74006811d0eca01842e885f10f1e1e2c1d284531ede029c6ba851f124a16140378b2105523922053c38f03a6153c03782a91c920b7c0428e010b123e643d181810d5e029c6548d33057a27fa053c8df11c622940538a09140233bc4c740a7909a01f685e8b6c80c3008c3e590310a021f0c044802701b204743b28d450f9a1e7400680a700c23dbc2068053009e01f448b84510f6601bc1548d491c922b8c069869d06223d22037c01700da01bc41a883f00622254180891e80c3008c3e590310a021f0c01380d9023a1d940538d4500c20a74072894900ed029e2808d0b0a3e3602030c00d2062008c3e585010f86009c06c811d007a07843e6840d00a6013c03e891708a21ecc0f180a71a32355403041e3878a0f0c221411d8d1a0e9404740d98a02008c3e19031004e1f2c2ab83150eca1a3404785f10be61e3c3c588ff222e34c40f182211f31009e16883bd068613047168026811340c401187c3001a140408e80d90236022414e830b183a18ac03b80af21620b240e6864906b20e4a044c5012062047408d802301b20e443e587cd0f3a003412285f10be61e3c16c87570eb60e9488b80891a92073c21880628113008c3e59031023a0e44122800d0f3a1f3406c82d90eb60e942f885f30f1e445c29885d10a02046c854873d0dbe392459080850112162465788e111c63034452837120a20ec453d8a3919de267a16cd0a904b60d8c280831706c6140465c87650bd60b6417c834185ee2622122c00d00461e743e687cb2152096c1b185012062047408d80d9072200f404783c70a621d6c207840d0392014c2dc873d0c56392403b8b2115c6160412284790b121e6c657839911c6239445287fb06e20d0453f8cb313450d063598340881f0034011879d0f9a1f2c818811d072203641e3853104b642a428084110a3e437c2bf839908f2103c53f8a11134634244318d46881f096c85483410d662a4453e8a0f14be) (ReplayFast.packedGroup 6 0x12cc22d44ff8bde41b227ecc9909eb2fcc6fa44ef8aa60aba260c30709aa1a9a256c22f0c52194c24283071d290ab631484c116ce073c15684998862372a242c73b0d4e1354355404d87720132230c0b3028e14a222acfa70faa170c74040fb8aae0c7c05a80fa86e70a1433c87210d5e12120bfc17f08d9045e3a68a6c819f1a2418e80c70bda17bc230906c818f09142ad8fc51be61e5c1d58709099e31ec6e38de105fe16fc2bf40c3952628e42488a86805300642e390330032171c27f84ad044e170400c85890b8e021c1b984fd09fe1a24256871703de115481b84c7018627b44e3898d022e3af405287a902ee31b444488931632157c40a8809113e115c27a80e30c0600a424c89f48187162400c85c7010e131c81b832d019e1d4452b89d1132e36cc05281771baa222444980f1102a20244298c6d0a6a038c67c855f0186031c22b80290ffe2084084856c8933200c443856b093211f427744f58d8a1c043c1873109ea3e9a22ac0190b8e115427f45c18032171c27f84ad1899045e4e3898d022e27f22dcca3d0f82285a27fd0951cd242d427e83730032171c04385890b7213fc3ee898d13ee27944e389eb0f82375a2dcce69216a0dcc00c85b914da2a4c52e8a390f5627cc275873307963f6a2dcce69216a13f41b985890b7216f63a68a308b731d344f585b911420f2c4468c5914b516e65308a1b0f822f822dacc7b0f0516c6462860089fb174446a83ac87531f041d4424393ba262c4ea824313960ea44e643ad8032175a1d4c4eb08e10dce00c85c706e613f43ec84b71fb20ea41d6874a8b5f2df452d40ad815a372a16ac88d19aa425416a90b48b570c2c0d381cb0b520a7406a8e488b530a741858e4900ce058c0f38eda8b4b308c0c242c581320b146ae85108b27163c6c78c98876b0edc1da906c811f14142818dcb0e7610dc0474587964203540ab814884a7094c0e8458584a61bb22c1c8c50e39160673d890c840308041fb457f98f605fc37345778fb22ca22b9c00714ad15c64cb89b51462290c2bc8a5a8a9f1f3c586453d94ca0f1c4cb89d1136a318c71085a48a3f29c453089dd134629fc551853f0ba605dc2c78e3889af1d947e584d6888b111430e4507945a001c50e4405800e141c35386a51eda014c2024507800e1b3436784051eda1ab2278c6831c65130e27587b50b1e401a258d06d0bda3cda19fc33f166617041be878484571d3c51c40e985620d4c15980e90fa608aa24fc7f5149d0de63c3879509b61e5a124c123031205220c3c30b0591021e8198086828b267c5498a7b16c228e2043c3790f0a021c0c385b30031021e1bc87830f0a12dc076829f0022051462380550b56021c2d74145809e0514727418786f21e0c3c284b701da0a7c729824918ce01540c38145032e393a248c49117c112566b38a2c8923222c62c40ed853e0de43c18785160e2ccc370813b21820714076448b8f860c64125838320e23b94248848b060a156434644918706092c18c87c31de2123e599864d0f75122e24583f10f2e050460d448b876e0ed472a83f7049e0a52243c7b50d763262242c1f71a0e117a238c1770a96182a236c3890f05119651b86b11475117637886e888b71b2c3148d4a873f162c58f4183862640c204dc10502da0e7c2f280c903061fc2041c107018a026c6ce808310a10b961d982e488a3059406a8e7715e5113e14e8f8a889b3b94125844b98f60b6a224c61d0c4a11160a0807888870c4c65c443385fe051c3178432887f0bfc0a3862f0cb210ce25983ff10ae0152213c503086214b417f8658881f25d4003898683eb17742e989fd000e27b207ac2850cd613ac01c81770c162284451883b10ee30340fa845d0cbe03d2206c4b30b990ff602785cc87bf3b5c51243d59442267447a90a2878f2964532858f14ad021648080850a0d0d3614f87d51d020de43c18b2f218204ec1a643b1932e29645f18a1a874b0d543ba43959b5a3cfc1a442238556088a1c8ca09140233bc50842978aae141414b40ff8aae03fc07d852f028237621bfc15703110dd60e6805486e306cc33986bb0b250d664268ba914a90d5e2228449156105ce2c881728687328453a8a830b16294a19fc7830f020dec5ce433385fe3efa190cdbf016a1df46cc84330a5d0c5e688857685b30594188400f884e003c22782d8862317d400385f685b712dc2e442d585aa144216cc4f108e10b56650858b14e90af635d8d2b16810a2613d839d1aed0a1e3c084b10c4d09b626784db0c49095e18c8c4484ab02dc18f85571f2e03fa125c3830fb21e0a122c7d70f061e042df8d98823328b44d38119067508ce1b182850f6e384c1e9422985f20d8c2ca88908443281c77c89d282d31e2c3c681688347001c35681a317323db4035806717d507f63148d0f0cb207340e28f73095201520f1c487153106860d08a4e83c31c2c18841d7877a1e5a0ead0cd1391074e0bc832083931c1c6bf4007800e006429b41a594a6280c4f48a4f13660d547688e210ee906866298a52830f43048914183903e420a0c0ca231472385c4de410b8bfe1c7a03bc7e70fde2014412821306ae042c199400b878a4004005807680e701cc595871b0e32127c57d40d186a60e7410b8e9719a501be14e80d100dd057e0bb8992829f0fbc1fa8fa906fe095409f8394823b))) (q (q (ReplayFast.packedGroup 6 0x26ba03cc9cb060226a2028cf8900a201e20edca191322285c2a481da83e7351c669898883e32a8c51589a515060ea451f41db943226444e58d9f14390726384870b20d9064e02f844b04050476511899f14da2a4c5258a7b147203f42c5888b075103f64cf8a6d14f636cc4ec40f188fa201a074c03f0aa20fac3b140a1865a30f4536899f1446026c01f80a107d638da050c99f14460be41a98541152619c44a3897d1222115c53d87ab09d6051445088a31152213443b8c0d0ff60acc5db8d4707321e5437787190d7a18dc25a806f888e116201fc03f164601bc85a407f8e8e271201fc06f007e03a485a403fa0be01bc85a80f10232064c07e87d52062332c01f86890cc607fc65e81c9023a096c7ed8cbd03e21d3450d890312e224f44da8997051a296418080390bc606cc357854b02ee213c4288bc7159220f440e8c670c7a10540f98b8301c208e420d81db00fe028455e41f1937a267c5118a5d16da29ec01c81b30136213c42485d3159220f443c88150c7a07dc2708d41083609ec140411d9bd63d4c1c640fd8faa1b6a037c06f1979031617082df0c922512037c06f007e1a243ea842f20623f1470f83e711ce1c1416c406fa06232f401f87d5039201bc3938ad31ea501be65e87d5039203f403781930a1a00fc343868903fe13fc2af8b4903e21d3406240fd80de143401f86870d1207fc1a685b7018901be65e87d500de0474818406f832600fc343868903fe01bc0f8874d14b603f450242038f0631bc2fb400ba0c2002a0f8c9d9150e288c4de832b141901be65e850d00de40c20c9c03f0d0e04ce2de8a3880df1f5480e8fb1063e1d54078803f0d120a740e48381047617dc25787350e0a094c1d5806e823b075c18a82a5077a0b840b28fd48233045c52b40fd823a286a078c7d517ce0062074c7d508aa2d0a062c57113a101de6d98996807f1f5401f8b2f01fa3a047d88785070e1d7c1f481331c96157403b878919161d244e88a0514b2265c07883a1143501de1f087d501fa3ec43b0803f165e1e141c3875f0266157472583e90a620ba41a88e81024a1b1435781ff00ee001c7ed80c51322287c4e589af143228740d9839e818b0314501835d1419031606282dd13b1031607488510ff203144c489b7137236cc4d940c59c8606cc53d8a6d133e0e7c52540779242255c4c389e1151e2a145338a9f142a269c51689c514aa080c19d81b302323edc1ac80a502ee12842c5884910a20314064841710b201dc40e82b70432038c0f8819282670fa43ea875f0ec20f8401f8b2f01fa1e141c38fb102662a840ff87d50652157c4098deb071a07247a941338faa1d843c48133062a1d2a099c7d50ec203f43c283511f620f8401f81ff07d21e2459783871d021abc66182e90e06118c228813317122e845014463931226cc4da8dff135111464c889cb0af228621f4c3e10faa03f43b0803f165e1e141c3875f0aa60ba435781ff1fb60fa449f43f38e9a26f21f4cfb104b61e141a88e810366417c15983e9109e285c56486750c750fa67218ba11471025e04b8dca87c31f54065438d9b7613fc71a40fd807e1b7436281ff0faa1bac63380fd0e4a32f43ca8793021e1d841f08267062208ec0148e9f06f1094674f874a81fb03f43ea824d83061d82087c79502ce1e4a07ec0fd0faa1d840ff803f0d8a1b743758cbd021e09343d7825104a741b4188870715b9094636e8c670d8a2cbc0a0813b158a1bac17f85890d5e09441948919078a38d43ca85d10dde094c61f82dd14060d7616e89c9135a2824503898f03be22c46d942dd8e9a0a364e889b51c86286a129c91112fa251c5368a91141a044423f884884a30edc1f9424d8faa1d7c3b0803f0dba319c0ff86c50dd62a842af410f8e6e2b4a069c1670f2900ce069803281fb1f5415c403f8faa1e043c181470ebe043c02a824d0e72185c07e8553007e17da087c7d50ec2051c029810f0b7e170c25783e909da00a4630838c83ff1f5433d86d504a21d843c08783028e09341f48055096612bc62b81ff09d9094636a867b0faa1ce43af87810f06185c087814701fa0154231825118ad008e1428717139a19e401142378f9e3b9a028cf8900a205041ae41b980ce08da0bdc1570b4904fe14e83b305be04fc27f87990e0a3c9c0f3817b032a0fd416e8f030e5a16ec311413f87662c9c14e828d0372189469e83ef0c2a184c09f860f0fa2114436b82531d7d0f9e0e483e68c9b09143ca426b84d6079a324c01103cd1896146901e87cf2dec1f3862487ff0a841ff464786361eea322cded118a17d2316cc1d206a078216dc78505b61e0a2dac38b0b69033e06781548c4b17b4836453593a2208c2ee800713c110fe29a843e8c3f1f0c682415f82be285a308c1670621180e3418bce8bef1e0466b878283fb0a841518dca81db03b41c4838b166607f2076c7c70bed02c605880ec83fb2e7472640ed86120b22002c0ed0d9639fc5838005028e07f22fbc7830f0a1b845ce44ff8bda13fa284c50b0a1117d633c8e168be71f0c2f8c7970f2a405c122c4db062105567ce830b0a7209140aa8f030c9a1a322f5c67b0a7117a61d481770ac618222e0c7cd0ebd0dd61ba82c687ff0a7c1518f7307fe372a2bfc3f107ee099c14a443f8c521b2c5838781028e0154128843f1ac514d6368878115b6) (ReplayFast.packedGroup 6 0x176c5368941018a28ca075ca5714ba25c449e8a59146217642ea80c58cd6169c57d8bc2816740dc2888ad10a6a33b44cb853519da174c4cc409594ea2a0c2e98a6480c70d0c031807520a20d0c47188a5206203ac04a8f19212a2f8409940ab8e9a28e204ac8e3114a237c44680fd0e9a0ec203ac32309e232f2013c79d11a6422a00bc01d1dfa007400b85510165005e00e8683206202ac00e9031088614c41e5879d018a18a461380950d06044c19486cb0d861abc1c8811b0e820aa46e584310cae06a400b89d51506287c4cd8a09004e0be45a98afc802f03fc00b810d00ea28fc4e68993142e28042c782f91ac1043644f8b2d209a163c20a4017920e25d453a8a6d128228cc50e8999044219ac0bb801681ff29944e883c71462265c50d84eb1ba101d62e984eb1bea18242c78074818b007434186290a0a140c6e581bf0cae145c059c44320610256341808f09dd007600e8cbc811727cc4de8a2311ee2832018ca5d0cda26d200ec01d2061008e3e788ab0f261e5c38483b720d90076365832907ce00742e381131a1e18a401880231e321a042a780c5039e10ac6e582a90e82022c04a80911c921d6c79c81e705ce1d4c1de81890545008e018801d07ce044c19486cf0d9a1b2c36186af0c5203142af831500461f3c45583b3052a053a011d0511716422c01180b314c9008e8459051171642a484a8343209603fc2988c9911be2384472888d181a1fec49f90b500460a1417b850f06c62fbc2088757039d00c6365832907ce007408986c30d5e052c0758031062a3c648268b8b20a2422c08680b394b2295c4da8a311436326414280b2821b2e2c3b2905121160d0c854810d0e9a1dbc4de8cdd10f5043653489d51372291c3b7836304f60a1417b88e501321fec350816b07b503fe4db89d314660a1455d80b38dca2f0a018c3e7003a1b0c365814b21160ca4089804107d600c43a6811c80630ca400e80c5016600c2062c50b023500c634083e702261b3c3618629039e00c40358709174e08c43cd86ad080a132423a40b38d0200741f3811306521b0c31483bd0a12073c01884d71fd101d65418a2b02ee269200ed03107ce044c1948d0f0d961b0c3578629082e02cc2ab80ff0e7e141428185171b96007406287570eba01d43c987951b7203543d684d3077a3f3a062cdcb07ce044c1948d0f0d9a1b2c36186af0c52153c32b908b03ee0fac0d481970246412a00ec70b0e124184062854f21160fac1c8801d209503163ab875d018a1e5a07fc0b32062105c1f381130d9e18a461387411a8a0aa46e58431039e1d5c07f87090d32114c66640ff83461e542469000816740c4687862901661d046a2892d05521262059c6c307ce1b2c818814b2116105c08983291a1e1abc314873f0a0a140c6e580b30c96146428e8765062a0fac1c8904b003a03fc1de86d881ff0e3c2c380ff078a092207fc73f0f360b9c7e784d3060d02ce818814b082e010c1f38d0f021a02cc18a80fe821b140c282873f2062052c36183e7082e044c1948d0f0d961abc086833482971f3c584410d8a0614146e5873f21160fac8258391003a01d406a80d9021a0ef41cc90f70ee223943fd874d0a9904363ca875911f501d603383c50f2a1e6c3ac80c4803b2e2c09286ef0e161c24830906d029604340f890f703ee2e2c7b38c830486321403a84eb09d2139400e893715f6285a086c10d09f50e46845851f144d0cd66e586c307ce044c1948d0f0d9a1b2c35786290a9e1d7c32b908b03ee0fac0d48195032e412c091870b0e121e3483682e7204a43dc7b3824397f61dc20f8ca7f13aa26e47128a1e8247422c356849300d2134c0c4879b1fba0e641c7812303e216240a480990486163c4ea8e031411090e4e98e03140d07c684581f1113e22a459687fb082a0cd20f8d08b03e2090c6b08a07131e28242e98390882f3c643408553086e010405e84ee882b43dc3ba40d79d4a035a1f5ca6114b214f450d43e9898628c21f3c7cd07c30e7c81883ab9e720f1425841698e161c240b4906c834b069450c411382260a7481843a18f9a0e7c1e083bf09610e7e3e687970f2a1c2c27f4317925225246e54113a06218a465e8741043e1b3c366830b101e3a3c0d385a91c9202442d58dcb0226102c1cf83c3062e18b21cfc23120da1c24356438da046292a133c3f704ce0fc2155c59f19d90a8e1c78148852f0aac3d340fb8bf2174c07d905484cf099c7f040b98c42189c2f680b881f7001c53840db816a0c7c2ab804304aa2fdc07d8157052e036c48582a3087236f43e282ca852f03ec18f855717ee055c14b80da870f02d44fc4381800e1f34538858f14fd0dee78283bd0f9a1e5c3ca85ef0bda3c9a1b8c56d0ad604a41fd8abc86df0d741bd859d18ce1e021aec7850b8a311a1acc5570ec50d365ab82b2868b162c20e867517490d0605a8dda867f34ac31f41f593de07d44f5407b89a201ec2af417f87121d743ab817e86770fdc1f781591ca90cae18e854486530d140038cba85bb3e9463386e11d05023615283bd03ae1e5426d90170e223e3c1378da5069e0df4046811e856f1f5c19f4281914e0dc446f427b99423b2a11dc36f149507fe13684cf0889014602881591f1107564ee81d51352302c4eb417182e2165c3f9881883ef01e44c88341131501e603c82fd05f2)) (q (ReplayFast.packedGroup 6 0x2c24189816d02aa096a0b6ca5d14be299435b828c82ab2c2482f874d152e288c4de8a3906662e8209fc7950f260efc27f40cf939639bc0ea40c79ff6043c6bf906c80f71f341de837b03ae1e5418a85ef09fe17b4137807a80c340c40638a5d0ab6265c2a88a43000e295c2ac8a31032e417c03083990a621f341d982351436297c09f8539019e198c532859504620f2c33d89b514c23e8c004c6b30011033e3e685310aa201841cc819720be031c2ac8a31000e295c521855b132e0ecc50d823514be04fc29c803f01da033a09fc93d120625c44e880a506a62ea442488510ffa20543fc9083065e144428985650ace084c10c856e818f065c82f80610aa215642ad85310f9a40c41d98235078613fc0b6803f027e0f2c1898761018e017c625858902aa08a410682ec84531d345488a93150e1ac413141559326285c4e6835305f2224209fc74d000e15442ac819720be1f34818806102da00fc0aa8c4b0766156c0fb8a6d133e288c11d89d906a6224409f85890f0105b6030903107860f1483684ff0f9a08d41d98197073215442ac855b0a6208a43f5905f000e41340b6886321520d5482787b70e9a267c4de830119d108a682f83cb045105b6596874d152e05b45494229800e42a482683550e9a28e4525838d04510016002843e84c71074338874d0fd202944cf416d8ed62a441c6816d1445065e81d806082db1edc5d740618ab61f341cf80610f2a065c3cb901709fe17b4137903100f70a943338f8e80c305b41cf85510ab2156c29887cd000e417c131876b00f640c415c874d13b228e4525899f071a018417e8229079626f215cc74d13b229b45258df9133d086e69f898b05ea271a03dc39f04362a44131807b0d66086c131876b00f61c5c2a885590ab61f34003838d20623b6c29c830b053a2ce475f81a903f206542d481e71e9e01ac13990eb0f320b243f183510166236c3bb426382da1d3403d871720be05b42a885590ab614c43e68007152e28e45368a4b133e2ae43cb84ff0c1a09cc3c2878106a21abc3a889f31db62764052813f150e19c46ee413f93b2156c4cf8551149625f448889470ab228e41828b330796288c0fb8125137a2ea46d88083109e104c20c883d1a4202ca03dc07b04362a4a03dc21b0f9a14c42a8855b0ab205b482f800714da01ec4ec803f071a292c51c8a97073e04fc511835504c608a65438335083a13da09fc0e70ab61f3418c813f206101ee4cf8a4b007e2a5c1588df904520bf451189bd11a601ea114ca97149608a44cf421b8e9a05b61cf85510ab2156c29887cd000e28c452b8a43132e29740b685950462086c530867b0ec20ba40cb905f1bf20ae44e841978f9a2d7c0cb421b8aa20e7c2ac8a31148605b452e800714ae16541188a5f0ab6265c29887cd0de20d744e886030436314476d830b20c6079a1aeca5f0d661c5c0038a570b2a029470c8889111a22e446f8c6b0eee08441a8835b140a3694818416d873e297c52e855b132e1544521800714ae1564518893d120625c429887cd14ca00fc3cb8a611f4613fc306866b04b2086c3c2878113a20d4435780a50e9e27ac6ee8a5b060a2ccc1e58a1b03ee04944da8ba90072213c428883d117a20747668ac101c606bc0b680f084370e7c2a88a43000e295c2ac8a310f9a086c530803f14ca29742ca823104c719ec15c42318a620ccc2d7421b94ba086c5328ab904e63b6c818421b8ab228c4335839f14be1544521800714ae14c43e686b30b2a2df452d8603136a086c14f879504c609bc50d8347050a1edc64f421b8f9a1564518855114860e7c52f86b30a62001c52b859516fa296c30189b50cd6019c035905f10fe286c6288edb0fc609cc3cc41b98ab21a2c2e0407f80fe40bc6cb8523197a05763f0830f0372239c7e28e1f09b60b6203fd02f0aae0c5466590ad0eca24c43e586890086057410d84950666330c665879d0aae0c543b286631dd601fc4de40db8fc2332c118868901b50cce1998335950e1adc54843338e9a0cae52f86b714b5057605a8557199609543ef8dda81ab03540ae801081ab44540ae80d485d70d8c70d42a989a618420b1c30b053a0b7c58081631e9d0a8e0b180c4852b06a45e042498cf21c82121c6811af108d61d5839e846719ec57f42318aae1da2110c44f1daa069c0f9c62b015d07c63e58e9e81d31f3407441e186ba0ccc73f41cf8f9a18620d1c5570ec9068628d81c501e9065e27f8796831303d43a0401b80360dc20b8c7c1096902263478088811b001c04640a3814605c2059cb8b0165053e3e081f2824700fc2f941218f82191203ac7c100e9047e01f848a823b0bdc119406d82c201b207cc66d01f1046e0fe905881fb03f441841158f8217d2086c2a1065502c614e80b0809b0a9402640ff8a06347a07ac50301e903ae15380ea815f02bc6e540fd822a372a054c0a91b9503d62828dca81d70aa46e540918122372a009c01302410356009811e8023004408f40c580220352059c9bd133e28e45498b69144502565258a03093e068203ac30101e901c63e381ff1be5018e2c582ea804f01ac033831103c1007635786c30d96343c09283290226007400b80270f9a0f2c8184027804e42d403a90510686018c04a876f11be2384471888d181a2294059823521523354288801b01d6172c03885df0ba6) (ReplayFast.packedGroup 6 0x2cb441383a502fe1dd42b68a0d1cde0d4408083bd17f103b6828814f05ae078c02889430f6a001c0c180ed1826055447188a5030e0fb4081418785ae41440f1800714da2a4402889430f6a060c6fa8fa281db414454886b305ae078c0038a6d00a2060c4a1811f1cde0c7c0d1876514ba2f5c2ae85d311c603b44528dc282ab26f48288a910dee053c16b81e300a2250c3da800703061bbc1b18c13023a0bdc46f88d911ca0e6442688150ff643fc0ba816f137a251c4be8911000e29b467281550f35060e4a18b8f0b1e1bc4536417f98261c345c741558ba203c42b54153863238ca08fc2d7004240c2050c7c300a20ca408f831d0c061134772824b051602820a7ca27144a1bc451140f992861f040a286f106ed03b60818a3c8143319c17f824f0675008637780ed01f21f0c55c83b3004214848288ccb01f21bbc61a85d100a20ca4081894309d604dc5488a6d14461eac52e8a4b014213742c58a87113e228c3418827181a15ac3488360814313ac53687ab14ba1ccc52540218dde03e43e1810f1afe41b425d8ab9077a417c61a83b30ba20144194866300420f2c3ee831302aa1d8c29880a11f7e1abc0a781f91f8e125c8288103128604dc488897d128e29b451187ab14ba267c0bb8145113e228c4548827181a35045de8afb019303240a9414f853a2f440b18e77018a18cc60e40a182fe1bbc55c83b3077a055473790510dde2ae41de905f186a1f0c1d985d1020604dc0508a5c804303e43778ab9077a417c61a83b30732174402880210306061c73790510206250c09b84eb14461eac52e899f029e05dc29d8ff510d1061e3e1805106162d242af868d0c82068460e41838d0205fe5438a890de22a2a010c0f90dde2ae41de905f0f860ecc1cc810f00a218d46f1802106162d242da855302fe3c0c0e88ed9018a2c02010ce6f03ee008454d89bf144a0a446be4021a0a21bc44de8021144505563e180510652157c5a48192827f15446f44105863e155c12a834081f30b5c82881e3000e03e203ac54b00e903e607c9051020603cc16b813715322a44536805112861ed42c78105175d04de378907e820b238c4528df514b9040e51c86f1147503e6828868120d603cc16b868b0cc603e454f8a89152226fc003805114de250c24388df11ca22bc3fd863b03be06a44ed8669053a0c2c081814b164e154c2ae8ebe82070c2c858809917820d443da868b137e289414288dd13420e1c52688cd14bd03e6340906b01e60b5c34586630de21bd437b8a99150e26f4003805114da250c2c787b5090e3ab446f88af12723aec73781a92062001c5368681150e121c47188a50f6a297414e830b059602645e08351000e29b42c7894712fa115c2e988cd0b26292c2108553070e21bc838899f101a288c29f82f281e72a5c55186f1153903b60f18aa481d32bb424140d181061ef205ccd3b072902ce03881cd167614ac164843103f901c61658071059d028e2e985dd0a0d020e3b5904100a240e203dc29d030d01c639e842703f9018663383890b8a319c59981cd00c20b3439e81fd08621962030cc67039a171459985250cb2070c0f9405f826e0352028c7cd00a23e74818405180c20a6402f80610b821a043e6823300e20e841cf8235003a18a43c3906709fe0142038c0b914ba2a44818805f00c2170434187cd137a288c1198a93050a267c3408a39000e29b44be8911128e1d8c1748663061601ec4ec905f013603b441c8863118202cc0d781ab010603a454b86b30f6e01c412480d11b0a1bd4273408386a6150401c897d1222251c52580831f6e028c70e40ed80f6417c3e6806100be1d8c18589d906a6170434189bd133e08cc5498b2d10961c346af8a9701d2292a05cd0a900be01842e086831bce017c03087cd04661d3452f8a610172033c81589d08173265c02f80610b821a0451882330f9a299415b80ed01d2417c4e88a4306a6357c052854910a21fe440e8511170616240b582870171033e35980f8818f1bf415d407195260664511405f818e01843e685c100e21e5c13a805f0e0a1ca437f906c80bf1f3403087630b82017c06381cf0d1a0c8c028806903fd01c602f80c709fe1c1c3e680610ec617040c1868c80bf017c09f825a80bf055407980c700e213fc383870b1fb6017c50d8a5f14c20754010905e80bf001c08b819711320ac43e680610ec60ba42e08663037203cc063807109fe1c2c38382590ba23f6c0ea905f019e017c2c48b9d0ada15ac11c8103020a40c447c874d128e25f40788a9083ab01ec81841979fb61f34030876305d2170433181b9018e01c427f870b0e0e065c0d9893e832f2134457863b0d5e41ac6c1878282ab06e449f40f380c20a62038c0c700c21f3403880230ec6392c3cb83e309e63cca038c0c7032e1f3472580f302aa0f8403087cd1e66405c3c38f9d00e1055681d819681e701842e086630f9a392c3b18197018e3f6c0aa83bd0ef60f04279826d09b2187422480f30b124144237841113f63ab43db84c682ab1f34030876305d2170433181b91c96031c0cb8fdb07c2417c799815516921e1a0cbc7cd0f2d0556067816c818f031c09fc7cd00c240aa063d0310f9a04fc82f8fdb00c208d406385c10ec62c2433182e9062605b40aa8687019f065c06789de832f41443a68a91152e3ef44de4155a0be)))) (q (q (q (ReplayFast.packedGroup 6 0x7e40aa879d038206540e281bd033607548458fc3008604140f9904d098e1ee411341f396023b6c1e280c483370a840fc8155033607ca0fcc2a103361e743a187b106721b6c0f9c0070a161d020f1ca7b0f7e2a520eac03f18ce1e1416187610ec6154c3464193800e0e0c3e4819281bf0e0c2bf80df08d904de52285d3148d016e0fe873f0aaa016a06fc3f7049e15fa02dc0b501bd01664a3874d1279015e185873f010a3922025ca430b162962024c53513a9011e02b80590092016c023804b026e33aa0d9c0511979065e34281cb058e1cf45bc81fc82cf3bec0de80f482b70a947d04149853a3c5209bc74d12e1037e214852a815b0c9c05a8dbd1d4209c429584610819020e34182208017002c29b40558d5208445f8832e8017009465e80510016037c075400b80aa2cb465e800b06b61ddc19986af004a1e74028881f0e02045a02ac025197a0144194876b078e020c02a858f0b95020e0058329197a014449a80830292212c056807f1de6148c16881d515fa244c0d9858f136d02b63b58cbd00a20ca41e380ad03e240c2056c00b10960ac445a40838b1200943ce8cbd00a20524005881f026e056c0418fc316e21c0436387950732059c37c821104d20c4426986ad0e7618bc31880ad0a59056e09b8cbd0b1200943ce80510292002c40f884b06b60ac419680231de6056c7e187010a461e5470f8fd7073209dc0ea83110df2399415a84d3042202646b486ac82b71dac65e805106520f1c06f8024826f009465e80510652207c3b58137078e037e3a681de80ab29a43da8a70804b32f402883290016207c5968ef90d5e0ccc09b80250f9e32f40058b2d1df20ccc1948051103e1abc09b8025004622ac08b870905b20154473903080ab32f40058b2d1df20ccc1948051103e05243578137004a008c08b824502c2056c38482d90f221dac158832d06461d841fa83f1051e07ec810805501be050c13b857b0926065c3554025804a1aec5108a79169e29aa0cbccbd0ec22cb440f800b1df20ccc02886af022e1c2c1fa83f103f637c45e89030822f045c3c9413780a21f2c09b4149997a0ca4005881f165a0d6c3b5805106861ddc5fe86af06661e740a48b710e021e541cc81670df2084435386a90c5e134c8368493094a3fca0a4c7130d76414209bcb710e02045e3ca839902ce1be4188821109a61aa2005c329001503ae53087b514b1002e8188cbd00162cb41ad876b056201440758717022e020c77c877319461abc1a18b8f0aae18a4097879f0ca61a0c0fb412f8862145c0cb41178e2e0144596830f09e2045c0ef87b500a2424a08bc3b30f9e01443b98ca3171e008c79c80ff8f2a239c38482d881d703ac694905081d7014484a90a9165a1dac5a78c63022e0f1a005cb2d206232f400380510296078c33d800b004b289c53f8b4f14e1002e8188b2d06b632f40a581e30cf6020c3b9858900a21dac003834301fe03ac77c84a30d5e0cb4158838f004a207c4258ca306d22e3c314819701ea009c0c6800b05d20c5458582b5025e1e7c04c880b0872210c09b821d042206741128101065e01541cc814906fe0b9a005c0f50c5203ac00381f3090a04dc005843905be065432c41f38422067460a832e83c732f4028800710962cb41ad875f0eca31b43ce82e920a23be43b98afd19461abc0d48d13171d077e53d87b515250756158821b13560bbc4c441b3835206cc0fc89b8804b2cb43a28985004a25ac0ea8987081e01445a7897683ab016c02c80570096011c02481de804b07544b78745130a212c01281e315fa06a40fc895f036625ec69481f283f3134434483230526155c2a985ce804b1d144c281d512de2cb44c1802503e725943a88970804b0d6c6cb89770f6a2c4477c8773194625d435786bb0b122604280897b0c5200940cb41e380b6016402b804b008e012467581e30e8e261a0f1cef30a46256c17e895e83ab07543a2898483ab2cb40ea8bfd1632078c4bb87b505561ee43d0905112b625ac4c38325111e25b462c897b0cf638ca0f1c05b00b2015c0258047009201444c381df8e8e33aa0eac50d0b2a25d43a28019130907464a480ae839f13942ea860080c7176403141c3805e12fc262856a837314a42958433087906666278780802b00543188136832f03ac3a041938b6a0b6a0c3c62905f61b2c46b865309821aaa0c1c62905f61b2c3288653060e10d4215806b1cb604da0acc4870696237a0aac155094d02ce05a80b282ab00fc1ee414f813201ea070c17706020382054c0a90a51047e61382a5129203d41178137090a047a09bc6a70d561354249411f90560d1c1dd83b920d9040e18e8cb881f31f6418c838307de0fdc0ac83d1030903ce3e1875e81db414407686f114be1d34076c2d720a2078c07680f3023e1f0c07c8cb5206103e616b905103c603b408f80f30f861bbc61a8761021e014408180f9010e0c2c1bc831081f30b5c82881e301da03cc3e180f9011a13e207cce6f05ae41440f180510dde047c4a180ed01e61f0c08187ab029e267c3af853115720e6461a85d120be15346868869149622942a980f882072c3c27c40eda0a20b5c0f1811f02062a44076854f13e61d447d14103826e4142076c14f20a20b5c0f1805112861ed40038183152229b435980ed133e05dc52e853f0ba61d4430289f3113e) (ReplayFast.packedGroup 6 0x3c3c0fa8443025e14c42878a4280bb00bc194811914b217542ec876b078e00242eb87cb14c2240c00088710512028c06380ed03261acc64c88df11c222344268c0d117a2b7c5608a3108f60fb44cb80770092072c02e407782ee0be41af836b04750176341831d0206069c04981970176290c23482c5202a195a017c0090652175c3e58a61000221c434181a9005a064c35983290bae00044388683035200b40c980090f9603b408c8a590baa17643b583c714c20a2405180c70ede240c0f788e111ca303445e87fb15821a540c88adf08f608f451880cd07da20bc4198997043608640bb827f04ba0d9c1eb402d8c52007432a4001851207bc19481190012175c3e580a3018e000482880490d761994453836311be238446c8723115e22dc60687fd18622d0476381ad0e9a29642ec821d10e600bc3a7805d10860a242e881f5005a19843778fa31b26033a017c3f9005e1974261400185120ca408c80090bae1f2c05180c7000206a401581f500be01dc2e982bd14fd01de52c815914c1017e1a8835500f6417c1de891900be2ce2000c2890e9a0ac4144863503de0ca408c80090bae1f2c05180c70ed6174452c8a61078e17642ea82970d7619940ac88df11c2236445788b7181a1ff440a8255043a20b4439802b03ea2f0485c8351028601dc0db8001031e064406786ef0986070c33040cf9fba1e6c82f8399065d01de3b582391d4e08fc1c9402b8e9e0a22004d031001214e40248329001214e42e885d703ae417c08c80770ebe033c66581f705a20a1c05180c7004a20640158a5901d71d34144402b8aa614c40b685d90baa07ac6928a31073a00e40154077801214e406385d10032175c08c8ca103ae447446f888d109a32d4240816d0a6a01dc52140cf81d6001c12880ce81d7033c2e885d7044e03ac82f4227819e3a7c0fa81190012028c1cd876105d20c9c11381eb82da07ac4cb40cf8012033c1268286819f0a2412c8009019e14e415640cf814641440678048851329ec0b68a5c850f26e40b689b484b3064c12c816d1982064c12c816d0ba201ac6e0425984b2174452c8cbd0f2e1e4c385826d0551096619485d111aa175a0c9ca7d14be05b62e98cbd000e0462004ccbd212a028c063876b0ba2001c08c85d30b1e17642ea828720be002434386890cf62dc452e8a31136a010c52d8259065605b475788df11ca290c40d87fb020a1d3c4cb854b00720a24015c193005500260519095050e417c00381190b1e174c33180c70ba203ec1648a3109d606fc16b86bb10e21a0c00442d79ef60e92004d05f0f12198c4da8dc100d600840048a5e8593417c3c486630d021a2c52d89b51b821aec035802110fd0a1e00381190ba6174452e81d718a103ae3cb879307821c1414340c7818e028c3dc8a590e9a0822063ccbd018e1744003802302320b2452c80eb14ba148c4da82d70d0e19ec518887106560d1452182df8e9e01fa16bc54f20610b363cb87930e0a0ed2164c0070232174c2e542ad8e9e07d2154c75103e9031e3a280c683a70edc0e942238b86319c2d98fa70e5e088a14bca6514b6298466084870ae509966188a5c8327205c10e40579ede142c02b40f98a421a3465a40df80a2092c07c80df0325050635d82851c45037e01f87d906320e0c06f8e7f02820b6a0dfc6ef0f25005e3148683002e195432981bf08620a5c0c4420b855a03d400b84ac83c71a042a982b88177072c341831d0416083c1328e5f178202ea0b0c3bd0f2a136c3f2857502ca05844a8406b83ae2dc403541d58f2a0aa435240ff915601441d980fe82e7014401f83b30be101ae79c879304da1e5a02cc48900b1019e03580670621038e0ea81e2805b087441b802c81c335046a88172805705dc18080e10056038a078c217042603c2155c32309e10a9e3e585ea851f26642e9899a84c71acc3da828e81d30fec24d80e904c509b6155870904d907fe15381fe8587199c59c42bb815e16a47a742b9886e11cc23b84cb081202f4691429f853e08bc0c440b38aae0c7c05942b78dde0ad655c8cbc855725541e4424f8aa614c452c8a571a4a286c51887c1177e231412742a3828a23145df42758126154c01f8ef100b60c8207cc7d9198a03e2047c43711da353434080bd0a5e023c13a42a18e7635e2087c05102461f0c01f82871e66043a149c0b518ce1df4149424f89d617a2029c05307f903e607c8b59049e319a149c31b202100de1de8037123102ce05a80b3070a03d2148d04100a2422a07dc0fb14c10a3e27585b1177d0a364cb8a1b16c228c2143c31120da3c743cb41ed8b06182207bcefd064623b401e88d301ee07b213bca310cde297213ac0ef008109b61e18f5284d318a4328865882df05bc11d42638936109212cc3330edd095637e867e818f2a04531903f0ba6001c539405988761a0c002404780b2011c06340f1808e0164078401b80b2011c00d424980b2011c1ab407380b201ca0b8c059008e05c2001c059000508ee02c804715f508d60238059110108ce0238059074d08c602c804710bd08a602c8047198d089602c804708fd088602c80470619087602c80471021086e02380591019017602c804700b90866023880a8423011c3f6420d808e2012051ca1f0146286a0ffc2e305460b7a0fcc209152d075601f87ab152507062dc8a348337)) (q (ReplayFast.packedGroup 6 0x3be4cb8f191461006e8568cbd013e32f43e58b4921ee00940038119212a14343b581f118da33240fb8687206e076c3dc801a818f289c51081591445006e2cf801b1a2e2fd204fc7cb018d006e2cf850d05d60d8c6ea827b11be23641a689891326027c4468815035e06ac2d3801b0a1d03ae04081290211033e1ad905f019b08dc3e7830f03ae056c59e84db1e75031e0b081d68177157c83840a3827a062a047c163023502266b2836d0aba014400384370572022410580ef00a614ac1f282a08113154c047407f8aba3b4a03bc077004703fc011407787661f3c02885f080bb001c14e8f6f00ba2f04165804702860ef47828b3903ce035427d405d9ede1cec4a680491db61e3435686a709561612024c19503cd011e39d829d000e2f041658143210239441c98e8f0e12091c78386aa80630ef4514402b80ce1e6a012c025075a022402e8077004a00c40c98001018e174400387cf075e0aac08c8ca10606417c1438baf11be2134015804906b6357c023832500fd00ae00087cf000e022402e8b290cc61a0401540898062064c02e80770d6603b40128001018e1dac3718cbd000e1f3c08c8ca10b8e0c0c4388baf11be2384457888d117a1a4c23c808906322d1459485310cc6143c70c90070c76104404c84df035212e484740898002174402e9057197a1f3c1d7905f0062064c03b86b301da001c01280c719422ebc47088bd0d2a084c10b81190d2615a423d847d11b21ff446f884d06060f340248b6302a208cc169821b10aa33ec106405d997a00042e887e1059900960188001004a017458182df051101fe147899680bb32f40128001000e41c40a985530cc600ae08c8031032601dc07682890d661d341f48a58804b012406380010ba20ca42eb87cf075e417c01288c106b61e2408c803103260f34015833310e23be446f88e1115e22f402e8077037e2b946018089042e0a1c2b48b3120120a24331874f0461017600080311cd201fa015c0010262000419485d700920464023830f0055011e06380010ba21f3c1d7905f06b600c40c98077194623643fe88e1117a1acc0df82ab050e00944608789079a38cc3318289190a1d3c560827d046215a45b14031800217440118cbc8003031c3b580a300120ca42eb87cb00020a1c03b805d11be00c41e3804710e20a0435d80bb0091011e0238329023200c42c789090ed60f1c2f085e51942166c2cc805d11be21940518001050e00242eb87cb00ee0a14063804906c60bdc0bf836915660f4c314820d0d5e086c1d1839d03ea047c82f4047865200c43b583c700ba237c05185d7018e011c05dc0bb0ee1011e000828701460ca43b58031078e3284059828f060204642c789090bc217942cd859900ba219400485d70f9601dc14280c70d661b043b68193041a0f4c314821b07320e8c1ce81f520be0a7414f82c28063017446f88c310ca028c000828700120ca42eb87cb00ee0a1408c80c718260124066816d0bb21754481876f0ee61b0435f836700be083410881f5051200c410d82f1008e042c2d140cd8652175c02e88df018e028c609804914b202ec3b9405d81d6028c000828700120ca42eb87cb00ee0a14063876b14b20f1c02e86ef00620334024836305ee318c47088e5181a1fec38f85ff07b5033600483290bae1f2c03b800100ba29743778a590ed60f1c01d80a3050e031c066805f055903361428eb911ba265c1b68a31022a1b943b9405d8ed60ca41e385d700121f2c03b8001050e028c2e8879b07320474024805d00be00ae01581f480bb002419485d70f9601dc0518001050e1dac1e3805d0ba21e6c1cc811d0092296401d888d050a031c75c8fb307a60f5c4cb82f10bfa02cc0fa8a431fba143c2088113115900ee19485d70146000414380090f9601dc14280c70ba221c414086bb0ce60124066876f11c2239460687fb19021c84377879b073200ec52c85ff07ae0f6402f82f103e900ee19485d70ba2031c000828700121f2c03b88710d76028c066876f11c2303464086ef0f360e6414288e50ff623643fe80cf00760d9c09683d705e2049c0fa8fdd0662417a067c0c700020a1c00483290bae1f2c03b88710d76028c066876f11c230343398721115e1274618828880770ca408c85e50ba6028c00485d70f9601dc43886bb00020a1c33980c7019a1dbc4708c0d0e420a1425e8c81115e39ec06781370d7200ec44188850436084412f836503620902067c3290232174c2eb85d1018e000414380090f9601dc43886bb014603343b788e1181a3204377879b073219cc3908285097a0a0402488af019e0a6c0a084570602010c082828e819b000414383290012175c3e58077014621c41408049018e1dac2e8858919420f1c06686ef0f360e64067814105d20c0414780b5034604142ab868d08d614ba067c3290bae02ec05140cd86521dac1e38001050e00242eb87cb00ee028c14080490ce60a1478080bb80be0aa202ec0090652175c3e5805d00ef03ec53f405d8652046402e856300020a1c03b866d051101de000828701460ca40c986b30012175c3e580ed018e2f642f388c080bb064c00082870146031c3598baf11c2303422e828880030a243a68000805f04e406a40018652000443886830bae028c3b58a59078e00bc02e8629003a36ac32980490822318c46f888d109a) (ReplayFast.packedGroup 6 0x1fc0f38117054a003c173407f8a163512007c019009a00a4034807f008200fc1528b21013613ec1a4869f02123e9c3a080911cee100400780bd12aa1d6c0eb408794c2296452d8a43009612445184069a066045c0cc81b3003200a4034873b0c6218bc0438103007e03e40608097054a026c34f87951979025e0cc82a5012e04ec3698c470b920cdc19e8adb05ce1aa402681e680d300a400c82a50e82142c0348e490eb206640858117877a32f2085c2a505ce38440f386d3045a399a034c0190a1600fc08180290d1a06cc04884070802042c08483150eba3f2c3ac8f4f08de0664034885a821700642858091020600fc01483bb206603e47a7410980520064152809b0b4208b40f3410783ba0982081c1b3010e00a400c82a50a1201640c38b670c521b2c3ac8e1105c60244205840108b500a607f81b3005232f4080c7c30332023207fd04d01f7000c85a40ef997a023601f87c3011903ae33187610ebe0c4c2a98b8081a70a741718ee31c9102c6184829d1b3202c41ba40d18b8a088a067c3b30f920b940b280888187138c37d8718805f00bc1a7409b868e0d3c1be80d4809b0a941378273009a0d1c01782e681172a640038a6c811319345bd4065879a06cc01f81f8806b00740288a7b000e29b4525858b00060a2454b80c30f861484818401d94462a4c0288a7b000e29b400e8a4b0006162c54b87c300b203b401a899f108a187c4de8a390242297201ac05114f6151c0bb800700062a5c3e1805914da162c54982890be218146ea8399115227643fd86031f6626f200eca231526014453d8035133e00743e1848900ca03b451c80890752228c6068115137a0f2c27c408980a229ec3e180651472152c27582dd141a12240bb800714da24442c4858d0b221e043c286af16660e2c1448a5d021e27640f6809b097608ea00ec05114f6001c5368a970b1e007201ac0891dfa26f405989d914462a4c0288a7b0c3e1f0c16e84891716332c50680ed13e60d4c01a81808113288c05989d91526014453d800714da2a5c2c78c6311c622940448a391bda2972044ca2300a229ec0038a6d152e163c05989d918c623943fd83631dfa2a4c3408f190112022a00ec05114f62a5c00e853f14b900760288a7b02ee0074040c0250c09007654980031496228444f88a3107621dc5968c0d18262764744805114f618a400e824311a228e44de84eb06e501f605c85290a5612cc2e6813b159901ee1178a5110560052001c1b3000501e64e88a5b136a0a0450d40558f960de40698252803f1ee459b4003800640c200dcb2d103e027c82f87cb0eee1dcc35783330f722dc438081d51c3e045c39d89cb03e23dba001c01b0a62009465e8007023242542cf80031fb6007c03c855d02662f543878889111a41443fe881511be1f2c04f856b0eee417c23c86af06661c0402a4079803e32f400d8531004a42542cf850d0abe017c85487b917ea05dc03bc61b133d017e18787cf1c661f743438076803f32f400f805f04b60d8c06790a880bf0d44003829d0616017c85483b30f9e0fc40bd8b26803f006c2ae8133003615741a880031fb632f429890950b3e10743879051013e07c482f8b7f06b630ec14a825a800732f400d8531004a001c08c90950b3e14343b58635003e1ed4001835100f2157c06e802117c2228444f82d5104e02642b6807b0202096c48c835b20bd01e684a8cbd000e0464012801b0a6218d400f80030f6a167c22b86810042153c854805f1baa096a00fccbd003614c400381190a1a007c2af84570d024144010854f054e027c0f8825b00f237e482f401f862a41443e58d028007167c3da8e1b17ea237c46c88e3111a205445285150a22143c2b5856d039e01f45f0808107f60534211800310de208443e821b01d6120c37b82151801006e0128cbd000e046484a859f0ed6006c0a580d101f6386c47188a520a22f8400f802101ba151c5f290a107610086077874d0cee28e200fd0950b3e006c65e814b0ed60344003811901f6386c82888df115e3f6c35d802104b6007c081834c803f008407d8fdb020e1dac65e814b071e0ef40038119004a42542cf801b01a2386c46c88150ada04041528dad072e049412d88df115e223482880ff083e007c35d82d10f1214340da8235041a0b5446683cf08823caa010d095003632f40a5876b01a2001c08c80fb1c3641447ed86bb11c2303446f88af0f1214341858b5d1692198c31d81a92162026416a88cd0882297450d89b50dd20084013805c820f42542cf8025003632f40a5876b01a2001c08c80fb1c36414435d88d9102a15b408088df111a22bc48c905f1a82041c084825b16ba2f043318b6e8213167c35d80ff04423584081c63b05d2356a07fc6bb1e26099207dccbd0296006c0128007023242542cf835101f6031c87b907d123204042b6881520a2236424340c786a2001c08c805f178206a406340fb86a21dac65e814b01a200940038119212a167c07f889f20a203ec5f08889102a15b4080891920be43dc1aa830b11d2285a07fc3510ed603440038119165a209c3b7856b0ada1abc23c8101123243dc6328b5d1782193c13440fb86a21dac0688025197a001c08c90950b3e41445f080fb1b660d8c4c88f19142d03ee07d854717ca14440a789ca81f703bc2998511013201ec4e68f191315))) (q (q (ReplayFast.packedGroup 6 0x40cc01b829d061600b401f85390d1a19040d08740806f00b40d990330abe2d22016c02d0d0240c4185853911da006401b402d86520464016850d20620c2c14e803b01a6021477181fe8077000c026904c805b003c03281b30002417c2b090310616011c016855316922d743ce86630d0e32f43e1904d20d6163c063877511be236447288af102a1fec2c080a70c7618e40d4841121622f0405b9081072624bc11c80f5007615b42b5818d07f6126c114402d801e01940d98a4d1432265452489b3005a00fc0768a4f1ef21ac46408c170089011e818856101261f7401bd033005900560d98288801f40c4007801900fe06cc01b803f002900de01b830b0002003c00c807f00ca06cc0238cbd009e38ec3ce87c3209a000c7178a19132a293c51781e911c62294238404f8b1216b41a14047853a0c2c007807f0c52418c10f80d30b522d9c7a78090806f003c00c807f005a00dc023804da0661f72023c01900ad00de0008681030500b60d98015a09a0d0c009c1b300061dfc000905f14322cdc47188a500ca26540bb90370101003e03f8001001e024c2a9804103c640c41858b4916ba004c02a86870e7607fc0ca819d03ca42c45e080b7100209b459c80c512aa1f0c02e4013801e004c0498f6e8027154c34082ae801f003c81981e0801f01fc0d98001001e055414880e7006e0c2c1538f6f00aa066c023400f801e01fc0008cbd0026005401b830b054e3dbc02a8053032a011a00ac013209a001c08c81b3004a009c00a902a804f019451189bd14722a4c027899e802b01942c7874d143628c46928a6100ea26d2009d04d00ca001c08c858f03660094000831d0c06039c3b185310025003e65e886d0f9606cc007801500021d94013868d038e06f407a802d0a5614a46ba84b3185a42ca016c2c103a1009e0038001022618a40e2864f0ca203d40268526802b1f2c00381190f3a01fc2988757002a044c31481c5039a194c1ff8316802b41340d9802500ca163c0008e2f11c622940139050801f413403280070232163c3e5879d000201fc0d9800f0a621d5c012802d002738bc47188a5004e413c1d8400f8f96001c03f81b3000201c405180b7002a2f04163873d0e7e07f406b801302d224940074015816e001c0009081057e0e4c4a48e8f048e0054057407180e20b2c167873f010d01fe0d98001063e32f403f81050346155c05a80b306b21f0c02d8043040a043416780f5010f42040dc405b816a155c18f81a303660414000805b08d636f41658f870a5d01fe65e800702320c7c03281b3000201fc4988d6507da4144778879d0f8600d482683430006292435d8159034a06a40238f6e80ff32f40038065036603fc01f87c320a2016473f8cd50b1242d4043807f0ba201ac81840878f8206ec3d5407f997a03fc3e181b3000e016401f8119006a1d34043407d82ea05ba03dc0b50516043414980f5099901b634a80f10d2501960d9909480ab0a7448082bb1c91014e58081f3011d01460d990950013001c08c81b30002417c0048289137a297451c89d9133e14ec0bb804f152600fc032904d0b1e35ba027c7170f82190c00e8a868013001c0d9800120be1d344da89d11462265c13b83530a9605dc0048a610f8214f4142807519c61f0c2c488670fee1e02004c0070366000482f803f0f9641341e380090f7235ba024c1b30002080a022c2850002417c7d988dd07320d441aa8edb197a2f04826804904e62ae201bc05100022dc4380805480671bc41314001800240c2018c20104cd00be0b380ac8057227c013c6010c0a13ac0af40178a5214ac21685cc8023288452d8ded146d003e293892f096e12a4352400186520a9465e83bd00220c4c141846705c200042fd80d5009e04e407240018232009c8268cbd013e033414883bd054a004418982e1001e119c07a8fc900a2252400b9115108e00cc8758001069e246401e81c9008a0d443ca802f0a5a14a420885310eae083c0d4802b0b1e0e0449a8a7b0d76199419f402f86a216240a385cd096614ac298802b8ee6238c45283b121521d340a24027997a009c0074011997a003c00880278f860dbc04640118022009c65e83bd019a014415280530056051c0188edb16720354135834e80570ef41528da5123204ec06a826b05cd00460138cbd013e0ef40668051001e0a940688053005600bc018891900da04ec0084031828e0e5a017ccbd077a0a9476d802f167100ae5288631045e2bda013ccbd077a033415281010056009c0188a5109f608bc0e48139204a2ce404e807a804f003c65e82a50056252408083bd019a014407a818900fe2d9c7b780b900fa14b42a980271d56079c4158036805732f41de8051001e0a9404b8189013603d401591151642100c7fe402b869e36b42fd8c750055026e65e800f054a062407a8101077a03340288b3905c20c5405c807d0a5a1d6c20181d70f2a03f41224097997a027c1de82a5012e0b9c06c819f12a204e40368010812f32f404f83bd054a00bc7828315018a405c0b28fdc805f0674017819e80ff03d42ab80a880d326d4518811514c10136254892e8053055c0c2400f81fe03bc00781170569003e00c807f00d206cc01f8029054a01340f3800f022e0b9c2d0809b062a1a7c2af874101e602444aa8f4e801f0064007804d87720132007c0290032) (ReplayFast.packedGroup 6 0x291c52486bb148632f40038119068613f2005c00501fe002400083190aee0e0c247824a800b06cc000800f08ae002405d8cbc80030ca400290b5001232f43e7800114ee005a000c0650bf232f40048ef3209a0004005801d2061002e03287b50bf23d6c0ef400182320194826858f0bf200940078457001232f4779801b0002417c818801d00163d6c275874d0031007600481f102b900666ab89d080170464032858f001e000482f89d914ba2a4c005889f1be9001665e80050006413400487d9007e06cc286800f08ae40c418783b3161e301471d80cf01121a340fd81d2800b000c826850d001232f415587d9000a005e0b99030801f32f400b822b001e005c5178003209a00243ec81b3079a40c467083b3161e301455c84db0032022416c8067019e05e464488fa803300240078017145e000c82683cd19c21f640d98e3a802f32f4818805f00110046004830f05c200a45ff400f801e32f42a982990011003e5188009206202ac2a9814b1979003653b80a0801340c400690b5003a002400b9051062a003400c81190022003c03281b30002417c001858b209a32f485480350f860d4c3a687610a4201243318cd514621abc2758b7d1fb60f2c02c89b502461d9c14282f707323a64465401d801241442be8064802f002403281b3004e42a400681b3206e006408c80110002417c00e89971486012c17c8016803b0034032816d189600340088019023201942c58dd500ed005e4cb8a1b014a0d4c58e4011801e096a006c00f04b60074032800d0afa00247ad400d803a00247ad8cbd002e003477b86631dfa0a2c00e8fc900ca06cc000905f000e04643e1904d004a163c854800b17fa227c46088df002222bc3a68b550d763ab45188bbd0186106c275807d0c0d0036000905f003a005c7e483130012019401e801b197a007c3b083cb0cc600343a689971436240c1468a3114b60be41a981771142227c454884d116e2cb43fd8f9305660a5c6a38cfd07b606a40d68399073a09e410382b704920764330400d802e0c4c3b0866307961d8c0038fc9001201940d985d102da21c40358fb50019007e032801b0366000482f800702321f0c82680250b1e002c015401d8012003c0d98a9313b21eac000905f002e3f24004800f00ca06cc010801b144624441448a5d1472267c0a28c7d06a613ac17c81771142228c4548cbd011603244268877181a1fec00e801f01c2153454380eb07322fb41598bbf0d7a18dc0378170804301940d9828b0512297451c84eb0a7632f400fc00120be001c08c87c31ab2413200bc009001e0194000905f002e155c66590510f3a42a465e800702321f0c826801f13b226f400e82f71d0a2a1a00fc065209a163c007800121ee417c0049051062a007c47287fb0e9a27444da8079050a0bdc1ed8bb302d602643504017a152003c12d8021197a0fcc010800f0082002402881e300ee4144032800120be0d4c007801710ca21343a6811080430104004800f00ca000482f89d1132e286c4da8a6106a632f400b805110ca078c42685e314b5006e00d8047132d006e29d803a802f1f046714009997a004c7e187cb002e155c065800f00ca002485440178f96004c7e18c6d0d1240c400780652152332c0044013807e03fa007c013063e003c01f8931209a005c07d400f80260c7c00d8d65001e09d402d400f8026006c1f6831f1aca3bc40108013063e006c2ae87650cc60fb46b28ef1001e000481980948037019400b80190232006c2c590b48037005c009801b16e642d4010c0032066413200dc017001e0004331801b0042413400180948043006c346801301ba00b40108c5a805b005c016802f002600d465e402f802e00640d98cd50026414485a802d21520194275801b0d1a046400780ed0002417c3a689b51206297c034828518a2230c46088c9119632f4058888d1176229409184970a22018c0e7860b073204ac03686b5041a086c10b8106805b414403281b30f8244c4071401b8cc6005c00c811920a2003c03281b30d06006c016802f1ef21f040718543037500be0168cbd002e004c828800f00ca00d485a874d14be225c52d402d80ca003c82880170032046400d80ed0366000482f8a2f11fa285c51d81c108ca32f40878cd5146212ec0b68225113a22fc44482f31cea01ca00dc0ed209a41ac00184c3145d005e009831f036604140d18557016a09c40218205021a01ec01782cf01ea07f42308016802732f401b903100360c74016800f00ca06cc003811901ce42a4022904d004a163c009808320d63f8c44f88c1209205dc302853f008f152c5184045801e006c07380ed036600b400390a9006e0c7403287c3191a2f3c3b186630a62157c7df86af001a05b43a68a3905462a4a006c0ed00ca06cc5188a5b14be2984127800d177d00de00d806503661e746308027852242a407187c11eb5006e8188037209a01940d9801b0f7244c4104401b801e00dc8268027197a0a9c199802d017e019400381190b1e06cc3e58b490a62004c185805500a606545e083510eee237c457858111b2205400d889f000242c405b839304720634012905f0c0a0f5430083df155a12742b5856d07f608a2013ccbd005a06cc0228289004d011600381191eb600dc82680650b1e00b43a690a9146226d403a8996807714fc4c94037a062)) (q (ReplayFast.packedGroup 3 0x117c270856b0d6603a2003c011000e31fa009c01500231d34002800f08ae00440f780130d1a005c826866f00120004001813f197a0ca43e790710a6240c40128a6114b20f1c011803314bd005e001800100121f641c180610f09004e09a80088023004465e80090002000c838874d1a49004606e80090002000c09f874d197a1f3c0a99031136a052414e83b303f6095c008400d8d0603da005c0010012054c002800d0005001665e80090002000c007845701b61f84630813f02ba40c2001c013197a00240008003070615dc3ec8329001600140d9831901be0b6c0be80310c8d000e00590510366003c82680031fde) (ReplayFast.packedGroup 2 0x29b8001000e0462000c001209a002c65e4001802200345438a5d000a2a4c0048001000604fc53d800f03be163c27a8486801b004452e80090002000c09f8a7b001e14ec0028a9309d6004c28684570c6a02cc0068017133e2e2c4de904d0072077c2c78df51142227c43b88271fc6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1847690 : (runProg 6 (evenMask 217) (s1847690,get4 s1847690 0) p1847690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h107 h115 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1847690 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3352,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z990,Z4078,Z990,Z990⟩,(R u65 Z1675 65),Z2456⟩,⟨⟨(R u1 Z373 1),Z3670,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1174,Z4144,Z1174,Z1174⟩,(R Z1874 u5 5),Z2687⟩,⟨⟨Z580,Z3918,Z580,Z580⟩,Z1392,(R u121 Z2096 121),Z2834⟩,⟨⟨Z784,Z4005,Z784,Z784⟩,Z1519,(R Z2325 u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3441,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1034,Z4095,Z1034,Z1034⟩,Z1715,Z2484⟩,⟨⟨Z433,Z3760,Z433,Z433⟩,⟨(R u121 Z1251 121),Z4162,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1923 6),Z2742⟩,⟨⟨(R Z631 u69 69),Z3937,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1418,Z2156,Z2885⟩,⟨⟨(R u65 Z834 65),Z4027,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1538,Z2342,Z3267⟩⟩,⟨⟨⟨Z188,Z3521,Z188,Z188⟩,⟨Z1079,Z4112,Z1079,Z1079⟩,Z1744,Z2568⟩,⟨⟨Z473,Z3827,Z473,Z473⟩,Z1303,(R u7 Z1973 7),Z2768⟩,⟨⟨(R u70 Z674 70),Z3961,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1466,Z2232,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z876,Z4044,Z876,Z876⟩,Z1576,Z2371,Z3284⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3613,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1132,(R Z4128 u107 107),Z1132,Z1132⟩,Z1828,(R Z2617 u49 49)⟩,⟨⟨Z552,Z3877,Z552,Z552⟩,(R Z1371 u123 123),Z2016,Z2797⟩,⟨⟨(R u71 Z727 71),Z3983,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1493,Z2276,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z926,Z4062,Z926,Z926⟩,Z1618,Z2393,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1000,Z4082,Z1000,Z1000⟩,(R u65 Z1682 65),Z2460⟩,⟨⟨(R u65 Z402 65),Z3707,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1191,Z4148,Z1191,Z1191⟩,Z1886,Z2691⟩,⟨⟨(R Z601 u5 5),Z3923,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1404,(R u121 Z2109 121),Z2846⟩,⟨⟨Z790,Z4015,Z790,Z790⟩,Z1525,Z2329,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3462,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,Z4099,Z1041,Z1041⟩,Z1721,(R u121 Z2519 121)⟩,⟨⟨Z451,Z3764,Z451,Z451⟩,⟨(R u121 Z1258 121),Z4166,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1940 70),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z638 6),Z3946,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1422,(R Z2166 u122 122),Z2891⟩,⟨⟨Z845,Z4032,Z845,Z845⟩,Z1561,Z2356,Z3272⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3563,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1093 70),Z4116,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1752,Z2577⟩,⟨⟨Z481,Z3831,Z481,Z481⟩,(R Z1318 u122 122),(R u71 Z1988 71),Z2783⟩,⟨⟨Z682,(R Z3968 u115 115),Z682,Z682⟩,(R Z1477 u125 125),Z2238,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z884,Z4049,Z884,Z884⟩,Z1584,Z2377,Z3294⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3618,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1146 71),Z4132,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1840,Z2651⟩,⟨⟨Z560,Z3904,Z560,Z560⟩,Z1375,Z2025,Z2803⟩,⟨⟨Z735,Z3987,Z735,Z735⟩,Z1499,Z2291,(R Z3104 u122 122)⟩,⟨⟨(R Z948 u115 115),Z4066,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1624,Z2411,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,Z4086,Z1004,Z1004⟩,Z1693,Z2467⟩,⟨⟨(R u65 Z409 65),Z3713,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1204,(R Z4153 u115 115),Z1204,Z1204⟩,Z1895,Z2703⟩,⟨⟨Z613,(R Z3927 u115 115),Z613,Z613⟩,Z1409,(R (R Z2140 u41 41) u58 58),(R Z2855 u115 115)⟩,⟨⟨(R u1 Z798 1),Z4019,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1530,Z2333,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3491,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1051 u69 69),(R Z4103 u107 107),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1727,(R u121 Z2532 121)⟩,⟨⟨Z459,Z3780,Z459,Z459⟩,Z1269,(R u70 Z1947 70),Z2754⟩,⟨⟨(R u6 Z653 6),Z3952,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1451 u25 25) u61 61),Z2223,Z2906⟩,⟨⟨Z858,Z4036,Z858,Z858⟩,Z1566,Z2360,Z3276⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3569,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1100 70),Z4120,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1796 u107 107) u115 115),Z2586⟩,⟨⟨Z506,Z3860,Z506,Z506⟩,Z1322,(R u71 Z1997 71),Z2787⟩,⟨⟨(R u7 Z706 7),Z3972,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2261,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z894,(R Z4053 u107 107),Z894,Z894⟩,Z1604,Z2382,Z3299⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3641,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1153 71),Z4136,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1848,Z2659⟩,⟨⟨Z568,Z3908,Z568,Z568⟩,Z1380,Z2038,Z2807⟩,⟨⟨Z751,(R Z3995 u107 107),Z751,Z751⟩,Z1510,Z2303,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z961,Z4070,Z961,Z961⟩,Z1636,Z2422,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3433,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1022,Z4091,Z1022,Z1022⟩,Z1704,Z2474⟩,⟨⟨Z421,Z3737,Z421,Z421⟩,⟨Z1213,(R Z4157 u115 115),Z1213,Z1213⟩,(R u6 Z1909 6),Z2729⟩,⟨⟨Z622,Z3931,Z622,Z622⟩,Z1414,Z2148,Z2880⟩,⟨⟨(R u65 Z826 65),Z4023,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1534,Z2337,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z161,Z3509,Z161,Z161⟩,⟨Z1057,(R Z4107 u115 115),Z1057,Z1057⟩,Z1736,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z468,Z3801,Z468,Z468⟩,(R Z1295 u58 58),Z1952,Z2759⟩,⟨⟨(R u70 Z667 70),Z3956,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1459,Z2227,Z2911⟩,⟨⟨Z868,Z4040,Z868,Z868⟩,Z1571,Z2365,Z3280⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3593,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1110,(R Z4124 u107 107),Z1110,Z1110⟩,Z1820,(R Z2592 u122 122)⟩,⟨⟨(R Z525 u107 107),Z3873,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1354,(R u71 Z2003 71),Z2792⟩,⟨⟨(R u71 Z720 71),Z3978,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,Z2266,Z3096⟩,⟨⟨Z898,(R Z4057 u115 115),Z898,Z898⟩,Z1612,Z2386,Z3303⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3656,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1163,Z4140,Z1163,Z1163⟩,Z1852,Z2666⟩,⟨⟨Z575,Z3913,Z575,Z575⟩,Z1387,Z2059,Z2811⟩,⟨⟨Z771,Z4000,Z771,Z771⟩,Z1514,Z2311,(R Z3184 u58 58)⟩,⟨⟨Z981,Z4074,Z981,Z981⟩,(R u1 Z1644 1),Z2435,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3353,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z992,Z4079,Z992,Z992⟩,(R u65 Z1676 65),Z2457⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3689,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1178,Z4145,Z1178,Z1178⟩,(R Z1875 u5 5),Z2688⟩,⟨⟨Z590,(R Z3919 u107 107),Z590,Z590⟩,Z1393,(R u121 Z2098 121),Z2835⟩,⟨⟨Z786,Z4007,Z786,Z786⟩,Z1520,(R Z2326 u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3443,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1035,(R Z4096 u115 115),Z1035,Z1035⟩,Z1716,Z2485⟩,⟨⟨Z434,Z3761,Z434,Z434⟩,⟨(R u121 Z1252 121),Z4163,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1925 6),Z2745⟩,⟨⟨(R Z632 u69 69),Z3938,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1419,Z2158,Z2886⟩,⟨⟨(R u65 Z835 65),Z4028,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1539,Z2343,Z3268⟩⟩,⟨⟨⟨Z189,Z3524,Z189,Z189⟩,⟨(R u70 Z1086 70),(R Z4113 u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1745,Z2570⟩,⟨⟨Z477,Z3828,Z477,Z477⟩,Z1306,(R u7 Z1974 7),Z2780⟩,⟨⟨(R u70 Z676 70),Z3964,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,Z2234,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z878,Z4046,Z878,Z878⟩,Z1578,Z2372,Z3291⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3615,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1139 71),(R Z4129 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1836,Z2647⟩,⟨⟨Z553,Z3878,Z553,Z553⟩,(R Z1372 u123 123),Z2017,Z2800⟩,⟨⟨(R u71 Z729 71),Z3984,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1494,Z2278,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z929,Z4063,Z929,Z929⟩,Z1619,Z2394,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,Z4083,Z1001,Z1001⟩,(R u65 Z1684 65),Z2461⟩,⟨⟨(R u65 Z403 65),Z3708,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1194,Z4149,Z1194,Z1194⟩,Z1889,Z2693⟩,⟨⟨(R Z602 u5 5),Z3924,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1405,(R Z2112 u107 107),Z2847⟩,⟨⟨Z791,Z4016,Z791,Z791⟩,Z1526,Z2330,Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3467,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1043,Z4100,Z1043,Z1043⟩,Z1722,(R u121 Z2522 121)⟩,⟨⟨Z453,Z3775,Z453,Z453⟩,⟨(R u121 Z1260 121),Z4167,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1941 70),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3947,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1427,(R Z2167 u122 122),Z2892⟩,⟨⟨Z847,Z4033,Z847,Z847⟩,Z1562,Z2357,Z3273⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3564,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1095 70),(R Z4117 u115 115),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1754,Z2579⟩,⟨⟨Z484,Z3832,Z484,Z484⟩,(R Z1319 u122 122),(R u71 Z1991 71),Z2784⟩,⟨⟨Z686,Z3969,Z686,Z686⟩,(R Z1478 u125 125),Z2241,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z886,Z4050,Z886,Z886⟩,Z1585,Z2378,Z3295⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3619,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1841,Z2653⟩,⟨⟨Z563,Z3905,Z563,Z563⟩,Z1376,Z2028,Z2804⟩,⟨⟨Z739,Z3989,Z739,Z739⟩,Z1500,(R (R Z2297 u41 41) u61 61),Z3158⟩,⟨⟨(R Z949 u115 115),(R Z4067 u107 107),(R Z949 u115 115),(R Z949 u115 115)⟩,Z1625,Z2412,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1013,Z4088,Z1013,Z1013⟩,Z1695,Z2468⟩,⟨⟨(R u65 Z411 65),Z3715,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1207,(R Z4154 u115 115),Z1207,Z1207⟩,(R Z1900 u69 69),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z616,(R Z3928 u115 115),Z616,Z616⟩,Z1410,(R (R Z2141 u41 41) u58 58),(R Z2857 u115 115)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4020,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1531,Z2334,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3495,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1053 u69 69),Z4104,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1730,(R Z2537 u115 115)⟩,⟨⟨Z460,Z3782,Z460,Z460⟩,(R (R Z1291 u25 25) u58 58),(R u70 Z1949 70),Z2755⟩,⟨⟨Z656,Z3953,Z656,Z656⟩,(R (R Z1453 u25 25) u61 61),Z2224,Z2907⟩,⟨⟨Z860,Z4037,Z860,Z860⟩,Z1567,Z2361,Z3277⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3570,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1102 70),Z4121,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1797 u107 107) u115 115),(R Z2588 u122 122)⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,(R u59 Z1329 59),(R u71 Z1999 71),Z2788⟩,⟨⟨Z709,Z3974,Z709,Z709⟩,Z1482,Z2263,(R u59 Z3024 59)⟩,⟨⟨Z895,Z4054,Z895,Z895⟩,Z1609,Z2383,Z3300⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3645,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1155 71),Z4137,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1849,Z2660⟩,⟨⟨Z570,Z3910,Z570,Z570⟩,Z1381,Z2042,Z2808⟩,⟨⟨Z752,(R Z3996 u107 107),Z752,Z752⟩,Z1511,Z2304,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z975,(R Z4071 u115 115),Z975,Z975⟩,Z1637,Z2424,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3434,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1025 u5 5),(R Z4092 u107 107),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1705,Z2479⟩,⟨⟨Z424,Z3756,Z424,Z424⟩,⟨Z1214,Z4158,Z1214,Z1214⟩,(R u6 Z1912 6),Z2732⟩,⟨⟨Z625,Z3932,Z625,Z625⟩,Z1415,Z2150,Z2881⟩,⟨⟨(R u65 Z828 65),Z4024,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1535,Z2339,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z162,Z3510,Z162,Z162⟩,⟨(R u6 Z1060 6),Z4108,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1741,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z469,Z3803,Z469,Z469⟩,Z1297,Z1958,Z2764⟩,⟨⟨(R u70 Z668 70),Z3958,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1460,Z2228,(R u121 Z2942 121)⟩,⟨⟨Z872,Z4041,Z872,Z872⟩,Z1572,Z2366,Z3281⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3594,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1113 7),(R Z4125 u107 107),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1823,(R Z2593 u122 122)⟩,⟨⟨(R Z526 u107 107),Z3874,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1356,(R u71 Z2004 71),Z2793⟩,⟨⟨(R u71 Z721 71),Z3979,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,Z2268,Z3097⟩,⟨⟨Z902,Z4058,Z902,Z902⟩,Z1613,Z2387,Z3305⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3658,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1168,(R Z4141 u115 115),Z1168,Z1168⟩,Z1860,Z2684⟩,⟨⟨Z577,Z3914,Z577,Z577⟩,Z1388,Z2060,Z2812⟩,⟨⟨Z775,Z4001,Z775,Z775⟩,Z1516,Z2315,Z3198⟩,⟨⟨Z984,Z4075,Z984,Z984⟩,(R u1 Z1647 1),Z2437,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R Z4080 u107 107),Z993,Z993⟩,(R u65 Z1679 65),Z2458⟩,⟨⟨(R u65 Z396 65),Z3690,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1181,Z4146,Z1181,Z1181⟩,Z1880,Z2689⟩,⟨⟨Z596,(R Z3920 u107 107),Z596,Z596⟩,Z1402,(R u121 Z2100 121),Z2840⟩,⟨⟨Z787,Z4009,Z787,Z787⟩,Z1522,(R Z2327 u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3445,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1037,Z4097,Z1037,Z1037⟩,Z1718,Z2486⟩,⟨⟨Z437,Z3762,Z437,Z437⟩,⟨(R u121 Z1255 121),Z4164,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1935 70),(R Z2747 u125 125)⟩,⟨⟨Z633,Z3944,Z633,Z633⟩,Z1420,Z2161,Z2889⟩,⟨⟨(R u65 Z837 65),Z4030,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1540,Z2345,Z3270⟩⟩,⟨⟨⟨Z190,Z3531,Z190,Z190⟩,⟨(R u70 Z1089 70),Z4114,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1749,Z2571⟩,⟨⟨Z478,Z3829,Z478,Z478⟩,Z1307,(R u7 Z1976 7),Z2781⟩,⟨⟨(R u70 Z677 70),Z3966,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1471,Z2235,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z880,Z4047,Z880,Z880⟩,Z1579,Z2374,Z3292⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3616,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1142 71),(R Z4130 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1837,Z2648⟩,⟨⟨Z556,Z3879,Z556,Z556⟩,(R Z1373 u123 123),Z2019,Z2801⟩,⟨⟨(R u71 Z730 71),Z3985,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1496,Z2280,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z935,Z4064,Z935,Z935⟩,Z1620,Z2395,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,(R Z4084 u115 115),Z1002,Z1002⟩,(R u65 Z1685 65),Z2462⟩,⟨⟨(R u65 Z405 65),Z3710,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1198,Z4151,Z1198,Z1198⟩,Z1890,(R Z2696 u115 115)⟩,⟨⟨Z609,Z3925,Z609,Z609⟩,Z1406,Z2117,(R Z2853 u115 115)⟩,⟨⟨Z792,Z4017,Z792,Z792⟩,Z1528,Z2331,Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3477,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1045,Z4101,Z1045,Z1045⟩,Z1724,(R u121 Z2523 121)⟩,⟨⟨Z454,Z3776,Z454,Z454⟩,(R u121 Z1261 121),(R u70 Z1944 70),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z647 6),Z3948,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,(R Z2168 u122 122),Z2895⟩,⟨⟨Z854,Z4034,Z854,Z854⟩,Z1564,Z2358,Z3274⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3566,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1097 70),Z4118,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1768,Z2580⟩,⟨⟨Z500,Z3850,Z500,Z500⟩,(R Z1320 u122 122),(R u71 Z1993 71),Z2785⟩,⟨⟨(R u7 Z688 7),Z3970,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1479 u125 125),Z2242,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z889,Z4051,Z889,Z889⟩,Z1587,Z2379,Z3296⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3620,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1150 71),(R Z4134 u115 115),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1846,Z2654⟩,⟨⟨Z566,Z3906,Z566,Z566⟩,Z1377,Z2033,Z2805⟩,⟨⟨Z745,Z3991,Z745,Z745⟩,Z1508,(R (R Z2299 u41 41) u61 61),Z3178⟩,⟨⟨(R Z950 u115 115),Z4068,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1628,Z2416,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3408,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1015,Z4089,Z1015,Z1015⟩,Z1696,Z2470⟩,⟨⟨(R u65 Z412 65),Z3733,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1210,(R Z4155 u115 115),Z1210,Z1210⟩,(R Z1901 u69 69),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z618,Z3929,Z618,Z618⟩,Z1411,(R Z2143 u58 58),(R Z2858 u115 115)⟩,⟨⟨(R u65 Z821 65),Z4021,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,Z2335,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3496,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1054 u69 69),Z4105,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1731,Z2541⟩,⟨⟨Z463,Z3783,Z463,Z463⟩,(R (R Z1292 u25 25) u58 58),(R u70 Z1950 70),Z2757⟩,⟨⟨(R u70 Z661 70),Z3954,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1455,Z2225,Z2909⟩,⟨⟨Z863,(R Z4038 u107 107),Z863,Z863⟩,Z1569,Z2362,Z3278⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3589,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1103 70),Z4122,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1798 u107 107) u115 115),(R Z2589 u122 122)⟩,⟨⟨(R Z522 u107 107),Z3866,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1349,(R u71 Z2000 71),Z2790⟩,⟨⟨(R u71 Z714 71),Z3976,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1485,Z2264,(R Z3078 u58 58)⟩,⟨⟨Z896,Z4055,Z896,Z896⟩,Z1610,Z2384,Z3301⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3653,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1156 71),Z4138,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1850,Z2663⟩,⟨⟨Z572,Z3911,Z572,Z572⟩,Z1383,Z2049,Z2809⟩,⟨⟨Z755,Z3997,Z755,Z755⟩,Z1512,Z2306,(R Z3182 u61 61)⟩,⟨⟨Z976,Z4072,Z976,Z976⟩,Z1638,(R Z2430 u107 107),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3437,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1027 u5 5),Z4093,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,Z2482⟩,⟨⟨Z428,Z3758,Z428,Z428⟩,⟨(R u121 Z1246 121),Z4160,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1918 6),Z2738⟩,⟨⟨(R Z627 u69 69),Z3934,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,Z2152,Z2883⟩,⟨⟨(R u65 Z830 65),Z4025,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1536,Z2340,Z3264⟩⟩,⟨⟨⟨Z164,Z3512,Z164,Z164⟩,⟨(R u6 Z1063 6),Z4109,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1742,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z471,Z3806,Z471,Z471⟩,Z1298,(R u7 Z1967 7),Z2765⟩,⟨⟨(R u70 Z670 70),(R Z3959 u107 107),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,Z2229,(R u121 Z2943 121)⟩,⟨⟨Z873,(R Z4042 u115 115),Z873,Z873⟩,Z1573,Z2367,Z3282⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3596,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1124 7),(R (R Z4126 u107 107) u115 115),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1824,(R u59 Z2611 59)⟩,⟨⟨Z527,Z3875,Z527,Z527⟩,Z1365,Z2005,Z2794⟩,⟨⟨(R u71 Z723 71),Z3980,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,Z2269,Z3098⟩,⟨⟨Z905,Z4059,Z905,Z905⟩,Z1614,Z2388,Z3306⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3661,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1170,Z4142,Z1170,Z1170⟩,Z1866,Z2685⟩,⟨⟨Z578,Z3915,Z578,Z578⟩,Z1389,Z2061,Z2813⟩,⟨⟨Z777,(R Z4003 u115 115),Z777,Z777⟩,Z1517,Z2317,Z3200⟩,⟨⟨Z986,Z4076,Z986,Z986⟩,(R u65 Z1670 65),Z2442,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,Z4081,Z998,Z998⟩,(R u65 Z1681 65),Z2459⟩,⟨⟨(R u65 Z399 65),Z3691,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1190,(R Z4147 u115 115),Z1190,Z1190⟩,Z1883,Z2690⟩,⟨⟨Z599,Z3921,Z599,Z599⟩,Z1403,(R u121 Z2107 121),Z2841⟩,⟨⟨Z789,Z4013,Z789,Z789⟩,Z1523,(R Z2328 u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3456,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1039,Z4098,Z1039,Z1039⟩,Z1720,Z2487⟩,⟨⟨Z440,Z3763,Z440,Z440⟩,⟨(R u121 Z1257 121),Z4165,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1938 70),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3945,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1421,(R Z2164 u122 122),Z2890⟩,⟨⟨Z840,Z4031,Z840,Z840⟩,Z1559,Z2346,Z3271⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3543,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1091 70),Z4115,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1751,Z2573⟩,⟨⟨Z480,Z3830,Z480,Z480⟩,(R Z1317 u122 122),(R u7 Z1978 7),Z2782⟩,⟨⟨(R u70 Z679 70),(R Z3967 u115 115),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1476 u125 125),Z2236,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z882,Z4048,Z882,Z882⟩,Z1581,Z2376,Z3293⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3617,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1144 71),(R Z4131 u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1839,Z2650⟩,⟨⟨Z557,Z3881,Z557,Z557⟩,(R Z1374 u123 123),Z2023,Z2802⟩,⟨⟨(R u71 Z732 71),Z3986,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1497,Z2285,(R Z3103 u123 123)⟩,⟨⟨(R Z947 u115 115),Z4065,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1623,Z2410,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,Z4085,Z1003,Z1003⟩,Z1687,Z2465⟩,⟨⟨(R u65 Z408 65),Z3712,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1200,Z4152,Z1200,Z1200⟩,Z1892,Z2700⟩,⟨⟨Z610,Z3926,Z610,Z610⟩,Z1408,(R (R Z2138 u41 41) u58 58),(R Z2854 u115 115)⟩,⟨⟨(R u1 Z795 1),Z4018,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1529,Z2332,Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3488,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1048,Z4102,Z1048,Z1048⟩,Z1725,(R u121 Z2531 121)⟩,⟨⟨Z457,Z3778,Z457,Z457⟩,Z1263,(R u70 Z1946 70),Z2753⟩,⟨⟨(R u6 Z651 6),Z3950,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1450 u25 25) u61 61),(R Z2169 u122 122),Z2897⟩,⟨⟨Z856,Z4035,Z856,Z856⟩,Z1565,Z2359,Z3275⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3568,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1099 70),Z4119,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1773,Z2583⟩,⟨⟨Z503,Z3854,Z503,Z503⟩,(R Z1321 u122 122),(R u71 Z1994 71),Z2786⟩,⟨⟨(R u7 Z704 7),Z3971,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),Z2260,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z892,Z4052,Z892,Z892⟩,Z1593,Z2381,Z3297⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3632,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1847,Z2657⟩,⟨⟨Z567,Z3907,Z567,Z567⟩,Z1378,Z2034,Z2806⟩,⟨⟨Z749,Z3993,Z749,Z749⟩,Z1509,(R (R Z2302 u41 41) u61 61),(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z951,Z4069,Z951,Z951⟩,Z1635,Z2418,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1019,Z4090,Z1019,Z1019⟩,Z1701,Z2472⟩,⟨⟨Z417,Z3735,Z417,Z417⟩,⟨Z1212,(R Z4156 u115 115),Z1212,Z1212⟩,Z1905,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z619,Z3930,Z619,Z619⟩,Z1412,Z2145,Z2859⟩,⟨⟨(R u65 Z824 65),(R Z4022 u107 107),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1533,Z2336,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3501,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1056 u69 69),Z4106,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1733,Z2560⟩,⟨⟨Z466,Z3787,Z466,Z466⟩,(R (R Z1293 u25 25) u58 58),(R u70 Z1951 70),Z2758⟩,⟨⟨(R u70 Z664 70),Z3955,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,Z2226,Z2910⟩,⟨⟨Z866,Z4039,Z866,Z866⟩,Z1570,Z2363,Z3279⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3591,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1105,(R Z4123 u107 107),Z1105,Z1105⟩,Z1799,(R Z2591 u122 122)⟩,⟨⟨(R Z524 u107 107),Z3868,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1353,(R u71 Z2002 71),Z2791⟩,⟨⟨(R u71 Z717 71),Z3977,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,Z2265,Z3095⟩,⟨⟨Z897,Z4056,Z897,Z897⟩,Z1611,Z2385,Z3302⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3654,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1158,Z4139,Z1158,Z1158⟩,Z1851,Z2665⟩,⟨⟨Z574,Z3912,Z574,Z574⟩,Z1386,Z2054,Z2810⟩,⟨⟨Z758,Z3999,Z758,Z758⟩,Z1513,Z2309,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z977,Z4073,Z977,Z977⟩,Z1639,(R Z2433 u107 107),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3439,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1032,Z4094,Z1032,Z1032⟩,Z1710,Z2483⟩,⟨⟨Z431,Z3759,Z431,Z431⟩,⟨(R u121 Z1249 121),Z4161,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1920 6),Z2739⟩,⟨⟨(R Z628 u69 69),Z3936,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,Z2154,Z2884⟩,⟨⟨(R u65 Z832 65),(R Z4026 u115 115),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1537,Z2341,Z3266⟩⟩,⟨⟨⟨Z187,Z3519,Z187,Z187⟩,⟨(R u6 Z1074 6),Z4111,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1743,(R Z2567 u58 58)⟩,⟨⟨Z472,Z3826,Z472,Z472⟩,Z1301,(R u7 Z1971 7),Z2767⟩,⟨⟨(R u70 Z673 70),(R Z3960 u107 107),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1465,Z2230,(R u121 Z2944 121)⟩,⟨⟨Z875,Z4043,Z875,Z875⟩,Z1575,Z2369,Z3283⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3611,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1126 7),(R Z4127 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1825,Z2613⟩,⟨⟨Z550,Z3876,Z550,Z550⟩,(R Z1370 u123 123),Z2011,Z2796⟩,⟨⟨(R u71 Z726 71),Z3981,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1492,(R Z2271 u107 107),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z919,Z4061,Z919,Z919⟩,Z1617,Z2389,Z3307⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3663,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1172,Z4143,Z1172,Z1172⟩,Z1869,Z2686⟩,⟨⟨Z579,Z3916,Z579,Z579⟩,Z1390,Z2063,Z2817⟩,⟨⟨Z781,(R Z4004 u115 115),Z781,Z781⟩,Z1518,(R Z2323 u125 125),Z3204⟩,⟨⟨Z988,Z4077,Z988,Z988⟩,(R u65 Z1673 65),Z2444,Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1847690 ok1847690)
