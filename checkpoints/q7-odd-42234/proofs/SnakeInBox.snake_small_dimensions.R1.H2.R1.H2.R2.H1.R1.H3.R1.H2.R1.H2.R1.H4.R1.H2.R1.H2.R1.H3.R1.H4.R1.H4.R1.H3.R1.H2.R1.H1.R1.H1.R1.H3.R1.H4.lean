import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16912523388) (lf 286725) (lf 286725)) (lf 129204361715875) (lf 114912455614601) (lf 9298240007367613317292)) (node (node (lf 139273) (lf 15704662122) (lf 139273) (lf 139273)) (lf 11363464596172608667668) (lf 132505178595529) (lf 1040509)) (node (node (lf 1269787) (lf 139650191573046) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 121510733455517) (lf 3326223)) (node (node (lf 55528894308389) (lf 16107044960) (lf 55528894308389) (lf 55528894308389)) (lf 12953575609) (lf 66527500738633) (lf 3391845))) (node (node (node (lf 303109) (lf 13422878792) (lf 303109) (lf 303109)) (lf 12684992683) (lf 129206509478091) (lf 132507192058031)) (node (node (lf 1220629) (lf 10201333784) (lf 1220629) (lf 1220629)) (lf 31339772813353) (lf 14899929286) (lf 16980484317)) (node (node (lf 981886983952629915) (lf 117660629778496) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472861) (lf 140202699612367) (lf 3244337)) (node (node (lf 56628540153895) (lf 136355146301546) (lf 56628540153895) (lf 56628540153895)) (lf 13624729795) (lf 132506789388489) (lf 3408241))) (node (node (node (lf 110512261243017) (lf 16643981319) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 7315628109) (lf 62129856946225)) (node (node (lf 30238650327059) (lf 126455112319016) (lf 30238650327059) (lf 30238650327059)) (lf 101717107974297) (lf 6510256153) (lf 16980517057)) (node (node (lf 2080595991) (lf 138551887888456) (lf 2080595991) (lf 2080595991)) (lf 106115691405471) (lf 1603338648727093284) (lf 3309885)) (node (lf 8486322021408760414342) (lf 125908377215173) (lf 130307900137643) (lf 3441021))) (node (node (node (lf 918828892453732484) (lf 12885426193) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030849709) (lf 14027448523) (lf 8892402629997261095088)) (node (node (lf 7896026205551422750854) (lf 128654940913716) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1531963) (lf 121510733373595) (lf 3482023)) (node (node (lf 53330676293657) (lf 128657222615126) (lf 53330676293657) (lf 53330676293657)) (lf 9371810785588751548574) (lf 130857454854310) (lf 3490121)) (node (lf 101716168319113) (lf 127007486189767) (lf 110016824881924623630434348) (lf 13422862408)))) (node (node (node (node (lf 1335429) (lf 10201653272) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 128106595131529) (lf 69826572574823)) (node (node (lf 1187977) (lf 16644186232) (lf 1187977) (lf 1187977)) (lf 1396149973103861798) (lf 1080978823225868432) (lf 1040491)) (node (node (lf 10404368998033204142098) (lf 117660227125306) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187765) (lf 1135028616763637916) (lf 3227927)) (node (node (lf 99517413499043) (lf 126459138850916) (lf 99517413499043) (lf 99517413499043)) (lf 12953559225) (lf 66528037642281) (lf 3539301))) (node (node (node (lf 1351813) (lf 14362402902) (lf 1351813) (lf 1351813)) (lf 15906250925) (lf 120410416439491) (lf 131407411994831)) (node (node (lf 46732801187861) (lf 138548666662936) (lf 46732801187861) (lf 46732801187861)) (lf 66524816023607) (lf 122060220711062) (lf 17114718399)) (node (node (lf 85837127663781805736280084) (lf 128655746220096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298023808193998979228) (lf 1004422578034032798) (lf 3424565)) (node (node (lf 96218610196643) (lf 138554572243056) (lf 96218610196643) (lf 96218610196643)) (lf 55531042021443) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 630801) (lf 17046683655) (lf 630801) (lf 630801)) (lf 16040452267) (lf 14832738507) (lf 13577312605488510992432)) (node (node (lf 87421443301523) (lf 138549740404776) (lf 87421443301523) (lf 87421443301523)) (lf 101717107875993) (lf 8120967241) (lf 139654890193088)) (node (node (lf 12819112095) (lf 14227865684) (lf 12819112095) (lf 12819112095)) (lf 140200686117047) (lf 15638241477) (lf 3350935)) (node (lf 26940786663461) (lf 8412670172895966150788) (lf 1071986469458493610) (lf 3441023))) (node (node (node (lf 9961593105864873607174) (lf 14227767313) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766697) (lf 13893198023) (lf 2039989)) (node (node (lf 88520954929301) (lf 139650057355316) (lf 88520954929301) (lf 88520954929301)) (lf 103916399583387) (lf 122060556427418) (lf 3227913)) (node (node (lf 725166411895472272) (lf 139652339056726) (lf 725166411895472272) (lf 725166411895472272)) (lf 1581121) (lf 1908841) (lf 3490133)) (node (lf 8560081976655523119240) (lf 127008023044291) (lf 132507057873101) (lf 14630821978)))) (node (node (node (node (lf 1597575) (lf 12080701492) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 1044945627757707400) (lf 69826438291535)) (node (node (lf 1204243) (lf 17046839422) (lf 1204243) (lf 1204243)) (lf 105015642742935) (lf 14832804037) (lf 876603)) (node (node (lf 120407060603027) (lf 126456320278586) (lf 120407060603027) (lf 120407060603027)) (lf 103916399665325) (lf 53332690034767) (lf 3490079)) (node (node (lf 6641602578041397330052) (lf 138553766936676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12953460897) (lf 128108608659625) (lf 3457383))) (node (node (node (lf 319495) (lf 1106016) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 981897982156300482) (lf 140203773452495)) (node (node (lf 117108257235091) (lf 102265856147496) (lf 117108257235091) (lf 117108257235091)) (lf 35737953542169) (lf 5839167513) (lf 17114833145)) (node (node (lf 14832345243) (lf 116561655005256) (lf 14832345243) (lf 14832345243)) (lf 35738356211743) (lf 6510321697) (lf 3359031)) (node (node (lf 127005338443943) (lf 139654889193596) (lf 127005338443943) (lf 127005338443943)) (lf 97926090784102505085681668) (lf 9150666052579048063144) (lf 3449251))) (node (node (node (lf 1417361) (lf 11274616849) (lf 1417361) (lf 1417361)) (lf 8781505959783715651750) (lf 14832738501) (lf 16175194349)) (node (node (lf 118208171548823) (lf 105565196386356) (lf 118208171548823) (lf 118208171548823)) (lf 106115288703129) (lf 1794139) (lf 3162371)) (node (node (lf 14966579355) (lf 131955623329876) (lf 14966579355) (lf 14966579355)) (lf 105015911309471) (lf 1892455) (lf 3473729)) (node (lf 89464347790445215167578120) (lf 56630151012419) (lf 1941613) (lf 1089553))) (node (node (node (lf 1302663) (lf 14630469649) (lf 1302663) (lf 1302663)) (lf 7084346957107568115856) (lf 16040714439) (lf 1876181)) (node (node (lf 101715631349911) (lf 116560447045686) (lf 101715631349911) (lf 101715631349911)) (lf 855787295844155546) (lf 1810525) (lf 3260685)) (node (node (lf 2617548835) (lf 128657491050586) (lf 2617548835) (lf 2617548835)) (lf 35738221944865) (lf 57731273498665) (lf 3318163)) (node (lf 1400875) (lf 8486466154191170060422) (lf 130307900350637) (lf 15435874309)))) (node (node (node (node (lf 873787397950718084) (lf 12483354682) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 50032947060803) (lf 132507192090831)) (node (node (lf 10134659219) (lf 109961363914776) (lf 10134659219) (lf 10134659219)) (lf 855785096552431766) (lf 120960574849172) (lf 1711436585126035516)) (node (node (lf 120409073901723) (lf 138550948364346) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021021) (lf 69825498701855) (lf 3457321)) (node (node (lf 8412526040113757855876) (lf 136354877866086) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5033746499) (lf 136904835915977) (lf 3309933))) (node (node (node (lf 1368199) (lf 15436144742) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 1679437) (lf 8855513644349823500462)) (node (node (lf 117110136316053) (lf 117659019165736) (lf 117110136316053) (lf 117110136316053)) (lf 35737953443865) (lf 8120885321) (lf 17114800321)) (node (node (lf 14832345237) (lf 126457259802696) (lf 14832345237) (lf 14832345237)) (lf 96114251527134608856825886) (lf 59930430971941) (lf 3522871)) (node (lf 127005875298467) (lf 117111747289283) (lf 1925227) (lf 3187075))) (node (node (node (lf 1679493) (lf 12214255633) (lf 1679493) (lf 1679493)) (lf 62126769446953) (lf 1695823) (lf 16175177937)) (node (node (lf 118209782210711) (lf 119858847760436) (lf 118209782210711) (lf 118209782210711)) (lf 136901614182553) (lf 6376087579) (lf 3227907)) (node (node (lf 8191210140627843104918) (lf 119861129461846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551833775) (lf 13208364209916567142438) (lf 3227973)) (node (lf 128104984289447) (lf 113812943986883) (lf 68727060930661) (lf 12080685108))) (node (node (node (lf 1695903) (lf 15302008932) (lf 1695903) (lf 1695903)) (lf 1482805) (lf 62128917192783) (lf 2039929)) (node (node (lf 828750302635278484) (lf 125356540198966) (lf 828750302635278484) (lf 828750302635278484)) (lf 35738222026805) (lf 68725718605909) (lf 3211535)) (node (node (lf 93469629776035) (lf 139652607492186) (lf 93469629776035) (lf 93469629776035)) (lf 11806208975238511067168) (lf 66527500754985) (lf 3490145)) (node (lf 102815948431523) (lf 114912455614661) (lf 132507057823917) (lf 16107217008))))) (node (node (node (node (node (lf 286739) (lf 17046683653) (lf 286739) (lf 286739)) (lf 129205167055019) (lf 128106595147913) (lf 1957999)) (node (node (lf 270353) (lf 16107044881) (lf 270353) (lf 270353)) (lf 12148056213) (lf 132505178579145) (lf 1024107)) (node (node (lf 50029725442067) (lf 105565599039546) (lf 50029725442067) (lf 50029725442067)) (lf 35738221977629) (lf 139103053766861) (lf 3391763)) (node (node (lf 55528894341157) (lf 16643981408) (lf 55528894341157) (lf 55528894341157)) (lf 106115691323553) (lf 66527500738601) (lf 3424613))) (node (node (node (lf 565253) (lf 14227767303) (lf 565253) (lf 565253)) (lf 15906218155) (lf 120410282221763) (lf 140203907735759)) (node (node (lf 29139004465171) (lf 126454038577176) (lf 29139004465171) (lf 29139004465171)) (lf 31339772813337) (lf 14899929238) (lf 2089087)) (node (node (lf 1286173) (lf 119859653066816) (lf 1286173) (lf 1286173)) (lf 9298023808194401697964) (lf 140202699612319) (lf 3309873)) (node (node (lf 56628540137507) (lf 138554169589866) (lf 56628540137507) (lf 56628540137507)) (lf 111063963566275) (lf 132506789388457) (lf 3441009))) (node (node (node (lf 6198790635083801870468) (lf 16644104312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 100344827939109294114947140) (lf 62129856716849)) (node (node (lf 47832446984211) (lf 128654135607336) (lf 47832446984211) (lf 47832446984211)) (lf 106115288719529) (lf 8120868937) (lf 16712081601)) (node (node (lf 4228112407) (lf 139651399532616) (lf 4228112407) (lf 4228112407)) (lf 140200686117051) (lf 13134568226422339960868) (lf 3211583)) (node (lf 8486322024707362447494) (lf 7822338331541218279556) (lf 131407411765419) (lf 3473789))) (node (node (node (lf 253969) (lf 12886089792) (lf 253969) (lf 253969)) (lf 106114751783081) (lf 14027448519) (lf 2072825)) (node (node (lf 1253401) (lf 131953475846196) (lf 1253401) (lf 1253401)) (lf 11584834534455803985946) (lf 122610245001371) (lf 3514795)) (node (node (lf 106113677910173) (lf 131955757547606) (lf 106113677910173) (lf 106113677910173)) (lf 9371810785588751483038) (lf 1071984270166769830) (lf 3440973)) (node (lf 128105521160357) (lf 127008023060679) (lf 110016824868412175078228012) (lf 14227767301)))) (node (node (node (node (lf 1597573) (lf 11274616839) (lf 1597573) (lf 1597573)) (lf 1053944579064430763) (lf 1044949476249747652) (lf 62129856897103)) (node (node (lf 1319057) (lf 16912449553) (lf 1319057) (lf 1319057)) (lf 1396149973103861782) (lf 1744981) (lf 1040475)) (node (node (lf 102815008792731) (lf 119859250413626) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187757) (lf 1135028616360984732) (lf 3277079)) (node (node (lf 125906229436579) (lf 128658162139236) (lf 125906229436579) (lf 125906229436579)) (lf 12953559217) (lf 132506789404901) (lf 3359079))) (node (node (node (lf 1613957) (lf 14630469639) (lf 1613957) (lf 1613957)) (lf 12684992677) (lf 129206509461699) (lf 131407411994799)) (node (node (lf 83418980732527781374738436) (lf 139648178307096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 66524279136297) (lf 6510272597) (lf 17114587327)) (node (node (lf 10805813403) (lf 136352327729216) (lf 10805813403) (lf 10805813403)) (lf 1564735) (lf 1144036915530023070) (lf 3473717)) (node (node (lf 100616656707747) (lf 139654083887216) (lf 100616656707747) (lf 100616656707747)) (lf 55530505183301) (lf 132506789159081) (lf 3375481))) (node (node (node (lf 630813) (lf 17046757502) (lf 630813) (lf 630813)) (lf 12819226791) (lf 15906480331) (lf 111225344864161882050265136)) (node (node (lf 100615582834835) (lf 139649252048936) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297257) (lf 6510157849) (lf 139654890127552)) (node (node (lf 14966595743) (lf 125358553464916) (lf 14966595743) (lf 14966595743)) (lf 140200686117039) (lf 15638241445) (lf 3375425)) (node (lf 57727649128487) (lf 8412670172896167501956) (lf 1071986469458493610) (lf 3473791))) (node (node (node (lf 1302673) (lf 14228267092) (lf 1302673) (lf 1302673)) (lf 132503030833321) (lf 14966972619) (lf 2072805)) (node (node (lf 84122774184073) (lf 102266795671606) (lf 84122774184073) (lf 84122774184073)) (lf 105015911211163) (lf 999920078253801626) (lf 3178765)) (node (node (lf 864779649745649808) (lf 14630518874) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738356260913) (lf 62129454243941) (lf 3490135)) (node (lf 8560118005452542083208) (lf 127008023109831) (lf 132507057873069) (lf 1089632)))) (node (node (node (node (lf 1335443) (lf 12214255623) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 1044949476249747592) (lf 110621361578709332567638062)) (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (lf 104465954168998) (lf 121510330671253) (lf 745531)) (node (node (lf 120409073885339) (lf 128655343566906) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 53332690034719) (lf 3227943)) (node (node (lf 8412490009117514285188) (lf 139653278580836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7121298999747529801888) (lf 136905372803303) (lf 3506535))) (node (node (node (lf 581639) (lf 15301640199) (lf 581639) (lf 581639)) (lf 3288719399) (lf 1053955576194228418) (lf 140203773452463)) (node (node (lf 117108525670547) (lf 105564391079976) (lf 117108525670547) (lf 117108525670547)) (lf 66524816023605) (lf 6510272585) (lf 17114833137)) (node (node (lf 10805813397) (lf 117661166649416) (lf 10805813397) (lf 10805813397)) (lf 69823350956087) (lf 6510223393) (lf 3408183)) (node (lf 127005875314855) (lf 112713432342723) (lf 9150634525732254580904) (lf 3473785))) (node (node (node (lf 1679505) (lf 11275477032) (lf 1679505) (lf 1679505)) (lf 1450033) (lf 15906480325) (lf 16175194345)) (node (node (lf 118209782161559) (lf 109963242962996) (lf 118209782161559) (lf 118209782161559)) (lf 101716973658265) (lf 6376104027) (lf 3187075)) (node (node (lf 12819095703) (lf 136353669906516) (lf 12819095703) (lf 12819095703)) (lf 140200551866551) (lf 1612349146718330950) (lf 3522881)) (node (lf 89464347826477860678582280) (lf 56630687883331) (lf 62129722712165) (lf 1187973))) (node (node (node (lf 1433735) (lf 786449) (lf 1433735) (lf 1433735)) (lf 8855234388183685070992) (lf 16040845519) (lf 1876149)) (node (node (lf 88520954912905) (lf 117659958689846) (lf 88520954912905) (lf 88520954912905)) (lf 103366643761306) (lf 53332555817045) (lf 3293453)) (node (node (lf 11208532131) (lf 131956025983066) (lf 11208532131) (lf 11208532131)) (lf 96716463925156082222497824) (lf 66528037642343) (lf 3408225)) (node (lf 96218878664867) (lf 8486466157489704943750) (lf 139104127639757) (lf 15436128358)))) (node (node (node (node (lf 1089541) (lf 12885426183) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 50033081278531) (lf 132507192090799)) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (lf 104465886920854) (lf 1761367) (lf 2072813)) (node (node (lf 120409073868947) (lf 139650460008506) (lf 120409073868947) (lf 120409073868947)) (lf 106115557138605) (lf 122610245099727) (lf 3522857)) (node (node (lf 1368103) (lf 138553901154406) (lf 1368103) (lf 1368103)) (lf 1450199766641705027) (lf 136904835915945) (lf 3342701))) (node (node (node (lf 1630343) (lf 15704342535) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 7315529805) (lf 9372026984762365821102)) (node (node (lf 6641530511650192507012) (lf 119858042454056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524816023593) (lf 8120885273) (lf 17114734785)) (node (node (lf 14832607389) (lf 128656283091016) (lf 14832607389) (lf 14832607389)) (lf 96114251522628260181950494) (lf 59930162274341) (lf 3391803)) (node (lf 127005875364007) (lf 125907840311491) (lf 7449976939) (lf 3219847))) (node (node (node (lf 1417373) (lf 12215001142) (lf 1417373) (lf 1417373)) (lf 91880723694654925561987088) (lf 5436465223) (lf 16175177905)) (node (node (lf 6715326495144419672198) (lf 12080382004) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9150449853405433594024) (lf 12765570287955624935450) (lf 3350935)) (node (node (lf 1318945) (lf 14362083414) (lf 1318945) (lf 1318945)) (lf 140200551833759) (lf 131407277777095) (lf 3162439)) (node (lf 101716168335497) (lf 118210990497987) (lf 62129722662989) (lf 12214902838))) (node (node (node (lf 1695919) (lf 15435874321) (lf 1695919) (lf 1695919)) (lf 1387141674337476644) (lf 62128917192781) (lf 206716307046456)) (node (node (lf 828746454143238280) (lf 128655075131446) (lf 828746454143238280) (lf 828746454143238280)) (lf 68723839311931) (lf 68725987057749) (lf 3244303)) (node (node (lf 1351717) (lf 15301640288) (lf 1351717) (lf 1351717)) (lf 11806208974138999439392) (lf 66528037642341) (lf 3514795)) (node (lf 129204227498147) (lf 128106595147973) (lf 9298240007368016167116) (lf 16643981317))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046741118) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 128107132035269) (lf 62129856929895)) (node (node (lf 401425) (lf 16107315312) (lf 401425) (lf 401425)) (lf 846777897163456660) (lf 1080978823360118928) (lf 1024091)) (node (node (lf 50029859659795) (lf 109963645616186) (lf 50029859659795) (lf 50029859659795)) (lf 68723839311925) (lf 139103053766813) (lf 3522835)) (node (node (lf 95119098552483) (lf 16912449632) (lf 95119098552483) (lf 95119098552483)) (lf 12953575601) (lf 57731139051561) (lf 3457381))) (node (node (node (lf 1122437) (lf 14228185172) (lf 1122437) (lf 1122437)) (lf 11879686309) (lf 129206375243971) (lf 140203907735727)) (node (node (lf 46732801122323) (lf 131951596797976) (lf 46732801122323) (lf 46732801122323)) (lf 66524279136309) (lf 14430027926) (lf 1720444884026638398)) (node (node (lf 1946378261) (lf 12885688384) (lf 1946378261) (lf 1946378261)) (lf 9298023808194401697948) (lf 140202699579599) (lf 3375413)) (node (node (lf 56628540203047) (lf 139653681234026) (lf 56628540203047) (lf 56628540203047)) (lf 1613893) (lf 128108474212521) (lf 3457393))) (node (node (node (lf 237585) (lf 16912449543) (lf 237585) (lf 237585)) (lf 11745452199) (lf 14027432139) (lf 62129722499121)) (node (node (lf 47832447049751) (lf 131952670539816) (lf 47832447049751) (lf 47832447049751)) (lf 106115288719513) (lf 5704851481) (lf 139654890193136)) (node (node (lf 86441664369572614550798358) (lf 117661971955796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691372719) (lf 15906709733) (lf 3277119)) (node (lf 8486322024707295297670) (lf 8412634141899923931268) (lf 130857723322570) (lf 3359103))) (node (node (node (lf 385041) (lf 13422362641) (lf 385041) (lf 385041)) (lf 132503030849705) (lf 14966989007) (lf 2040037)) (node (node (lf 2214797335) (lf 136351522422836) (lf 2214797335) (lf 2214797335)) (lf 105016045559979) (lf 122060556427466) (lf 3547567)) (node (node (lf 106113677910169) (lf 136353804124246) (lf 106113677910169) (lf 106113677910169)) (lf 9371810785588483047582) (lf 127558852591782) (lf 3359055)) (node (lf 6789194545579406164104) (lf 118211393151171) (lf 132507057873125) (lf 14228168788)))) (node (node (node (node (lf 1204359) (lf 11275395112) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 936859236700815496) (lf 62129856897071)) (node (node (lf 1450129) (lf 16912621692) (lf 1450129) (lf 1450129)) (lf 1396146674501730326) (lf 5704818709) (lf 1040443)) (node (node (lf 120407194837147) (lf 12483035194) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187741) (lf 1826911) (lf 3162395)) (node (node (lf 99517413531813) (lf 131956697071716) (lf 99517413531813) (lf 99517413531813)) (lf 12953559201) (lf 136904835916005) (lf 3408231))) (node (node (node (lf 73735) (lf 14630838362) (lf 73735) (lf 73735)) (lf 15906218149) (lf 129207314800843) (lf 140203773485263)) (node (node (lf 86321931657363) (lf 98967321215016) (lf 86321931657363) (lf 86321931657363)) (lf 66524279136281) (lf 5839167561) (lf 140203773386943)) (node (node (lf 10537361557) (lf 138551351017536) (lf 10537361557) (lf 10537361557)) (lf 35738356244535) (lf 1144036915261587614) (lf 3506485)) (node (node (lf 127004935774371) (lf 138555109113976) (lf 127004935774371) (lf 127004935774371)) (lf 55531042054213) (lf 136904835670185) (lf 3408249))) (node (node (node (lf 9887797121271134814212) (lf 10200743953) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452263) (lf 14027432133) (lf 13577312605488242360368)) (node (node (lf 118207768879251) (lf 100067638165556) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297241) (lf 8120967193) (lf 139654621692096)) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (lf 140200686117023) (lf 128108474179749) (lf 3408193)) (node (lf 89462576903014139050622984) (lf 1630279) (lf 129758144315562) (lf 1106053))) (node (node (node (lf 1433745) (lf 14362001425) (lf 1433745) (lf 1433745)) (lf 132504104607917) (lf 16040714443) (lf 2072789)) (node (node (lf 101715094462613) (lf 105565330604086) (lf 101715094462613) (lf 101715094462613)) (lf 104466222637226) (lf 120960977551514) (lf 3195149)) (node (node (lf 864779649745617040) (lf 125358956118106) (lf 864779649745617040) (lf 864779649745617040)) (lf 35738356260897) (lf 66527500755045) (lf 3359067)) (node (lf 8560118009301034123400) (lf 7896134315035445444742) (lf 139104127639781) (lf 15301640197)))) (node (node (node (node (lf 1597587) (lf 12214919222) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 1044949476249731208) (lf 132507192090855)) (node (node (lf 1812111379) (lf 100065759117336) (lf 1812111379) (lf 1812111379)) (lf 104465954168982) (lf 14832803989) (lf 2072701)) (node (node (lf 102815008776339) (lf 131953878499386) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021045) (lf 69825498701911) (lf 3408169)) (node (node (lf 8412526037914533249156) (lf 128658296356966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1597507) (lf 132506789404873) (lf 3539303))) (node (node (node (lf 1122439) (lf 15301927012) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 1053962173398221003) (lf 9372026984762366017742)) (node (node (lf 99516339658901) (lf 109962437656616) (lf 99516339658901) (lf 99516339658901)) (lf 66524279119913) (lf 8120967255) (lf 17114833089)) (node (node (lf 12684894365) (lf 119860189937736) (lf 12684894365) (lf 12684894365)) (lf 69823350956063) (lf 12986944728738600452128) (lf 3424567)) (node (lf 100617059360931) (lf 117111478853827) (lf 9150666052579047833768) (lf 3506553))) (node (node (node (lf 1286277) (lf 12080021521) (lf 1286277) (lf 1286277)) (lf 62126769446959) (lf 15906611405) (lf 16175194321)) (node (node (lf 118208171532435) (lf 116560312827956) (lf 118208171532435) (lf 118208171532435)) (lf 106115288604825) (lf 6241869899) (lf 3195139)) (node (node (lf 14966579351) (lf 138552693194836) (lf 14966579351) (lf 14966579351)) (lf 140200551866543) (lf 1612349146718330918) (lf 3547567)) (node (lf 89464347826477860678565896) (lf 56630687948871) (lf 68727060930667) (lf 10201636888))) (node (node (node (lf 1695879) (lf 1187936) (lf 1695879) (lf 1695879)) (lf 8855301943827497320592) (lf 8781650092566125297862) (lf 1745077)) (node (node (lf 6789122479188201341064) (lf 119858981978166) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466155389082) (lf 68725987057755) (lf 3326221)) (node (node (lf 11476967587) (lf 136354072559706) (lf 11476967587) (lf 11476967587)) (lf 11806208975238779568176) (lf 62129454243913) (lf 3440993)) (node (lf 102816082665643) (lf 1646665) (lf 139104127639725) (lf 15704342533)))) (node (node (node (node (lf 73733) (lf 12886007872) (lf 73733) (lf 73733)) (lf 11879686315) (lf 113813212455107) (lf 140203907735783)) (node (node (lf 10403111059) (lf 117657945423896) (lf 10403111059) (lf 10403111059)) (lf 1515577) (lf 1540282755446259734) (lf 2072797)) (node (node (lf 837756402579759250) (lf 109964048269376) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557138589) (lf 140202699612375) (lf 3178801)) (node (node (lf 56627600613411) (lf 139653412798566) (lf 56627600613411) (lf 56627600613411)) (lf 13356277955) (lf 128108608430249) (lf 3285391))) (node (node (node (lf 1122313) (lf 15704580202) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 6241755205) (lf 9372026984762097385646)) (node (node (lf 7822230220957683957892) (lf 11275075624) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524816023577) (lf 6510256201) (lf 16980582641)) (node (node (lf 8117414157133615939732) (lf 131954818023496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691405495) (lf 1603340847951945796) (lf 3178813)) (node (lf 6715398561535624495238) (lf 117111747322053) (lf 131407546245323) (lf 3391869))) (node (node (node (lf 1679517) (lf 12482723857) (lf 1679517) (lf 1679517)) (lf 91882494582086001678942224) (lf 7449731143) (lf 16175145169)) (node (node (lf 7895918115861830975622) (lf 125356405981236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9150449853405433594008) (lf 122610379350219) (lf 3416479)) (node (node (lf 53330676293663) (lf 125358687682646) (lf 53330676293663) (lf 53330676293663)) (lf 7084410014100092207262) (lf 131407143297191) (lf 3211591)) (node (lf 128105521160359) (lf 127007083520195) (lf 62129722662957) (lf 12483338298))) (node (node (node (lf 927837191354318982) (lf 15436226662) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387141674337476628) (lf 62128917192777) (lf 2040041)) (node (node (lf 828750302635278472) (lf 136351656640566) (lf 828750302635278472) (lf 828750302635278472)) (lf 33539064504349) (lf 121510733455565) (lf 3260687)) (node (node (lf 55528894275619) (lf 15435874400) (lf 55528894275619) (lf 55528894275619)) (lf 12953575613) (lf 62129454227529) (lf 3539297)) (node (lf 129205167038635) (lf 110514274869385) (lf 9298240007368016167084) (lf 16644087928))))) (node (node (node (node (node (lf 1204357) (lf 10200743943) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 114912455598217) (lf 69826572574827)) (node (node (lf 663569) (lf 16643981329) (lf 663569) (lf 663569)) (lf 1499191) (lf 1080978823360086160) (lf 1024059)) (node (node (lf 10404224882845128286226) (lf 116560715481146) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 95509714830349899919622172) (lf 995415378645057692) (lf 3227925)) (node (node (lf 99517145063587) (lf 17046683744) (lf 99517145063587) (lf 99517145063587)) (lf 12953575585) (lf 66528037642313) (lf 3506533))) (node (node (node (lf 1220741) (lf 14362001415) (lf 1220741) (lf 1220741)) (lf 12685025453) (lf 129207314784459) (lf 140203773485287)) (node (node (lf 46732801155093) (lf 136349643374616) (lf 46732801155093) (lf 46732801155093)) (lf 35737953558569) (lf 122060220711062) (lf 17114718431)) (node (node (lf 4093878293) (lf 125357211287616) (lf 4093878293) (lf 4093878293)) (lf 9298023808194401632412) (lf 140202699579551) (lf 3391797)) (node (node (lf 88858040197222780681601030) (lf 136355548954736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55530505150531) (lf 136905372803273) (lf 3482023))) (node (node (node (lf 368657) (lf 16912539772) (lf 368657) (lf 368657)) (lf 12819226795) (lf 13758980293) (lf 13577312605488510992464)) (node (node (lf 84023517438318590189256710) (lf 136350717116456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136902151184567) (lf 8120868889) (lf 1144052860462170304)) (node (node (lf 10805829787) (lf 119860995244116) (lf 10805829787) (lf 10805829787)) (lf 106115691372703) (lf 130307766132933) (lf 3326271)) (node (lf 1384489) (lf 8412670170696942895236) (lf 130857723322538) (lf 3383707))) (node (node (node (lf 647185) (lf 13422960712) (lf 647185) (lf 647185)) (lf 132504104607919) (lf 16040730831) (lf 2040021)) (node (node (lf 2214797333) (lf 138550545711156) (lf 2214797333) (lf 2214797333)) (lf 105016045559963) (lf 999920078253801626) (lf 3383707)) (node (node (lf 106113677893785) (lf 138552827412566) (lf 106113677893785) (lf 106113677893785)) (lf 9371806279240076607646) (lf 130857387475110) (lf 3391829)) (node (lf 8560118009301034123428) (lf 127007486173379) (lf 139104396091627) (lf 14362386518)))) (node (node (node (node (lf 1335431) (lf 12080021511) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 8560226109437932765320) (lf 69826438324327)) (node (node (lf 1712273) (lf 17046683665) (lf 1712273) (lf 1712273)) (lf 105015777091735) (lf 1531274456545656852) (lf 876635)) (node (node (lf 102814874558611) (lf 125356808634426) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472891) (lf 53332690034775) (lf 3490077)) (node (node (lf 125905692598437) (lf 136354743648356) (lf 125905692598437) (lf 125905692598437)) (lf 12953526449) (lf 128108608659657) (lf 3424615))) (node (node (node (lf 188423) (lf 786439) (lf 188423) (lf 188423)) (lf 15906349229) (lf 129207314768067) (lf 140203773485231)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (lf 35737953542185) (lf 8120885333) (lf 140203706269886)) (node (node (lf 12684861595) (lf 139650862661696) (lf 12684861595) (lf 12684861595)) (lf 35738356211759) (lf 6510321745) (lf 3522869)) (node (node (lf 100617059377319) (lf 139654620758136) (lf 100617059377319) (lf 100617059377319)) (lf 55531042086981) (lf 9150666052579048063176) (lf 3424633))) (node (node (node (lf 1286289) (lf 10201735192) (lf 1286289) (lf 1286289)) (lf 16040583343) (lf 14832771277) (lf 13577312604388730732592)) (node (node (lf 100615985504407) (lf 102266661453876) (lf 100615985504407) (lf 100615985504407)) (lf 106115288703145) (lf 8120770585) (lf 138555110064320)) (node (node (lf 12819095707) (lf 128657088397396) (lf 12819095707) (lf 12819095707)) (lf 105015911309487) (lf 1062977070777794724) (lf 3440961)) (node (lf 89464347826477860678582308) (lf 56630687899719) (lf 130857655943338) (lf 1187845))) (node (node (node (lf 1695889) (lf 14362484822) (lf 1695889) (lf 1695889)) (lf 132504104607913) (lf 14966972615) (lf 2072757)) (node (node (lf 88520954929289) (lf 109963377180726) (lf 88520954929289) (lf 88520954929289)) (lf 104466222637210) (lf 122060489179290) (lf 3244301)) (node (node (lf 1335331) (lf 126458467762266) (lf 1335331) (lf 1335331)) (lf 35738356162593) (lf 57731273498697) (lf 3391835)) (node (lf 8560118009301034107016) (lf 8486430125394151096454) (lf 130307900350669) (lf 15301910628)))) (node (node (node (node (lf 1597603) (lf 12482723847) (lf 1597603) (lf 1597603)) (lf 4094009381) (lf 1663051) (lf 140203907735787)) (node (node (lf 1234000593027235859) (lf 105563317338136) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 101167352037526) (lf 14295802005) (lf 8389500989)) (node (node (lf 120407194820755) (lf 136351925076026) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021037) (lf 69825498701903) (lf 3424553)) (node (node (lf 8412526040113556504708) (lf 131956831289446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4765294659) (lf 132506789404841) (lf 3178861))) (node (node (node (lf 1237127) (lf 15435874311) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 1053962173398212802) (lf 9372026984762366017710)) (node (node (lf 117108525703317) (lf 116559507521576) (lf 117108525703317) (lf 117108525703317)) (lf 66524279119897) (lf 6510272537) (lf 17114800369)) (node (node (lf 12684861589) (lf 13422559304) (lf 12684861589) (lf 12684861589)) (lf 69823216705591) (lf 1876069) (lf 3473719)) (node (lf 127005338427555) (lf 125907571876035) (lf 9150666052578913616040) (lf 3539321))) (node (node (node (lf 1417349) (lf 12080783412) (lf 1417349) (lf 1417349)) (lf 62126769446957) (lf 8707854109071898132676) (lf 16175177961)) (node (node (lf 118209782145171) (lf 117659824472116) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184553) (lf 6241869851) (lf 3219847)) (node (node (lf 14966841503) (lf 139652204838996) (lf 14966841503) (lf 14966841503)) (lf 140200551866527) (lf 1612345848116068390) (lf 3391811)) (node (lf 101716168335525) (lf 98530627489893313900199942) (lf 68726792478821) (lf 11275378728))) (node (node (node (lf 1433759) (lf 15301640209) (lf 1433759) (lf 1433759)) (lf 8855301943827497287824) (lf 1712209) (lf 1135043460841767092)) (node (node (lf 720660063086346376) (lf 12214599734) (lf 720660063086346376) (lf 720660063086346376)) (lf 1548349) (lf 53332555816989) (lf 3162383)) (node (node (lf 11476983971) (lf 138553095848026) (lf 11476983971) (lf 11476983971)) (lf 11806208975238779568160) (lf 62129454243881) (lf 3473761)) (node (lf 129204361732267) (lf 99135754491495030974873608) (lf 132507057823949) (lf 15704563818)))) (node (node (node (node (lf 172037) (lf 13422362631) (lf 172037) (lf 172037)) (lf 11611234469) (lf 120410416455883) (lf 132507192058063)) (node (node (lf 84672462880915) (lf 119856968712216) (lf 84672462880915) (lf 84672462880915)) (lf 35737953558581) (lf 122609976533143) (lf 2072765)) (node (node (lf 981871590655615122) (lf 116561118134336) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472877) (lf 122610245099679) (lf 3211569)) (node (node (lf 56628003282983) (lf 131957099724906) (lf 56628003282983) (lf 56628003282983)) (lf 13624713411) (lf 136905372803301) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 16107233392) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702695) (lf 7315497029) (lf 1974385)) (node (node (lf 1237015) (lf 125355600674856) (lf 1237015) (lf 1237015)) (lf 106115288719541) (lf 8120967253) (lf 16980582593)) (node (node (lf 1302559) (lf 136352864600136) (lf 1302559) (lf 1302559)) (lf 106115691405487) (lf 1603340847951945764) (lf 3277117)) (node (lf 8486285992611741450374) (lf 125907840344261) (lf 131407546245291) (lf 3416479))) (node (node (node (lf 1679533) (lf 12483436602) (lf 1679533) (lf 1679533)) (lf 106114751783085) (lf 100949364644900102929465414) (lf 16175145137)) (node (node (lf 7896026205551489900678) (lf 126455917625396) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9150449853405433495704) (lf 122610379350171) (lf 3449251)) (node (node (lf 53330676293661) (lf 126458199326806) (lf 53330676293661) (lf 53330676293661)) (lf 9371810785588751548590) (lf 130857454854342) (lf 3227975)) (node (lf 128104447402121) (lf 118211393167559) (lf 68726792429645) (lf 12885991488))) (node (node (node (lf 1187857) (lf 15704342545) (lf 1187857) (lf 1187857)) (lf 1387139475112755220) (lf 114912858317001) (lf 2039993)) (node (node (lf 828750302635262088) (lf 138550679928886) (lf 828750302635262088) (lf 828750302635262088)) (lf 68723570860085) (lf 139103053766869) (lf 3293455)) (node (node (lf 29140078370853) (lf 15704342624) (lf 29140078370853) (lf 29140078370853)) (lf 106115691389105) (lf 62129454227497) (lf 3375461)) (node (lf 102816082649251) (lf 128107132035271) (lf 9298226494919463764140) (lf 16912449541))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1552370c6e10e31291628d842d09dd1ef63df87bc948727cc39249dd86862772518ca310e31290628f84a8947f10bc2774a3d8dca1cba18fc31f00c11da63df872704fd1b8e37187688ecf1efc3b34a3b8f0a1caa3e2c7c70f8928e651187aa946f193451ac7af0f621e8a519c51d095128c63d387b28e271ea43894a2f87c61292516c3cd09491d86371876094570f8c2b2475f8f521d7a514c3cd0aa528065008726944f0bfc13d4a238f8e1e2a510c3ad0a811b9e23886e6943f18cc238807c93df08142e749e7835a166c2b249d38c3e01f24dfc6150b9d1b9e127807c8dbb21d441887eb0dce25fc34786830d1225ac4c28987143e288c4f386b50d621acc49289831302289c08d84e50cd6274c4df86af12f61eb419583531442174c2bd86dd11ee10a43c080190a7e05ec4f74a278dce25fc4f38a1f0d1e13a44b549e78dce25fc347896b0d12261c28e8683130a19b433189e71305289622584ec94471b9c4bf8689130e1a9c373897f0d12261c3548a1f0dce25fc347896b144611b42724a238dce25fc34189850d3e1b9c4bf868f12d621d441882ed05de092408c807c94430d5c1aa807c943f1b9c4bf86830d3a2612506c78114031efc3d649eb8e6e27a63d3879093cb0bac27746e7941a26144f28a01130e27a437389eb0b86080c10281fd10ea20c43f58a1d00fa11a4215846b0952006435780cd0686108404c809d05ca05b434e813d00c128761ab85270d5d279650689e4940328344c286e713d2080c10281fd10ea20c43f5868b140225ac217842d084e006403e80610236141450c4a1b814209fa506c6e713d2080c10281fd10ea20c43f586810d0a261c4b5842f085a109c00c807d00c2283408d835702760bba50cc2ef02ae13a2506c6e713d2080c102887510621fac3408685130e25ac2178a0d0032285e08d84e894270d041774a11895a24da3c2c6e10f09281e0d082888dcf27a410181fd10ea20c43f58a070dce261c340868b130a25ac08c811300fa278c03085c50a0611cc27246e7940e27a410181fd10ea20c43f586e7130a1a144b58119022628344ff806109ca282622a85c48dcf28444f48a07040a07f443a88310fd6180c4ff86170c4e042c08a8151029a25f43358663137e018400c89970f561b9c3c58553079a0e8c25483b312b60f3c49b4a07906221d45048a0709de25ac34589870d0a284c4c24a15894226ca509c2ef06ae27fc508c69b0b89281e4f4820303fa281c4b5868b130e1aac50482ee940f21d441887eb09da28344c38681130a281c2828060941327a4101887510620ba450489870d3e2614342896b09de2836291852100f927de002818313ed28264f482e903fa21d43f586810d1626144b5831900c2281e28184ec940b140c03049e993d20bcc4188875140a261c50489ff0b9e171c4f487eb140e2614342896b085a01f4505c35505e92826502898713d20d5c17a4a078632278a502c9e910ea1fac3408985140a0bcc500c681130a0c645004a058b9a278c18c82f293d321d441887eb140a04bc4f4811913fa27fc4c38681140226144f185cc93fb171c2e7822f089601824f4ca05025e21d43f5896b13d21a144fe4a0590ea1fac503811b021e25ac1768685140a26144f185c6940f21d441887eb140e046408982ed140a171c2e789e3085a261403e86811411281e50689830fd620c44b5868b0d0a261c4c28a0b00320bb41958a0506a60d0c2e388f7124a17442f385ed055226044bd857b13821eac3d686e70dba1cc43c08289140e14fa505ca1105da281450585ce942325ac345898706ae0bb2506c7eb106221d4176814f140a171c2e7844b141600645068113085a018403e822d141f092c0bc4a0d92d61a2c34289870d622612505c875106210bc215896b00fa1a2c504c355130d28160a7887510621fac127807d0c5a11b44c385cd0d021a2c4c2896b0226278a4f4c96b0d0a261434589870b9a21d441887eb05ee04bc1878317062a249403088db084a108450281150032171c30186170c4e26044be89e9056615cc33d87ab0f5a1b9c36e878b0e4e155413d8a07833605ec0bc4a0592d61a2c4c38875106201f4501c62f0b8d280643a87eb0d021a2c4c2896b062e109c03049ff8c5e18b403e46f98df21bb602686d78dae1bb24fec9e313091b46368800493f710bc2e649f9800a27de02686d10f721baa4fac2890f5627ce3e3873093e315ec29f49ef855227043d586e70e620a240cd817893db088c17649eb8d6226ca4f4c6b11305279e4ad84af12912796336898493c717d42f9806093c310b44efc52109c9277618482ee93b70f8c25049bf8cde236c33189830d6a26fc159892493b30f644ebc4290745275634e84e493a71abc34e82eb09d1274629289b2939f068c0d289cd800a01a436a87bb0df1272e37c806893931b7c3e049c3873e17124dfc6b3130227144be86b1137e270c4ad49c781a612924e2c5730cf5270e33d85690b0e24dc1f184a10d4e157a4e0c57b0cf526fe24d89bd8cda26ca476c2b311d926ee4a6857312a126e64dc895b099224ca4dcc4b5097224da4dbc9b511da0acc46649b5854a0aa44684997932e263c4cc856b134d265e4cb89890ae626324cbc56d0af6265a4aec95d096a25ea4d9c9b3136a251425a8948936b12fc257895a9367254c4b284ab1305) (q (ReplayFast.packedGroup 6 0x1ea43ac4235846a08cc14441c983922c4616b895305aa1ee2587c20305d92c2e04d812d01792c0e0ba819681eb010407a4b0182ee0bb250dc04101f91e96146817b0336079a3c5c5ad136507260e489570f161afc58341c98392126c35c89b28f1707243c0c49b13651d16301855e8e4f0534177471d83360a322e4c465094107264a281c9129a0f8c252886b104a25140e4894d0b3a0f8c2b2855f094206c438e43978b3a0f8c02081ed082606c425284a101a2119403e41c9839217241cb4721834615522e4c5a50ce6235458188f10cca254c152867b0f5a1efc39385c90f7117f6305860d00d21d1419c45c9808203ec07e80a1072209fc0bd81ee872f0e5c57f87b912a511de10282ec82d30bbc0b48392872f252c0e48945008203f45818551104a0e441c683970b5607b40f78173038a091417643978fca010407d80fd02660e342e4895307222c0c478836910d21f8c4a885fd12ae1b141cb89c1054a19bc46a43978c120fd40e387ad0f662c2c3df87a70bb617743c087a50f222c04531819b034a0f340f2817b0a820e941cb83b1081a1d6423b87a90c9a1c8412d45fd81fa059458745c98cd202f404d82ee839307243328953160623c405f87b90ce623542d280410cca254c152867b0f5a1eac3df87c70e4e1cc4146819b03da07ac1c8817b143603fa0e4caff12a61ee44a581c912ae2c0c2a88945104a1f9402080cd0bfa254413785ab03de07b40bd819b02e600640e283db048a09342088413074a0c9432c85410b921dfc4a787c70c1e1e2c2aa45fd929607244ab8609008225140688b0311e22bfc4a9882510d61f945888955061e19bc34d82ed11aa0a9433d87b316161e9c2e98791129e298c102820303fa0f3403e84a108e617f42e24b1387b61282588c63f13ff1a5436241c9960623c457f8953128a0fd41b486bb0d6a25444aa85d91622226c156867b0f5a1ecc3df87a70f021e943c8853f02f627fc30186490aaa094c119819b0392079a4ffc6b512aa28744ff4b1181a22c3e35a89ff12a92c2e3d687b30f7e1e9c3c087a50f2214fc324855502f62c2a4ffc82510d61a0c342894f128e27fc586c51d0d5d2c2e129819b03c92c2635f8afa960f1a044aa4169828e04ac0b44b0396062bfc4a94b05896e2522581c2c314c219e44d980d30f73226c26689488eb710ac1d1471d88e6055403e45fd884210ac0308019061a043c17745f985ea0bb409789fc8bef17e42fb45fb8bf6017c2fe41c9923e1ad44aa86bb12a2180c4988869104615a40e488b70b3a16944a6894b0bb214fc29e85530c8e19241cb845b0422096c1eb871d0f721d6a0e4c5690c0606844a6858f1296176432481c90a7d2c06304855495ff1afc57ec6b915f72554340895695f306cc149436183720a6a1afc36100ee0d7a1bec38906fa0a4a57bc56d0cf628e42ab4af5868e033c14a4af3854e2bc6196828894af00e452b4aed83022bb455c4aef908601f237bc7b90ded2bb651d827a95d70e7c2194a678aa6299c29e4ae98d5e2b9e1a186ce95cb0d4c14d4ae384b2193a570c56b0a791e0e3d8878295bf1a0444647398eaa1ce256ec015013a1d4a56dc84f01a6216a369c5d90da52b6616a839295af2b2c43a4ad58aa60f342504ac7958e128a561c6030b892aae5618aab10b52b4e3d387a495a3174c29f46fb8df601a23bcc77b0ef12b3e00a811b0ea52b3627f89b2959712fc4354ac7817e0a2a552c4b510dd014e5528ac700a62b2643784b510e92b1e3338888958318f42e2405380a62b04446868111212b1619582f707252b0e0458089053a0a941568857109e02e407f4ac1954a01bc03584ff0a55014e552804f00a614743368508957f18142a94a9f879a2a7a55ec0bf09492aa60458089053a0aa415e8aa910b52aee16d80b905bd2ae60c0853e94d329a43984ab783021502552c875154a2ace559886a956b174429e4ab3897e198c4444ab1814e09fa557c1a10aa91cd63d887348f1f1ec43c74aad81a60b1407e4aab8116022414e82b71553213c553c0d301f92a96029804f0a152a8e0458089053a0af407e884e95430f342064a9f8c06154a54ec6b711092a6e506853e953306e42b34a97886613923a9c43309dd1b963728752952b10cc2764a9388fa193a1d5c3ab0a792a460d085568f77174c2bd853c8dab1eec36a4a8f82be1be637c8068951b023c046805300a2187435985ff0cc12a2e0ae833106f12a2617c8376950f0acc542c2f904f51bae375804c8da70eb429e46d18da61b42541ca3b0a7d0c961cf844707910c8e192805b06452a061618a7f836607b218fc321063d29f63108a7b836e158253cc2c3052529be1f58a6e94ef11441e44a058a0a281253ac3e10abd274e31089d28e5f16542b047018e5e1c0433d4a73835207aa538c1ab052d29be30f855e94db066c2b34a6b83360a22534c7c70efd299e511877e8e8b1bf43ce87448e031b943db46db80d21b6c3804a6582360bd22fbc5f700c11c6e372871a8e2f1ec438b49c993921ca2531c6090aa5298619e829494bf06cc2b04a5d86a60bba52dca510e2929661f1855e94af092c03e4a5594a61d3239ec73d060d294e3df872694a31efc3c04a4f8e621f1c3a546df8dbe1eba526c71d0e1b1ee43864a4b8f5e1ec43a74a4982ae0d92523c5d90ad614fa38cc7b313d2) (ReplayFast.packedGroup 6 0x20a63b884b50f8d20964c18965096e229a410c8db11ae12d4472481d80ba047240cc03b0072159a40ac5c5057218020c8c175032120462c4867a901b0604513480989ba140415c806090030abc3f9c18104f51fa619682a706e91f8621783a28573171411185ce82c3058415c837a8323087c0c847d7949e0dd23e9c57115d91f362b58a6280331fe400c47c78fce1f1a3dfc7e50f7d1ea63ef87a88f3b1f6c3ce477b90021dea3b8c7eb0ee11dbe3fe876e8edb20143b6476b8fee1daa3b2c7e10ec91d8e3ec87628eaf1f543ab47558fe61d523a4c7ef0e911d1e3eb87468e771f7439d47118fd21c4203ec7d300f900d601280348f9300a45754043847a1f22016c02500850076040802d003901f63e6807c8023004403e400f801e01f2006c00d00f9006641f80188f8f20a400c47bf904a00623d4c81d00311e7640a80188ef7211c00c4771906200623b7c84300311db642580188ed720f400c4765904200623b1c81100311d5e40480188eab20e400c4749906a00623a3c80d00311cee40c80188e2320b400c407380e60062038c071003100ee01d8018807300e400c4035806a006203ac075003100de01b8018809b1d24026470f8e921d1a034c77100d11bc63ce86f08db31e7436c40058f520012384c7a90e111c1e3d487068dd31ea4374439b8f7e0e6a04bc7bf012d1c163df876e8e071efc39d445f8f8e117a37fc7c70ed91bd63aa86f4828b1dec0a241298ef604a237ec77b0ed5117e3b2845e88871d8c221439b8eae0e6a0a2c711028904a63878128812f1c0c04b46f58e0a025a034c6ff00d11bc637e8068809b1bd402646ef8dde013236cc6f10099001636c80048bfb18242fe46d38062273a2bac5750da52bd616c8a1a95730b1457a4a1f8ae22ae21ebc03b143d031e01780c684bb021412e40ab803e02aa0d3c031034d0ec601983d6807f008c1d8401d803a00fa575c21f16051f2604687c894ef00ac53b4487811e121a1f9c03b07e50fb601d83ec87e300ec1f843ef80760fba1e3c02b078d12260478488890b023c24240bb804e02ea05ec027017909ce046827284e302341384277811a09da0b6c08b02d9010e01a80428dcf00ec37340db806e036a06ec03701b9037e01b80de838700e40e141bd807206f2070c03701c10f0e01583c284eb023413a4199805206620b5c08b02d5070601c81c0838b00e40e241bf807206fa1e4c02b07910f1601583c4879700ac1e541978052065a0c9c029032506560148194832300a40c849ff804e2c2a4e9c44715d50c9601583248f93087413a47b182c20ac41bb47af8276142c3d3c05f06511e4621684e48e8b11fc2064397896624c20e4c3eb0acd063e21685c482d305a41cb81c90b2e21ac4128341031e0cfc03e8a6f13650e5e0b4818f12a607241a18957104a21ac19f834100fa0e5c2c8874507c20fac58d89308e8b157c31487318d12253a1cbc94b1292063c4a9895102d20e040e48385067a23c41a18957104a21ac19f834100fa0cac1cb8b308daf10b431485c4872f254c412886b07c216743a286d70f921ec43d789c1055a26cc1cb889a8daf1a943448515129e25143148a58839305a41a189570392252c340866b12a907260b4818f12a62094435833f068201f40e48949166225244a985ab090226cc26683df113601042094587885a11d20e4c94d02d20d0c4ab8951031e254c19e88f1065607244aa89490c1215b433788d5054a19ec3d987af0f561e9c3d887c70f221f243988a630d4a0a2c1e6850d0a2a02fc2548944839305a41a189fe831f05a41a18b0882d305a4498818f162a254a0c7c1c902d224c436b85810afa2544361895282d3161c0b483890716063c4a9882510d625244d983971651063e0b4830f15f905a657f895316222524595886b104a161c0c789d304de0e4c0b2816896232bfc4a981c912a215ec4a58b230fca21ac41281c9031e161c57f895312a215ec4a58b1116320e441318673129218c403e82ef1616053407a8b2896330e4c58c8b238cd61b1258cc6310c662c8a4ddc04101fd161e0e4858712a626ec35d86c115f5161e4a681c90d8625442b586d6831f07240c7826f04c60e2c4a88b27163224c42c38b2512a52c663f28825039215a4593818f07162c62593c18f04de25440e4894d137615ac36b8952831f2bfc4a98b1715fe254c0e4856910d61f94593818f061e0c341858061165a2cbc36247298f621ca2597c4830cc2114c59789b2965b15a443587e5129a26ec2b68483129617dc330418f831e07243f288250ad22c66435856103622c620c7caff12a6252459581c9129a15b44a58393129226ec2b4886b0fca2cb43308483031d2cb643587e50bee059c594418f87261984599818f165a0182599c1ef080e153a593c6bb164e2542598c4c912612cbe1f1840a965b059c0b44b2b85aa2ca6266889a963315842af8b0116312c962b4882510d61f942b0855f16022c9458cc3e107ba2c62593c63f039215a435c89531376161c498855f07c626ca592c9310afa1b5a591c07d028e0bba590c15105dd2c7e2f485eb00c12c760fe82ec8def1bdc0344b1980fa2c6417746f3809a1dc43794b1b8972251258cc1150031072657f895303922c5e4988b158992252238fc4f5128d1b5e332894a8dab1b54002425b84b6013436b871e8eb3))) (q (q (ReplayFast.packedGroup 6 0x1f7c18287410faa1f6c14f800b0012001c16c874705161cd435b874f1676006203ec01b0fbe1f6c02b800b0012001c195832d0e760bb403e86ae8ff309142e347f78406282a3eec20905e51f461818b548eaf0a7c1968a8880fb092403e862d04111d063f5800b0012001c5e187eb0cce2efa00dc00b0012001c00d87fd0eae2f7a014c7e709561faa00dc7dd004e002c00480070052006c3ec8309050a19d45ed473f837a159a00dc7db0fee20143ee800b0012001c39f801b060f1a043bd401b80160024003874717d20b8434081810b060a9433d87ad14a609fc13d8bc9024e001c004800b0ef60da43e8801b04360c1c3a086f30bb61fe239fc73f0eaf1fdc34088048e7f002c00480070ef62f745f287568db30c1c36c873e97bb1f6c152800b0012001c360801917ba27045f4c66b0fdd2f7616a8027004a03ec3d589f305aa1fac3ee830f0fb60a9402b8055004a00240038029017e0a2c146832b03360bbc17681e5029a08f4070811f041201f428d842d09ca13fc5ee4be797a60024003800b0cda1efa5f2c4cd0fd52f7e35f877a97b70b445ed87e494870a2c521827c8fbb1fdc402868d0fb91fde003800900161ad43fb86b90ede2f7c28e882897bf001c004800b17ce1dea3fbc7f70012001c00586af06861ad43ee86870ef52f5e3f587d90cea2f723fbc00b0012001c5eb834d17be1f1c29386b50ef61fdc5f28be78d0a1c425f2c00b0012001c343873b17c304645f084ee8fef1a0c3fb4be38a4613925f0c5c305e92f7e0058009000e1ae43b7849b00160024003882897bb12fc3f24bd993d21ecc4e24bd797b218bc5eb4bdb898e1d5a38cc1a105561c644084bd980fa18b45ebc7f70016002400386b50d061dea5eac24304e52f4e25f87ea97a3098c1284bcf835e0d1414c4bcd8406171a5e5c33305112f262c18bc783022a6e54d867a978b055c0a882f0978713343b74bc180aa009c01280ff01f603440b54bbf89821f925afc027004a2d7a5d5c1810afe09645d5874f06e927e61d783a913f12ef623584ec9777053c1ae4bb9829605aa4e6c1830a7d17c62f885ef00c117fe02e805b0bfd0f4e1e983d513992ede08984ec976b0e741f94bb385ea08841944bb185de088417a45fd8ad6287c3e981a10efe0c1451189f30aaa0a3414481430bf92ebe0c08baa975b29443d04bab8f0614fa5d4c35305d92e9e36e869312192e963438ba38dba24325d0c875001e00343b84b9f89d213bc09d844900c127de0be89f6973b053406d4b9b808210425ccc5830cf52e5e0078011006d2d4615a8b50972b18542b04b938d82247a5b9c66d16e52806500827c972315ec45f4b8f814a00125c6c589102228c40e94b8987f60e741e24ad18afe06045684b41810e021432648d78476060443b4803856a0abc495401d803a1a3447447e991ae199c25588d48dd319b425f88d4833b06742aa4533873e111c1e2401d85c2212c00e4161897a261a00ec68d130e26c45c488cb0d7e24bc35e89ab04b20abc17c888f100619944c98181100215fc3958a5315a61b843a681d50fd205841bd8b41007a2404455815b02be2a9c4b485330966193c00e85db0bba1ba43774b898d1a261c4d78b89171712fc4ab4b898d1a19b44d84b878126031a262c4c5126d27264e4827c9653021c5944a55856229525c2c4ab12cd2e0e39589e90f992e0625e89408ebb1d741d84b7d8b8a1a84272470796fa1392055c70701552dfe25a896696fb05442764b7b8376159a5bcc1b505252dde096809b01752dd625a886c96e719c44c84b718af206844fa867a96df12fc47847f98d821fe25b6c0b302792dae42b800d0022003c3b14b69896a25a238fc4fb0e3d2d9e4a6860912a12d962b8854096c7003c3a34b61801e1dba59ccb3901552d7e06980fa96bb19c443b4b5b8b2a29625acc177040d295617c80a68477020404281d4846f08dc11d81ce814f029c3d88a5504f92d5e0fd85c685fb0bf45aac0a904f92d4e008800d007111ee2ed847b0c8d2d460c085830e031c0413d4b4f94a22d360c08542969711ac4e94b4987c616545a3c6150abd01362f0804d0f352d160698a2e968721ec41b86f8968305843f488ab059a240259fc0d309452cf62648942967709641ba4a1181a60a520bfc17f04f50e5e1cb8a1112910e5e255839696731c1c3774b37966e0aec15988ac966f22cc15a88d0966b2cd415582b511992cd645682a5115d200617c880096671a34345890a966307dc2e54b2f8a4a149c0084b2d88ca11bc2094b2b840a17e2594c47b08f21be2593c39f09d92c964c9858311952c8e124824d02f12c6e0db85669633081458f85c6962b2c7c2e24b1180f611ac2e782b9040d2c2e2ca855e96131a1c3418912960711bc23583a295ff00ec01b84a481bf055406f4afd88de0fca576c6850d0625c2575c9a50bae264a548c1510239267e2eb853c907320e44cf85d71319298e465899d15222402527c07500e214b24e7c6530cae1712425c687108f1a0448d44cf908e212c26484cf1141212e49b84cd1131211e4c188a7099624fa421c3bd081920964048824907f0554070483d8afe16244c748398baa17644c54051802609141038051001920b647c880d11992026416895b09762282029c05309fa202241ac0d7052920c63428687121520b625a84cd1139) (ReplayFast.packedGroup 6 0x17642fe457d8c6a01ec31b447d8afa11f2012c2af175500860108024883b15e438c43d380660f4a1ddc41d077521f615a8bc88fe31fc45a147e5855e1f920bfc2af02fd21e62398b1090eb18845cf486f8c4e159a435c2c3179d219e1228b5890c711a45f442cd82ea0b3242fc09d1739118e20884630829216e027800f001a00443aa4853809e003c00680110f51213e53a87fc900b027440247fd809e0034008800f10311fbe47f866311f91f3e058809e8f7b013c52b4337801e2c5215fc89b0cda22a2140cb8512a9013e43a804f10f219943388aca811b0afc1a4829280ff0cdc144406f853e09ea036c15d151d01ae06982c1052d013e03f866700fe19a4559889100fe1ac4446887510d613ec35b88850d72218c04687ef109e01b4035806f16d6013c0cf82d90f821ff4429408d80fe2acc44886b1111a176454e408b82ea064a03fc88900fe2b5a044ca29081901fe33688890fde213c036806b00de223403f863f0bb21b3c0448b6b01160a7416a8bc910a5022e037806d00d602245b5807f0c7e1b3c44685d911122acc4488875011a022c42f834307260bdc14087ad0f561ef452989f30d3213ec4358aa50fde213c508885b15561f3a140c06f00da01ac0448b6b00fe222443a89c1097e0a0242fc88d0d0e217a044cbf7111101fe4448bf7110a22340448ab3112222042eb86bb10c601b4035806f16d60c145598891110a1aec43188890566194c54687ef109e21d425a84c910de219c2d58b5b10a621f40c082c500fe216a440c0891566224435d8863151a222443a806d00d601bc25a84c917ee21bc4338b6b155216ac5e38852811f08142e3408991022acc44886bb10c62a344448875011e022455187ad14a213244338415074a14f2440cab31122023c04685d10bae22043304a8d91122acc44885370ad215b42c0857b10fa219c4428a8d168e0f8c5644bf790ea12fc33a886a97eb1e143d9867a97e706ac1494be7802602f25ebc2d3017226ea3f7cbe710ea199c3f74ac5802e0f2242bc34914f11fbe26688888e5f187439747cf811a022c04480fd01fe02fc42b8ac505150a0625a886b155621ba03fc0d30ada2a8c3d68a5314a2022c044807f00da01ac3e7806f01ee03f45eb80a105922dac3f7885303022f245b28281087e0c0c182804c97e3084c12e4adf833205e2551c8750cf612d45514ab395662b7a5f7c2bb17312ace43a866d15652fb62ee86ea8e730a9c2b881a10aaa1e5439c8bca97d707bc0f68173032d2fa61d083ee97cf21ac260887490af028413e80b910ad013e0458089009e03fc07e80990179095e12a825697cb17442e24adb885e1392551c2a915460af456d886e842b08541ba41dd8536077414a4bdf82360bca5eec5d70a7d2b2e5658888975b046c276447d88fa0eb43238bad0a79220630b888097b72c040de4bd78116022416080fc97a703fc07e809901c12f362098bb508290eee2f783bb0b8a11c41d14a8386421f622c2c58503022a0c4004bc3840a17325e0c31106260182507c5bd045a283c2fc4bbf86aa18bc3574bbd88aa04ec0304b9f8b2e177e0d885608757177c1d5479d90b6003c00680110f392e5e21285cc8047008c010854296bf0f7401d47bb938228343dd4b558c0629b25a9cbbd09d12cee14f8288965704dc05d4b1f940e257a12bc2570df1001e0038b9e9633001c5cb45f1800e17c258ac00716a52bfe0038b189513001c5954073800e01ca527c007149d28160038b1480a7001c0294071800e01c201bc007006d01d600380748073001c01c49fd800e2bfa01dc0070075206600388188bef001c2fb45f9800e17e24fbc007163d0c7e003831e93c7001c5024061800e01823f5c00713f91f6600389e28fab04ec09882f08bfb0a842fe4701844e09d2166c21f040d0b161528700846f1efc119c4bf0ee1067e1828698804b0ebc1d489f68037067c11b8554801705f413f400985860a62003c00b0012001c0128233004a1fac00d800b0012001c26084ab0faa1f1c16687d8804b002c00480070f7e006c0058009000e1fac333876f105213343ea87d901a60b140124a0b8c562f32402c14d01b91ff62bf8bae8ff3165c52f47ef8602060c14047e787de12a23f2c2f90fa51f7e06c829a8fb706fc12687f88fb32d7c00d474189ca1c4623985c48deb18b429086ae8a13090413a43078ca61aba11cc2c501a62982119cbd30edd084611c821082e305c413d421184660dd200dc01b0fb2084433487fc8423006c5eb417f860205fa02cc35505d90156180827b005708441ba4029814a1bd200dc0070016002401487bf00361f9c3f58667096a1dba014c01b0051009e30b86ce8037006c3a087d500560344012c055004e009407b8bb9094500ae0058009000e00ac40280590f7e19b418340598fd6002c00480070fb600ac402800b0012001c331830680af165c2b0402b80ae001c00580090a3a1c4401587e517a61ff433186850ef500ae02a802b004e0164336850909311f6e25f876e8a73080c17a407d893e103202bc05717ce1ac43fe4057803601540b5827900ae002c00480070ef60ca403e801b0fbe0c143f587410faa1f6c14f8027004a002c0048007178203dc05f8a0b0ede0a2c39987350e721ef4529874f0f6e09ec1bb84bf0cf61efc29886990ce214e43f74a0b8036)) (q (ReplayFast.packedGroup 6 0x55c5e3458b8b1615825e7c3a109412f1e0a784e89757044c1794b9f83fa171a5cec15309452b0e3f4882091bf1fa44728ac311d2236c25f88de911316ac4444b8180822f4a5acc8d30992236a46fc8d50cda237a58acaa501f92c4615688cc95871aac5614ad788f2191a561c7e911ca2b0c33688d5097e236a561c8e71586236c3f488e5099a208426484a31126128446980d107be2daa561c3550d0e233a46cc0d500e122d60a9809e91230b644dd47e98cd21fa447186b711691fa631f86691122238433188e70cca1a1c3408685119e23a446c87e906ae0d545b5862d13c210b42e288a588aa20523f4c6690cc6239c34288d90d0223a434388cf0fd2224447086af17c21bd44528b6a941f032403848a58c5e2292138c21d04e11fa6334866311ce2294334866311ce1fa428e868511b124f60d681ea9273035408b809e91bf1a0447348b58cc6239c452c68111d122760dd8560912319a4331868311cd1fa633487e911b520b60b98bd103311ce6027842f084e044c08d8061141e01ca307c60f0e71205e0db81788fd319a43f447ef889210ca021c51d008517f648a890f1162244442e88eb102e17f23e1c90f030222c23d2c82d115d1ca614f82af115d19fe0a9835c8aeb13bc2728131023909d620583a107e5010e33386650cc619a425084a30cfa010c28787930fde11a443183a1082a09d435781530f7a22445a18247048215d4066804113fa05e40cc805f045a1f0c2194575809e12841d08469094619fc33e86670cca198c3348939005a217c00981e709d2065c224849d80b6142a13ac04f0cc6199433384a10946010c287867d0f261fbc4318415074211a433f86b9017e0f3424d80a70cd2180c354849d00ee03440a68639005a13a421385c309e2142c17a805b04ea15d4332871f8d0e1c6648a85d9121d15d62ba87c10d0e233c0cf89028aeb1e3c38f857511aa130444945758e3215d434389028aeb1cd43948305053e1e94037449d968618bc124843300ba017c224832909d20bb421bc09d0239010e33380a709f212841e686650cc619a435c85750f8210dc021889d08e2127221bc4a3094211a41d084370862017402f844b06521f0c35485c305da20c23e1c6af0b8e054c1238b428aeb2b5c2ba85d9158515d63428972893b128c053866510722c545a180d10ba2199c58885d9114a2542021c667014e1fbc27c84a30cfe19f435c83cd0cca198c3348ad70f821e0c3c7849d0bf62c4458a8b59168611c454685cf0f92010c2ba87c3143e22d42b7856b127922d629e85570336079c45a83ad116d15d647188d511be15d44694b598946054c0a686af0b7e0bd44184b43809e003458c4b158c5e1abc12385ce96231994561449d814e1fbc332849d15871a144b6449d8cd2029c35c87ef0cce13e456b87c10f1e19fc33e83cd093a0f7c561894d12a215ac2a98abf0c0617144a74ad78d0a23640cf89229587013c05384a3114a03440668ad7163122963c780a7114a2b0c2b585530c0617145764ad795da2efc4184ac392fa130445148a593021304452471f92fa25ec4c0856b0aa513e638f894909f225aa49cc04f163227f449c80da9557033405e80fe95270ff42008456927322445bc47ef809e128c33e86b90cce199433186690a1e1e4c27784e5029a027409884f10f5e142c08e84550fde10541ef83db16222c623f7c04f0cfe19f435c83cd014e199c3328669093a1a0c4c585c517862efc23880110e91127624e898112a212f449e449d893a1f0e4a6897d097a24e224ec5d90ad612743f788d51292247c0cf87c10f861e0c3c78baf15a6291c2ab88b7152605ec0cd825303cd1fbe25e8ba4893b234c48e819f0f821e3c55f8553158624ea053c6670cc625544c28b810cc6199c35b899b1556261433e86b9135212744bb87930cca143c334840b082a2c5423483a107e6128c05384e9029a027452b80350fde017402f811d06522b5a3f7c14d14ae0274219862f0d5e2d0c1aa860100b60472053c4a30cc61ae449686b7130a19a4473866712aa199433c84490a1610cc02d860116861aa431785c30faa295c48c80d901a20be43f788a9053e0cb40534b438d5e171c0a9824714ad2c564c2895509de13943d78131162a2a345c24b15970a128c1ed814d013a295c08e8b11806a2b5e1aa8ab383fe0bb23c9c6fd09de1394098844f0a151bf623084450909143e19284ef09ca04c4228850a893b199433189910cce255424e84a1170912762b5868f13461274357850f0956259c349891906aa295c25e8a8d1281143e0a98ab2893b0f3430184710c5e154c52b87930dfa1304454849d0a1e259c565c0d10945127624e8ab389462e1224ec0bf01a212744b34aab8cc61aac3538aab0a4a14742938a57156625da564c4c111512ace349891915461a3c4d14aab8cc626143338280955306bc1494aa582d605b4099804101f52a8e02782030bf12a7609b8328951f093c31c4a8d8a4a29d61ef84a094af013c0078011001a1dea514c3f313831044209844d079122762e885c510712246027835b06b2003c008800d13f9223602081ee911301040f64885849a0cda440c0d909451c6638c84a301b2034447b88f10982225238cc8f3128a256c14a80cf0c6f130444e4337809e0cda31ac04f0a4e2cbc007800d0f3a00e401b829a8bfb) (ReplayFast.packedGroup 6 0xb0c21685c5186e1392161c07900f60d9c1b1801316a60474643812b0cda19d433388df18fa146c1614c7d80261284161cb6918f231f40d582c31376037414b4c7d8d1a2464458890f18fa244a423cc85003a211a643c12d023931ce2a48c72990b007448c4c83937224fc4b284b31305320600e891698e701e40ec801700260f1402e811d16a5082e27581d900f601e4009852113c213945a9841f08d211b408e805b025a04ac3368c7308120f0425086750cce320410586cf0b620e044dd88248417082c2d586bb03320d740bc829118dd32060098a9901c231ba639c0170a920f12099c0fb01fa04cc05e4c0b981622f21a4c3490d9d13ae2a484ea8b3f0fec25044eb83b201ec03c801700260f24192805d023a31cc1b1859f09d611cc2e286bf18ef212c634459f83b201e41928013002e0f2402e811d0b3d31ce29084ea8b3f31b427541d98a92167c33381d8933f15044cf88e10302230a0ecc59f0cda07642358bc318ee31ca63fcb350cf531ee07d882483b307642cf8c77002e139420f8469078a16542d58c7a98fb175c43e4c7b8cda0b841d284a116d219d4364833d0d0218da63cc689134131de5a9811300f2005c29089df083e11a41e284090942004c1a980e1068605ac24b8c6f81ee20922cfc1d9002e31bc2d3859f078d31be2a48c6e86ff0dfc4d847cb897e25321bfc9af1196264c575887d11d107660ec866706fd18de4c888451116266c46488ff0286239a1bfc54903b218dc00b83c9064a0f1c02f844d07f616642d6837f178613b417587cb0cd206623e5c07b0afa05e40e1866318ea1f2a1c1c38312d131d63408683134931ae635895083b315240ec4383930e12ac4ab437f978615f423a41d996a60bac1738c7508d2138c00b841f078a044c03084a1081211b40ec859d104a0dfc0b9856686ff01ec03c823102f209dc1bf838303722f4a63acc6f0cda18dc5e184e518e7146c6398c6883b316c40c2823103b205e2639c68116d125764ae898e96d3261c5b489ae98e3268434489ae98df0c942728c6d8a3626ca635c96309562602634c9b10d12268a582c73112ad2b9e56888b68c6f005c2908c6915ce199400b852118d22b9c3338521064a1392258c63709622c1444d44b1895612c4450463792b618dc4a24c6989ca107c63348e391ca233447188e111ba26d43dd4c678cda31962a483c886330c640304c63889a0f0a630c113026e0bca62fc061084e281262ecbc11755316e0a9814d05e931660a6809d01c1315e2b6855518ab28e433d4c53897e261a61cc00f18713146137859703d9313e5a989d309d931361d9840f189711141d1493d830e24f2624c6270d5d16462af85670b2206f261dc18d05091f7e0688b4286c3149c29283368393072429286ab0d4e18d40dd829b0fbe127c58d41c98392004c61a836106b20d6c6184361986a1abc2ae8bf6839307243578c3b06c2310425441c986b20d6c35481c918621ff403a8c450522159a623c26303c9311600883e51859158e318856280af187402b4c43885e1712620c3e9007530ee06c8c2e8fbf1f7c14d8bf7185e30ec01b47df86b61f7a61fc30506ed30f6442856498770fa42b34c39801a00443b64c3788e6055c127800e986b035c2544c33885e2ffa618c3e907d6003401d41c98372003c31881c88f8f0044006800f0f8d30be3188633168530b659784a898570f7c2534c2986a61aba139c23f04e5309e25f897a863b197c32b823086370c7418d8060984b13a42728113084e018258ec3171639242e348868f12150806100800e84370c341858060842f0c6418b8060842b086c10a402b842e00aa541c6190c360032460c8c1117e15e44c448c18ada160c460404f809e2a0a5dec04f1779001e02780069633013c58c45f1809e17c257fc04f15fd2a260278a88940b013c502400f809e003a006c04f001900460278010965f013c59745f7809e17da2fcc04f0bf127de02789f6863f013c18f49e3809e278a1ebc04f07ad00b6027802c8dcf013c3734061809e01823f5c04f0fd51f6602787d8984730844c88663131d308633586651359307e02782ed05de07f40898060983b09ec13f8541024e10fc3774c1b8ada060c29f821b04f5158e1f085629833013c19b800d0022003c01d8562982f15b429e4aa785922a9a60ac04f0a0213f40304c1385662712608c29301e20a6a607c22b032d30361648a1096c3013c0088b6095df013c290852315dd302e47b81a112f92f060278bc097cb16642054b63809e1f642e34b21809e00445b14a3d88da13bc51984e5114b04c421b473d91ee12fc47e436b86aa0bb412486ae8427055c5904143854206842b881810a821dfc3c48a2313e61c6c51e85550aae0a24146801b039e09ec13f845d0286084c1b581270dee1cf23e5c157065626a44d8868d12321a244d18c051192143419e834f125a295c12c846b08de22942b3899b0c1215dc35287cb15a62f9432448a593de0d3c0df86d70b9e157c1758545114a13b2604c4fd09d9301e19986a4980b300c4d8868512f1300e340868b12ed30064d4868113552a6e2bd8a9a97ff17342e28249040d2ff6027800f001a004439d4bfb848e081a218c469074210c2215c017085608225fcc59b0ac128ae2ce8a2a97ef035c14d4be98c661aba21bc14d086d2f461f584a0978f)))) (q (q (ReplayFast.packedGroup 6 0x5c1aa834319ee09dc277813105d60b9c03082310cd20652673c45109220f22307c5490c1d21e61238241046112b625689648fbb0d3c3ee460f852e33c4275839d0c1e21e41da85af19ce320a275c39f0b9a31f44e182eb09de055c275487995be183c678839d073e0a5c3568cfb10f215f44d986cd067e004428d847490f30d54008852110f133ee4d98ce799ce128267bc3550a420042307c60f092204ba658c8f9054a2372307ccf1073e0a5c0978cfd13c6183c63ac1fd0b99183e67e8297025e278c22883cb0b56165456f8cf1073a0e7c1d286c1062e33ec2b4860f19ee26ca307c24704820d3c118817b18ea263c4d789a1118e266447e860f125531d66298c750a821e143d98b0519622fbc67fc4bf117933f6287829719e20e7c1ce8adf19f6055c6348c7d138618640084cfb86aa0d5c00885210c4611d22d1c5a30b560f1267cc9db145e146c5a146ad82ae1ab267bccf706ca054c0ab84a699ef0d44250851b19eb003c6534cf1825e12446784cf38a4218b42c34cf1825e33be2a48a7699db054c5a142978a920a5a44dc687122d076600a842f03b1132e265889a99d712f448248ab898222aa674c953127e12f44c14ce782ae146c3de8011049e159a672c94119c713244c24ce18d06238266ac07919a9337e2678b3f1905331e0bc807290f31aa423a44eb88e6004214bc4eb025e0a5c26e8cc702ae124453b801710f2004214bc12f09220a5a66ec2ff05f623425b8c8ff133626b45b888c899b71a1c4874cd98a3a128266bcbd31049335603d836699a72bbc668c011199b003c5bfc00d1051293e5bf89848d5b01e40a789d309dd13ae097869d19210a5e1928a77002a07662778131029e0472097c549149e13ac5e382970d5a3334661812f03b233441da80750a5a330c4fe4cd18a6613b417585cc949f1aac356cbc7052e04bc0ec8adb142e309427281fd0a661ab42e3803b006e129c0398075103a333a356c12f052e30940fe86ac8f230aa433d46ad8d52171a275c297025e076419284eb175a13943c885c50d5a11cc00883c70f7e01d440e8b61097e2e8240ec5a70b3218f23c8c24f138601ca14bc549052d0d8e3c8800c852f33340ec812f178e334414b881d10f2003214bc36706c613942168296903b33340ec812f103a2f1c6688cd3076a329c5274cd38a6613b408e805b17fd334666681d9025e20745e389e1002200345a1803b1466199c667c82916c1333663e812e999726bc664c6811359207619284eb198e207443c84e4903b0c9440e4cc7849e1712097c549025d331611b876e995b285c65684e4998700342358bac9983245c65fc687135932f64d08cbb8d0626b265cc9af196f250c2648986996b1f1c25787be963f18ec3fe48b991e62c7c45c4cb3966e19ea147c0f7051e03fa658c6891251083603d835c825f04bc106866d19620d0c6344cb1825e08340ec8c4f023632b43368bc7194a0d544ef801114ae1a0c3b54caf876a320a656c9d3073e01d2106c12f0cda08323e1c7c3119d32ae33a801c8f7700743dd4ca992020a94474420d841a31a2653c51b002200344fe4ca187f63282652c6670d9132861ce83ec81bb027406e420d8d5608323ddc913121e245c3dd8914841b04bc627814f0136076427289d3088e0e7c03d8469078a01d410684090222128403086750cce0d7c1a4835d07020e1c07f882486bf197c2d586bb032a0c8c118412f8cfa04bc19284e50d560d7c27581d91942328e636801099430c94276811b193f27f45274c9d8b361cfa4adc4bd12b50d7e097833f06aa0d7c3318c98993723b447e829f125523b64da88ec99332d4c36e8689129e12fc4d04c778e6a1b7c33d828b11f92d4e4ab8aeb930e12fc4d7435f8cfa1b22097c12f192e0c9427589df06be2d4a40ec4ed06bf0044006881d07910a5e3de8b4307020a5a097c2c3064a01ec03b84ed09ca2bac20486ab18ee32443318077064a076427684e50d560d7c575807b058604bc3664c97992e1a346434c9792361a444d2412f813616ac29684a5051e10dc02d812f03260a1400e891b190f1a24489409b8136321a648cb0912321a444d14c77868a0e041c3852d094a027442f8c8701fd05864ab81611285309e4aa84bf1309200648c88e7125a20044644aeb878e0f2c00a881c95bf101422683ca9073309c4a542c387f60e741e341d98586199c0ec454d924e0c1446e43c3932623a448088cb133a24bc57582a1060a1f4a0ecc3c3058619b40ec8bc7001e0d5419f86c8878707645e383c3001d12e64a084b912cd0f0e63e82c3078619b463b44e7907232444c843c398fa07644e986ab09c90b0e0ec801705862b7c2a68c8f192a003c08c815709ce274c21382050786171c2c785a10c7932561258c9383fe05e2647c35506ae003a56fc2c303b2005c1e48325078e017c5e184e502ae003c3de81ff06aa323c2d68c690cde2b7a648c9a30ba626a2647c157001e0d5419f81ff0f7a1b243378179033216ac3664c8d935e264c4d2892f1356240415487ba98eb1a244c54c6998ea31a2645c8b917de2482644c8cb17de24ba161c549058531f612782470b8d31ce28e89b28587005c1e4832500ba0b0a629cc5312ad2d4e35584e685870b0c275c157029e139a161c013023a13b2105c35b06b2003a0ecc1d909d6082c63983fb0782) (q (ReplayFast.packedGroup 6 0x232443e88e6998b01cc03a8071163d22ce10282f4858719d46778669037a19bc1618bad198a2f0c4598c689a4b003c0da8c92916715244594d238ede00dc039807500e2211c5198ccc9927324c0074d218c2e317a466c5c5145e18f2161c549064906f60de86630585211e039807500e223e2161c2c30cce06f2161c549058606f41e385ad108e19a40de48ad915a2abc4664d1f8eae313c4e9807901352b06517874115810b0e16186b1037917f62fe88ce858706f43338549058633644998d1d921a241c4adc4ab121124ce49989458d0e2552499c9330d0e2e12499c68713090e5e1cb893312b625120dec54903792bce0d08af29a373364586847107dd03b614980ed053534664a684bf12f90a6619b8b430531345e04e80369a2705342544741885a1d02687c25f0461342e1008178801300dc01c80088e2310b43884c0980f2302428f84e8998f171c4428cc70c7933e627484ed0a42274a673c10d00c12ffe006811112432a0c03048f3921223cc490832d11712dc60da829a94f3171c5008061150631ea500c05b022201cc1034297852e23c21e2c7fd163620620dec3c516e206f46848706880b280433d41bd837a0f1433684048133026401b440596e20c9420284e4852f0cb448f41bd878a2dc414b81bd0b5e0fec3368d0e837b0f1433681bc8f771a2447d41bd94f20f145b88d0b052e04bc1d283c9078e0c94161805d0b3a13b408e843700261294296807b08e6159c33781bd052a0a743dd4a79878a2dc4685851d137928be2e282490b99225615282b711290f1614b83c50d8923e652b87c38d0230e22a1c1f711f201ca202ca7707920c9402e805f09da2a440098bfe878b1f0c14b8a2f0a860f142d7840507f610240978cf319b2148c6738cf9092e19d453c8d05999a2bba53cca830a4618bc60885c50b8e01cc0cb84e310ce08f4367809f03ca29e416a80de99f30f24192805d09da17143178c7a999f003c41448f9835205e246ec8f911ba0a9413e4c85801a295c42d800f0e920064640c5d9182d1f0e14b87c30d8931de0c2817898df03dc07d82d502d5302603b863d124d1f0e28784910f851c7e38f8698950718bc0fb85c6922b045c03847c3945e150c1e282970b5e0fec66c840519e6143c204812f09d2125c357862f0f86051c0a68c6e8f870d8c0078cce878b167436b8a830a660f1467d85c518120174315815118f51c663e18c488a8728bc14b85b70b620fec54183a50ad21c643e186750a851f0e36b85230d4e21bc2e382450ff91c6651782970b622a0c09783a50ad219d46248543990a0074640890f11621f0c46789150e32150c15a8a0d10212a0e36b8a7707920c9402f85cd0e0e08045ff4a2f852e04bc6738a83145d037606e8d0495071b1467388b31a22125c62785230a4214746788ca1150616bc20480dd18b2209407b80fb02560b545dc40dd835e0a4c14d82c901b92a0e31981b10acd28be14b85b707f610242d8812f1506343c33a8c4f1a26054463b8675145e33e421b809d00b600dc0cc8d1596462c6a689c5b707f6128463b4a8399b226cc24b8675077a313c6888cd919e218cc2b38b1b048a08fc0dd8073032a1b3c62c811115060182688c6af190e1392471cc9b11c5337647884bf11ed22ce16188b2990f11b44e94c7796d200746434a8384620e3463748b399b226ca1afc5ab1a190a5e14b8b7106be19b41e4832500ba139427687070b8a2a0c54842978ca60a5c1af83a50ad2171421383250a66168c33a8595003a245c48788b10f86233c48882b51165304610085c6963307ec2e64927821a045c6088060916719ec406ca0d16c90a9e1538a568eaf139468884ec85f714cc2d986150b890a5e6738296854f00345908bfd16c22dac3a48cdd16a10a5e35d8b19025e0d7c689829707f633642d584090c2e0e942b4860f0b8a0c1c192852309c619d424b832305b60a9c5e9813d01be317c04f8b570ec60bec3d442a785b6056c0b680fb017e203448b88c711fa24ac472832d054e1d5c63b874e901b2cd463f87ad0f56294452989f3101a243c45887c316ca2442406c7a505160cb449388b3101a2342608cb5700e12c66097835f1a260a5c2d589e10c2e1aec1838523139e171c19284e30cea125c1918c1118be2d5c0fb87db001a2c6414d4c1180b604f44338c1102d90bee3a387490e760bec5a8876e9a27165429989ce9a23054404d4d0f87920c9402e84ed086e12944d94d0d8cda0f1a685c4e51a1319b41924d078d1a245a682c00d16320cdc14d435f86be325a681c67518a534064c188a70982254a4dac9b519362332267cc0d099d33f608b800c99f714cc1e2845109c933de0c088e696e313fc53b435f852e0d7c1fd8cd90b56102409786bb16e133c6290852319a531ee006811c96e30c1c29189b30922313c04d8c590cea0b6c63d460f923226b446488ff125a0aac1968b7086bf1acc14b83fb19b213ac09783070a42148c14b83fb19b2334c0978569052e16ac1fd8cd90b4e19dc1d28491189e0ef43078073013a044414d8061048a0d7a307cb79053a25744cf87850f6619ec44d45a78cea26ca275ca4f13590b9e4a784bf12fd0a5e29983c508a2139413bc51d190504be2a4812f09220a5c67884eb0d5a0e7c307812f08a20f2c2d385ad04ee0b9c02d86630a150b9e4f18c6884ef) (ReplayFast.packedGroup 6 0x33e6312826704a10f3e4a083cf12cd301e3358c0699e30d441a7800e998f0bd41288119001d32d621783a30b8a11c44664caf978608140bc842d0b8e093431e4cad92fe12d44b04ca387b60e8a650c4e909ca044c2118060980f301c3624c998ce20e7264bc9a3157e26a2646c11b142e2ec417784ef182a04ec224850a990b2ec4003c00705dd27664ec8074896712cc4b24b61801a2d82587cc7d161d31c643184a098db31f4633c61b15451f9e0088b430fcd319621686190b89301e33885a119d216841ce4a158852004224ec05f0939152617782f3048e08220dec22b065104be008811909dd006600c8663180d00660de8549003211440978b891429050e42088871332231c0a1898e980f06f42a4812f0a1d2efe5b0800f19692d3e1138250962f16dc3674b05927613244bf4a0d807600dc25349379292132c49845b784360bc2097c67d025e16dc28e81bd160a31c425f8c5311c71a244bf4711897a24fa0a1c14311f916de4d981bd89220062097c12f0032137451785b7136604bc00c84dd145e1c44008852309fe1b1400c84dd139d04be00c812f037a114463287bb89be2ec460a460783f20bd22dbc51b0a3e0042267c2f705d90ee62cc8396873f086c5068060803319f400c42fb86520bb200cc019073e139400c839f05f624dc161866d18e6325a1cec719162d0bee49b866d18e600641cf89370cda152433782c30e0e0e7400b812f074a0bec02f83b3077216bc5828b4f061e133c4d089af131e24fc4d389830ba6181c23e44cf8a1a16dc2d785691366146c00881b10ace180c2678c8d11c61eec33d87ab0d121f146038928969f0bb455bc209048a09242b343cb91aa060445b42fb80320e7c2768113126e19b4383812f00c20c5c17d43b980320f2c1dc839f058632621e5c019073e24dc2a4866f05860e942b4866d0d820f2c2d58ab6926f006449b851d195e26ca506c1f51a1d0bee17d82ec926f00641cf82c318d123b647e83331255168e2d1821a901b06bc12847c39a0626ba38cc4bf098624da2d1c3b90ced0bee0fa8ca285871c1c3a08a2f0021078e1318988803319f40f182fb037a04bc00c8549058616bc1fd85a311da111c10b8b01101a1d5469145a385f60b0c0f180190e82168c46686a70b89168e09781bd141a0062161c1bd03c61f0c16185a3088e13b417486530b950b0e3e1812f037a078c00c8b010a920bec16185690e312c065e184e311651c661d288ed088e085c58086170eaa171c38c81fd061a0182580c8ed09c60bd40fe8061061a1b223e1c54903c606f409784771602168c2d5805d00be111c1e38bad0e0e19b4039877b00ea34843e14b0185f6152400c81e3037a0b0c09785691602319c22389ce96030e9458087550d761c62580cd33088e307a406c8ed09c622cc17a81fd0406018409b8847101a330a506c4e305dd23b627682e90b9920360aa809e8eab148c08d87f7198500660f182fb037a0b0c09783a509ca13a46128b4f088e10b40fe854917121d542d182ed03fa046450b830b0456331c08c8bbf19b2003c5b0885b16d6037400c88ed190a28344e247558a920b0c0f181bd184a07f4274811909ca10b417d812f074a15a41768a17061608ac38c8a891646003a38cc76f0ec61d243aa874719660604406435f8c2e1aba0f1c1e30a9232841af8718931306a41284719994206f44c48b4b09da044c38382fb195a1c642a482c3025e15a42d98cf10cda0bb4580819118d933c61d28317061e01841de8ab796a631e465987ad14a21a244c588e1156e230a650ccad18d1262665681bd0e3204bc3b581f905da0c5c65046c79336267c4c441e38a9232b40de8719058604bc3638b4b0e0e31a40f1866d05da2c043e48c6d98da324a0f1c1bd025e0b0c17d85490e3232b43638b4b09da044c00985af0e0e31a418b8061077a02f418782e907f616c40b58cf11366146c252800f10be06a44dd81e3192533c60d5829303c605e2363c6c70ed532b638c8549037a04bc67c8119195a33c42d5853313be003c31281ff035209941284cf1995a06f438c854905f60b0c09785690b660fec66c8d090d6633e408982e1074a33c431281ff05da0bdc35d832904c209440da86371a1b1a0c6954d09825e3442656c1bd0e32152417d812f0b6216bc1fd8cd919f204646888521001e06a408989b3077a01840c28d2699430c2c364476b89ca13a4223811300c11c660de8cad16962eb43b58d2f1a510bee0de812f19421b5c505854905f61c64102800f17eb046417a42fb8b2a165c17d47198a9206f416185690e322fd42ce8d0c97eb0e945fa8d0917592d3e272844718cd1c6665087190a9206f45a7859d0a6634ce5d68846969f328438c8549037a282c16183a50ad22d3c423811b175a330c1928155092e027a5a7ca170ede1d8c00c87470e921dec15a8b4f10211c6636b812f0e32189c1fd8b0d07d934ae4d0898b11c2230c47d818105892fd63b787630e921d1c0c082b517ea1502650c1bd025e34ac627811902363284698c66d18d11b1e0fc82ed062e0c2c3634ca19a2214742908ca11a5e003c31983c49a5f14740398cf09a5715240de82c307920f1c192805f0b3a2eb438384e5033231cc6958c6d1a5b324c0db800e9a571dac694c6890ed9349e0fc817899ef33dc4644b4f8bb22d3c3d64cef9322))) (q (q (ReplayFast.packedGroup 6 0x2b043a0842718122d845878d068b932fbc28189e3063e09a46a78d068113322404485c880fb17cc3ec850502ce03fc07e80b7025a01f22e4c97d0cda1f2a190c30f063e0c8421384ed0eae10dc07d408999120224471866d097e1cc2071c20517550226603801b0b5e322465c8d59180e006c2d885af191232e416a80410112038c2f987d902ce03fc07e80b7025a26cc03eca45090a13b4274832500f9038e0448d5b180e006c2d885af191232e40208d450ad200643368cb515821d0437e8427081a0f341f987cd181227a43d9867b01c6348c55680d3070e0772071c2d5097e038c46d8ba1054a31f45bc873c8113301c00d85b1191232e427f850313c617d41348d4b003226cc6ad8c07003616c42d78cb9008235142b48bef011219ec0718d23155a034c2e48b3e81c70b5402080e3097e1dc446d80cd054a03f439e87970b9305946a040898f5a1ecc52889e90f9a02241e685c90909357608d80749ab7006c4c08c889ab30c7c0278503084e00646aac45708fe23324c0c9810cda354e25f89509aa308ac11381e4811315a4304819d011135163378c889973006c3664cb7890a1032655c2b91a79257e4be84b512bd322600d86c48db31b644be4c4796ee12625c5c1a9188d2da63e481e496330a9414547c3840a05e21bfc68112cd006e5c5801b135e0dfc2d58cb686ff006c1bf891b0f8600721bfcc070b66006c4658b19132626744d785691912356c33a88e906fe0ad443e8cc30cf6174410d87b3003227a46a88b690a36147c6a94c89980e006c46589b1132626bc4978c8905761eb45298c530cea23a43f9c3050fe52c666ac86c1003626bc4c38d610036356c58c8cab12352c6600d8d59180e357458c8d4506fe16ac65c4d45942e355456d821b0eda17a46a24b199aba006c6ac8c07135e357c4ab8c15130e2c641bf8d618b562cf258cc30b0bd607f45d18b1905e5357e00d8aea9abb19d46ad4c5d832605d462e4d5b80362d4a6acc6c91717006c4c3866d171626ba6abc19b18ad2c66270811b16321db26aaca1715b61db4102847705e6053c08989f7153d354e54f8c390eda080c5ef4ce98a8228ec0374ce39756044c123c24705dd33260fa82ec988700445d04b3193ee186c59842cf859e06340f2401b803619b4674401b803633225dbca8918861dbc2f589f7085e30545db401b80361a046714d51885e2814089850109d935362138d4c9a8321ac653401b803616ac340894099d3006c2d58d4119d1050e2f581429a9f07f45ef8d4b0edd0c5e18b84ee9a9b197422b4c3380ea10ca54fcc65153e003a429c01718651ea63d48853153f186c6084a05885e0e8c54f8a0499bf1a1c48648d38cf6337c4694d4b830a07ec1184d49885e0ae2482c6871209351e08b8c6518f535162138bc29a87109c09c80609a83006c69fc5ab073922d664688b50019317613584270b992e8e2178c6518da04ba4f2c061178204e4142443f822613ba135cc5d00c1050e188826b03fa0634118401b8cae006c63c843f0cda10fc360801b0286341a476c66f11c90c6626088a68287301c2d9801b087e00645d1869505c219bc47288ed02860c640ab834f18ca2d82476c01b087e301c2d98019174619bc47282e10d2a050c4f283188287231c401898f030224ac4a9899911fa23b40a181a116761ccc529848d04fd310e5448c430edd27961a8834f16c210b430c89e50b9534e608d8c8d148a0bd428f820300191bce5e18477084e086a21fc01b19910c5e5e1811b0edd006e21f8c070b66006c3798cc31a7e13fc33783171a7134fe603843f0d02264269ecc1518492fbe2178ca2887f1bcc336843f11471a044cd46d9899a228a21fc01b0de618fc2b48bef06d21a3434087ff1116232433a88e719ee0ad443e867b0f5a29445298b65183609fc13d843f024e1b6269dc21b183d2fbe2dc86810ffe222c464892d0cea239c67b8bee998717a42138483077a13f422b4b9390e6273e266884c9073020c04283788de73464603801b0de62e4c41c4317842e179c3298c1f18ca273c5878317178e30442178cc30e9134e600e890e972733fc34a85b90c7e34dc43487e30cde23541e58b9317df21f415d8bef0f5a2944529827b02fe2d94181843f009934de25f8ab4983b116c2a94ba38bce109c241850308ad2c76213848308ad0c6660f8b1d06312e3e4fd87be956b1a345d14799963a278a3cbc8f7167e2282379c681184d184643484bf10e517865e08c1e8883110429e4033806600c42ab43178bce0cd40fe831713f62f7c3a4847718ca31b4179814f001d0cd64f18c24842b109c22b401b80361a2433a82e6833b15a41d28ab50031006e603863f0ad231a434a868910fe20ec3fa898b132a2384461866d129e006c36089288037060415a867b0f5a29442a0887d087e1ecc4f486e100361edc3728a53033a18443cb8335042a17843cc87d10de51e5e15a86f70f2e306c2f0419d83020ad433d87ad14a215041d487b313d2294c43e819d02fe30745c7827e97bb06045ee4d3587b600ea699c91f097e2492697c4ef026217c2694c0cb006d33fe67f88b6993304c427748ef8b4a3262469c8d30992236c15288f691a7234c15288ee9a47235415288f08a8f151c00c49ed861627b2476c8ed135d344660a84e89a1f044c1944d09874601ca681ccc3142d) (ReplayFast.packedGroup 6 0x6160a4815301f9050e6488143030a006c156862f0ca51976274814d0945194e19089b30bc31f7c25145bb921a12fc48342ad800e050c156459f884e2822156c6cf0b5e16c400d86af06960d3415685599686128a0c2c18519210e062518cd9086e0f6c3a94349875613a20efc34b0d5d061600d80070b6216bc0a186cf030a0ab40ef42bf84d20e4a0efc1850d5e18bc66882bf15b613a45f183f3022e043437e84270b7a170c03880610032077c63b42bf8d5e18bc6688c1509fa09a4242880905aa01040b280ff0726124c1178221081a27ec1f941df83be1032156c6cf069a0d241c083870971061624585690946167c66c8bef079a100c2d98b0d0c0618bc5a180d101aa03640a68a0d09d213bc68881fb030a13c42de826904620bdc1c48d51033615643e0871f1336264415f88ff055a315a2acc78f0ab21b622d9c34b03e22d0a2d0c0411541050e00381430bf600642d785b10036168453a86af08ce11c420680411011168603c86cf06920e041c38a7509732e0440443ab813612620a1c007003618b42168143054e20521afc0070d9d0a9e22a84e4828710b400d862d0b8901b60a18998800f0a9c003806d12a6260c2d08710863b0d5c6468070862f051c0958c7a860f112427742a7800e16841ce806d8ce2001e00d86b3000e006c03682a715de32f432b8c6c85ff2bbc3128355176e1eec3aa42a780360a9c18342e3885a097464c89e0858710b465542a78036001c03689ad06aa0d5c5b08657054e1a0c4d042a7885a2e8c18b406d80361acc036425d93ee3192105cb0d1365050e57988fc80db3304003c01b0d76006c036851d0d66001c656851d0d06293a036c01b0ca6050c036820b0cea26cc50e8b0d09460d5453a8b42841701b42d5801b0286194c35980070ad230a412e8cb30f6627a410586831336239c47f88c9155e16ec43e425d9346238411ac929060a34aa119c6750739085663884e480db006c359806d000e139443184a1042a2c12036c39d0ca6006c3598143000e01b464142158d0612e2105c683132101b660a801b143a2c34614832b06aa19d43f38459041e15a44da867b0f5a1eac3db8a5113e61b940368683158e23fa036c98b132a268c470887f10761fd4494897f127623ec61f83ab1676069403641f798f600443a941f18a3a2e720a1c01b0d663244003c657000d04261aa8a8900e5001e00d86bb000d038e0068bfd16d62c843a482ff16a1001e00d82a704ee050c32e80190036185c0038adb13c213a410a85e0800f15a40a182a7000e006c46987b313d21eb452985b3038e1acc19182330032185c31f84d10a0230541078b5703ee0b0c105899b125a2464473898505f20acc5438a0502f6038c18e809103e20c1c09f87b70dca1eac4f987ad0e060cac1ad837506ee0b8c47f823502be0424526825c8417006c3598143054e082c2648cde85873194006801101c507de1198c150ad2050c15380070036234c3d68a530d660c8c0fb817b06be0d644da82c3125a246454288e68587294466d853f0d0e1a5c46782c511d50a9e00d86b3000e050c19182330032185c2d582c30a42148c54f819500a608dc1538cc300e607dc03080b3093107de0fb831c858708cc66181430036185c1618adb13c213a42f0c927153e29e216fca0102390b0e00d83070466305400d86b3000e050c19185ab0c2e2d5c0ca831d03ee15a465987ab13e62cdc19581d901c63194006835b02a6183c2518cdf096a22e20a1c01b0d6608cc0a185ab04ee185c5cf8d3c84d712d43e341438466001c00d856919662cdc0a187ad182a30945298755046e278429187a9153e1d8c3a487470fe61dea11bc42f058508ce00d86b3000e19da0a1c01b0c2e2e7a003c6750cae001a044c34b19f1001e0a1805b0036185c2e3808910a601740038233153e148c49384e88467280463984e8828734fc00d86170032001c2d98b1d00c22d5c04486b318ca1714541842f0286038e071877a8287351c006852309d1038e343873a8113001c00d86170112017402d81130bc209ac3fb83570b8a0814681842f046d022600380e302860222071c0191a9a0182044c0070032006c30b85b3163a01845e08b5703fa02245c7801b0c2e2d5c0fe8311011227ec119400780361acc35d800712aa006c343890705be0174098813b183e1fdc63280e306ae004400687be85bf12746904007800e1c62105c9051281022e0668036800f127400d86170b56001c3cb8771027204ec63285c70b8a022c26e828505be0c1c1058bfa8f2f16ac24e801b18ba1dc402e81310276279452e82de8ee31274690801a800f16ac24e801b0c2e001c2e385c51a42022c26e813902760a1418382c118fa19fc25189b2800f127400d861718da31942e385c51a42081426e842f09c204e40038741116a0d5c5df47418a3a283406684a28e7b12fc336895680373224336801b16a517d605280208037301c644801b131e25ec25f866d1295006e644866d003517ce29f80210a79006e00d8d010036322433683218f72131c19045c9899a131c4a44321897e2282044c1fd17bd006e044801b18f101f612281770389006e00d89bd1911006e603801b0b6216bc6448cb905aa010403e8c07003616bc04485b1191232e416a804100321724190801b180e16c42d78c891972022400c85c917de)) (q (ReplayFast.packedGroup 6 0x128c53a88b501b524161178328895b08bc256486381a629c23f9cb3f14220d3c3f947c78cc61b2a0c7c18f0d721f1c4b4818f0d7e0dfa3e3c18f0d72063c35f886315f5063e334818e863b04240078c8f063912b630084ad144915265e08061022615223b6cbad0ed91e7619b8b4315ca1e723a9cbb104110956197825506f1063e3328663031d16d61ab831c8213042408d87f6863b046445980770a460c741c1c42f025d04263178203021210bc2e743818a421bd4216862d13be13bc24e84ad05d6172a0c7c35f07061b2c1c187530702063c5d28683095625821c0c75307022e9434185b50956258447187c690b72654471885a8ea70e0c1c08683129e238c3a9818f93c2063c477c49d09591d4e2da875291c70d543178aa28b6b148c45a443f84262ec454e809e8707198c35b838306fe198c35b83830d0216d212ec42d087e0972469c3830d020d7a465cc6d0bd627dc61287af19c522e63a987d3988612ac3e3413582d604d467143c3925e240414f83051326267446583c30fa6174463648b580ee046427484ef08921ebc24e850b05e604e43ef88b50866005c10448b5885e081403848a58d0223fa446c1ef03d608fc0e2486389561a5a2dac5b512a90e061c089b2805b00b45e64753801a004443143819a3a22341c0868d0ea51d2e302874a8ecb0034008800f0ec916d62558984870316d444686b1070122362da866312a9218e00787be90a7179463e45b58d2a1a1c2da890c909717744e6482d808231ba404c2af17911f5e3eb81968fe7147c65347df823622d22a2c29f0a8912e625c89b8873700d41cd47d78f9220b239cc5c10e7118d6292863485c7148417147cd8926347a3e5c05b166104263178108859f09a416741d983b22b6a3dcc279193510ae03d842a8f5319d446f4797845e2ef23c9c2d511191dee041808506f5084630682110aa91dc630589ca8ec706942aa47558bca31923a9c9690956261a3a5c5d308f91d062098415176a11c439dc20d0d5d0b7e00680110aea0b7c02e8449023a13a2258c4b10db30104287879308291a5e4c28681130d197642589190d1a26c22dac95b128a241a2d9c9110d0e266a2d7c8e3130d161e00a82df09dd0cb619689088a97250c4ab847d130d151e4b084ab12fd15163eb8b3a82672d0c0068132895b1154300441780e201d403981f6873700ec03a8cb687032e144c2435f85022612196c4ab12190bf64a084bd1309083e0b9803883e307c425141438cfa050a0f8c4a110c6070a0b7c2a111c9050e0a1816f0d2d070e27288a509dd05be0b7866b02de001c00d81f105fa16d4107862f0c5a151c2a581c285fb006c0a181f10c5a18bc0b785a50ce224fc4a984ad0ce2169439d41f182de001c33881f10b6a161c107c671136507c60a1816f0ce2254c1af801b0b4a24fc25685450b6505be0b7801b0d6a0e020b7c1430d2e0d7c337839b06be050c0f8801b0c5e18b45b0892b1332263c00385b1122e269c472865d12ca2b3449588e505f218bc3168b61027e180c44388410ff615a427484e5178e105c086814d084e05bc0ee806111fa326c107866d065a1b644a985af07a6299c2a983a9075e1e340028a5305fa1bba1cdc35f0cde0e6a20bcadb122a13a21cdc35f028607c400d862f0c5a2d844958999000e16c44d388e50cba259448b892b11ca0be44c785db0bba18bc3168b61027e180c44388410ff615a45668adb09d213945e38117029a105c3b7816f03ba23f464d832d0cda254c2d786d907a6154c3c68a5300de0bf429d86ef0736001236cc255034a0dd42aa8a230e9519760a189170cba128c06884ff01b2229c4c1895311fa0cb452a469793421a4448b45f5815217d20f8c143122e07c434889a083e3006c1c086b503e116be06180a5148507c61c0866f0286006c2d789e1070213a449589170d2e23f41968adb0cda254c4c1898f110e21044728c9b05f2295445389b30ad207c42518741182202fc21b85d10516048c3998a5114a614f429f85f504f91a5e36c874916c116be34e83818286330216fc46d0865050e0a1866b000e0b7c34b85af02860e0427484e508da1d4c4de4381800e0b7c34b85af0286006c27f85030a0a26cc3a383808d2f001c2d782df0286006c33686af0d6a1a7427484e50d2e08344d98753894610dc02e84a107b610ca34bc01b02861a7433680070b5e1d244d98a8d0d2d083603c820c8e930d6435741f183e22c3236cc35b0d5d110603c80150852047427742df80360b7c317862d028619b422089b30d2f128c32e8b4288831a740a142df8286006c357869d0d362df42748adb13c22f1c2e3842717fe304416f443d887a11020c7c62d031d050e0a1800700361b6434b86710a961d242da87530c722c8c4d984a30e3200dc1ed8cd88ea719c43a389b28e9323bc0a1474788e228f238cc09d15ba13bc22484e88d2f1b640a18547003618b431787190b4a1a5c2a589b303872fbc2518b43029a035406c803709de070c2e181788e771cec3f3849d0cb91cee00d87e703e2346c2178adb1a5e214a36cc0070d2e1cec36c89b28e77006c38c869713661c7e1ef8cd88b0f1b641ef87930b0d1c6634b839c8e0730445ff80728db3006c2d986ce8a8b10b42a285c48b672c342d984a28d2f19c40a14653885a0ae2193c42d10290ab63f58221064d) (ReplayFast.packedGroup 6 0x16f45448a0c8963002412684b1098a199437986bf18d117be1f389d6898b093435f84c518d1143e1ee8396898b12c4004824d0d7e131447783b90c79131635f858d0c7a17bc69d44b1849a002450b84b10be21b6466284e500f611b427d841f08d22a642cd821b17b6159a258c24d0d7e285c00484e509d204642878b1f0e52331421986691a5a017c33281990b3612c426247298596328418582ec8a1f093450b800915b630941858477007200ec40c80730aca20741cb424d801209345e88009049a198c64686650a1e1ca447787db0faa19a445a87af15662c7a3eac49d198a31041d184490a162adc3ea47db991a010c5058011001e2832394cbd1142e13a43348663022604643948b1f05960bb40de8d2d0f333104250472989d2044c08c84e5142e2b6c2138a0d183e06f4696424d849a01ec03c866500120e5c2cc83e1109e119c3948663191a1e6400b8a7717c91e6628789d88e53093400483970b321be627d84e48a8b09642a246f38dae1e6447746d980f601e450a84e48be3285c3148adb151201d2126c6650012198c3348c8d116a0e5c2cc85f111de1ebc31e82ed163e09340ff8b5e8be300241cb8599190a044c3318669116a32342f88b1f049a0b2c1ee803b05da06f440b463d991a010c5058011001e00ec2d4424d8aca157c126863a8be33234004804315b60e5c2cc85a900762a24315800e8b5330f41e2457d8c7632722b7c561036e05dc5fa8c188a971594442855e898b166c1f689e7098913ee23684690abd132e2b084710ac913161f680390ac911f608c8153190910a6234840a8787331c17682f5044e343a1c1ccc900c10cf6111890505e50b662f28c6c8597285c0ff81f5194201ca163c1fd0be217320c7c8a51201010e0218119191a22cc038404380ee01e41c14009831e002435b8042848f01e445a40098012091a14cc05d00b6180212ec7f5107621fc37c404d8fda20cc43b86f880130b1c634804d0d86063c12e82c700120134165851b0a3e0a64334866511f20cfc1018aa31a76221402f842703321734649845317de327a165c4a109460f7c1ed82cb040a316c334866511f20cfc4978aa313da066459142cb941a026469c833f0fbd097602686c304b90a6628f851b1a720cfc006425d858e1994026818f15f60a6412e82c78d7e0132004c669009a1afc634818f05b2147c28d8665009a1afc16b8169001219e416385ad0d861a5c47c833f04c6080c55182ed1a760bd444282f7071a109c4ff81e7112223340bd885f0ba212941e682cb09f61a643e08783067a1a044ce433d8d0226ac52389928597266c4d88c2313522e0c16542c7831e0b64332804d0d7e05a436182998a3e146c34b88f9058e0cfc551829916010b6602686bf067a0b64634433d8cca063c02686bf001216b453a86c309461b6442f8c8506820cfc47c42d9809a1afc361825d8cca01340c7825d122a08145e186f30b8e10b419f863c8597239c47f88a905462ac2163c69711f20cfc1018d39108e10bc4fd85cf0533174430182990d0226ac2a58992853326444d4847d128109760c7850f009a08544778cb5108e34e408d8341067e29143f34009809a0cf435f818f058e298406c82930012146c14c8885154631a2004c009009a0cf435f82c7052631a469d805f084e309422a8bc30fb500260c7804d058e298406c833d106a0a4c4ca895b17e60cdc004842907ca13bc27281130d7e142c227845108ea1f84361857c809b0134123c6630cb9058613280bd835e07b2026c7c7031e02f433187e90cd2199412381610a36147c12e804d18d109761e189b0809b16e4170863f0d0224b4394804c82c3198c334818f02c21f1c2b78c68848f198c33487c702c2063c63482cb12c215ba0bfc24705e501364aa899b0ffe239c49688c9111623fc31b899103420ebc5e5873314a2294c50f87d102fe01320b0c0bd0f8e063c33187e90cd2199416c8c6905c2058412e851b0a3e13141e1c3c318711316170868102c10b6633187c718d219a4331818f04ba2584165c34f18cd05864aa899112820eb431b40bd8f8e063c0b082d912ae261c26282cb0b5222ac28d851f0179131616c898712ae063c3e38161099622aa16cc4c50267198c63440bd8cd20b64020813304ca04d44448af501fe09140668c61017916a63318669121229d425084a305b222d41ed80cd168627f413281a9111113160c787c702c2198c26589b90d0213122b7c8cb14ea128c45a8b428997198c33482d90082132c4658a75116a04ca265c0410a36147c0998c6704ca1ef444442cb859626544e6895b14ea03645a144c5959225520b0c1610cd213143e386bd18d216a435e818f0cf21fa412e851b0a3e2c1c45184cb05b22262265c681184624b447f894114ae15bc1d68c670406099463687bd13ee079c5d5817b05ee33a212ec8cb04b913160c787f3126e063c3f984cb098a22824e6c4a3132b0b2c4ad896084bb097445a87e68fe70b2c43187f292771284251893b07be265244cc9b90997132c49884c11131132e25e84ca93731a044c249b5882610442268484932b217c3f7c4ef0fde13a2484c4a314ea1c6448449618a36147c67a495b869e2aa24a1c29f051524ee25084a30742217c277492f995e2c3c494c22b0331245647784e909ca046421687390fcd244611681989213))))) (q (q (q (ReplayFast.packedGroup 6 0x89c5ef4533850e30a45d886250c4604643ce42e386fa2ea216fc23f04ee085435f42098a42148c161835502fe046c17782ed09c6342410442c3801e07fc64782ec84ef199c13b423f8d7e08fc16f82e30a3a312416186270a6614044fb8c7d173a1ff2299c2e31892076431384e509d21f54213814f0cae1c0c3fe42df847e1afc28e87dc8587189c28e83c7058628743fe423f8ce21afc28e823f0c3a2c3416f80770a1e165c39f42df8d7e0b7c11f861d0a6613f435d855b0a3a01ec1f584c5186a12da2adcb0d0f7a14742ad85668a6708fc16f86bf0c3a2c3428e84e509d214cc3f342df847e1afc30e851d078e28743d34117822e1fba11fc23f0d7e0b7c28e86310942156e1f4841f8afa128a16fc6bf05be14745e8851d0a1e1594586423f8d7e0b7c28e83c7047e156c3188247083e30542d483570232181c3cc45a98c6217bc1eb85a8883f13a42f88119083d156e28e83c70cce28745748c1909fe1be216fc6bf0a3a0b7c2ad84ff0cce1afc28e87c7161a1b3c1a687a797a21ff22adc55b09410b7e35f851d09ca13a429987e10f4e1fb4318855b1a260b7a3f6c51d09d22c343f3c14f07551f8628e84e909ca199c1e38a1702322854506866d001e18c457447dd8fba1f7e3138c490cce305427f86530f8e1b3c1a687fc8fbb312431389e109d21e9c0a787fc8fb71abc26285648a1f01e428747d589ca13ec3ea41d784d20e4c0eb82308fab13a40a785648e7f01e40a7835b0fde13bc00b83a10e7d1f1e5f487af86961b3a3d3c66717d21e961a587538cda1b3a39dca53161220044c845ff8032313c2ff811c8e531a1c481890f1162202446745df8c66177a379c5210a461ff211ac23519c117be2f780108dcf0d543dd46cb982a13f427f84df03ea2c5a11fc3c719f614cc11f812e846b1a0c11a46bf8cce320a31ec16515b1175e4d0898f0bae26b22a6c9910a9a2372315c6670d9d18863d288ea8afb070c21987ef00ba10da2b7c15f06ed143e357814f0fde13bc1d0855e898b18c439d443f860a10fa25bc575142a131461944b1976a26d2256c8050535121e29085230021113e182819f053e2722224c5210c5a0b0a220c00d002200d221fc9c9033d0ee64c288a9096e259a193c629064d0e5e2178574837318ac2e7413189de13940988440807306e401c852306ae12c201cc1b9001200e428e83b9037200e42908009083e0e5c00683550d95107e0078c8f0c6615ba1cbc1b9007214741cb81b90072148400483e70d4e30621f3c63300e60f742af4039837200241e383e70cfa00e21f3c00903720f1c009811b142e0034277842d083e1ac422743c786aa2fa201cc039001e00240dc86310abe0fac31040398372002401c823f0aca2fa4008423f8c620f9c2af41b9887e1b0c0dc823f0a3e10fc35f88d2847f00240dc843f047e1afc33e863b0aca152c29683e91a7227f433284ad001d08fe21f86bf0cfa08fa16bc4e3084616da11fc009037218ec2b28b1f060e08fc2a5843f0cd2112400b8d2d036e0bd4176866509be138c10d85fb12520b5c0f68a93078e121c22b4449801206e431d8565163e0c1c532857c887f06e400487c70b261af431d843f002e29f4007811902ae084c45986690f5e187c54a443f801206e43e385930c761af4334863d0c2a2d1c1268c5f0226112428f843f0a1e00e236cc92d066623fa224c5650892306231ec00903721f1c31e80770232055c265463d8b2618ec2b2863d00720034365c30714c918f62c9863b002a15f231dc46f08e6157a256ca0b0c56080c2e784e3095a05fa2bec52d1882152a21fc15502ae10fa265c75305e9112631582030b9e2994217803a847f090c11f8560860f09141248560849b07f42f585c6848f046c1838a16837300241238593049a15f453e844900f2132c0dc86c306c915762ae86608c3f01743d3457d8012091c2c984490c3e13ec2af84ef07ce3572224c2470d7a093400485930aca0d04224444f893a142c104813b17bd091e3318247089e31a2262c46d08d22a62227c0090cca1b5c21688ef09c90c1e1838ace848f0934123844f06820cfc007444f8cc60024227858d0b36091c2628017001219a42248d2d0332017c24e8a96898b0024227858d0b36091c33180090cd211240078d2d1222282a227c24d0cc600242b283410d95112633488b4848f0934004824706820cfc2b2863b163d091e00482470b3218ec12684c50892046408d87bd0ace31041cb4449801219a412682470c76131433184ef09d2112424e87af08661f741d0844f0af918ee00485990b1a198c126863d02360bac31d8adb11de27ea31ec0090b321634331824d09de13a4224842f11de142c63e81390fbe18ee5068396848f198c12680090aca19a412345658a961ef43738560898b093c31d444f8496159a126c009049a164c2b28a6f098a1b0c2274565849a00242c9856500f201ec30f8621909e0e5a2b2c6c30012164c22784c594fa003c258c1191909113e35e8c8d0012164c26280390be212c41d0812f09de188408985610a1608fc22a844f0cc100e601c803b0ac917c627284e90232152c1d0803a898b323431e861513ee20640898a3e89631af424e80090b2615942af8621110a082408c86690f5e0bc2126c00909622f4412686bf096219946348c8d00121f6c47784e515b6) (q (ReplayFast.packedGroup 6 0x16c401640df878219b405f83bd090a037c4ae83a51982265c410895f033a2f34020838f18fe302c3d684b514a2258c6408966833b06743c287b30cf60a9447f868711d5088e0208bcc828f051c0fd86010452088c128819b036206ec1c7ccc1166a0d3433d895d0af60e262c188c4869b1eb43d58a5313e60a3431088fe83f7006418385c6828f1ef42b28b890acd00d609881e3077a0ed41e083a50176199c01a834d132e0f143368491092e077c27284e907ae16d4038839b178e051c0a68cc103f61abc25186030b7a1b3c41280f915720b2c14e8389071e31fc11887ad0f6605ec5288a5313d216cc1fd85fd144e22b21fdc99116ca23221ebcb611686003c2518828878b11241eb439b99ce34421a6c131077a0ed41e080bb0fbe312431389e1178e15945c483c4806b199c28e88250cce02ec0f183a502620f041da82450cda0d3424b89970a46148428e83bd073612c401a8041001e080431785c70ba218041168cc11a1606d463f87ad14a216cc60b8cdb16e50e6e1de83b5078200642d88601045a016c2a18b431059014e2918521001e18bc029434d8a421474084831d10522bba122c5230a42189c1e286f310320fec53d41e38cea078a0fcc5531335078e05d824503c61f7c27f84fd182a04c41cd849503f200542678143069a18b4242800d081624e41f9434d8176199c3a986af0ca60d3400641f98cce02ec12281e30fbe19c44cb839b09fe13f409881f902860f5c242840b079a139c5f78a0d0946003c06c80d10b0e180c2598cc1073e19ea273c1e3017609143ef84fd09fe0e6c0fc814302620f5c242840b079a10543338671132e30541f983971a92180c36784b3104a010455c8c7f1981133e22485b5001912ce3d989e90aa616ca1ebc079085a15d20fcc0bb0262112418e85b503f10e6e05d866703bd0dae3d786ae85bb0b740f341e38cea09142748c47026213a433684e50dfa02ec2138adb13c2078c24c839b016e0c7421b87dd0946050c1f9840a83bf18bc0ef42458ce214841b584fd090a147405d81310cce0f5c02986270c5e121c12243d78cce1474412437d8f7226dc472436b86fa0dac28e80bb0262199c33883d71049108e0d788570d9d0f5e24c8757085e1bf4122439f912a2c44449437d8176189c379836b0a46148428e8667104a078c24c837d016e10bc213881900c20804608822d102d0dae33685230a42147405d866702120c74577848716fd09de23483a10fdd02ee05d827685970b5450d40bb8cea02ea11fc355199101661658058817719c405d41f980220e6a05dc667084602ec098866706d6305427e84ff09222ba425983d7047e0d4c64686cf043608545d4863903f2276211fc667026202ec11f893b104908fe09880bb06d613f4248866709fe2ba460a84b307ae08fc1cf863887af18c424283d689670d5c08c8bb088e329d4412423f88e2119c11f412f89c204640978cce873f04c41b584f10a0213f427f8667132e01ec2428c1503ea0d5427385fb09660e7c3e084cf0d310e7e3c186df0cf632c44db839f0a7d12ce4d488e711fe266c25982a517b10e7e0bd839e8967139c677899b0b42325a1b5c0bb0cce1394274866d15d2321c62380bb09d20464333866d15d213942368885190e1bf450b813109320f5c4cb8639151e0dac07682f70d9e0c2c6508073164605ec244868311c20b1447d448991ce0b1447f43d7878e0f5c0078441081902ee33886670176108e4d0866d0cce32ea05dc6a701750fbe42d8683133502ee05d84ff0a42148c1f7800d0dce32421f7c5230a4214741f783ff890e333a1f7c0bb09fe0fbc64843f1896a22f21f7c66706aa1b2a1c1c3a115f90df63ab849885af0f741d140bb817609de3368c90848b2bf411fc40b081a01042d840bb8a46148428e80bb090e333205dc6750b520d5405d821b042b338c1c140bb86aa199c28e8131077a02ec276842305ea07fc0398209904a078e058849881770d542d4805f0fae04c41de8667042a265c33684e7047e148c290851d09c6046c05d83a3041201cc17b82e91a4a078c6868cee81770ef422b805d09ce0ffc549849901762574410887d048a0bb41c4827712b60b5a122c4e7048a08f40f482d799de1a0c461427787120e345e942158cda0d5429185210a3a04c433386cf04ee0b5c219821b04290b5e367805f0fae34b4039811b14ca05fc1228389071a0df412283070ace100c66b4277876a0f742b383a3048a0b5a11fc66d0bf508565d682c300e504c633383f102621acc4d6862b113504c633383f10c56245c09884ff197d04c611f8667026201e413b821507de320a098c62b0966122409844b38cce0fc449f898316c2156c25941df83be1d4a315c3f1042a199c08484490cda17c62da8b6087e30fc42f884890d7d181e56d84e509d2109c08689f7124d17c610a82770bdf185c1268d3c8b0f2c341a686ce891309dc11f81f087e309dc11f858703e21afa1f7cadb09d20fbc0a68a32826309dc10a823f13c210b409884fd07e2122467945878b0e09dc10a866d0b520d0c0218449188613243b245a98cda18aa2c3c6671906156e10a862f0cce1e9458642df8b96087433042158cce0b7c4d08cbb04ee08fc33384ff042a320a16fc2df0d062c1216fc2df09fe3392299c3530a65089e08d82470b0e13bc2308661043a) (ReplayFast.packedGroup 6 0x35243e585cb15de0cdc52b8441059a08740f480e2816f199c29185210a3a334c28e80190cce02dc41240db82222db205bc02d093202dc4fb8a831a41026e290851d0cce00b400c86b305fe042418e84cf090e20a200cc675005a1aec098809b077a0ed41e08019005a1acc33381170f9a037430e8c870c4a188c27284ef03860c5c2808c7b01be036c3568417025e04740d5829a825f010407b40dd822e04c404d83bd0cce0064097850101ba04743a486af0d5a077a06ec09b025e140408b87cd02620ef41da83c10032199c01680070d661abc356816b01ba0d6414781f707fa101c020847501be13842b184b705221f3a06ec20d0afa0372097c09b0262199c00c84e513a629d441281310032026c27289d314ea00b4240807b00f211a408b86b30782199c00384130082213c0a38b09149d045e04d8019005a199c08b8c870c4a188c27284ef048e046409741178262026c1de8667005a00640038c29022e140460a849303e6078c614802d0d6604c40da8355168629d462c80e1067a089a0dacc29191a2c340704117803230a4170813101360f041d28667005a1acc00384e509d2274c23484fb0232044c2408a7518b2209406e84130142010431b8cbd136e230433d87ad14a2294c4cf854c813700b435d809a81b7045c0fb409b836a026c27e85010382036c00c802d0cce047410486af0c4607dc44088248413070404d81b5023a13f428080db0cce0064098835b03bf11c40fb411d8cce006408e41b58ce204c404d84fd0a02070406d80190cce00b400386b3036a2cfc0ef81f706b61abc30e86550446037a0efc481082a102c02083e101bd06d609881c10cce00b400386b3036a187406f80410caa10520dac1310382036c00c8667005a001c35981b50a1e037c5cd81df029e09dc27741df80321aba0dac35d0d5d026e0e0802d0032199c098800709ca13a46238499036a02dc04d8437029e128c35786550c3a09d20e0c02d0ce21aec00c8667005a07040ef8c150a6604720efc0db0032199c098802d000e077a0e0c0190cce04c401680070412070408c81f309de09dc32a840a8413091c08d81b509dd070600c802d0262199c00380db03be3054299850109e21acc097848114ea105420580e100820f8406e80a10382293c4608234825f00445b0800f0fde283409741f386ae1aba0efc4e509d2285c08c8a15036a003c219803b0882120c42141b5890210a206dc667005a0064098807b00ee189435d81b50a02077c3a480db002a1c643f7809b03c7037408ec825127604c206ec16b01b9036e3388667026200b40038625036a01dc00c81df0aea140408e82770abe1d2435d86b301be2e6c06d8a331049037e06f814683bf00b400c862506aa1aba0e0c8e5135a175c49587b9087d06d600c802d0c4a01dc27486af06aa0eaa0a3c5d70369006633a80190922051a0dbc3f1191502ee02081e8803300b435d802d0a42148c00c800d0262051c62781110d6602ec04e8b4b0eae199c312851d177206dc41240078b2a001a0dbc3bd00c209841e080f701f220b420483fd080e0b6c5bd86610ba206d43948cee836b239448b898f125626643f288c6828f19c433a802d0d76199c28e88250032051c26f8495013e02fc00985210a46003400a86e7005a1acc1918c1504c2199c28e8131019606d43978595060e21d40cd81950e7620844ae82310e661ee42e8828d11fa21f445741b5800e2bf420880410e76037c3998917125601b446341478cce147410480188177005401686b302362eb41aa82ef08661aec30f40198cea148c290851d0cce334c09880bb076a199c016851d0c4a01cc00c8501182a124c13081f302c21aec5dc8147104905861ac81b504a1006601686bb0cce147400c882481db0d645b840198176313c09883b500e600b431283c1074a199c35985230a3a00643e685ff152229ec095814701da32f44608cb30f5a29443638161133e336a0b0c99119ee0fea0a3c83f026b03e407b804105b50066098802d0c4a148c290851d0d66199c1aa82c3022607fc482832917720f0c00c8261036a06a433082db080e2f4a05dc5230a42147433380bb07fe2bba05dc671005a1acc05d8c9081db0b24020816081bb20b416d80f881771b9c01686bb005a199c09880dd0d6602ec660802d0cce001c28e86b30262209424c87570706104402080df8e7623043d68cb281bb1cbc2ca81b707cd02ee24c80bb16ee2cac0bf40bb86aa00b435980b701762ecc0bf40bb816e028429185210a3a00b435981310cce138c05d8007197a03740398afd0586104417b81bd008234944608cb30f5a294c695854d0d0633dc24440dd8cce00b43598cbd09c6005c1d183cd0a3a0d5401686b30a46148409a80dd01da230459b819b01bd04d61e686670a3a138c05b8523026a0d5401686250d6604c40a381c115762f4c20081df042a01841748b4e83bf230422b85d1046a33ba0cec85511ae21420a3c9b7005a199c003851d016e0d543598521026209940208bcd090608540de81e90336257c57b898b0d062dca06fc67b0f6627a42ab83ee81770b5c39781b700e500d6132880c805b19d40f180bb0cce00d4016849103be278467e84e8805b00d409881e3077a0f0405d86670a3a14842918485001a0424317866d092e2054271809f017e051c06f80cb0846))) (q (q (ReplayFast.packedGroup 6 0x291437a838113de044c08d82eb01be1dba036c0db197a014606d898300a6008401286b30cd6263c25089a700da268400c895301e22664028874b07be24fa078c3eb07d22d8408c87ee81c718b43aa8ae881bf27dc4fd40dd8e8e083458640db81ba014c38f80da81bb009401080530ab20064565832080af06b402b40db80320e7206ac2870391009e01386ae816f18343b1409d9892189c1ad87fc813706840e9406d80da2d841ab8be103e501b6316842d13be0cd435081fd0b9501663c981730389014631c81f316c100a601489a707122632014c83d1722231a010c01900420024012803900ee18cc5f48359069619f43ed4021804a0164010802906961abc3178cbc8053016401089ad004a00a41aa889a80531abc31286ce80431ad402c8021004a02dc4b2807700f600a43a483590c5e22145fb8575179e037a014c0b700b22594014862f161a01442f68c7c80a302dc02c8965004a128404d80250d6601644c180b712ca00844958917005201444cb81430032254c1e684a303861bf4192841500da231c020831880db266447e806d03421cdc4f48556813701640128983016e2594010802903e2014600c862f161a092c4a9886f07c61c42014c0590042009435980b712ca260c33589a1134e00644a9807b131e00a44cc874b127e2c4c20f40298032254c388807700f62fa431983e3049628cc028857c8043016401280b712ca00644a9898300ee01ec1aa86af110a008414d80d30631008600c805912a6009404e88e5016e1ad449589650d66260c3dc809b0e561f4433583c711fa00644a989a7133204244d0860500f6091c443884100ee263c4cb85d30e9624fc58984a10fde01cc1e6810105862afc53384a305ee1e5405f806f0052008204dc025078e016405b899912ca1acc4f4866b01a90166012801901b618bc3a480e30d7626cc586809b10a6016407684bf12fa23dc49280dd12f503b64a6891f11e2252c06ec56d0f21016600c80590b76036c07180dd004a26cc34387ab13e618bc586832b0d761d2447f892d05522b1a04dc09b0cae31f2071c02501b618bc06e836a81bf01ec2be80ed00e5037601280590d66036c35a862f0e920374335899700a62c3419580e301e2037c26384bf0946033445040f18c5e01dc03d869b1821038e00c891f11e20aa43c887ab13e62b1a06fc077072e01ca06ec02501b618bc00c8be90496159c4d983e30739036e02c807b004a014c00c839d19b2128c1ed857c80b300641aa80590c4a082a02cc05906aa01dc03d801913662c3444282490d9e0b8c00c86dd1aa61b7402c83550032036c4d986cf161a180c25f88f102d2107445b40db804a00641e38d1880b3009434f805881ab0d545868603004a0f1c4cb8ad4816f00643c0409d862a016602c823f13c5014600a8567074215d2012c0190a3a148429188b90a3a0064012810900a21ac404e89330659027600c8051004a042448386b11289009601286b900a1009601286b700a1009600c851d18d6009428e8547004a006402880390a3a1a4419640258032014401c8009129e241c334891f0c66235417c80250b1a15840cd81bb036223c414b8545116d009646a891f0c66252c2e9809d1262166444e891f11aa0be414b8025116e06c45fc409d8b0a22dc2cd85de80a700644d94051803231ca016c97f12f6236c56888bc803300b435d8675013a305401680190c2e14044fb8b571a92014c0288667026202dc06d807101ba035425140dd8d5e05241ad867f104a02c409a40db8032199c098802d000e0144029809d0c2e305428089f701b62d5c6a48b61001a283466840db890210b416f40b78bde00b204ec01913c2199c0298051005a185c3038b6106c62b6c0078c43168600ec519826a80a704c401680191986014c28080dc80a719d400c810900ee01442748adb005a185c3a486670262001c04d86bb00f61acc02983a50782036c4db80b709422c3425183f90656092c12088df017e027433080730ba2342c2d9817b01be1a1c475890f051629a460b40df9322246449688ff0ada0be467440db803200b408486b30cce330205bc13100a60f04333802d00a213a400c8adb0c2e1d24003809b0d76042403b807b1986037438186af00b604440958659049601cc3a08d0b0332078425c409b80ee01ec2b28c4880a7006408480770692014601686bb0cea0064016805300a2305426e87ca80a704c402983b50cce148c290851d1a09014601686b301360c8c0988053076a148c29080191986185c24b80dd00a205b406d813d00e6138c10085ce80a300b4359809b0cce330401680190262330c06e805b0c2e02dc02986b301360ed41e086670a46148428e800701be2a7c33087030b8e07ec0398197080e1f3c02880bf019607a44db88c118fe1eac1a689f3181612d447940df805a00640988cc301ba016c30b80b700a6125c35586b301360c8c1e086670a3a001c2e880df0026044406d809f032e13b405f80ef01e2032c2e081ef136e09440cd834d0cf625742c181b681bf04c41da83c10cce00b435985230a42185c1228073040226240b087290c1d03764fb8920816f196c11e85c6813704c402983b50a421474333802d00321acc17f8109063a133c41440538a4614843338131005a001c00c86170d66026c05b8501182a014c33884dd13ee) (ReplayFast.packedGroup 6 0x8d648c865d003220c2118c66d0b7508a62ee818313e101d61648074844f14fc29e817d036d037e00c80de81c7038c32e411f8ad6212a05bc56b016d043e0aa847c80e3043c0384115822a01c206bc0d700e102b60568070816302c403840af815e01c208dc11b00e102460488070802b005408f40138026047a080c6710bda199408042238db226c210ec2fd12a9085659784a0841f080c128420d8bda07ec105c0190cb908263f488e483f707ec338803883f700642f685e50d8907de4d48685180200644b941f38b32078e0f18a5883e30064634413387d2157a066c0cd003204ca066c0cd0d6207be57681ef1345033606689a50d1e25e20f7c68f12ed07a6316862f0019027e04f807083cb242c489869312e1078e2cc80e187c6276c23980e083bf0e2c33041d987f2318a0ebc473013107260aa800c8387186430d800c83830abc0c08768837715ac3058c1d0c8d06de36a83a70dd906d62e3846d0b9906be1a78538835709642bf81ce831b12f449a418785e60bb40a78364830b0d5c1aa800c816702cc038416d861e0bb20b5c20505e5038625280e1094105861908d00829718ec2a5412f889610c4097414786820032097c5bd0abd02e64c389af0e7a1b244c389af167a165c30a812f01722d6c41241438c2a17a433084450b89043608684ec826b1f240f4413192ce12ec454412f87c22c2a095c96d0afe22ea093c94b0af6254205dc0bb05b904761608a10801724742648924800705f4001800b04f6049c59c407580822cfc0698aa702962a92018c5270a4a0032017c02f00620a34409407386b60032038c07500e601c40064117928e12ac4ac403b965a26d2007c58317b9003601d8667001e004400687bf0fa60044006800f13f900ee5b0800f0022003401d8b43094a20a2088c05b03fa2d8a071cc0518d2305430a824c81c3127c0aa854a81bf08dc3b640dd90e2006444740db97622a7417740cd8d121a2c4b840cb8bb62fb2064c4f912ee26142798954817b010416a8109070a07b40c283368173010416a810904de31443c9833702ca02e4116821f045606140eb40b9808200dc13782d518a21e4c0d680b9150204240308197017a083c1ee83b7081e19542c840bd85aa02b406d40b980ba017c2418197077e17dc2ae840e80b30b54020805903d900de01b82cb00820b5407d80af017219bc05e80cd02ca032406584a707b62832066c0bd006e30ac13c87e9006e010416a80fb017226ca05ec66f006e010416a80fb017202f459685ad13a2037a05ec0370596059402082d501f602bc04c80c91a6a00dc1658165017903260c38b8b001d02f625280998a52006429640378cde026407080dd01a2033406480bd0b5a006c088811f01a60b5402080e3022e098c12581e5059e061c030803707661094651411796860d9c1ef830905e607f41028061006e0ecc3a240e386962a345a140e1813202f42d680dd0b4a19d406880cd0b560b5402085fb01c600dc0c38b8b01c22d0a071c11101ba034c33a80c9017a16b400d85a50082005c1ed80e3081a0ecc18d8061031a0b3c43c81c482230b5405a80f182ce26ea071cadf0746111423084348133037406880cd05aa010404c80f107b6103462580e28203309c4d640e385aa04044dd816701c5040616a80b501d20442078c037030e2e2c5a183df081a119453a409981ba03440668675017a16b416a8041013203a40b380e11686038c1d98037030e2e2a070ca8d01bf2bec66584bf0d2d026606e80bd0b5a03442d582d5008226ec05a8111076602640c38b8b16862a3436240dd8cea037200dc019003503763c580bd8192010405e807901a205943398bd701ba005c51440dd85aa02f40b289bb0192033c02082831119032e4d986b911a502f606482d5008202f44dd80f101ba2d0c1ef83d901be004c06581c5072207b206ec0f101920b5402082630f2607b40c381af01ba03341ed849f141902f606482d5008202e405780b501d2045c04c810108220f641ed8b4301c2098c05e4117802e061c3398a73001e037c1ef89c0820302641d9831b00c209a408040c985aa01042ce810901922d0c1f080f1082602bc2338a5f14b20382064c59d05aa010449e80c902a6059403889bb07ba02d42098411089a044618d82bf00c104260d8826303d9040607a81ed07260a440e240f580f601dc13181ed0f7a0e4a078c2d5008226ec209841102ce1134071c31b1876018206ec1c500f601dc06e40df806e03840c381ab03d503761f9801501c1036e064816501e902762dd891680db1a9c354815880a7199c00440518032314a012c7a10c9d00862a98a390f210066028866500a2009400c800900da1ae462486b700a600e4010809d0cfe128c00c805100720084012800900da312431386b900a61adc04e8bbb01b616642b084e9093a23bc43385c6813b027421686d7054e0c9a06dc01900a20094004806d0c4e00e462481d901b60fb433e855e81b7006401c80090d721312036c0510032014c01c8c9080a71ac4028c0db00a2245c65f80db00a2245c00c89531306014c012806d0e8e2c3419586b51256037406f8a3301a6229c52a88ec81bf11a44ea406d81b60094029802116c2260c00c895315960c62028c0db0042009402880df00da038c2f840df80a2036c0298021003201b42f8862d085a)) (q (ReplayFast.packedGroup 6 0x23433d40818136220c4478025110e0204046c2bb040d020606688550f6e1b943d986e1111e018c032804700ce0114024800f0fe200944438579010a020404181d30336068442c808d10c20de4195829305822e4a066c7b70dca026c441888f004a221c15a80cd040d026e447806300ca011c03380450092003c3f88025110e15e404280870136222c0cc8855056a05dc3438195138a066c0d0885d10fe1ecc42c835315a61934327829b0c0617442e385c51852080c23581c8833300940cc409b911e026c35a886081371a5417f8025110e0aec0318065008e019c0228049001e1fc42bc80850106021c60987b30f6e0c5c56986e10dca06043268ae301361dec1bc860505f2178c19d870f0f3500960ec80250cd22152066c3050ef500960668883004a199443b402580c601940238067008a012400787f10aee021404381810bb2009452340cd833a033204dc06300ca011c03380450092003c3f8808501020a8404d419d8fd2018c032804700ce0114024800f0fe2071c13c82af060a1dec3a787170cca01342b8819c804b294401240cd8d862182021c86d095621ca007c04700ce0124032804500c6010c12e81cd10aa033444381df1116003c43b82218ce21842103c6bb10c1003e15a81810b06003c52d823a832b021404385890baa06520efc0cd110e073442a82b5040e15a4023806700920194022806300860974335866d009a077c46b88690302220c38a859514a228844324207856a011c033804900ca0114031866b0cda013443481810b0608ec38a8a511442219425780e110d9077e033806500c601240228047009a235c52d8ad083b3198c44540cd808603320e8c86d096a21ca021c043039b19a40ccc88703230b8c439404385fa222c042806700ca018c0248045010e011c0218883032201342ec857f0c9e0bf444588550086220c023804900c601940338045032201342bf85d90639065615388108323010c441885503a2199444382b50b1220440bb87b303362b4c16f856082ef021404082b51719010e0c882fd03a2071c30a81cd03be065443b85e50a9e19c42c58b47060e17144e18177088e0764218866104c6010c1368206832b215417e888b03a22e540cd8199032a21841828220832b07445ca819b03321b843d9822d032908863708751055e1dea0efc1cd032221540e881c700ce01940318049008a011c0ef82210099077e30a85e50a9e19c45a389c303b2077c1314221844207445ca886703a20bf44458b950336066437087b3045a221c135868510e108b615a8b98839b185442a82fd11160744033806500c601240228047063201340e6822d05720662116c2f7010a020c37086870ea221742fc87eb06560c3443082af06e507360e8861505fa222c343885d05e626fc2e389f7022604ba0ccc181010a02040e682af056a21840cac6c3110d064642a81c700ce01940318049008a011c0c88315009a06540cc8173045a0c8413b888286430bf444581d1010a021c2ec857f0ac2180c325831d975e1e8a18ac1c703220c5444183198bca09da18ac85502f60c543328886862b0ad42c4831510210c5e33d8315946208ea17ec2fd0cd621da17ec2fd0cc6221a17ec2fd056a0bfe337885485fb0bf4441857f0a6e071c33d87b30dc219bc0ce42fd8d7a221c2c186c110c20aec0e88085010219ec3d986e103a60ae60cd8b9483a3019c0328063009201140238569057201340e8888705fe19bc17e885485ff011c024806300ca019c02282b9009a07444438569010a021c44582ff10aa19d443483150b2a220c2ec864f0f46058425786df10da2e645a282ab10b10c5617f88550cea21a4023804900c601940338045057201340e888870986219217fc0470092018c0328067008a0ae402681d1110e15a417ec2b511ae1b843d98b9883a315a40428081010e1fa42c985990cc6199c0c0888310ca222c43485d9075a2d343c3878914a21d8438d87a107ee074432583cd16a90bae43982b510aa0b8e25f867510d10b7e3018b4085731634443858f10ca132443940df81be1a1c48d40b9817215ec4d540df85ba1a5406f8203067e17e430d86c481bf037c34a82dd057234ec2f486c485730b744d78341187210b416f82b90b9e0b94175827505c3305402842df81be0b7434a86510d890afe0e186c481bf037c4ab82dd15d5037e15f80df084e10b410d82cd0019037e5e180de85bb199c331803885b30a1416bc67303250b3e00c8665135e19c462942cd8232284a021c75505b200341a0821300850b0e2cb801a857f0cfc51784271a7505661098158854f28d4327410d827604dc086842f013d00e660280390cb9070624681c081bf037c63a8c14829f053c009429785da0d441a7800c85231ac44bb428f815e027a13bc6150b8d02e629b8679164a15b405c899c84eb09d40bf84e909da11ac006427582322862138c59d14fd09ae333803884c70c1c138866084c318343b84249849e33b20d4c26500ee010444481a901162c52123c03114ea1782058c0b101f509161ed83b51735052e25284a101a2052a120c345068e003211ac26d00c1005600a814d0025005668b814d002908c61188234813b07cc04e423183e608c448b40e181c229620f9c667120e0904486824503e633aa122c6671a390906333800904822ccc48d42418d62) (ReplayFast.packedGroup 6 0x20c1ed849f047e048404280f3082a19cc1e44085850a062404f4083894a03bc01d407f80620d2c2928675006e0b441c986bb04be121403080b501f20a1424f840b00a719cc5628192809319d401b82d109422b2c58984a307be003433986bb06960f24242841501de0e4c12f8bd50d5d01160268045006600dc33c805300fe012435d80828093059c0308569006e19e4018834b0d761a9c33d87ab13e6012412f82d100f2129410f80bf0e3a0942041c4a100930f8c024407f8cde001c602407980f20a12029c66f009a0b4433c805307b60f7c201806501fa03fc06880b5001a018412f8189072621e41a586570d89014e003866f009a00dc25082d10cf23014018834b0726011c353825f04e6159c024c6730b61011e32f8392800f0b44024800706360134337805300fe020c00680470415020e28d84a080ff034452040538032013432e82cd00a5001e024866f0cf2006400386c480cb02bc04580f8800f017c02682d10cf2001c241820b06120b34023805312c2102c228876a809319bc33c804d009201fc02683e3079a19e40038065006600dc00c86730462230433d87b313d21a34531407f800e019403f84830826020607784a480ff059c33a82d10636142c0308079050a062425280ef086e022c593841080f303a4252406582ca014c032896109410196184803705a20cfc0bf82ed03ea080c0ff854905b2046c0798c4c80a70c241ed83df001a0cfc0bf82ed03fe046a024c0190091013633c85a6809319e433786c4808f0cfc176823d0725011647b867516dd00ce33a803305563372019c0370cea33fa017c04d1082011c4178049005e014c0268841006620dc26688070cea01e45a28b34805f014c0268841006620dc03287ab13e620bc0228827099a201c5a2802e80cb20bc03f880b009a0194420407f81020134420858300fe20ca040c04d0cf62102029c81f009a014c420407f8ce20122032c06500f301344208033106e12d441384c900ce207a022c04d0089019e2ce83e302950196266880680a71324417403380660126411804d00a500ce0198675101d00ce02688410092209c01989e90f66019c33d829d05660adc152881b100e204c5088b3f0102271a019c04d108201940194067809a2104032c56d106619c44118053908212fc417404d80a62124340804c80a7006435880531055018e3f5820505590136331884480930124415804d1092011435880538d0a2112026c0490d1620aa024c049008b011442040498aa2014a023c827008b12d4417404390621a4c4bb4039840a07f408a810b084a0182012c07700f20a5c0c3400f8cce00e2004c025110e199c0128887001e002443886630d0a222a007c025110e199c434804310e60094443800f10a2166c333886901c212f44324025808e0124031806500ce0114110804d004a1604432856d10f621cc25a886d07c615a40a589ce804b011c024806300ca019c022807f04ba1a24012867b0f5627cc042888300fe020c3db86e5111e04cc43080cd0656021c30e80dc810f02c4012877b05ee023403e82ec8107011c024806300ca019c022825d0162066c0468859004a217457888610d821a0c445407f810a220c012867b0f5627cc058819b011a2164043886100fe0094058819b011a19ec3d589f310b204d4023804900c6019403380450442013401280b10336020c3f88c570c0602345448aa30389021e01280b10336020c046807d0cf61edc37287ab13e62164578877b019a217417b832b05d9020e0428883004a19ec3db86e50f5627cc30a808710c2020c06e888e810f02c40cd808d10b20094043807f90ba01fc099c6bb111d021e00788510b2e09bc0a18b470c2a02c40d681b1049a086c0308873096a21b40998c3100e20d040b188d902b1021601280470092018c0328067008a0884026867b0f662b4c04280870c9e17640bb40dd8162003c42881b10336023442c802501ba04d6195828881bb02c4357836103a102c605888728107023442c8025010a020c1998378816302c42648864816321cc058887b001e21445158b74816321cc0ca80b110c221cc0c8888f001e214406e85ab004a021404187b70dca0de419584bf10d219c426684b5109a21b40208245048e06a4132862504a20b4c09a4195804a12fc33d88690ada2d720c8c08d10b2019c0328063009201140238333097e21a4338819081bb03740bbc88b0cda184206ec6790d2a1b3a058c025010a020c04380b110ba05dc4418573138a1ecc3da8ad30ef219343018609111e03741a186af0d6a1434445887309ea14d2058c0b10d0e222a058c6c10d6a220c058888e832301342b680cd811a216401280cc82ef21cc007885104de13242668865109a0b5444440b1804a021404380b0819b1e445258838816318242b98a371389026e0388060811b0234007885110e6133426484b5109a219403a886c811b21cc0078851096a21b44e780d3181a129459f808188de0902012c873053a003c428819110aa0adc152884d10b212d426484bf10da219443480d310c6271c02083db0161003e012888705d6020400786811115003e17f8025110e018c032804700ce0114024800f0fe215e4335804d03020c5a040c88f0136220c04086b31115020601288870136220c447806300ca011c03380450092003c3f885790102)))) (q (q (ReplayFast.packedGroup 6 0x3c00c865d004a03944d68d2901ae04c2072c9ef116610b467840b9801e24b430f88e7135a0bdc01280190cba088c47f80b901ca018c047805b02761744106860119de264416180e702f605cc162856d172a266a073c0190cba22cc64a8a4909d1039600780e5135a027c05f89430e6a1d3c1bb80e71152022c52740e5801e26b400c865d080a09f43928a5313e61d341448b1906ea0ddc0cd80bf0396056c07288c9115203e407b81e10f86027a05cc13701b6241417285c6804b003c00c865d0312109c21685c30b7a0bd41798c7d024a092404d82f717820034012814906a20df4274813b021606f4077809f014202e434084a306bd02e600c80c9059e23a44c980b9080903be00780190cba2f9c69380ef0d020b3c33b40ef801e26b44aa84c701de22a20c4c4ef001e006432e809b05ea080c4b080eb1995061e00c865d085e28fc276817902ef05dc6a44179801e26b460a8c2682ef11cc0fe8c75045e0bc45e2824f002105d608c8113085e07ec1638a2f00c20eec006416f801e00644d88d37135900d6101834f0069058e00c80aa811b0234029406d80da07a2085c13b0651003e0858663001d0216042829f06f60954180802e82b307cc48b40c985ba26ba055c0c90155052e2b9860b15ad032634a8c0515da20c44b580c912ea132426680eb126a227c471824682430f7c00640ab92ee03244ba896b0cda0482043c0870155051e589808a806700cc1464143975230a41018030826b00c4075409b849e055c239800c8073080c0fe8039001a1084215809a824b0cfc0a340ab815619342a9845b00a5048625f8946815719343248219087600ea049c1a5065e0a2202ac2a90f5a294c13e87b70dca1eac4f9805516321ec401e80930155041e3178030814f04842e54095812a0494083400f814e003a099c1c116c904ae08a82ee824310b4006410f8ad61e343d085530e4206ec034875c814f029c090810f130a199c0f182808243043c2cc80a6822f0d4c544410f8cce0872086c451088e1392085c10b0d0a032201bc0a5015200da085c01905b903f61f2875a81e30b5407840eb81d612d407e8679137903f65d28a4e81d703ac4ac8679136619b4342896681e707ac11281ec81d719e400c8969136619b41bf40c985ba0a4416e86b90cce1a5406480eb124603cc4b9866512da17643e0819f0fd103ae07989730cca25b42ec80fd01d622ec5d787e881fb1994075812b01f903ae3318667019203ac333894681d703ac07ec97301e71adc16e40eb8cc625dc4b580eb113e19944b6848b0bb203cc4b784bd05ba24d435c89230fd2067c3e08783148e2b84041844f022e01d447a40f392d603ac44f80f312b2019c0c640e9874203a2079c4ab12d503ae260896a81d30f9446640e3809a1c4c0d340e186a612b452e40dd811603da039c35900e501de4d088e1054a23ea012c025002e046403b810f01c20d0464280dd0995038600c866d1949009633881190032038407484e91a2213fc5d881fd0292054c1a88341004a0c443cb822b0cce1ea424a85c70f72027c251860302f2066c07783b90d021b3407180ea81df03e407b81db05b503ae4d7899318ae2672074c0e102ae055406ec7bb01ba1c1a070c0191a61037608c82ef1762109c459810d00c1033608d84ec81972cd4463816f11f901fe390807f0aa502d6181856e806f019401b402f809200da004c02f00120982058c009005e089a057c00901950236004802f036d000e0048002811300bc00489f8810f002412d4085805e002412b4083801200bc2fa4081801200bc2f9407f80120f4a03cc02f165101a601786d4800b00bc0024065805e1b42029c02f0012272a026c02f00121bea024c009005e1bda023c02f00121b6a022c02f00121bc2021c02f001201a201ec0090ddd00ee00486ec806f0024375403380121b4a009cd07135d001e00983090cde001c00ac0430461004e003866f009a0b4400a8033050a00dc1ed83df015e00f407584a3002600ec10985270cb9004e33c86c50a4e004a01ec01302ca034407e401380ba004c006817f1646079410085cf0896304201dc6bb0a5500de1688033050a005402686750cde001c01b867900f2128425280d101d600ec0328673138200f42068453088e01140238c370b8a07ba022c5b10d8a1a9c58d8030807b11fc241800d1a2a16c201dc3b318961032019c01500be00dc16b817b031605d40b980490506005402e80070cde0134019803705a2014c009804505e600c41a5808900fe127c01d8c2f0acd00ee33c88c10b6219ec041803b0f5a1ecc1c9803d14a21b8412985b303aa23144648a47117d01fe1a580f903ca18bc1c8825080a7059406880f8809305d400a805d000e19bc0268acb14ea004c00682f30cba0d2c357862f03c9011600982f30cb90056003804d008a012403f8085002a059429580811659005603f804d094a021403f804d000e01140248675006e0b44068852b165a1194075840b050a014c1688285000e016c112821f002a0e4c1798cd4810b01fc250804c80ff01340038045009219bc168867907b60f7c03f808502ce018425180e90116062414240858cf20b4432e84a301a2003419f839304ce1b1203fc2d10a56127c0b2815701f20e4c05a82350d89012633a82d100921494018852700fe059c03086bb090a) (q (ReplayFast.packedGroup 6 0x446028019002a07a41ab8726802f003c0088c050032185c3138537004a005c2d881c701561a144cd89ad03ee15cc00a81e9027e180c3ff869318060bdc01c8063006a02fc03883950cf6315c3d581a3034a27cc145802706d2086c18483390872239c3a1805100d1009e0078011180a006400a81e906ae055401340518ae619ec62b8405058a1ecc0d280a303062b4c4f48086806b003c01280170072018c17b801101561a1460280190c4e266c4d6861703ee15cc00a81e90c0600d410d830911ce0b1462b817b03361f0c1c6806d05d22e5c08a4035801e00446028019002a07a41ab80270022301400c8107006900e60078011180a006430b86270a6e16c400a81e906ae02ac342803911fe07740a680508073003c03f89ac804b003c00880ab0d0a301400c8627133626b400a81e906ae015c0128051029a00e2012c00f002202ac3428c050032189c4cd89ad0c2e07dc2b98603079a009202bc011180a005400c81e906ae084c177814d094600d200bc011180a005400c81e906ae005c02b84770255015e007801700e2004400a80ab0d0a301400c8627133607a41ab89ad00ae00e601c88ff00ff0aa4152892d0612239a02bc01700e20044602801903d2018c02b807b82a2129c01a405780e2004400a8c05003207a41ab88b30122015c08384a880af003c00880ab0d0a301400c8627133626b430b81f70ae607a409f86030ffe259c62a805680e3003c008801501561a146028019135a07a462d8205141e23640984057816e01fa00bc00f0a6e00446028019002a07a41ab80170b9a015c174807102aa009c1d189dd0b4501c60088c050032011e317804680c700440558685180a0064313899b002a07a41ab88ff0072003c0088c0501561a1447f8019135a018c0f44051801e00440558685180a00644d6801503d20d5c14e805111fe0a54031c0cf01b204c2028c00f00a226b202bc011180a006400a81e906ae18bc177814d008f30b401a4039801e180c4d6829505360a746ab402598aa07e200bc011180a006400a81e906ae170c176800f084a00642e180170a6e00440558685180a189c4cd89ad0c2e07dc2b981e9027e18bc301801505ee086c5e0892d0e02239c60782b31826315c3d687b30f6e066c52989e90dca09ec0b881f9042233dc0c08c5b185a259c1e783d501760a1c0714019801e0064023801101561a144d68015180a1fdc09a40198022009400c80150b8e00e42e2405185520a9449689dd11cd011e0088c050d5e004401285c5002a171c1018c0506ae003423484a100c500ae056809e804b004405586850202009402380350056004400a8c05143a2a8c0064047804a00440158c0500f600d401886ae806b003c00880568057004400a8c050686003c3674025801e17ac2f489f7002202ac34285d1003226b400a8c05004a0a1c1a98c290cae00ac02380350c6a03aa023c00f135a33bc5e08a5d1752050c096820305b206fc16080e08057003c0088c05002a30a414380ab0d0a26b444e87f90c7633bc3ce8bc104250096007801101561a144d68015004a1b742648a4f16b62502012c01101561a1447f899113360094007801101561a144d6863f180a300c2dc86bb125a0aa4197833100562bdc62b845d0c26011c3cf402b80220054602832b01561a140cd809b00a10096007801101561a144d6899b0ada23fc4fb81230ba200643ff8015180a009435d892d05521e4400d87ad0f561edc0d281a314a227cc372853f0a7a0a2c01580bf014e0d541ab800d08b201c44b380c501860232038c1230ffe31140488071013e02240598954814f004400a8c0500c6026e357865b041e00c2031c00f00af02ac34284ea80a3003c2754025801e0044055868511fe26b4602819b0d7624b400dc2a913ea1e4200cc00f002202ac34289ad002a3014102811713de023c54488ff0ba2112c1958343125a0aa400c816b05ee1fac5e088e70036264414c8cef00ae266c2b68791058a1eac0bd89f314d61f0a00dc011002a02ac3428101011d006600880ab0d0a0054602811711fe2a244f7808f0202003c0088c05002a0d0c0a780ab0d0a26b449682a9065617444c882990cae04bc4cd856d0f221eb43d58a5113e614fc144817b03361f0a008c0190cba009408c80110236081400d85cf0bf2023c39c842d024a33c41b2401b801e006432e802502320afa008c00f00321974012811900220afc6a44011801e10bc00c865d004a046408980610022139469e810d08aa167c4d983a303860fa40744011801e006432e8025022601840ba842f002e046426f82370ba2114c5818011040606e42e7801b1996026c442824300a21a040b789550cea12641768905032e33bc5bb82d503cd01462178061046e114c58180110406173c04d80191362014406f867505f5009600c865d004a10bc0c384ed0d0203241708a3f085e05da012c00f00321974012817f05de0bcc0b581fd04ea3054031800d148a26ca031c15702a613bc6a1809e804b003c00c80250d021b2400c80de804b003c01280190cba26b4066892d00c60af415982a91152239c47f80e501ae0a3a031c019019a009432e80a706222f04189842700c602e2066c02500321974185821b084e27bc05cc1790199029e01280190cba02e40d780e501ae027c09b80db120a0b941a880a681af) (ReplayFast.packedGroup 6 0xfd424d801b0872176c23d8a9b0376305c004817b079601341d283a7004601043af83b10aae066c3e1809107b603f465b401b80f21ed43bc87b315a600ec02780090a6a015432640058f221eb45298a5104521edc37287b313d22b4c3da87ab07ea058c21e84d709aa134c298852f09ee00ec01e8001000a04fc1988a8b028a07a400d8253017e066c25283df030a083c00640058eb20214004814b08be15542e883cd07a2066c01f80050a8205ec3e180910256085203bc3e301e6129202ac36f06e20152035c02b02c619b434782e680bf060c180806e80b31a4c483404f8a22017a022c2130131010e528894911b625ec45e809f12f900ae015866d00861a2c06440438d16314a015c66b008601ec01580c9009e0114096404f80560324096807b0086179c027804300f6179c02c806b00ee31f45244077842e0bba035c5e700b2085c01b81fd05e500ae03b84bf00f6010c01580450cda243400a8017004e007403580f880ef01ec021802b008a19b448380270cde0072022c5e700b20114027c0d900f901160d7821705de0bcc1a881fd001a018406780e3022500de05980e701c60182015c66d18a634cc015802f8d1a0272015c66d19ba314c199866d18a634dc03d80430cde002c2f380590cda0e7400b8b4918a6005431f87e31292252c478894d006e23543d687ab14a2294c3e289f301260a2c5038c1b005e1a94301804f011e00ac08e402f8f6e1b9428685170a2a14640178045087213343858217018e030c0b580cb012100be28b8519005d010e02181070191010e336804318a501ae03580cc808719b439884bf0b5d00be021802f0e4601da059c0d901e902c602080dc813f0604099407786f22fc41bb405180fe0ac404f809b00ee0142055c053009200ec05783af15c101de03b808c814f1f6408d408b816e27ac049407d816202ac02cc05901b6070a03bc2c900ed017e289805280ab0acc3db86e5016a015202ec0cf01d1016606f804f15fe0392007c0b3021a003a027c0cb0b89003e007801080270594068400f8176029c0778117009e02cc14e8059063e017400986b5017219b400780170d16010402f816701e20b2c07f89ff0231017e033804100c2017c134838700fa352c09385cd01f6032c045400f81661ad400780b8802719b405986b5017202cc02c80a7017603bc14e80ed0166029c02c80e300c209a4351805d063e02ec02780ef0082045c14e800f017a004c03e80e1836a038205ec0410b3a042408a800d017a18f2076c0ed02ce049202ec11700b9049609c89ba80bb1a546104059817603bc053805900ce0492007c689001d016608b869d01661ad405c80bb014e03bc020804f053a01642d2868b026201741d984470d1204bc0398bd30596004c5e18a0e82631ad4344807301623552097c0b30d6a045c053829d070e0e4403e816d0025017602e80410cda017c1c3839100fa05b4096c68d02b101f603e8b68824f27fc177801280bf010455582ca80b3045c34a8c210166017c02e80a7017603bc020829d17d60e2c1c88059024b19b400b40e183fa31d409280e10b6d035e1878127141618a409280d7001904ae1018a02824f282c04785c5019e032c0588125001a086c09541158c52045208dc11b0b8904762e2824d023702c4030404f809e02ea086c6c1002102ee05d839f021a0822077c11700c6022425e80570cda0042027c0b301de013a08cc49f01cd013e059811701720044344868d0d1601cc0ac87d9009e02b60b380e30159045e05d82a5000502b606f816b027a02b406580aa81a303441654115819e171207ac0b101d102ee08a818f0cda01c405d88f680b30b2c068804101ea0164006826908c60f7c030844d082502ee25f80ba81ff03fc4ff80ab064a1bf4206411580221ad4059411381be02aa086c2a300a1042e08380c900e61a3c0b141078d1201ca080c147094503e659f801681af036c17740cd81ae0334006402f82be057401740f3817e03441468c2f14d9000e46d82090dd2000c4734025804a1292077c6b5002101ae035824b023903b62688506815713b405540e989ca02aa073c4e90155039608d80aa81c7141405540e189c202aa06fc1130155036e08c80aa81b3140c05540d78a3e02aa067c42d0155033628d80aa819710bc05540b1884e02aa001c6950021000600080028047008c05840bd8b3a02f201bc0ed00ad009e0138016803f007c01b40c5824e015a05dcd2300ad02e665480c880ef01042ce80b8801701dc159800b00ee0acc15b8897166e02ec05940c389de02aa05dc07501d502e60d9827101e6142457c407791a20af44498b3701662b0c03a8b588057022c015400f801e01da059c00f06f9029e00780ca8053003c0144013801e004a04fc00f0f71026e0078802811b003c4634089801e260a043c00f0ff501fe007892a80f7003c3664073801e2682038c00f11f901b600789a680c7003c49f4057801e254a028c00f114d011e00789988073003c4c74035801e265a013c00f02c201d41ce402587be01cc14d40198d66004200bc00f136500560078160802300440f881ee8023003c00880ab0d0a00544c889ad0ce2309a00ac0250022301400c801503d20d5c00b85bf18b601ec17a401780220054602801903d20d5c00b84770256009c0088c05003200940234027802e))) (q (q (ReplayFast.packedGroup 5 0x663ec80d700010056000830f0159003e0008ab5001b12fc3368168801300041878008801719b400a400980121a6c587800d019a084c0eb800b0222029a006c05d01ce036c006400b80020c3c02d80df022600dc06780448013000407180d90fb201840fe80e0800b252c4a788d502d22b9a001c8f1129a2d9c346841d120e05a445b40018cd600ac337866d00021acc0448057097a018c25584c1002e005401c807f000601b4005803500121c54002807501a6023404d818104b2073c0cd8024800b1dcc3a6804702c613cc043800300e2003c002815f01520c0c3e8837b0e5a1b8c094848f09b2040c1d485350c8a190c0874005800a022c3d0878d0ee61ccc0b184f3010e006c03c80190a22182c29a85530c9a0dbc1e68abd0515006e3c687730e9a1ccc279851302ba0cc454585350516190c32281410182154c087808107321dfc37f84da803313cc055807900a6012402687870f0600ec05787090dc60ebc221848f083202945c380328013011c0448057097a018c00b801500fe000c528800900ea027c0464009808e000c528811f14a61d9c02b84bd00c6058c279808700e2003c347808b00e600243e88693011a0564020801b0eea1ddc3be87350f1e2b4c37280190156182c0dd85530e4211ec1e8801f091e14ec13f401994a61f4438284f30a260cc400c8a8b05160a240578641028203040d180650aa60e6426d401b82c6000c3498a530fa2022c528811f0e0a13cc00d80ab00f21164288860b0a6a0614011827d014a02042ed80af0e1a0082011c15b00060bdc1b8836d08ee193408087a300621cd4101894305e202fc4ff80f6804301bc13e817d012a007c20d84da8037294c3e88163027e07a400c85d1011e040409580308033294429f8ae10102020c0608105012d002e03684bd00c600e403f805100ce0f8c0468029030209640048715039e066c437810a801306045288a5304fe12342a04005823e28ec02f4001805619bc001866d0016000400a80171a66009c35980d301aa230433d87ad0f66294c3708043097e252c1e588b712a22a1c0d5809d03362b92000c66f0056058c336806b19ba000425f8ba6800334cc00c80c50f221eac4f9800b0006005400b839d00ee253404987ad14a625444a58a5104521ed43bc89490fc617240b18059000a006c004804b0246057c1818001058a09f40bd83cb0146008428884790a690086050849b00a601340348709072a2e1c146819b0f8604045dc80b080371e443db86e50f6a1de43d589f302c6144c0ae8331151614d44a18643017e28b401040098f221eac4f980930f5a254452882290f6627a456989490fc6) (ReplayFast.packedGroup 2 0x21ac09040058cda000c005809d000208e40754003800619b401740039302000400580070006003c4bd8001001a00a463f87ad14a20012006c00d12f5003e001800b0002003c003857b000231fc3d68a51005a001633684bf0009001e0038232801b0034000400380162ad4000868b0cda005400c84bf0005)) (q (ReplayFast.packedGroup 1 0x436080010d6a000c06481070006032434580090259000e00086b5000619b462940038cd619bc0058003000219b4002801d002e0e7406989c70026) (ReplayFast.packedGroup 0 0x22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  intro h44 h58 h59 h61 h112 h122 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3936,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1043,Z1832,Z2805⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4006,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1295 u58 58),Z2043,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z580,Z4076,Z580,Z580⟩,Z1492,Z2362,Z3390⟩,⟨⟨Z860,(R Z4143 u112 112),Z860,Z860⟩,(R u128 Z1620 128),Z2661,Z3776⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3956,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1091 70),Z1881,Z2839⟩,⟨⟨Z421,(R Z4024 u112 112),Z421,Z421⟩,Z1377,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u128 Z3198 128)⟩,⟨⟨(R Z630 u69 69),Z4092,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1523,Z2422,Z3547⟩,⟨⟨Z907,Z4159,Z907,Z907⟩,(R u65 Z1679 65),Z2685,Z3827⟩⟩,⟨⟨⟨Z187,Z3973,Z187,Z187⟩,(R u71 Z1144 71),(R u6 Z1925 6),Z2863⟩,⟨⟨Z486,Z4042,Z486,Z486⟩,Z1404,(R u44 Z2236 44),(R u128 Z3305 128)⟩,⟨⟨(R u7 Z697 7),Z4111,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1563,(R (R Z2565 u49 49) u58 58),Z3603⟩,⟨Z948,Z1733,Z2736,Z3876⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3989,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1193,(R u71 Z1988 71),Z2908⟩,⟨⟨Z526,Z4058,Z526,Z526⟩,Z1428,Z2311,Z3335⟩,⟨⟨Z758,Z4127,Z758,Z758⟩,Z1583,(R (R Z2642 u113 113) u123 123),Z3658⟩,⟨Z991,Z1778,Z2777,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1053 u69 69),Z1841,Z2811⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4010,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1344 u25 25) u59 59),(R Z2063 u112 112),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R Z602 u5 5),Z4080,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1508,(R Z2379 u112 112),Z3425⟩,⟨⟨Z876,Z4147,Z876,Z876⟩,(R u128 Z1626 128),Z2665,Z3783⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3960,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1099 70),Z1889,Z2844⟩,⟨⟨Z440,Z4030,Z440,Z440⟩,Z1382,(R (R Z2222 u105 105) u123 123),(R u128 Z3246 128)⟩,⟨⟨Z656,Z4097,Z656,Z656⟩,Z1533,(R Z2430 u112 112),Z3566⟩,⟨⟨Z925,Z4163,Z925,Z925⟩,Z1701,Z2691,Z3854⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3977,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1152 71),(R u70 Z1940 70),(R Z2881 u64 64)⟩,⟨⟨Z501,Z4046,Z501,Z501⟩,Z1409,(R u44 Z2240 44),(R u128 (R Z3313 u112 112) 128)⟩,⟨⟨(R u71 Z720 71),(R Z4115 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1567,(R u122 Z2581 122),Z3613⟩,⟨Z952,Z1744,(R Z2749 u113 113),Z3883⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3993,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1200,(R u71 Z1997 71),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z554,Z4062,Z554,Z554⟩,Z1462,(R (R Z2325 u105 105) u125 125),Z3353⟩,⟨⟨(R Z787 u112 112),Z4131,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1587,Z2647,Z3713⟩,⟨Z1000,Z1786,Z2782,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3948,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1069 6),(R Z1849 u108 108),Z2823⟩,⟨⟨Z368,Z4014,Z368,Z368⟩,Z1365,(R u122 Z2160 122),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z613,Z4084,Z613,Z613⟩,Z1512,Z2384,Z3465⟩,⟨⟨Z892,Z4151,Z892,Z892⟩,(R u128 Z1633 128),Z2677,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3964 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,(R Z1900 u69 69),Z2849⟩,⟨⟨Z451,Z4034,Z451,Z451⟩,Z1387,(R u44 Z2227 44),(R u128 Z3291 128)⟩,⟨⟨(R u70 Z668 70),Z4102,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1540,(R u44 Z2448 44),Z3572⟩,⟨⟨Z931,Z4167,Z931,Z931⟩,Z1715,Z2695,Z3861⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3981,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1158,(R u70 Z1949 70),(R u128 Z2887 128)⟩,⟨⟨Z507,Z4050,Z507,Z507⟩,Z1413,Z2276,Z3317⟩,⟨⟨(R u71 Z727 71),Z4119,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1572,Z2594,Z3617⟩,⟨Z974,Z1758,Z2753,Z3901⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3997,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1210,(R u71 Z2003 71),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z559,Z4066,Z559,Z559⟩,(R Z1478 u125 125),Z2329,Z3376⟩,⟨⟨(R u1 Z795 1),Z4135,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1601,Z2651,Z3756⟩,⟨Z1004,Z1796,Z2786,Z3927⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3952,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1076 6),Z1857,Z2835⟩,⟨⟨(R u65 Z396 65),Z4020,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1373 u123 123),(R (R Z2165 u105 105) u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z622,Z4088,Z622,Z622⟩,Z1517,Z2392,Z3512⟩,⟨⟨Z897,Z4155,Z897,Z897⟩,(R u1 Z1653 1),Z2681,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3968,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1127 7),Z1905,Z2855⟩,⟨⟨Z463,Z4038,Z463,Z463⟩,Z1392,(R u44 Z2231 44),(R u128 Z3297 128)⟩,⟨⟨(R u70 Z677 70),Z4107,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1558,Z2554,Z3579⟩,⟨Z939,Z1724,Z2700,Z3866⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3985,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1181,Z1958,(R u128 Z2899 128)⟩,⟨⟨Z519,Z4054,Z519,Z519⟩,Z1421,(R u61 Z2292 61),Z3321⟩,⟨⟨Z735,Z4123,Z735,Z735⟩,Z1578,(R Z2619 u59 59),Z3635⟩,⟨Z984,Z1773,Z2764,Z3908⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4002,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1269,Z2019,Z3052⟩,⟨⟨(R Z576 u108 108),Z4070,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1482,Z2335,Z3384⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4139,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1612 u64 64),Z2656,Z3762⟩,⟨Z1035,Z1826,Z2792,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3937,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1045,Z1835,Z2806⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4007,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u122 Z1315 122),Z2049,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z587,Z4077,Z587,Z587⟩,Z1493,Z2363,Z3403⟩,⟨⟨Z863,(R Z4144 u112 112),Z863,Z863⟩,Z1621,Z2662,Z3778⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3957,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1093 70),Z1883,Z2840⟩,⟨⟨Z427,Z4026,Z427,Z427⟩,Z1378,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3211⟩,⟨⟨Z633,Z4093,Z633,Z633⟩,Z1529,Z2424,Z3550⟩,⟨⟨Z913,Z4160,Z913,Z913⟩,(R (R Z1687 u105 105) u113 113),Z2686,Z3828⟩⟩,⟨⟨⟨Z188,Z3974,Z188,Z188⟩,(R u71 Z1146 71),Z1926,Z2869⟩,⟨⟨Z490,Z4043,Z490,Z490⟩,Z1406,(R u44 Z2237 44),(R u128 Z3308 128)⟩,⟨⟨(R u7 Z703 7),Z4112,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1564,(R Z2567 u58 58),Z3608⟩,⟨Z949,Z1741,Z2742,Z3877⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3990,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1194,(R u71 Z1991 71),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z527,Z4059,Z527,Z527⟩,(R Z1449 u25 25),Z2317,Z3337⟩,⟨⟨Z768,Z4128,Z768,Z768⟩,Z1584,(R Z2643 u113 113),Z3674⟩,⟨Z992,Z1780,Z2778,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3945,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1054 u69 69),(R Z1846 u108 108),Z2812⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4011,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1345 u25 25) u59 59),Z2117,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z609,Z4081,Z609,Z609⟩,Z1509,(R Z2381 u112 112),Z3427⟩,⟨⟨Z880,Z4148,Z880,Z880⟩,(R u128 Z1628 128),Z2674,Z3784⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3961,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1100 70),Z1890,Z2845⟩,⟨⟨Z443,Z4031,Z443,Z443⟩,Z1384,(R u44 Z2224 44),(R u128 Z3247 128)⟩,⟨⟨(R u70 Z661 70),Z4099,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1534,(R Z2432 u112 112),Z3568⟩,⟨⟨Z926,Z4164,Z926,Z926⟩,Z1705,Z2692,Z3858⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3978,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1153 71),(R u70 Z1941 70),Z2882⟩,⟨⟨Z503,Z4047,Z503,Z503⟩,Z1410,(R u44 Z2241 44),(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨(R u71 Z721 71),Z4116,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1569,(R u122 Z2582 122),Z3614⟩,⟨Z958,Z1745,(R Z2750 u125 125),Z3884⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3994,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1202,(R u71 Z1999 71),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z555,Z4063,Z555,Z555⟩,Z1468,(R Z2326 u125 125),Z3372⟩,⟨⟨(R Z789 u112 112),(R Z4132 u112 112),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1589,Z2648,Z3722⟩,⟨Z1001,Z1789,Z2783,(R Z3924 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1071 6),(R Z1850 u108 108),Z2830⟩,⟨⟨(R u1 Z370 1),Z4016,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1370 u89 89) u123 123),Z2161,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z616,Z4085,Z616,Z616⟩,Z1513,Z2386,Z3501⟩,⟨⟨Z894,Z4152,Z894,Z894⟩,Z1634,Z2678,Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3965,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1116 7),(R Z1901 u69 69),Z2850⟩,⟨⟨Z454,Z4035,Z454,Z454⟩,Z1388,(R u44 Z2228 44),(R u128 Z3292 128)⟩,⟨⟨(R u70 Z670 70),Z4103,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1541,(R u44 Z2453 44),Z3574⟩,⟨Z933,Z1720,Z2697,Z3862⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3982,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1163,(R u70 Z1950 70),(R u128 Z2890 128)⟩,⟨⟨Z510,Z4051,Z510,Z510⟩,Z1415,(R u61 Z2279 61),Z3318⟩,⟨⟨(R u71 Z729 71),Z4120,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1573,(R (R Z2615 u49 49) u59 59),Z3619⟩,⟨Z976,Z1760,Z2754,Z3902⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3999 u112 112),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1212,(R u71 Z2004 71),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z564,Z4067,Z564,Z564⟩,(R (R Z1479 u89 89) u125 125),Z2330,Z3378⟩,⟨⟨(R u65 Z821 65),Z4136,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1608,Z2652,Z3759⟩,⟨Z1031,Z1798,Z2787,Z3928⟩⟩⟩,⟨⟨⟨⟨Z35,Z3953,Z35,Z35⟩,(R u6 Z1077 6),Z1863,Z2836⟩,⟨⟨(R u65 Z399 65),Z4021,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1374 u89 89) u123 123),Z2170,(R u128 (R u122 Z3195 122) 128)⟩,⟨⟨Z625,Z4089,Z625,Z625⟩,Z1518,Z2419,Z3515⟩,⟨⟨Z898,Z4156,Z898,Z898⟩,(R (R Z1661 u41 41) u49 49),Z2682,Z3817⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3969,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1129 7),(R u6 Z1921 6),Z2856⟩,⟨⟨Z468,Z4039,Z468,Z468⟩,Z1393,(R u44 Z2233 44),(R u128 Z3299 128)⟩,⟨⟨(R u70 Z679 70),Z4108,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1560,Z2560,Z3591⟩,⟨Z942,Z1725,(R u61 Z2702 61),Z3868⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3986,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1184,(R u7 Z1965 7),(R u128 Z2900 128)⟩,⟨⟨Z521,(R Z4055 u112 112),Z521,Z521⟩,Z1423,(R Z2298 u41 41),Z3328⟩,⟨⟨Z739,(R Z4124 u112 112),Z739,Z739⟩,Z1579,Z2626,Z3642⟩,⟨Z985,Z1774,Z2765,Z3910⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4003,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1291 u25 25) u58 58),Z2025,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z577 u108 108),Z4072,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1485,Z2341,Z3385⟩,⟨⟨Z845,(R Z4140 u112 112),Z845,Z845⟩,(R Z1613 u64 64),Z2658,Z3763⟩,⟨Z1037,Z1828,Z2800,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3938,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1048,Z1837,Z2807⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4008,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1316 u89 89),(R Z2061 u112 112),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z593,Z4078,Z593,Z593⟩,Z1494,Z2365,Z3410⟩,⟨⟨Z872,(R Z4145 u112 112),Z872,Z872⟩,(R u128 Z1622 128),Z2663,Z3780⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3958,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1095 70),Z1884,Z2841⟩,⟨⟨Z431,Z4028,Z431,Z431⟩,Z1379,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z638 6),(R Z4094 u112 112),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1530,Z2425,Z3563⟩,⟨⟨Z916,Z4161,Z916,Z916⟩,Z1693,Z2689,Z3829⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3975,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1148 71),(R u70 Z1935 70),Z2875⟩,⟨⟨Z493,Z4044,Z493,Z493⟩,Z1407,(R u44 Z2238 44),(R u128 (R Z3311 u112 112) 128)⟩,⟨⟨Z709,Z4113,Z709,Z709⟩,Z1565,(R u122 Z2578 122),Z3610⟩,⟨Z950,Z1742,(R (R Z2747 u113 113) u125 125),Z3880⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3991,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1196,(R u71 Z1993 71),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u44 Z534 44),Z4060,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1456,(R (R Z2323 u105 105) u125 125),Z3339⟩,⟨⟨Z771,Z4129,Z771,Z771⟩,Z1585,(R (R Z2644 u113 113) u123 123),Z3680⟩,⟨Z998,Z1783,Z2780,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1056 u69 69),(R Z1847 u108 108),Z2813⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4012,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1346 u25 25) u59 59),(R u44 Z2132 44),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z610,(R Z4082 u112 112),Z610,Z610⟩,Z1510,Z2382,Z3441⟩,⟨⟨Z882,Z4149,Z882,Z882⟩,(R u128 Z1629 128),Z2675,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3962,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1102 70),Z1892,Z2846⟩,⟨⟨Z448,Z4032,Z448,Z448⟩,Z1385,(R u44 Z2225 44),Z3257⟩,⟨⟨(R u70 Z664 70),Z4100,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1535,(R Z2433 u112 112),Z3569⟩,⟨⟨Z928,Z4165,Z928,Z928⟩,Z1707,Z2693,Z3859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3979,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1155 71),(R u70 Z1944 70),(R Z2884 u64 64)⟩,⟨⟨Z504,Z4048,Z504,Z504⟩,Z1411,(R u44 Z2242 44),(R u128 (R Z3315 u112 112) 128)⟩,⟨⟨(R u71 Z723 71),Z4117,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1570,Z2583,Z3615⟩,⟨Z972,Z1746,(R (R Z2751 u113 113) u125 125),Z3898⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3995,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1204,(R u71 Z2000 71),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z556,Z4064,Z556,Z556⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),Z3373⟩,⟨⟨(R Z790 u112 112),Z4133,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1590,Z2649,Z3733⟩,⟨Z1002,Z1794,Z2784,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1073 6),(R Z1851 u108 108),Z2833⟩,⟨⟨(R u1 Z373 1),Z4017,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1371 u89 89) u123 123),(R u122 Z2162 122),Z3158⟩,⟨⟨Z618,Z4086,Z618,Z618⟩,Z1514,Z2388,Z3509⟩,⟨⟨Z895,Z4153,Z895,Z895⟩,Z1640,Z2679,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3966,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1118 7),(R Z1902 u69 69),Z2853⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,Z1390,(R u44 Z2229 44),(R u128 Z3294 128)⟩,⟨⟨(R u70 Z673 70),Z4104,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1544,(R Z2459 u64 64),Z3575⟩,⟨Z935,Z1721,Z2698,Z3863⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3983,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1172,(R u70 Z1951 70),(R u128 Z2893 128)⟩,⟨⟨Z513,Z4052,Z513,Z513⟩,Z1418,(R u61 Z2284 61),Z3319⟩,⟨⟨(R u71 Z730 71),Z4121,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1575,(R (R Z2616 u49 49) u59 59),Z3620⟩,⟨Z977,Z1763,Z2755,Z3904⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4000 u112 112),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1213,Z2005,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z574,Z4068,Z574,Z574⟩,(R (R Z1480 u89 89) u125 125),Z2332,Z3380⟩,⟨⟨(R u65 Z824 65),Z4137,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1609 u64 64),Z2653,Z3760⟩,⟨Z1032,Z1799,Z2788,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3954,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1086 70),Z1879,Z2837⟩,⟨⟨(R u65 Z405 65),Z4022,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1375,(R (R Z2196 u41 41) u59 59),(R u128 (R u122 Z3196 122) 128)⟩,⟨⟨(R Z627 u69 69),Z4090,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1519,Z2420,Z3545⟩,⟨⟨Z902,Z4157,Z902,Z902⟩,(R u65 Z1670 65),Z2683,Z3823⟩⟩,⟨⟨⟨Z141,Z3970,Z141,Z141⟩,(R u71 Z1139 71),(R u6 Z1923 6),Z2857⟩,⟨⟨Z472,(R Z4040 u112 112),Z472,Z472⟩,Z1394,(R u44 Z2234 44),(R u128 Z3301 128)⟩,⟨⟨Z682,Z4109,Z682,Z682⟩,Z1561,(R (R Z2562 u49 49) u58 58),Z3598⟩,⟨Z945,Z1730,Z2729,Z3874⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3987,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1186,(R u7 Z1977 7),(R u128 Z2902 128)⟩,⟨⟨Z522,Z4056,Z522,Z522⟩,Z1424,Z2304,Z3331⟩,⟨⟨Z749,Z4125,Z749,Z749⟩,Z1581,Z2639,Z3644⟩,⟨Z986,Z1775,Z2766,Z3912⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4004,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1292 u25 25) u58 58),Z2028,(R u128 (R u122 Z3089 122) 128)⟩,⟨⟨(R Z578 u108 108),Z4074,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1487,Z2360,Z3386⟩,⟨⟨Z854,(R Z4141 u112 112),Z854,Z854⟩,(R u128 Z1617 128),Z2659,Z3764⟩,⟨Z1039,Z1829,Z2801,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1051 u69 69),Z1838,Z2808⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4009,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1322,(R Z2062 u112 112),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R Z601 u5 5),Z4079,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1505,(R Z2377 u112 112),Z3415⟩,⟨⟨Z873,(R Z4146 u112 112),Z873,Z873⟩,(R u128 Z1623 128),Z2664,Z3782⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3959,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1097 70),Z1886,Z2843⟩,⟨⟨Z437,Z4029,Z437,Z437⟩,Z1380,(R (R Z2221 u108 108) u123 123),(R u128 Z3245 128)⟩,⟨⟨(R u6 Z650 6),Z4095,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1531,Z2427,Z3564⟩,⟨⟨Z919,Z4162,Z919,Z919⟩,Z1699,Z2690,Z3830⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3976,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1150 71),(R u70 Z1938 70),(R Z2880 u64 64)⟩,⟨⟨Z496,Z4045,Z496,Z496⟩,Z1408,(R u44 Z2239 44),(R u128 Z3312 128)⟩,⟨⟨(R u71 Z714 71),Z4114,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1566,Z2579,Z3612⟩,⟨Z951,Z1743,(R (R Z2748 u113 113) u125 125),Z3881⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3992,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1198,(R u71 Z1994 71),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u44 Z540 44),Z4061,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1457,(R Z2324 u105 105),Z3341⟩,⟨⟨Z777,Z4130,Z777,Z777⟩,Z1586,(R (R Z2646 u113 113) u123 123),Z3708⟩,⟨Z999,Z1784,Z2781,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,Z1848,Z2817⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4013,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1354,(R (R Z2142 u41 41) u58 58),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z612,Z4083,Z612,Z612⟩,Z1511,Z2383,Z3456⟩,⟨⟨Z884,Z4150,Z884,Z884⟩,(R u128 Z1631 128),Z2676,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3963 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1103 70),Z1895,Z2847⟩,⟨⟨Z450,Z4033,Z450,Z450⟩,Z1386,(R u44 Z2226 44),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4101,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1539,(R u44 Z2446 44),Z3570⟩,⟨⟨Z929,Z4166,Z929,Z929⟩,Z1710,Z2694,Z3860⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3980,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1156 71),(R u70 Z1946 70),(R Z2885 u64 64)⟩,⟨⟨Z506,Z4049,Z506,Z506⟩,Z1412,(R u44 Z2243 44),(R u128 (R Z3316 u112 112) 128)⟩,⟨⟨(R u71 Z726 71),Z4118,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1571,(R Z2590 u113 113),Z3616⟩,⟨Z973,Z1754,(R (R Z2752 u113 113) u125 125),Z3900⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3996,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1207,(R u71 Z2002 71),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z558,Z4065,Z558,Z558⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3375⟩,⟨⟨Z792,Z4134,Z792,Z792⟩,Z1595,Z2650,Z3735⟩,⟨Z1003,Z1795,Z2785,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3951,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1074 6),Z1852,Z2834⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4019,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1372 u89 89) u123 123),(R u122 Z2163 122),(R u61 Z3167 61)⟩,⟨⟨Z619,Z4087,Z619,Z619⟩,Z1516,Z2390,Z3510⟩,⟨⟨Z896,Z4154,Z896,Z896⟩,(R u1 Z1644 1),Z2680,Z3810⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1120 7),(R Z1904 u69 69),Z2854⟩,⟨⟨Z460,Z4037,Z460,Z460⟩,Z1391,(R u44 Z2230 44),(R u128 Z3295 128)⟩,⟨⟨(R u70 Z676 70),(R Z4105 u112 112),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1547,Z2541,Z3577⟩,⟨Z937,Z1722,Z2699,Z3864⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3984,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1178,Z1952,(R u128 Z2896 128)⟩,⟨⟨Z516,Z4053,Z516,Z516⟩,Z1419,(R u61 Z2286 61),Z3320⟩,⟨⟨(R u71 Z732 71),Z4122,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1576,(R (R Z2618 u49 49) u59 59),Z3623⟩,⟨Z979,Z1768,Z2758,Z3906⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4001,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1214,Z2011,(R u122 Z2998 122)⟩,⟨⟨(R Z575 u108 108),(R Z4069 u112 112),(R Z575 u108 108),(R Z575 u108 108)⟩,Z1481,Z2333,Z3382⟩,⟨⟨(R u65 Z830 65),Z4138,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1610 u64 64),Z2654,Z3761⟩,⟨Z1034,Z1822,Z2791,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3955,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1089 70),Z1880,Z2838⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4023,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1376,Z2214,(R u128 (R u122 Z3197 122) 128)⟩,⟨⟨(R Z628 u69 69),Z4091,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1522,Z2421,Z3546⟩,⟨⟨Z905,Z4158,Z905,Z905⟩,(R u65 Z1673 65),Z2684,Z3825⟩⟩,⟨⟨⟨Z163,Z3972,Z163,Z163⟩,(R u71 Z1142 71),(R u6 Z1924 6),Z2859⟩,⟨⟨Z474,Z4041,Z474,Z474⟩,Z1402,(R u44 Z2235 44),(R u128 Z3303 128)⟩,⟨⟨Z686,Z4110,Z686,Z686⟩,Z1562,(R (R Z2563 u49 49) u58 58),Z3602⟩,⟨Z947,Z1731,Z2730,Z3875⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3988,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1191,Z1979,(R u128 Z2903 128)⟩,⟨⟨Z525,Z4057,Z525,Z525⟩,Z1426,Z2306,Z3333⟩,⟨⟨Z755,Z4126,Z755,Z755⟩,Z1582,(R (R Z2641 u113 113) u123 123),Z3645⟩,⟨Z987,Z1777,Z2770,Z3914⟩⟩,⟨⟨⟨Z315,Z4005,Z315,Z315⟩,(R (R Z1293 u25 25) u58 58),Z2038,(R u128 (R u122 Z3091 122) 128)⟩,⟨⟨(R Z579 u108 108),Z4075,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1488,Z2361,Z3388⟩,⟨⟨Z856,(R Z4142 u112 112),Z856,Z856⟩,Z1618,Z2660,Z3775⟩,⟨Z1041,Z1831,Z2804,Z3935⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
